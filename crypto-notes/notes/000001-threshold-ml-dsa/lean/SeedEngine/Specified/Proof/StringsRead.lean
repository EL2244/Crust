import SeedEngine.Specified.Proof.StringsTools
/-! Reading strings in turn: all allowed lists are equally likely, and the bytes run out rarely. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Strings
open Finset Function Classical Common
open scoped ENNReal

/-- The lists of values that a list of rules allows. -/
abbrev Under (ds : List Rule) (v : List ℕ) : Prop := List.Forall₂ (fun (d : Rule) x => x < d.m) ds v

theorem readOn_nil (n : ℕ) (w) : readOn n [] w = some [] := by cases n <;> rfl

theorem under_readOn : ∀ {n ds w v}, readOn n ds w = some v → Under ds v
  | n, [], w, v, h => by rw [readOn_nil] at h; cases h; exact .nil
  | 0, _ :: _, _, _, h => by cases h
  | n + 1, d :: ds, w, v, h => by
    rw [readOn] at h
    split_ifs at h with a b
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .cons b (under_readOn hu)
    · exact under_readOn h

/-- One step of the reader on uniform bytes. -/
theorem mean_step {d : Rule} (ok : d.Ok) (n : ℕ) (ds : List Rule) (L : ℕ) (g : Option (List ℕ) → ℝ≥0∞) :
    mean (bytes (d.bytes + L)) (fun w => g (readOn (n + 1) (d :: ds) w)) = avg (2 ^ d.bits) fun y =>
      if y < d.m then mean (bytes L) fun w => g ((y :: ·) <$> readOn n ds w) else mean (bytes L) fun w => g (readOn n (d :: ds) w) := by
  rw [mean_bytes_add, ← mean_string ok]
  refine mean_congr _ fun x hx => ?_
  have l := length_bytes hx
  have s (y) : d.string (x ++ y) = d.string x := by rw [Rule.string, Rule.string, List.take_left' l, List.take_of_length_le l.le]
  have r (y) : readOn (n + 1) (d :: ds) (x ++ y) =
      if d.string x < d.m then (d.string x :: ·) <$> readOn n ds y else readOn n (d :: ds) y := by
    rw [readOn, if_neg (by simp [l]), s, List.drop_left' l]
  simp only [r]
  split_ifs <;> rfl

theorem mean_short {d : Rule} {L : ℕ} (h : L < d.bytes) (n : ℕ) (ds : List Rule) (g : Option (List ℕ) → ℝ≥0∞) :
    mean (bytes L) (fun w => g (readOn n (d :: ds) w)) = g none := by
  rw [← mean_const (bytes L) (g none)]
  refine mean_congr _ fun w hw => ?_
  cases n
  · rfl
  · rw [readOn, if_pos (by rw [length_bytes hw]; exact h)]

/-- All allowed lists are equally likely. -/
theorem same_mass : ∀ (n : ℕ) {ds : List Rule} (L : ℕ) {v v' : List ℕ}, (∀ d ∈ ds, d.Ok) → Under ds v → Under ds v' →
    mean (bytes L) (fun w => ind (readOn n ds w = some v)) = mean (bytes L) fun w => ind (readOn n ds w = some v')
  | _, _, _, _, _, _, .nil, .nil => rfl
  | 0, _, _, _, _, _, .cons _ _, .cons _ _ => by simp [readOn]
  | n + 1, d :: ds, L, a :: u, a' :: u', ok, .cons ha hu, .cons ha' hu' => by
    have o := ok d List.mem_cons_self
    rcases lt_or_ge L d.bytes with h | h
    · rw [mean_short h _ _ fun r => ind (r = some (a :: u)), mean_short h _ _ fun r => ind (r = some (a' :: u'))]; simp
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le h
    have one {a u} (ha : a < d.m) : ∑ y ∈ range d.m, (mean (bytes L) fun w => ind ((y :: ·) <$> readOn n ds w = some (a :: u))) =
        mean (bytes L) fun w => ind (readOn n ds w = some u) := by
      rw [sum_eq_single_of_mem a (mem_range.2 ha) fun y _ ne => ?_]
      · refine mean_congr _ fun w _ => ind_congr ?_
        cases readOn n ds w <;> simp
      · refine (mean_ind_eq_zero _ _).2 fun w _ => ?_
        cases readOn n ds w <;> simp [ne]
    rw [mean_step o n ds L fun r => ind (r = some (a :: u)), mean_step o n ds L fun r => ind (r = some (a' :: u')),
      avg_split o.2.2.2, avg_split o.2.2.2, one ha, one ha', same_mass n L (fun e he => ok e (List.mem_cons_of_mem _ he)) hu hu',
      same_mass n L ok (.cons ha hu) (.cons ha' hu')]

theorem refusal_le {d : Rule} (ok : d.Ok) {ρ : ℝ} (h : d.refusal ≤ ρ) :
    ((2 ^ d.bits - d.m : ℕ) : ℝ≥0∞) / (2 ^ d.bits : ℕ) ≤ .ofReal ρ := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  have p : (0 : ℝ) < 2 ^ d.bits := by positivity
  rw [Rule.refusal, one_sub_div p.ne', ENNReal.ofReal_div_of_pos p, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    Nat.cast_sub ok.2.2.2]
  simp

/-- The bytes run out only after more than `s` refusals. -/
theorem none_le {b : ℕ} {ρ : ℝ} : ∀ (N : ℕ) (ds : List Rule) (L n s : ℕ), ds.length ≤ n → n + s ≤ N → b * (n + s) ≤ L →
    (∀ d ∈ ds, d.Ok ∧ d.bytes ≤ b ∧ d.refusal ≤ ρ) →
    mean (bytes L) (fun w => ind (readOn N ds w = none)) ≤ (n + s).choose (s + 1) * .ofReal ρ ^ (s + 1)
  | _, [], _, _, _, _, _, _, _ => by simp [readOn_nil]
  | 0, _ :: _, _, _, _, h, h', _, _ => by simp at h; omega
  | N + 1, d :: ds, L, 0, _, h, _, _, _ => by simp at h
  | N + 1, d :: ds, L, n + 1, s, h, hN, hL, ok => by
    obtain ⟨o, hb, hρ⟩ := ok d List.mem_cons_self
    have e : b * (n + 1 + s) = b * (n + s) + b := by ring
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le (show d.bytes ≤ L by omega)
    have A := none_le N ds L n s (by simpa using h) (by omega) (by omega) fun e he => ok e (List.mem_cons_of_mem _ he)
    have B : mean (bytes L) (fun w => ind (readOn N (d :: ds) w = none)) ≤ (n + s).choose s * .ofReal ρ ^ s := by
      cases s with
      | zero => simpa using mean_ind_le_one _ _
      | succ s =>
        have := none_le N (d :: ds) L (n + 1) s h (by omega) (by rw [show n + 1 + s = n + (s + 1) by ring]; omega) ok
        rwa [show n + 1 + s = n + (s + 1) by ring] at this
    rw [mean_step o N ds L fun r => ind (r = none), avg_split o.2.2.2, ENNReal.add_div, show n + 1 + s = n + s + 1 by ring,
      Nat.choose_succ_succ', Nat.cast_add, add_mul, add_comm]
    refine add_le_add ?_ ?_
    · rw [mul_comm, mul_div_assoc, pow_succ, ← mul_assoc]
      exact mul_le_mul' B (refusal_le o hρ)
    · have : ∀ y ∈ range d.m, (mean (bytes L) fun w => ind ((y :: ·) <$> readOn N ds w = none)) ≤
          (n + s).choose (s + 1) * .ofReal ρ ^ (s + 1) := fun y _ =>
        le_trans (mean_ind_mono _ fun w _ k => by simpa using k) A
      refine ENNReal.div_le_of_le_mul ((sum_le_card_nsmul _ _ _ this).trans ?_)
      rw [card_range, nsmul_eq_mul, mul_comm]
      exact mul_le_mul' le_rfl (Nat.cast_le.2 o.2.2.2)

/-! ## Courses -/
variable {Tail V : Type} [Fintype Tail] [Nonempty Tail] (c : Course Tail)

omit [Fintype Tail] [Nonempty Tail] in
theorem values_of {c : Course Tail} {t} (h : ¬ c.Short t) (k) : c.values t k = some ((c.values t k).getD []) := by
  cases e : c.values t k
  · exact (h ⟨k, e⟩).elim
  · rfl

theorem mean_values (v : Fin c.parts → List ℕ) : mean (unif Tail) (fun t => ind (∀ k, c.values t k = some (v k))) =
    ∏ k, mean (bytes (c.length k)) fun w => ind (readOn (c.length k) (c.rules k) w = some (v k)) := by
  simp only [mean_bytes, ind_forall]
  rw [← mean_unif_pi, ← mean_unif_congr c.cut]
  rfl

theorem mean_part (k : Fin c.parts) : mean (unif Tail) (fun t => ind (c.values t k = none)) =
    mean (bytes (c.length k)) fun w => ind (readOn (c.length k) (c.rules k) w = none) := by
  rw [mean_bytes, ← mean_unif_at (A := fun k => Fin (c.length k) → Fin 256) k, ← mean_unif_congr c.cut]
  rfl

variable {c} [Fintype V] [Nonempty V] {e : (Fin c.parts → List ℕ) → V}

omit [Fintype Tail] [Nonempty Tail] [Fintype V] [Nonempty V] in
/-- A map that is one to one onto all tuples fits, with no rest. -/
theorem fits_of_bijOn (h : (∀ k, ∀ d ∈ c.rules k, d.Ok) ∧ Set.BijOn e {v | c.Allowed v} Set.univ) : c.Fits e :=
  ⟨h.1, Unit, inferInstance, inferInstance, fun _ => (), fun _ _ => trivial, fun _ a _ b k => h.2.injOn a b (congrArg Prod.fst k),
    fun x _ => let ⟨v, a, b⟩ := h.2.surjOn (Set.mem_univ x.1); ⟨v, a, Prod.ext b rfl⟩⟩

theorem mass_read (fits : Set.BijOn e {v | c.Allowed v} Set.univ) {v} (hv : c.Allowed v) : (unif (V × Tail)).map (c.read e) (e v) =
    mean (unif Tail) (fun t => ind (c.Short t)) * (Fintype.card V : ℝ≥0∞)⁻¹ +
      mean (unif Tail) fun t => ind (∀ k, c.values t k = some (v k)) := by
  rw [← mean_ind_eq, mean_map, mean_unif_prod, mean_comm, ← mean_mul_const, ← mean_add]
  refine mean_congr _ fun t _ => ?_
  by_cases h : c.Short t
  · obtain ⟨k, hk⟩ := id h
    simp only [Course.read, if_pos h, mean_ind_eq, unif_apply]
    rw [ind_pos h, ind_neg fun a => by simpa [hk] using a k, one_mul, add_zero]
  · simp only [Course.read, if_neg h, mean_const]
    rw [ind_neg h, zero_mul, zero_add]
    refine ind_congr ⟨fun a k => ?_, fun a => congrArg e (funext fun k => by rw [a k]; rfl)⟩
    rw [← fits.injOn (fun k => under_readOn (values_of h k)) hv a]
    exact values_of h k

theorem read_whole (ok : ∀ k, ∀ d ∈ c.rules k, d.Ok) (fits : Set.BijOn e {v | c.Allowed v} Set.univ) :
    (unif (V × Tail)).map (c.read e) = unif V := eq_unif fun x y => by
  obtain ⟨v, hv, rfl⟩ := fits.surjOn (Set.mem_univ x)
  obtain ⟨v', hv', rfl⟩ := fits.surjOn (Set.mem_univ y)
  rw [mass_read fits hv, mass_read fits hv', mean_values, mean_values]
  exact congrArg _ (prod_congr rfl fun k _ => same_mass _ _ (ok k) (hv k) (hv' k))

theorem read_even (fits : c.Fits e) : (unif (V × Tail)).map (c.read e) = unif V := ext_mean fun g => by
  obtain ⟨ok, Rest, _, _, e', h⟩ := fits
  have := Fintype.ofFinite Rest
  have a := congrArg (mean · fun y : V × Rest => g y.1) (read_whole ok h)
  have b (u r t) : (c.read (fun v => (e v, e' v)) ((u, r), t)).1 = c.read e (u, t) := by
    unfold Course.read; split_ifs <;> rfl
  simpa only [mean_map, mean_unif_prod, mean_const, b] using a

end SeedEngine.Specified.Proof.Strings
