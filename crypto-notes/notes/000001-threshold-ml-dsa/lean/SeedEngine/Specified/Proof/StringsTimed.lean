import SeedEngine.Specified.Proof.Strings
import SeedEngine.Specified.Proof.StringsTimedTools
/-! The list of refused strings is independent of the values, up to running out. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common
open scoped ENNReal
namespace Strings

theorem refusals_nil (n : ℕ) (w) : refusals n [] w = [] := by cases n <;> rfl

/-- The first mark is the test of the first string. -/
theorem refusals_head {d : Rule} {n : ℕ} {ds : List Rule} {w : List (Fin 256)} (hn : 0 < n) (hw : d.bytes ≤ w.length) :
    (refusals n (d :: ds) w).head? = some (decide (d.m ≤ d.string w)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [refusals, if_neg (not_lt.2 hw)]
  split_ifs with c
  · rw [decide_eq_false (not_le.2 c)]; rfl
  · rw [decide_eq_true (not_lt.1 c)]; rfl

/-- One step of the reader on uniform bytes, with its marks. -/
theorem marked_step {d : Rule} (ok : d.Ok) (n : ℕ) (ds : List Rule) (L : ℕ) (g : Option (List ℕ) → List Bool → ℝ≥0∞) :
    mean (bytes (d.bytes + L)) (fun w => g (readOn (n + 1) (d :: ds) w) (refusals (n + 1) (d :: ds) w)) = avg (2 ^ d.bits) fun y =>
      if y < d.m then mean (bytes L) fun w => g ((y :: ·) <$> readOn n ds w) (false :: refusals n ds w)
      else mean (bytes L) fun w => g (readOn n (d :: ds) w) (true :: refusals n (d :: ds) w) := by
  rw [mean_bytes_add, ← mean_string ok]
  refine mean_congr _ fun x hx => ?_
  have l := length_bytes hx
  have s (y) : d.string (x ++ y) = d.string x := by rw [Rule.string, Rule.string, List.take_left' l, List.take_of_length_le l.le]
  have r (y) : readOn (n + 1) (d :: ds) (x ++ y) =
      if d.string x < d.m then (d.string x :: ·) <$> readOn n ds y else readOn n (d :: ds) y := by
    rw [readOn, if_neg (by simp [l]), s, List.drop_left' l]
  have r' (y) : refusals (n + 1) (d :: ds) (x ++ y) =
      if d.string x < d.m then false :: refusals n ds y else true :: refusals n (d :: ds) y := by
    rw [refusals, if_neg (by simp [l]), s, List.drop_left' l]
  simp only [r, r']
  split_ifs <;> rfl

/-- All allowed lists are equally likely beside each set of marks. -/
theorem same_marked : ∀ (n : ℕ) {ds : List Rule} (L : ℕ) (E : List Bool → Prop) {v v' : List ℕ}, (∀ d ∈ ds, d.Ok) → Under ds v →
    Under ds v' → mean (bytes L) (fun w => ind (readOn n ds w = some v ∧ E (refusals n ds w))) =
      mean (bytes L) fun w => ind (readOn n ds w = some v' ∧ E (refusals n ds w))
  | _, _, _, _, _, _, _, .nil, .nil => rfl
  | 0, _, _, _, _, _, _, .cons _ _, .cons _ _ => by simp [readOn]
  | n + 1, d :: ds, L, E, a :: u, a' :: u', ok, .cons ha hu, .cons ha' hu' => by
    have o := ok d List.mem_cons_self
    rcases lt_or_ge L d.bytes with h | h
    · have z (v) : mean (bytes L) (fun w => ind (readOn (n + 1) (d :: ds) w = some v ∧ E (refusals (n + 1) (d :: ds) w))) = 0 :=
        (mean_ind_eq_zero _ _).2 fun w hw k => by
          rw [readOn, if_pos (by rw [length_bytes hw]; exact h)] at k
          cases k.1
      rw [z, z]
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le h
    have one {a u} (ha : a < d.m) : ∑ y ∈ range d.m, (mean (bytes L) fun w =>
        ind ((y :: ·) <$> readOn n ds w = some (a :: u) ∧ E (false :: refusals n ds w))) =
        mean (bytes L) fun w => ind (readOn n ds w = some u ∧ E (false :: refusals n ds w)) := by
      rw [sum_eq_single_of_mem a (mem_range.2 ha) fun y _ ne => ?_]
      · refine mean_congr _ fun w _ => ind_congr ?_
        cases readOn n ds w <;> simp
      · refine (mean_ind_eq_zero _ _).2 fun w _ => ?_
        cases readOn n ds w <;> simp [ne]
    rw [marked_step o n ds L fun r b => ind (r = some (a :: u) ∧ E b), marked_step o n ds L fun r b => ind (r = some (a' :: u') ∧ E b),
      avg_split o.2.2.2, avg_split o.2.2.2, one ha, one ha',
      same_marked n L (fun b => E (false :: b)) (fun e he => ok e (List.mem_cons_of_mem _ he)) hu hu',
      same_marked n L (fun b => E (true :: b)) ok (.cons ha hu) (.cons ha' hu')]

section Courses
variable {Tail V : Type} [Fintype Tail] [Nonempty Tail] {c : Course Tail} [Fintype V] [Nonempty V] {e : (Fin c.parts → List ℕ) → V}

theorem mean_marked (v : Fin c.parts → List ℕ) (w : Fin c.parts → List Bool) :
    mean (unif Tail) (fun t => ind (∀ k, c.values t k = some (v k) ∧ c.refused t k = w k)) = ∏ k, mean (bytes (c.length k)) fun x =>
      ind (readOn (c.length k) (c.rules k) x = some (v k) ∧ refusals (c.length k) (c.rules k) x = w k) := by
  simp only [mean_bytes, ind_forall]
  rw [← mean_unif_pi, ← mean_unif_congr c.cut]
  rfl

theorem mass_marked (fits : Set.BijOn e {v | c.Allowed v} Set.univ) {v} (hv : c.Allowed v) (w : Fin c.parts → List Bool) :
    mean (unif (V × Tail)) (fun a => ind (c.read e a = e v ∧ c.refused a.2 = w)) =
      mean (unif Tail) (fun t => ind (c.Short t ∧ c.refused t = w)) * (Fintype.card V : ℝ≥0∞)⁻¹ +
        mean (unif Tail) fun t => ind (∀ k, c.values t k = some (v k) ∧ c.refused t k = w k) := by
  rw [mean_unif_prod, mean_comm, ← mean_mul_const, ← mean_add]
  refine mean_congr _ fun t _ => ?_
  by_cases r : c.refused t = w
  · subst r
    simp only [and_true]
    by_cases h : c.Short t
    · obtain ⟨k, hk⟩ := id h
      simp only [Course.read, if_pos h, mean_ind_eq, unif_apply]
      rw [ind_pos h, ind_neg fun a => by simpa [hk] using a k, one_mul, add_zero]
    · simp only [Course.read, if_neg h, mean_const]
      rw [ind_neg h, zero_mul, zero_add]
      refine ind_congr ⟨fun a k => ?_, fun a => congrArg e (funext fun k => by rw [a k]; rfl)⟩
      rw [← fits.injOn (fun k => under_readOn (values_of h k)) hv a]
      exact values_of h k
  · rw [ind_neg (p := ∀ k, _ ∧ _) fun a => r (funext fun k => (a k).2)]
    simp only [r, and_false, ind_neg not_false, mean_const, zero_mul, add_zero]

theorem apart_whole (ok : ∀ k, ∀ d ∈ c.rules k, d.Ok) (fits : Set.BijOn e {v | c.Allowed v} Set.univ) : Apart (c.read e) c.refused :=
  apart_of_mass fun w x y => by
    obtain ⟨v, hv, rfl⟩ := fits.surjOn (Set.mem_univ x)
    obtain ⟨v', hv', rfl⟩ := fits.surjOn (Set.mem_univ y)
    rw [mass_marked fits hv, mass_marked fits hv', mean_marked, mean_marked]
    exact congrArg _ (prod_congr rfl fun k _ => same_marked _ _ (· = w k) (ok k) (hv k) (hv' k))

theorem apart_read (fits : c.Fits e) : Apart (c.read e) c.refused := ext_mean fun g => by
  obtain ⟨ok, Rest, _, _, e', h⟩ := fits
  have := Fintype.ofFinite Rest
  have a := congrArg (mean · fun y : (V × Rest) × (Fin c.parts → List Bool) => g (y.1.1, y.2)) (apart_whole ok h)
  have b (u r t) : (c.read (fun v => (e v, e' v)) ((u, r), t)).1 = c.read e (u, t) := by
    unfold Course.read; split_ifs <;> rfl
  simpa only [mean_map, mean_unif_prod, mean_const, b] using a
end Courses

section Spares
variable (k m : ℕ) [NeZero m] {b : ℕ}

/-- A string that is taken gives a uniform residue. -/
theorem mean_taken (h : k * m ≤ 2 ^ b) (g : ZMod m → ℝ≥0∞) (c : ℝ≥0∞) :
    (mean (unif (Fin (2 ^ b))) fun y => if y.val < k * m then g y.val else c) =
      mean (unif (Fin (2 ^ b))) fun y => if y.val < k * m then mean (unif (ZMod m)) g else c := by
  have m0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have s : ∑ z, g z = m * mean (unif (ZMod m)) g := by
    rw [mean_unif, ZMod.card, ENNReal.mul_div_cancel m0 (ENNReal.natCast_ne_top _)]
  rw [mean_fin (2 ^ b) fun y => if y < k * m then g y else c, mean_fin (2 ^ b) fun y => if y < k * m then mean (unif (ZMod m)) g else c,
    avg_split h, avg_split h, sum_multiple, s, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- The marks of all strings. -/
def marks (M : ℕ) {n : ℕ} (x : Fin n → Fin (2 ^ b)) (j : Fin n) : Prop := M ≤ (x j).val

theorem spare_marked (h : k * m ≤ 2 ^ b) : ∀ n, Apart (T := Fin n → Fin (2 ^ b)) (spare k m) (marks (k * m))
  | 0 => congrArg (PMF.map · _) (funext fun a => by simp [spare])
  | n + 1 => ext_mean fun g => by
    have ih (g : ZMod m × (Fin n → Prop) → ℝ≥0∞) := congrArg (mean · g) (spare_marked h n)
    simp only [mean_map, mean_unif_prod] at ih ⊢
    have cut (φ : (Fin (n + 1) → Fin (2 ^ b)) → ℝ≥0∞) : mean (unif (Fin (n + 1) → Fin (2 ^ b))) φ =
        mean (unif (Fin (2 ^ b))) fun y => mean (unif (Fin n → Fin (2 ^ b))) fun x => φ (Fin.cons y x) := by
      rw [← mean_unif_congr (Fin.consEquiv fun _ => Fin (2 ^ b)), mean_unif_prod]
      rfl
    have mark (y : Fin (2 ^ b)) (x : Fin n → Fin (2 ^ b)) :
        marks (k * m) (Fin.cons y x : Fin (n + 1) → _) = Fin.cons (¬ y.val < k * m) (marks (k * m) x) :=
      funext fun j => by cases j using Fin.cases <;> simp [marks]
    let G (p : Prop) (z : ZMod m) := mean (unif (Fin n → Fin (2 ^ b))) fun x => g (z, Fin.cons p (marks (k * m) x))
    have left (y : Fin (2 ^ b)) : (mean (unif (ZMod m)) fun z => mean (unif (Fin n → Fin (2 ^ b))) fun x =>
        g (spare k m (z, Fin.cons y x), marks (k * m) (Fin.cons y x : Fin (n + 1) → _))) =
        if y.val < k * m then G False y.val else mean (unif (ZMod m)) (G True) := by
      split_ifs with c
      · have e (z x) : spare k m (z, (Fin.cons y x : Fin (n + 1) → _)) = y.val := by simp [spare, List.ofFn_succ, c]
        simp only [e, mark, c, not_true_eq_false, mean_const, G]
      · have e (z x) : spare k m (z, (Fin.cons y x : Fin (n + 1) → _)) = spare k m (z, x) := by simp [spare, List.ofFn_succ, c]
        simp only [e, mark, c, not_false_eq_true, G]
        exact ih fun a => g (a.1, Fin.cons True a.2)
    have right (y : Fin (2 ^ b)) : (mean (unif (ZMod m)) fun z => mean (unif (Fin n → Fin (2 ^ b))) fun x =>
        g (z, marks (k * m) (Fin.cons y x : Fin (n + 1) → _))) =
        if y.val < k * m then mean (unif (ZMod m)) (G False) else mean (unif (ZMod m)) (G True) := by
      split_ifs with c
      · simp only [mark, c, not_true_eq_false, G]
      · simp only [mark, c, not_false_eq_true, G]
    simp only [cut]
    rw [mean_comm, mean_comm (unif (ZMod m))]
    simp only [left, right]
    exact mean_taken k m h (G False) _

theorem spare_apart (h : k * m ≤ 2 ^ b) (n : ℕ) : Apart (T := Fin n → Fin (2 ^ b)) (spare k m) (refusedAt (k * m)) := by
  have := congrArg (PMF.map (Prod.map id fun p : Fin n → Prop => ({j | p j} : Finset (Fin n)))) (spare_marked k m h n)
  rw [PMF.map_comp, PMF.map_comp] at this
  have e (x : Fin n → Fin (2 ^ b)) : ({j | marks (k * m) x j} : Finset (Fin n)) = refusedAt (k * m) x := by
    ext j
    rw [refusedAt, mem_filter, mem_filter]
    rfl
  unfold Apart
  simpa only [Function.comp_def, Prod.map, id, e] using this
end Spares
end Strings
open Strings

theorem nearlyTimed : NearlyTimed := fun Tail V _ _ _ _ c e v fits => by
  rw [← mean_ind_toReal]
  exact leak_of_fallback c.Short (apart_read fits) v fun u t h => by simp only [Course.read, if_neg h]

theorem sparedTimed : SparedTimed := by
  refine ⟨fun k m b n _ _ h => ?_, fun ι Raw Rest V _ _ _ _ _ k m b n _ h cut e => ?_⟩
  · rw [← Nat.cast_mul, ← mean_refused _ h]
    exact leak_of_fallback (Refused (k * m)) (spare_apart k m h _) 0 fun u _ c => spare_same k m u 0 c
  let X (i : ι) := Fin (n i + 1) → Fin (2 ^ b i)
  have : Finite Rest := .of_injective (fun r => cut.symm (fun _ _ => 0, r)) fun r r' c => by simpa using c
  have := Fintype.ofFinite Rest
  have : Nonempty Rest := ⟨(cut (Classical.arbitrary _)).2⟩
  have a : (unif Raw).map (fun t => (cut t).1) = unif (∀ i, X i) := ext_mean fun g => by
    rw [mean_map, mean_unif_congr cut fun y => g y.1]
    simp only [mean_unif_prod, mean_const]
    rfl
  have b₁ := leak_comp a (fun x => e fun i => spared (k i) (m i) (x i)) fun x i => refusedAt (k i * m i) (x i)
  have b₂ := leak_map e id (fun (x : ∀ i, X i) i => spared (k i) (m i) (x i)) fun x i => refusedAt (k i * m i) (x i)
  have b₃ := leak_of_fallback (fun x : ∀ i, X i => ∃ i ∈ univ, Refused (k i * m i) (x i))
    (apart_pi (A := fun i => ZMod (m i)) (B := X) fun i => spare_apart (k i) (m i) (h i).2 (n i + 1)) 0 fun u t c =>
      funext fun i => spare_same _ _ _ _ fun r => c ⟨i, mem_univ _, r⟩
  refine b₁.trans_le (b₂.trans (b₃.trans ?_))
  simp only [← Nat.cast_mul, ← mean_refused _ (h _).2]
  rw [← ENNReal.toReal_sum fun i _ => mean_ind_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => mean_ind_ne_top _ _) ?_
  exact (mean_ind_exists_le _ _ _).trans (sum_le_sum fun i _ => (mean_unif_at (A := X) i fun y => ind (Refused (k i * m i) y)).le)

theorem coded : Coded := fun _ _ _ _ _ _ _ _ f h w => leak_map (.refl _) w f h

end SeedEngine.Specified.Proof
