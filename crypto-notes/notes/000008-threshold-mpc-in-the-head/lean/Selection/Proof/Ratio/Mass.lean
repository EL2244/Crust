import Selection.Proof.Eval
import Selection.Spec.Counting
import Faest.Proof.ProbBasic
/-! Point masses, and programs with fixed functions. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {α β γ : Type} {O : Sig}

abbrev P0 := Prog Sig.empty

theorem mass_eq (p : P0 α) (a : α) : mass p a = p.expect fun x => ind (x = a) := rfl
theorem pr_eq (p : P0 α) (P : α → Prop) : pr p P = p.expect fun x => ind (P x) := rfl
theorem mass_nonneg (p : P0 α) (a : α) : 0 ≤ mass p a := expect_nonneg _ fun _ => ind_nonneg _

theorem expect_mul_right (p : P0 α) (f : α → Rat) (c : Rat) : p.expect (fun a => f a * c) = p.expect f * c := by
  rw [Rat.mul_comm, ← expect_mul_left]; simp only [Rat.mul_comm]

theorem all_mass_pos (p : P0 α) : All (fun a => 0 < mass p a) p := by
  induction p with
  | pure a => simp [mass_eq, ind_true]; decide
  | unif n k ih =>
    intro i
    refine (ih i).mono fun a ha => ?_
    rw [mass_eq, expect_unif]
    exact Eval.avg_pos (fun j => mass_nonneg (k j) a) _ ha
  | query q => exact nomatch q

theorem all_iff_mass {P : α → Prop} {p : P0 α} : All P p ↔ ∀ a, 0 < mass p a → P a := by
  refine ⟨fun h a ha => Classical.byContradiction fun hn => ?_, fun h => (all_mass_pos p).mono h⟩
  have : mass p a ≤ 0 := expect_le_on h fun x hx => by rw [ite_eq_right fun (e : x = a) => hn (e ▸ hx)]; exact Rat.le_refl
  grind

theorem All.of_mass {P : α → Prop} {p : P0 α} (h : All P p) {a} (ha : 0 < mass p a) : P a := all_iff_mass.1 h a ha

/-- The outputs of a program, each listed once. -/
theorem exists_support (p : P0 α) : ∃ l : List α, l.Nodup ∧ All (· ∈ l) p := by
  open Classical in
  have : ∃ l : List α, All (· ∈ l) p := by
    induction p with
    | pure a => exact ⟨[a], by simp⟩
    | unif n k ih =>
      exact ⟨(List.finRange _).flatMap fun i => (ih i).choose, fun i => (ih i).choose_spec.mono fun a ha =>
        List.mem_flatMap.2 ⟨i, List.mem_finRange i, ha⟩⟩
    | query q => exact nomatch q
  obtain ⟨l, hl⟩ := this
  suffices ∃ l' : List α, l'.Nodup ∧ ∀ a ∈ l, a ∈ l' from let ⟨l', h1, h2⟩ := this; ⟨l', h1, hl.mono h2⟩
  clear hl
  induction l with
  | nil => exact ⟨[], List.nodup_nil, by simp⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2⟩ := ih
    by_cases h : a ∈ l'
    · exact ⟨l', h1, by grind⟩
    · exact ⟨a :: l', List.nodup_cons.2 ⟨h, h1⟩, by grind⟩

theorem lsum_pick {l : List α} (hn : l.Nodup) (x : α) (g : α → Rat) :
    lsum l (fun a => ind (x = a) * g a) = ind (x ∈ l) * g x := by
  rw [← lsum_ind_eq_of_nodup hn, ← lsum_mul_right]
  refine lsum_congr fun a _ => ?_
  by_cases h : x = a
  · rw [h]
  · rw [ind_false h, ind_false (Ne.symm h)]; simp

theorem lsum_mass {l : List α} (hn : l.Nodup) (p : P0 α) (g : α → Rat) :
    lsum l (fun a => mass p a * g a) = p.expect fun x => ind (x ∈ l) * g x := by
  simp only [← lsum_pick hn, expect_lsum, mass_eq]
  refine lsum_congr fun a _ => ?_
  rw [Rat.mul_comm, ← expect_mul_left]; simp only [Rat.mul_comm]

theorem expect_eq_lsum {l : List α} (hn : l.Nodup) {p : P0 α} (hl : All (· ∈ l) p) (g : α → Rat) :
    p.expect g = lsum l fun a => mass p a * g a := by
  rw [lsum_mass hn]
  exact expect_congr_on hl fun x hx => by rw [ind_true hx, Rat.one_mul]

/-- Compare two expectations along an injection of the outputs that matter. -/
theorem expect_le_of_inj {p : P0 α} {q : P0 β} {f : α → Rat} {g : β → Rat} (hg : ∀ b, 0 ≤ g b) (G : α → Prop)
    (e : α → β) (he : ∀ a a', G a → G a' → e a = e a' → a = a') (h0 : ∀ a, 0 < mass p a → ¬G a → f a ≤ 0)
    (h : ∀ a, G a → mass p a * f a ≤ mass q (e a) * g (e a)) : p.expect f ≤ q.expect g := by
  open Classical in
  obtain ⟨l, hn, hl⟩ := exists_support p
  have hn' : ((l.filter fun a => decide (G a)).map e).Nodup :=
    List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} ha hb hab e' => hab (he a b (by simpa using (List.mem_filter.1 ha).2)
      (by simpa using (List.mem_filter.1 hb).2) e')) (hn.filter _))
  calc p.expect f = _ := expect_eq_lsum hn hl f
    _ ≤ lsum ((l.filter fun a => decide (G a)).map e) fun b => mass q b * g b := by
      rw [lsum_map, lsum_filter]
      refine lsum_mono fun a _ => ?_
      by_cases hG : G a
      · simpa [hG] using h a hG
      · simp only [hG, decide_false, Bool.false_eq_true, ite_false]
        by_cases hm : 0 < mass p a
        · have := Rat.mul_le_mul_of_nonneg_left (h0 a hm hG) (mass_nonneg p a)
          simpa using this
        · have : mass p a = 0 := by have := mass_nonneg p a; grind
          simp [this]
    _ ≤ _ := by
      rw [lsum_mass hn']
      refine expect_mono _ fun b => ?_
      have := Rat.mul_le_mul_of_nonneg_right (ind_le_one (b ∈ (l.filter fun a => decide (G a)).map e)) (hg b)
      simpa using this

theorem mass_pure (a b : α) : mass (.pure a : P0 α) b = ind (a = b) := rfl

theorem mass_bits (n : Nat) (a : BitVec n) : mass (bits n) a = 1 / 2 ^ n := by
  rw [mass_eq, expect_bits, avg_ind_eq]; simp

theorem mass_bind (p : P0 α) (k : α → P0 β) (b : β) : mass (p.bind k) b = p.expect fun a => mass (k a) b :=
  expect_bind ..

/-- The output determines the value that was drawn first. -/
theorem mass_bind_of (p : P0 α) (k : α → P0 β) (a : α) (b : β) (h : ∀ a', 0 < mass (k a') b → a' = a) :
    mass (p.bind k) b = mass p a * mass (k a) b := by
  rw [mass_bind, mass_eq p, Rat.mul_comm, ← expect_mul_left]
  congr 1; funext a'
  by_cases e : a' = a
  · rw [ind_true e, e, Rat.mul_one]
  · have := mass_nonneg (k a') b
    have := mt (h a') e
    rw [ind_false e]; grind

theorem mass_map {f : α → β} (hf : ∀ a a', f a = f a' → a = a') (p : P0 α) (a : α) :
    mass (p.bind fun x => .pure (f x)) (f a) = mass p a := by
  rw [mass_bind, mass_eq]; congr 1; funext x
  exact ind_congr ⟨hf _ _, congrArg f⟩

theorem mass_pair (p : P0 α) (q : α → P0 β) (a : α) (b : β) :
    mass (p.bind fun a => (q a).bind fun b => .pure (a, b)) (a, b) = mass p a * mass (q a) b := by
  rw [mass_bind_of _ _ a, mass_map (f := Prod.mk a) (by simp)]
  intro a' h
  exact (All.of_mass (P := fun x => a' = x.1) (all_bind.2 (all_of_forall (fun _ => rfl) _)) h :)

theorem mass_vec {p : P0 α} {ε : Rat} (h : ∀ a, mass p a = ε) (m : Nat) (v : Vector α m) : mass (vec p m) v = ε ^ m := by
  induction m with
  | zero => rw [vec, mass_pure, ind_true (Vector.eq_empty ..).symm]; simp
  | succ m ih =>
    obtain ⟨w, a, rfl⟩ : ∃ (w : Vector α m) (a : α), w.push a = v := Faest.Vector.push_pop_back v
    rw [vec, mass_bind_of _ _ w, ih, mass_map (f := w.push) (fun _ _ e => (Vector.push_eq_push.1 e).1), h, Rat.pow_succ]
    intro w' hw
    have : All (fun v => ∃ a, w'.push a = v) (p.bind fun a => .pure (w'.push a)) :=
      all_bind.2 (all_of_forall (fun a => ⟨a, rfl⟩) p)
    obtain ⟨a', e⟩ := All.of_mass this hw
    exact (Vector.push_eq_push.1 e).2

/-! Fixed functions -/

variable (f : (q : O.Q) → O.R q)

@[simp] theorem withFns_pure (a : α) : withFns f (.pure a) = .pure a := rfl
@[simp] theorem withFns_bind (p : Prog O α) (k : α → Prog O β) :
    withFns f (p.bind k) = (withFns f p).bind fun a => withFns f (k a) := lift_bind ..
@[simp] theorem withFns_query (q) (k : O.R q → Prog O α) : withFns f (.query q k) = withFns f (k (f q)) := rfl
@[simp] theorem withFns_unif (n) (k : Fin (n + 1) → Prog O α) :
    withFns f (.unif n k) = .unif n fun i => withFns f (k i) := rfl
@[simp] theorem withFns_bits (n) : withFns f (bits n) = bits n := rfl
@[simp] theorem withFns_coinsOnly (p : P0 α) : withFns f (coinsOnly p) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q
@[simp] theorem withFns_vec (p : Prog O α) (m : Nat) : withFns f (vec p m) = vec (withFns f p) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [vec, ih]
theorem all_withFns {P : α → Prop} {p : Prog O α} (h : All P p) : All P (withFns f p) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ (h _)

end Selection.Ratio
