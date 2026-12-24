import LargeRobust.Proof.Wire.Plan
import LargeRobust.Proof.True

/-! # Known polynomials, and the steps of the book in closed form -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly SeedEngine Finset Function Classical Book
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item)
open LargeTables (Profile Listing Long)
open LargeTables.Signer.Ruled (withHash)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {B : Book W}

section Through
variable {A : Type} [CommRing A] (π : Points p.Party A) (a : A) (y : p.Party → A)
theorem through_slot : (through C' π a y).eval a = 0 := by simp [through, Polynomial.eval_finset_sum]
theorem through_point (v : A) (j) : π.fill a C' v y j = π.fill a C' v 0 j + (through C' π a y).eval (π.x j) := by
  simp only [Points.fill, through, Points.phi, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_prod, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, add_right_inj]
  exact sum_congr rfl fun _ _ => by rw [mul_comm (π.x j - a), mul_assoc, mul_assoc, mul_assoc]; congr!
theorem through_degree : (through C' π a y).natDegree ≤ #C' := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => Polynomial.natDegree_mul_le.trans ?_
  have a₁ : (Polynomial.C (y i * Ring.inverse (π.x i - a)) * (.X - .C a) : A[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_sub_C_le _)
  have a₂ : (∏ l ∈ C'.erase i, (.X - .C (π.x l)) * .C (Ring.inverse (π.x i - π.x l)) : A[X]).natDegree ≤ ∑ _l ∈ C'.erase i, 1 :=
    (Polynomial.natDegree_prod_le ..).trans (sum_le_sum fun l _ => (Polynomial.natDegree_mul_C_le ..).trans (Polynomial.natDegree_X_sub_C_le _))
  rw [sum_const, card_erase_of_mem hi, smul_eq_mul, mul_one] at a₂
  have := card_pos.2 ⟨i, hi⟩; omega
theorem degree_down (hC : #C' = p.f) (P : A[X]) : (P - through C' π a y).natDegree ≤ p.f ↔ P.natDegree ≤ p.f := by
  have t := hC ▸ through_degree (C' := C') π a y
  refine ⟨fun h => ?_, fun h => (Polynomial.natDegree_sub_le ..).trans (max_le h t)⟩
  rw [← sub_add_cancel P (through C' π a y)]; exact (Polynomial.natDegree_add_le ..).trans (max_le h t)
theorem point_down (v : A) (j) (P : A[X]) : (P - through C' π a y).eval (π.x j) = π.fill a C' v 0 j ↔ P.eval (π.x j) = π.fill a C' v y j := by
  rw [through_point π a y, Polynomial.eval_sub, sub_eq_iff_eq_add]
end Through

/-- The outcomes of tests of points. -/
structure Tests (W : Wires p) where (P : p.Party → Name → Name → Chal → W.F[X] → Prop) (B : p.Party → Name → Long → W.E[X] → Prop)
variable (C' key) in
def zero (V : Vault W) : Tests W := ⟨fun j a κ c P => P.eval (W.pts.x j) = W.pts.fill W.slot C' (V.value key a κ c) 0 j,
  fun j κ D R => R.eval (W.ptsE.x j) = W.ptsE.fill W.slotE C' (if V.Bit κ D then 1 else 0) 0 j⟩
def respond (key : Key) (V : Vault W) (v : View W) : Vec 5 Fq := V.base.masks v.attempt + modq (scale (v.chal.getD 0) key.2.1)
/-- The calls that draw nothing. -/
def Det : Call W → Prop | .hold .. | .list .. | .release .. | .ask _ | .burn .. | .dispute .. | .pass .. | .finish .. | .show .. | .help .. => True | _ => False
variable (C key) in
/-- Reply and book after such a call, under a key. -/
def det (T : Tests W) (V : Vault W) (B : Book W) : Call W → Option (Shown W) × Book W
  | .hold j y => if j ∉ C ∧ y ∈ B.made ∧ B.mark j y = none then (some {}, B.holding j y) else (none, B)
  | .list j l => if B.Joins j l then (if (B.listed j l).Agreed C (base W l) then (some { toss := some (V.base.coins l.coin) }, B.completed j l (V.base.coins l.coin))
      else (some {}, B.listed j l)) else (none, B)
  | .release j n P => (B.lists j n).elim (none, B) fun v =>
      if ∃ c, B.Releases j n v c ∧ P.natDegree ≤ p.f ∧ T.P j v.attempt v.kit c P then (some {}, B.send j (v.third P)) else (none, B)
  | .ask n => (B.records n).elim (none, B) fun r => r.numbered.elim (none, B) fun y => y.1.chal.elim (none, B) fun c => if r.live ∧ r.passed = none then
      let z := judge key (V.base.kits y.1.kit) (V.base.masks y.1.attempt) c (W.tr y.2); (some { bit := z ≠ none, response := z }, B.note { r with passed := some z.isSome })
      else (none, B)
  | .burn j v G => if B.Burns j v ∨ ∃ c P, B.Joined C j v G c P ∧ P.natDegree ≤ p.f ∧ T.P j v.attempt v.kit c P then (some {}, B.burnt j v) else (none, B)
  | .dispute j v G => if B.All j v.list (.burnt v) ∧ B.Counts C G (p.N - p.f) (.burn v) then
      (if v.poly = none then (some { toss := some (V.base.coins v.list.coin), value := v.chal.map (V.value key v.attempt v.kit) }, { B with opened := insert v B.opened })
      else (some { bit := V.Bit v.kit v.number }, { B with told := update B.told j (insert v (B.told j)) })) else (none, B)
  | .pass j v R => if B.Passes j v R ∧ T.B j v.kit v.number R then (some {}, B.vote j (.pass v R)) else (none, B)
  | .finish j v R G => if .pass v R ∈ B.votes j ∧ B.All j v.list (.burnt v) ∧ B.Counts C G (p.N - p.f) (.pass v R) then
      (some { response := some (respond key V v) }, { B with released := insert v B.released }) else (none, B)
  | .show j n => (B.lists j n).elim (none, B) fun v =>
      if v.poly ≠ none ∧ ∃ r ∈ B.records n, r.list = v.list ∧ r.passed = some true then (some {}, B.vote j (.unlock v)) else (none, B)
  | .help j v G => if B.Helps C j v G then (some { response := some (respond key V v) }, B.helped j v) else (none, B)
  | _ => (none, B)
def Det.cast : {x : Call W} → Det x → Option (Shown W) → x.Reply
  | .hold .., _, r | .list .., _, r | .release .., _, r | .ask _, _, r | .burn .., _, r | .dispute .., _, r | .pass .., _, r | .finish .., _, r | .show .., _, r
  | .help .., _, r => r
variable (C C' key) in
def keyed (T : Tests W) (V : Vault W) (B : Book W) (x : Call W) : Option (Shown W) × Book W := if B.key = none then (none, B) else det C key T V B x
abbrev Host (W : Wires p) := (z : Bytes ⊕ Ask W) → Vault W → PMF (Two (fun _ => Out) Ask.Reply z × Vault W)
variable (C' key) in
/-- The host is the true vault at V, but for the tests of points. -/
structure Tested (h : Host W) (T : Tests W) (V : Vault W) : Prop where
  onP : ∀ j a κ c P, h (.inr (.onP j a κ c C' P)) V = .pure (T.P j a κ c P, V)
  onB : ∀ j a κ D R, h (.inr (.onB j a κ D C' R)) V = .pure (T.B j κ D R, V)
  (complete : ∀ l, h (.inr (.complete l)) V = .pure (V.base.coins l.coin, V)) (toss : ∀ n, h (.inr (.toss n)) V = .pure (V.base.coins n, V))
  (number : ∀ a κ c d, h (.inr (.number a κ c d)) V = .pure (V.value key a κ c, V)) (bit : ∀ a κ c D, h (.inr (.bit a κ c D)) V = .pure (V.Bit κ D, V))
  verdict : ∀ a κ c D, h (.inr (.verdict a κ c D)) V = .pure (judge key (V.base.kits κ) (V.base.masks a) c D, V)
  response : ∀ a c, h (.inr (.response a c)) V = .pure (V.base.masks a + modq (scale c key.2.1), V)
theorem tested_true (H : Bytes → Out) (V : Vault W) : Tested C' key (withHash H (Vault.answer key)) (zero C' key V) V := 
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ => PMF.pure_map .., fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => PMF.pure_map .., fun _ _ => rfl⟩
theorem law_det {h : Host W} {T V} (t : Tested C' key h T V) {x : Call W} (hx : Det x) :
    lawWith h (B.step C C' Q x) V = .pure ((hx.cast (keyed C key T V B x).1, (keyed C key T V B x).2), V) := by
  have one {β : Type} {z : Ask W} {f : z.Reply → β} {a} (e : h (.inr z) V = .pure (a, V)) : lawWith h (f <$> vault z) V = .pure (f a, V) := by
    rw [lawWith_map, vault, lawWith_call, e, PMF.pure_map]
  have meets {j v c P} {a b : Option (Shown W) × Book W} : lawWith h ((fun ok => if ok then a else b) <$> Book.meets C' j v c P) V =
      .pure (if P.natDegree ≤ p.f ∧ T.P j v.attempt v.kit c P then a else b, V) := by
    unfold Book.meets; split_ifs with d e e
    · rw [one (t.onP ..), if_pos e.2]
    · rw [one (t.onP ..), if_neg fun z => e ⟨d, z⟩]
    · exact (d e.1).elim
    · rw [map_pure, if_neg not_false]; rfl
  unfold keyed Book.step
  rcases hk : B.key with _ | k
  · cases x <;> first | exact hx.elim | rfl
  rw [if_neg (Option.some_ne_none k)]
  cases x with
  | hold j y => simp only [act, det, Det.cast]; split_ifs <;> rfl
  | list j l =>
    simp only [act, det, Det.cast]
    by_cases a : B.Joins j l
    · erw [if_pos a, if_pos a]
      by_cases b : (B.listed j l).Agreed C (base W l)
      · erw [if_pos b, if_pos b]; exact one (t.complete l)
      · erw [if_neg b, if_neg b]; rfl
    · erw [if_neg a, if_neg a]; rfl
  | release j n P =>
    simp only [act, det, Det.cast]
    rcases ho : B.lists j n with _ | v
    · rfl
    simp only [Option.elim_some]
    rcases hc : v.chal with _ | c
    · simp only [Option.elim_some, Option.elim_none]; split_ifs with z; exacts [by obtain ⟨c, a, -⟩ := z; exact (nomatch hc.symm.trans a.chal), rfl]
    simp only [Option.elim_some]
    by_cases a : B.Releases j n v c
    · erw [if_pos ⟨a.poly, a.holds, a.keyed⟩, meets, ← hc]
      congr 2; exact if_congr ⟨fun z => ⟨c, a, z⟩, fun ⟨c', b, z⟩ => by cases hc.symm.trans b.chal; exact z⟩ rfl rfl
    · split_ifs with y z z
      exacts [(a ⟨ho, hc, y.1, y.2.1, y.2.2⟩).elim, (a ⟨ho, hc, y.1, y.2.1, y.2.2⟩).elim, by obtain ⟨c', b, -⟩ := z; cases hc.symm.trans b.chal; exact (a b).elim, rfl]
  | ask n =>
    simp only [act, det, Det.cast]
    rcases B.records n with _ | r
    · rfl
    simp only [Option.elim_some]
    rcases hy : r.numbered with _ | y
    · rfl
    simp only [Option.elim_some]
    rcases y.1.chal with _ | c
    · rfl
    simp only [Option.elim_some]
    split_ifs
    · exact one (t.verdict ..)
    · rfl
  | burn j v G =>
    simp only [act, det, Det.cast]
    by_cases a : B.Burns j v
    · erw [if_pos a, if_pos (.inl a)]; rfl
    erw [if_neg a]
    simp only [a, false_or]
    rcases hc : v.chal with _ | c
    · simp only [Option.elim_some, Option.elim_none]; split_ifs with z; exacts [by obtain ⟨c, _, b, -⟩ := z; exact (nomatch hc.symm.trans b.chal), rfl]
    rcases hP : v.poly with _ | P
    · simp only [Option.elim_some, Option.elim_none]; split_ifs with z; exacts [by obtain ⟨c, _, b, -⟩ := z; exact (nomatch hP.symm.trans b.poly), rfl]
    simp only [Option.elim_some]
    by_cases b : B.Joined C j v G c P
    · erw [if_pos ⟨b.role, b.sub, b.votes⟩, meets]
      congr 2; exact if_congr ⟨fun z => ⟨c, P, b, z⟩, fun ⟨c', P', b', z⟩ => by cases hc.symm.trans b'.chal; cases hP.symm.trans b'.poly; exact z⟩ rfl rfl
    · split_ifs with y z z
      exacts [(b ⟨hc, hP, y.1, y.2.1, y.2.2⟩).elim, (b ⟨hc, hP, y.1, y.2.1, y.2.2⟩).elim,
        by obtain ⟨c', P', b', -⟩ := z; cases hc.symm.trans b'.chal; cases hP.symm.trans b'.poly; exact (b b').elim, rfl]
  | dispute j v G =>
    simp only [act, det, Det.cast]
    split_ifs
    · rw [vault, lawWith_call_seq, t.toss, PMF.pure_bind]
      rcases v.chal with _ | c
      · rfl
      · simp only [Option.elim_some]; rw [lawWith_seq, one (t.number ..), PMF.pure_bind]; rfl
    · exact one (t.bit ..)
    · rfl
  | pass j v R =>
    simp only [act, det, Det.cast]
    by_cases a : B.Passes j v R
    · erw [if_pos ⟨a.told, a.burnt, a.new, a.deg, a.one⟩, one (t.onB ..)]; simp only [a, true_and]
    · simp only [a, false_and, if_false]; split_ifs with z; exacts [(a ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩).elim, rfl]
  | finish j v R G => simp only [act, det, Det.cast]; split_ifs; exacts [one (t.response ..), rfl]
  | «show» j n => simp only [act, det, Det.cast]; rfl
  | help j v G =>
    simp only [act, det, Det.cast]
    by_cases a : B.Helps C j v G
    · erw [if_pos ⟨a.witness, a.poly, a.sub, a.votes, a.mark⟩, if_pos a]; exact one (t.response ..)
    · simp only [a, if_false]; split_ifs with z; exacts [(a ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩).elim, rfl]
  | _ => exact hx.elim
attribute [local irreducible] pick
variable (C key) in
/-- Reply and book after Number with the challenge c. -/
def afterNumber (V : Vault W) (B : Book W) (j : p.Party) (n : Name) (v : View W) (t : p.Toss) : Option (Shown W) × Book W :=
  if B.Open C j n v then (some {}, B.send j v) else
    let y := V.value key v.attempt v.kit (v.chal.getD 0); (some { value := some y }, B.numbered j v ((B.records n).getD ⟨v.list, t, none, False, none⟩) t y)
theorem law_number {h : Host W} (t : ∀ V, ∃ T, Tested C' key h T V) {j n v x k V} (hk : B.key = some k) (a : B.Numbers j n v) :
    lawWith h (B.step C C' Q (.number j n x)) V = (lawWith h (pick k v.list x) V).map fun r => (afterNumber C key r.2 B j n (v.tossed x r.1) x, r.2) := by
  simp only [Book.step, hk, act, a.list, Option.elim]
  rw [if_pos ⟨a.toss, a.holds⟩, lawWith_seq, PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨c, V'⟩ => ?_)
  change lawWith h ((B.records n).elim _ _) V' = _
  simp only [comp_apply, afterNumber]
  rcases hr : B.records n with _ | r
  · rw [if_pos (.inl hr)]; rfl
  rcases c with _ | c
  · rw [if_pos (.inr (.inl rfl))]; rfl
  simp only [Option.elim]
  by_cases b : (B.send j (v.tossed x (some c))).Agreed C (v.tossed x (some c))
  · obtain ⟨T, t⟩ := t V'
    erw [if_pos b, if_neg (by rintro (z | z | z); exacts [(nomatch hr.symm.trans z), (nomatch z), z b]), lawWith_map, vault, lawWith_call, t.number]
    exact PMF.pure_map ..
  · erw [if_neg b, if_pos (.inr (.inr b))]; rfl
theorem number_refused {j n x} (a : ¬ (B.key ≠ none ∧ ∃ v, B.Numbers j n v)) : B.step C C' Q (.number j n x) = pure (none, B) := by
  rcases hk : B.key with _ | k
  · simp only [Book.step, hk]; rfl
  simp only [Book.step, hk, act]
  rcases ho : B.lists j n with _ | v
  · rfl
  · exact if_neg fun z => a ⟨by simp [hk], v, ho, z.1, z.2⟩

end LargeRobust.Wire.Ends
