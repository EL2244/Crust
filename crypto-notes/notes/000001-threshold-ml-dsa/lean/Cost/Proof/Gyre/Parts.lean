import Cost.Proof.Gyre.Gap
import Cost.Proof.FastScale
import Common.Tools.Norm
import Common.Tools.Ring
import Common.Tools.Rounding
/-! # The pure parts of Gyre's reductions, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Gyre
open Classical Common Val Cost.Mldsa Cost.Ladder Gyre.Online
open Finset (univ)
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {m m' : ℕ}

abbrev Seen := Gyre.Online.View
abbrev seen : Rep Seen := both w1vec (both (vec 5) (vec 6))
abbrev ints (n b : ℕ) : Rep (Vec n ℤ) := table (sized b)
abbrev shownRep : Rep Shown := both seen (maybe (ints 5 16))

/-! ## The public test -/
def lows (x : Seen) : Vec 6 ℤ := fun k => (((x.2.2 k).val + (x.1 k).val) / 16 : ℕ) - 261880
def tests (psi : Vec 5 Fq) (l e : Vec 6 ℤ) : Prop :=
  (∀ i, 8 * 196 ≤ (psi i).val ∧ (psi i).val < q - 8 * 196) ∧ (∀ k, -261683 ≤ l k ∧ l k ≤ 261682) ∧
  (univ.filter fun k => 261888 < l k + 9 + e k ∨ l k - 8 + e k ≤ -261888).card ≤ 55
theorem scale_low {k : Fin 256 → ℤ} {w} (h : ball k w) (t : Vec 6 Fq) : centred (scale k (modq (Common.low t))) = scale k (Common.low t) := by
  have b (i) : |k i| ≤ 3 := by
    have := (h i).2; rw [(h i).1] at this; have s := (size_int (k i)).1
    have : (k i).natAbs < 2 ^ 2 := Nat.size_le.1 (by omega)
    rw [Int.abs_eq_natAbs]; omega
  have s : ∑ i, |k i| ≤ (768 : ℕ) := (Finset.sum_le_card_nsmul _ _ _ fun i _ => b i).trans (by simp)
  rw [← modq_scale, centred_modq]
  exact (size_scale_le s _).trans ((Nat.mul_le_mul_left _ (size_low_le t)).trans (by decide))
theorem lows_made : Made 400 fun c => ∀ E (x : Seen) w, seen x w → Ev E w (lows x) (ints 6 32) c 2500000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) (by unfold lows; infer_instance) (fun _ z i => sized_le (by decide +kernel) (z i))
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem tests_made : Made 3000 fun c => ∀ E psi l e w, both (vec 5) (both (ints 6 32) (ints 6 26)) (psi, l, e) w →
    Ev E w (tests psi l e) (sized 2) c 14000000 :=
  ⟨_, fun E psi l e w p => Ev.le (Ev.once (x := (psi, l, e)) (f := fun y => tests y.1 y.2.1 y.2.2) (r' := sized 2) (ev_id p) fun _ => by
    unfold tests; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem passes_made : Made 9000 fun c => ∀ E t k x w, both (vec 6) (both ball seen) (t, k, x) w →
    Ev E w (Passes t k x) (sized 2) c 130000000 :=
  ⟨_, fun E t k x w p => by
    have : Has _ (t, k, x) w := ⟨p⟩
    have h1 : Ev E w t (vec 6) .fst 1 := ⟨_, _, rfl, p.1, le_rfl⟩
    have h2 : Ev E w k ball (.comp .fst .snd) 3 := ⟨_, _, rfl, p.2.1, le_rfl⟩
    have h3 : Ev E w x.2.1 (vec 5) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 := ⟨_, _, rfl, p.2.2.2.1, le_rfl⟩
    have h4 := evAfter (v := w) (c' := .comp .snd .snd) (lows_made.spec E x _ p.2.2) rfl
    have h5 := (inferInstance : Ev E w (centred (scale k (modq (Common.low t)))) (ints 6 26) _ _)
    rw [scale_low p.2.1] at h5
    exact ((h3.two (h4.two h5)).comp fun _ ⟨_, _, e, a, _, _, e', b, b'⟩ => by
      subst e e'; exact tests_made.spec E _ _ _ _ ⟨a, b, b'⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {t k x s} [g : Ev E v (t, k, x) s c m] [u : Sub s (both (vec 6) (both ball seen))] :
    Ev E v (Passes t k x) (sized 2) (.comp passes_made.code c) (m + 130000000 + 1) := g.use u (passes_made.spec E t k x)

/-! ## The verdicts of a simulated pass -/
def norms (a : Vec 5 ℤ) (l : Vec 6 ℤ) : Prop := (∀ i, (a i).natAbs < 524288 - 196) ∧ ∀ k, |l k| < 261888 - 196
def verdicts (z : Vec 5 Fq) (r ct0 : Vec 6 Fq) : Prop × Prop :=
  (fun n : Prop => (n ∧ weight (makeHint (-ct0) (r + ct0)) ≤ 55, n)) (norms (centred z) (lowBits r))
theorem verdicts_eq (z r ct0) : verdicts z r ct0 = (LowerBounds.Exact.Passes (LowerBounds.Exact.pattern z r ct0),
    (∀ i, (LowerBounds.Exact.pattern z r ct0).1 i = true) ∧ ∀ k, (LowerBounds.Exact.pattern z r ct0).2 k ≠ none) := by
  have n : norms (centred z) (lowBits r) ↔
      (∀ i, (LowerBounds.Exact.pattern z r ct0).1 i = true) ∧ ∀ k, (LowerBounds.Exact.pattern z r ct0).2 k ≠ none := by
    simp [norms, LowerBounds.Exact.pattern, centred]
  refine Prod.ext (propext ?_) (propext n)
  rw [LowerBounds.Exact.Passes, ← and_assoc, ← n]
  refine and_congr_right fun h => ?_
  rw [show LowerBounds.Exact.hintsOf (LowerBounds.Exact.pattern z r ct0) = makeHint (-ct0) (r + ct0) from funext fun k => by
    simp only [LowerBounds.Exact.hintsOf, LowerBounds.Exact.pattern, if_pos (h.2 k)]; simp]
theorem norms_made : Made 1000 fun c => ∀ E a l w, both (ints 5 26) (ints 6 32) (a, l) w → Ev E w (norms a l) (sized 2) c 4000000 :=
  ⟨_, fun E a l w p => Ev.le (Ev.once (x := (a, l)) (f := fun y => norms y.1 y.2) (r' := sized 2) (ev_id p) fun _ => by
    unfold norms; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {a l s} [g : Ev E v (a, l) s c m] [u : Sub s (both (ints 5 26) (ints 6 32))] :
    Ev E v (norms a l) (sized 2) (.comp norms_made.code c) (m + 4000000 + 1) := g.use u (norms_made.spec E a l)
theorem verdicts_made : Made 8000 fun c => ∀ E z r ct0 w, both (vec 5) (both (vec 6) (vec 6)) (z, r, ct0) w →
    Ev E w (verdicts z r ct0) (both (sized 2) (sized 2)) c 47000000 :=
  ⟨_, fun E z r ct0 w p => Ev.le (Ev.once (x := (z, r, ct0)) (f := fun y => verdicts y.1 y.2.1 y.2.2) (r' := both (sized 2) (sized 2))
    (ev_id p) fun y => by
      have h := (inferInstance : Ev E y.w (makeHint (-y.a.2.2) (y.a.2.1 + y.a.2.2), norms (centred y.a.1) (lowBits y.a.2.1))
        (both (table (sized 2)) (sized 2)) _ _)
      exact h.once (f := fun u => (u.2 ∧ weight u.1 ≤ 55, u.2)) fun _ => by unfold weight; infer_instance)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {z r ct0 s} [g : Ev E v (z, r, ct0) s c m] [u : Sub s (both (vec 5) (both (vec 6) (vec 6)))] :
    Ev E v (verdicts z r ct0) (both (sized 2) (sized 2)) (.comp verdicts_made.code c) (m + 47000000 + 1) :=
  g.use u (verdicts_made.spec E z r ct0)

/-! ## The openings beside a stock signature -/
def spread (a ma l : Vec 5 ℤ) : Vec 5 ℤ := fun i => 8 * (a i + ma i + 523776) + l i
def second (lb mb : Vec 6 ℤ) (u hb : Vec 6 (ZMod 16)) : Vec 6 Fq :=
  fun k => 16 * (lb k + mb k + 261880) + ((u k).val : Fq) - ((hb k).val : Fq)
def inRange (psi : Vec 5 ℤ) : Prop := ∀ i, 0 ≤ psi i ∧ psi i < q
theorem spread_made : Made 1000 fun c => ∀ E a ma l w, both (ints 5 26) (both (ints 5 16) (ints 5 16)) (a, ma, l) w →
    Ev E w (spread a ma l) (ints 5 40) c 4000000 :=
  ⟨_, fun E a ma l w p => Ev.le (Ev.once (x := (a, ma, l)) (f := fun y => spread y.1 y.2.1 y.2.2) (r' := ints 5 40) (ev_id p) fun _ =>
    Ev.mono (r := table (sized _)) (by unfold spread; infer_instance) (fun _ z i => sized_le (by decide +kernel) (z i)) le_rfl)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {a ma l s} [g : Ev E v (a, ma, l) s c m] [u : Sub s (both (ints 5 26) (both (ints 5 16) (ints 5 16)))] :
    Ev E v (spread a ma l) (ints 5 40) (.comp spread_made.code c) (m + 4000000 + 1) := g.use u (spread_made.spec E a ma l)
theorem second_made : Made 1500 fun c => ∀ E lb mb u hb w, both (ints 6 32) (both (ints 6 16) (both w1vec w1vec)) (lb, mb, u, hb) w →
    Ev E w (second lb mb u hb) (vec 6) c 20000000 :=
  ⟨_, fun E lb mb u hb w p => Ev.le (Ev.once (x := (lb, mb, u, hb)) (f := fun y => second y.1 y.2.1 y.2.2.1 y.2.2.2) (r' := vec 6) (ev_id p)
    fun _ => Ev.mono (r := table (sized _)) (by unfold second; infer_instance)
      (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) le_rfl) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {lb mb u hb s} [g : Ev E v (lb, mb, u, hb) s c m] [e : Sub s (both (ints 6 32) (both (ints 6 16) (both w1vec w1vec)))] :
    Ev E v (second lb mb u hb) (vec 6) (.comp second_made.code c) (m + 20000000 + 1) := g.use e (second_made.spec E lb mb u hb)
theorem inRange_made : Made 600 fun c => ∀ E psi w, ints 5 40 psi w → Ev E w (inRange psi) (sized 2) c 3000000 :=
  ⟨_, fun E psi w p => have : Has _ psi w := ⟨p⟩
    Ev.le (by unfold inRange; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {psi s} [g : Ev E v psi s c m] [e : Sub s (ints 5 40)] :
    Ev E v (inRange psi) (sized 2) (.comp inRange_made.code c) (m + 3000000 + 1) := g.use e (inRange_made.spec E psi)
def retained (t : Vec 6 Fq) (k : Fin 256 → ℤ) (ma psi : Vec 5 ℤ) (x : Seen) : Option Shown :=
  if inRange psi ∧ Passes t k x then some (x, some ma) else none
def built (t : Vec 6 Fq) (k : Fin 256 → ℤ) (ma psi : Vec 5 ℤ) (hb : Vec 6 (ZMod 16)) (y : Vec 6 Fq) : Option Shown :=
  retained t k ma psi (hb, modq psi, y)
def opened (t : Vec 6 Fq) (k : Fin 256 → ℤ) (z : Vec 5 Fq) (ms : Pair) (l : Vec 5 ℤ) (u : Vec 6 (ZMod 16)) (r : Vec 6 Fq)
    (hb : Vec 6 (ZMod 16)) : Option Shown := built t k ms.1 (spread (centred z) ms.1 l) hb (second (lowBits r) ms.2 u hb)
def fitted (A : Mat) (t : Vec 6 Fq) (k : Fin 256 → ℤ) (z : Vec 5 Fq) (ms : Pair) (l : Vec 5 ℤ) (u : Vec 6 (ZMod 16)) : Option Shown :=
  (fun r => opened t k z ms l u r (highBits r)) (A.app z - scale k t)
theorem retained_made : Made 10000 fun c => ∀ E t k ma psi x w,
    both (vec 6) (both ball (both (ints 5 16) (both (ints 5 40) seen))) (t, k, ma, psi, x) w →
    Ev E w (retained t k ma psi x) (maybe shownRep) c 134000000 :=
  ⟨_, fun E t k ma psi x w p => Ev.le (Ev.once (x := (t, k, ma, psi, x)) (f := fun y => retained y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (r' := maybe shownRep) (ev_id p) fun _ => by unfold retained; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {t k ma psi x s} [g : Ev E v (t, k, ma, psi, x) s c m]
    [e : Sub s (both (vec 6) (both ball (both (ints 5 16) (both (ints 5 40) seen))))] :
    Ev E v (retained t k ma psi x) (maybe shownRep) (.comp retained_made.code c) (m + 134000000 + 1) := g.use e (retained_made.spec E t k ma psi x)
theorem built_made : Made 10500 fun c => ∀ E t k ma psi hb y w,
    both (vec 6) (both ball (both (ints 5 16) (both (ints 5 40) (both w1vec (vec 6))))) (t, k, ma, psi, hb, y) w →
    Ev E w (built t k ma psi hb y) (maybe shownRep) c 137000000 :=
  ⟨_, fun E t k ma psi hb y w p => Ev.le (Ev.once (x := (t, k, ma, psi, hb, y))
    (f := fun y => built y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) (r' := maybe shownRep) (ev_id p) fun _ => by
      unfold built; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {t k ma psi hb y s} [g : Ev E v (t, k, ma, psi, hb, y) s c m]
    [e : Sub s (both (vec 6) (both ball (both (ints 5 16) (both (ints 5 40) (both w1vec (vec 6))))))] :
    Ev E v (built t k ma psi hb y) (maybe shownRep) (.comp built_made.code c) (m + 137000000 + 1) :=
  g.use e (built_made.spec E t k ma psi hb y)
abbrev pairs (b : ℕ) : Rep Pair := both (ints 5 b) (ints 6 b)
theorem opened_made : Made 15000 fun c => ∀ E t k z ms l u r hb w,
    both (vec 6) (both ball (both (vec 5) (both (pairs 16) (both (ints 5 16) (both w1vec (both (vec 6) w1vec)))))) (t, k, z, ms, l, u, r, hb) w →
    Ev E w (opened t k z ms l u r hb) (maybe shownRep) c 174000000 :=
  ⟨_, fun E t k z ms l u r hb w p => Ev.le (Ev.once (x := (t, k, z, ms, l, u, r, hb))
    (f := fun y => opened y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2) (r' := maybe shownRep)
    (ev_id p) fun _ => by unfold opened; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {t k z ms l u r hb s} [g : Ev E v (t, k, z, ms, l, u, r, hb) s c m]
    [e : Sub s (both (vec 6) (both ball (both (vec 5) (both (pairs 16) (both (ints 5 16) (both w1vec (both (vec 6) w1vec)))))))] :
    Ev E v (opened t k z ms l u r hb) (maybe shownRep) (.comp opened_made.code c) (m + 174000000 + 1) :=
  g.use e (opened_made.spec E t k z ms l u r hb)
theorem fitted_made : Made 26000 fun c => ∀ E A t k z ms l u w,
    both mat (both (vec 6) (both ball (both (vec 5) (both (pairs 16) (both (ints 5 16) w1vec))))) (A, t, k, z, ms, l, u) w →
    Ev E w (fitted A t k z ms l u) (maybe shownRep) c 598000000 :=
  ⟨_, fun E A t k z ms l u w p => Ev.le (Ev.once (x := (A, t, k, z, ms, l, u))
    (f := fun y => fitted y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2) (r' := maybe shownRep) (ev_id p) fun y =>
      Ev.once (x := (y.a.2, y.a.1.app y.a.2.2.2.1 - scale y.a.2.2.1 y.a.2.1))
        (f := fun s => opened s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2.1 s.1.2.2.2.2.2 s.2 (highBits s.2)) (r' := maybe shownRep)
        inferInstance fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {A t k z ms l u s} [g : Ev E v (A, t, k, z, ms, l, u) s c m]
    [e : Sub s (both mat (both (vec 6) (both ball (both (vec 5) (both (pairs 16) (both (ints 5 16) w1vec))))))] :
    Ev E v (fitted A t k z ms l u) (maybe shownRep) (.comp fitted_made.code c) (m + 598000000 + 1) :=
  g.use e (fitted_made.spec E A t k z ms l u)
end Cost.Gyre
