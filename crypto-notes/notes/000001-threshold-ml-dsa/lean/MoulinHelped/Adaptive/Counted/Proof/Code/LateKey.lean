-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateKey`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgTag
import MoulinHelped.Adaptive.Counted.Proof.Code.LatePure
import MoulinHelped.Counted.Proof.Programs.AlgMaj
open Common Cost Moulin MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

scoped instance {o : OutputShares} {r} [h : Ev E v ((cat (1280, 0) (o .key) (o .tieMask) j).1, (o .tieMask j).2) r c m] : Ev E v (movedValues o j) r c m := h
theorem rowsOn_cut (g : Weights) (x : Vals) : rowsOn g x = rowsOn g (cut (1301, 1301) x) := by
  have e (k : ℕ) (l : k < 1301) : cut (1301, 1301) x k = x k := by simp [cut, l]
  funext l
  by_cases g : l < 21
  · simp only [rowsOn]
    have e' (k : Fin (5 * 256)) := e k (by have := k.isLt; omega)
    rw [cut, cut, e _ (by omega)]; simp only [e']
  · rw [rowsOn, rowsOn, cut_zero (not_lt.1 g) (not_lt.1 g), cut_zero (not_lt.1 g) (not_lt.1 g)]
theorem shifted_made : Made (2 ^ 15) fun c => ∀ E (s : Twin) (o : OutputShares) w,
    _root_.Cost.both twin (_root_.Cost.both keep any) (s, o, ()) w →
    Ev E w (cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • (s • movedValues o - o .wideMask)) (s • tagRelations o) + o .pad)) vals c (2 ^ 33 + 2 ^ 31 + 2 ^ 29) := by
  apply Exists.intro
  refine ⟨fun E s o w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · apply (call1 (f := tagRelations) (tagClaims_made.spec E) (h1.out E)).keep; intro u p
      generalize tagRelations o = y at p
      have : Has _ y u := ⟨p⟩
      exact ev_valsTo 4269 (fun _ => ev_cell) fun _ l => cut_zero l (le_trans (by decide) l)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem moved_made : Made (2 ^ 12) fun c => ∀ E (o : OutputShares) w,
    _root_.Cost.both keep any (o, ()) w →
    Ev E w (cut (1301, 1301) (movedValues o)) vals c (2 ^ 24) := by
  apply Exists.intro
  refine ⟨fun E o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · exact ev_valsTo 1301 (fun _ => ev_cell) fun _ l => cut_zero l l
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem rowsOn_made : Made (2 ^ 13) fun c => ∀ E (g : Weights) (x : Vals) w,
    _root_.Cost.both (table (table (sized 9))) (_root_.Cost.both vals any) (g, x, ()) w →
    Ev E w (rowsOn g x) vals c (2 ^ 32) := by
  apply Exists.intro
  refine ⟨fun E g x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · unfold rowsOn
      exact ev_valsTo 21 (fun _ => ev_cell) fun _ l => cut_zero l l
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem tail_zero (g : Weights) (x y : Vals) (j : ℕ) (l : 23 ≤ j) : cat (2, 0) y (rowsOn g x) j = 0 := by
  simp only [cat]
  rw [if_neg (by omega), if_neg (by omega), rowsOn, cut_zero (by simp only; omega) (by simp only; omega), cut_zero (by simp only; omega) (by simp only; omega)]
theorem tail_made : Made (2 ^ 14) fun c => ∀ E (g : Weights) (o : OutputShares) w,
    _root_.Cost.both (table (table (sized 9))) (_root_.Cost.both keep any) (g, o, ()) w →
    Ev E w (cat (2, 0) (o .testBits) (rowsOn g (movedValues o))) vals c (2 ^ 33) := by
  apply Exists.intro
  refine ⟨fun E g o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · rw [rowsOn_cut]
      apply evHave (calls (moved_made.spec E o)); intro _
      apply (calls (rowsOn_made.spec E g (cut (1301, 1301) (movedValues o)))).keep; intro u p
      have e := tail_zero g (cut (1301, 1301) (movedValues o)) (o .testBits)
      generalize rowsOn g (cut (1301, 1301) (movedValues o)) = s at p e
      have : Has _ s u := ⟨p⟩
      exact ev_valsTo 23 (fun _ => ev_cell) e
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def opening (A : Mat) (o : OutputShares) (c : Fin (6 * 256)) : Fp :=
  ∑ j, ∑ e, (if e ≤ c.modNat then ((A c.divNat j (c.modNat - e)).valMinAbs : Fp) else -((A c.divNat j (c.modNat - e)).valMinAbs : Fp)) *
    (o .key (finProdFinEquiv (j, e) : Fin (5 * 256))).1 + (o .key (1280 + c)).1 + (q : ℕ) * (o .quotient c).1
theorem tzPoints_eq (A : Mat) (o : OutputShares) : publicVectorShares A o = ofP (nth (opening A o)) := rfl
theorem opening_made : Made (2 ^ 13) fun c => ∀ E (A : Mat) (o : OutputShares) w,
    _root_.Cost.both matrix (_root_.Cost.both keep any) (A, o, ()) w →
    Ev E w (opening A o) cellsP c (2 ^ 37) := by
  apply Exists.intro
  refine ⟨fun E A o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · unfold opening
      exact tight Tab.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem tz_made : Made (2 ^ 14) fun c => ∀ E (A : Mat) (o : OutputShares) w,
    _root_.Cost.both matrix (_root_.Cost.both keep any) (A, o, ()) w →
    Ev E w (cut (1536, 0) (publicVectorShares A o)) vals c (2 ^ 38) := by
  apply Exists.intro
  refine ⟨fun E A o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · rw [tzPoints_eq]
      apply (calls (opening_made.spec E A o)).keep; intro u p
      generalize opening A o = s at p
      have : Has _ s u := ⟨p⟩
      exact ev_valsTo 1536 (fun _ => ev_cell) fun _ l => cut_zero l (Nat.zero_le _)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem omega_made : Made (2 ^ 10) fun c => ∀ E (x : Vals) w,
    _root_.Cost.both vals any (x, ()) w →
    Ev E w (fun l : Fin 12 => (x l).1) cellsP c (2 ^ 14) := by
  apply Exists.intro
  refine ⟨fun E x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · exact tight Tab.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem lives_made : Made (2 ^ 12) fun c => ∀ E (x y : Vals) w,
    _root_.Cost.both vals (_root_.Cost.both vals any) (x, y, ()) w →
    Ev E w ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (x c).1.val < 2 ^ 20 * q) (sized 2) c (2 ^ 22) := by
  apply Exists.intro
  refine ⟨fun E x y  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem moves_made : Made (2 ^ 10) fun c => ∀ E (x : Vals) w,
    _root_.Cost.both vals any (x, ()) w →
    Ev E w (fun k : Fin (5 * 256) => (x k).1.valMinAbs) (table (sized 72)) c (2 ^ 22) := by
  apply Exists.intro
  refine ⟨fun E x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · exact wider Tab.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem tied_made : Made (2 ^ 15) fun c => ∀ E (g : Weights) (x y : Vals) w,
    _root_.Cost.both (table (table (sized 9))) (_root_.Cost.both vals (_root_.Cost.both vals any)) (g, x, y, ()) w →
    Ev E w (∀ l : Fin 21, ((((y (2 + l)).1 - (x (1280 + l)).1).valMinAbs - weigh g (fun k => (x k).1.valMinAbs) l : ℤ) : Fq) =
      (y l).2 + (rowsOn g x l).2) (sized 2) c (2 ^ 33) := by
  apply Exists.intro
  refine ⟨fun E g x y  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · apply (calls (rowsOn_made.spec E g x)).keep; intro u p
      generalize rowsOn g x = s at p
      have : Has _ s u := ⟨p⟩
      apply (calls (moves_made.spec E x)).keep; intro u' p'
      generalize (fun k : Fin (5 * 256) => (x k).1.valMinAbs) = s' at p'
      have : Has _ s' u' := ⟨p'⟩
      have (l : Held (sized (wd 21) : _root_.Cost.Rep (Fin 21))) : Ev E (pair (pair (pair w u) u') l.w) (weigh g s' l.a) _ _ _ :=
        have : Ev E (pair (pair (pair w u) u') l.w) l.a (sized 6) .snd 1 := ev_snd (sized_le (by decide +kernel) l.ok)
        calls (weigh_made.spec E g s' l.a)
      exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem keyTagged_eq (r : Vals) : keyTagged r = recordOn false (cut (4269, 2629) r) := by
  have e : lowOf r = lowOf (cut (4269, 2629) r) := funext fun j => by
    simp only [lowOf, cut, ofQ]; split_ifs <;> first | rfl | omega
  funext o j
  show cut _ (keyWithMasks o + lowOf r + cat _ 0 (skip _ r + byCoef _ fun b => shareBlock (lowOf r) b * tagKey (keyWithMasks o))) j =
    cut _ (keyWithMasks o + lowOf (cut _ r) + cat _ 0 (skip _ (cut _ r) +
      byCoef _ fun b => shareBlock (lowOf (cut _ r)) b * tagKey (keyWithMasks o))) j
  rw [← e]
  generalize byCoef _ _ = y
  simp only [cut, cat, skip, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ext <;> simp only <;> split_ifs <;> first | rfl | omega
theorem total_made : Made (2 ^ 12) fun c => ∀ E (x : Vals) w,
    _root_.Cost.both vals any (x, ()) w →
    Ev E w (Proof.reduced fun c => (x c).1) (sized 40000) c (2 ^ 25) := by
  apply Exists.intro
  refine ⟨fun E x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · apply evHave (x := fun c : Fin (6 * 256) => (x c).1) (r := cellsP) (tight Tab.out); intro _
      exact calls (reduced_made.spec E _)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Late
