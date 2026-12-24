import Honest.Eng
import Model.PP.Main
/-! The honest batch at its end, and its true polynomials. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
structure Hyp (R : Par) (sd : Side) : Prop where
  hon : AllHonest R
  kb : R.kind = .batch
  w0 : R.WordP 0 (sd.wd 0)
  w1 : R.WordP 1 (sd.wd 1)
def J0 : Join := ⟨fun _ => true, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩
def sP (ω : Om) : Lab → Id → Id → Nat → FP := rdS ω.1 (.inl ())
def sQ (ω : Om) : Lab → Id → Id → Nat → Fq := rdS ω.2.1 (.inl ())
section
variable (R : Par) (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side)
def cs : List Common := (play R A ω key sd 17).cs
def hs : List Msgs := (play R A ω key sd 17).h
def tr (j : Id) : List Reply := (play R A ω key sd 17).tr j
def st : RunSt := ⟨fun _ => some J0, tr R A ω key sd, fun _ => false, []⟩
/-- Output h of dealing a, and value m of the deals 0, 1 and 2. -/
def dOut (a : Packed.Lay.A R.task) (h : Nat) : FP → FP := match a with
  | .inl x => outPoly ptP R.places R.places (openSet R.places R.task.fb x) (fun i j => sP ω (.point false) i j x) h
  | .inr x => outPoly ptP R.places R.S (openSet R.S R.f x) (fun i j => sP ω (.point true) i j x) h
def d0 (m : Nat) : FP → FP := outPoly ptP R.places R.places (openSet R.places R.task.fb (m / R.task.wd))
  (fun i j => sP ω (.point false) i j (m / R.task.wd)) (m % R.task.wd)
def d1 (m : Nat) : FP → FP := outPoly ptP R.places R.S (openSet R.S R.f (m / R.task.wd))
  (fun i j => sP ω (.point true) i j (m / R.task.wd)) (m % R.task.wd)
def d2 (m : Nat) : Fq → Fq := outPoly ptQ R.places R.S (openSet R.S R.f (m / R.task.wd))
  (fun i j => sQ ω (.point true) i j (m / R.task.wd)) (m % R.task.wd)
/-- The target of mask μ in slot g. -/
def tgt (μ g : Nat) : FP := (R.lay []).X.T (D0 R.task (μ / R.task.wd)) g fun a => dOut R ω a (μ % R.task.wd)
/-- The secrets on S by slot, on W, and modulo q; the opened values. -/
abbrev aS : Nat → Nat → FP := secS R ω (st R A ω key sd)
abbrev bW : Nat → FP := secW R ω (st R A ω key sd)
abbrev uQ : Nat → Fq := secQ R ω (st R A ω key sd)
abbrev op : Nat → Nat → Nat → FP := opened R (cs R A ω key sd) (hs R A ω key sd)
end
end

section
variable (R : Par) (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side)
theorem play_len (r : Nat) : (play R A ω key sd r).cs.length = r ∧ (play R A ω key sd r).h.length = r ∧
    ∀ j, ((play R A ω key sd r).tr j).length = r ∧ ((play R A ω key sd r).tr j).map (·.com) = (play R A ω key sd r).cs := by
  induction r with
  | zero => exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | succ r ih => exact ⟨by simp [play, ih.1], by simp [play, ih.2.1], fun j => ⟨by simp [play, (ih.2.2 j).1], by simp [play, (ih.2.2 j).2]⟩⟩
theorem play_take (r k : Nat) : (play R A ω key sd (r + k)).cs.take r = (play R A ω key sd r).cs ∧
    (play R A ω key sd (r + k)).h.take r = (play R A ω key sd r).h ∧
    ∀ j, ((play R A ω key sd (r + k)).tr j).take r = (play R A ω key sd r).tr j := by
  induction k with
  | zero => have l := play_len R A ω key sd r
            exact ⟨List.take_of_length_le (by rw [Nat.add_zero, l.1]; omega), List.take_of_length_le (by rw [Nat.add_zero, l.2.1]; omega),
              fun j => List.take_of_length_le (by rw [Nat.add_zero, (l.2.2 j).1]; omega)⟩
  | succ k ih =>
    have l := play_len R A ω key sd (r + k)
    refine ⟨?_, ?_, fun j => ?_⟩
    · show ((play R A ω key sd (r + k)).cs ++ _).take r = _
      rw [List.take_append_of_le_length (by rw [l.1]; omega), ih.1]
    · show ((play R A ω key sd (r + k)).h ++ _).take r = _
      rw [List.take_append_of_le_length (by rw [l.2.1]; omega), ih.2.1]
    · show ((play R A ω key sd (r + k)).tr j ++ _).take r = _
      rw [List.take_append_of_le_length (by rw [(l.2.2 j).1]; omega), ih.2.2 j]
theorem at_take {r : Nat} (hr : r ≤ 17) : (cs R A ω key sd).take r = (play R A ω key sd r).cs ∧
    (hs R A ω key sd).take r = (play R A ω key sd r).h ∧ ∀ j, (tr R A ω key sd j).take r = (play R A ω key sd r).tr j := by
  have := play_take R A ω key sd r (17 - r)
  rwa [show r + (17 - r) = 17 by omega] at this
theorem lens : (cs R A ω key sd).length = 17 ∧ (hs R A ω key sd).length = 17 ∧
    ∀ j, (tr R A ω key sd j).length = 17 ∧ (tr R A ω key sd j).map (·.com) = cs R A ω key sd := play_len R A ω key sd 17
theorem getD_last {α : Type} {l m : List α} {r : Nat} {x d : α} (e : l.take (r + 1) = m ++ [x]) (hm : m.length = r) : l.getD r d = x := by
  have : (l.take (r + 1)).getD r d = l.getD r d := by simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [← this, e, ← hm]; simp
/-- Common part and reply number r. -/
theorem com_at {r : Nat} (hr : r < 17) : (cs R A ω key sd).getD r .nil =
    com R A ((cs R A ω key sd).take r) ((hs R A ω key sd).take (r + 1)) sd := by
  rw [(at_take R A ω key sd (r := r) (by omega)).1, (at_take R A ω key sd (r := r + 1) hr).2.1]
  exact getD_last (at_take R A ω key sd (r := r + 1) hr).1 (play_len R A ω key sd r).1
theorem rep_at {r : Nat} (hr : r < 17) (j : Id) : (tr R A ω key sd j).getD r .nil =
    ⟨(cs R A ω key sd).getD r .nil, prv R ((cs R A ω key sd).take r) ((hs R A ω key sd).take (r + 1)) sd j⟩ := by
  rw [com_at R A ω key sd hr, (at_take R A ω key sd (r := r) (by omega)).1, (at_take R A ω key sd (r := r + 1) hr).2.1]
  exact getD_last ((at_take R A ω key sd (r := r + 1) hr).2.2 j) ((play_len R A ω key sd r).2.2 j).1
theorem last_take {r : Nat} (hr : r < 17) : ((hs R A ω key sd).take (r + 1)).length - 1 = r ∧
    ((hs R A ω key sd).take (r + 1)).getLastD .nil = (hs R A ω key sd).getD r .nil := by
  have l := (lens R A ω key sd).2.1
  refine ⟨by rw [List.length_take, l]; omega, ?_⟩
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.length_take, l, List.getElem?_take, List.getD_eq_getElem?_getD,
    show min (r + 1) 17 - 1 = r by omega, if_pos (Nat.lt_succ_self r)]
theorem vw_p (i : Id) (l a b n) : (vw ω i).s.p l a b n = if a ≠ i ∧ b ≠ i then 0 else sP ω l a b n := by
  simp [vw, view, mix, sP]
theorem vw_q (i : Id) (l a b n) : (vw ω i).s.q l a b n = if a ≠ i ∧ b ≠ i then 0 else sQ ω l a b n := by
  simp [vw, view, mix, sQ]
/-- The coordinator reads the same values from a start of the run. -/
theorem opened_take (c : List Common) (h : List Msgs) {r n : Nat} (hn : n ≤ r + 2) (h6 : n = 6 → 2 ≤ r) :
    opened R (c.take r) (h.take (r + 1)) n = opened R c h n := by
  funext j g
  have e1 : (h.take (r + 1)).getD (n - 2) .nil = h.getD (n - 2) .nil := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; rw [if_pos (by omega)]
  have e2 : off R (h.take (r + 1)) = off R h := by
    funext μ g; simp only [off, deal, headD_take h Msgs.nil (Nat.le_add_left 1 r)]
  have e3 : R.task.maskNo (R.live (c.take r)) n j = R.task.maskNo (R.live c) n j := by
    by_cases c6 : n = 6
    · rw [live_take R c (h6 c6)]
    · simp only [Index.Task.maskNo, c6, false_and, if_false]
  simp only [opened, e1, e2, e3]
end

variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
theorem Hyp.ok : R.Ok := H.hon.1
theorem Hyp.pk : R.pk := ⟨H.kb, (H.hon.1.K_ok H.kb).2⟩
theorem Hyp.hon_eq (l : List Id) : R.hon l = l := by
  unfold Par.hon; exact List.filter_eq_self.2 fun i _ => by simp [H.hon.2 i]
theorem Hyp.view (i : Id) : R.viewAt ω (st R A ω key sd) i = vw ω i := by
  have : R.C = fun _ => false := funext H.hon.2
  simp only [Par.viewAt, st, vw, J0, this, Option.getD_some]
/-- Message number r. -/
theorem msg_at {r : Nat} (hr : r < 17) (i : Id) : (hs R A ω key sd).getD r .nil i =
    if i ∈ R.places then R.sendP (vw ω i) i ((tr R A ω key sd i).take r) else {} := by
  have e := getD_last (d := Msgs.nil) (at_take R A ω key sd (r := r + 1) hr).2.1 (play_len R A ω key sd r).2.1
  have s : Sends R r i ↔ i ∈ R.places := ⟨fun x => x.1, fun x => ⟨x, by
    by_cases hi : i ∈ R.S
    · rw [stop_S H.pk hi]; exact .inl hr
    · rw [stop_N H.pk hi, keeps_iff H.pk]; by_cases c : r < 16
      · exact .inl c
      · exact .inr ⟨by omega, hi⟩⟩⟩
  rw [e, (at_take R A ω key sd (r := r) (by omega)).2.2 i]
  simp only [send_eq H.pk]
  by_cases hi : i ∈ R.places
  · rw [if_pos (s.2 hi), if_pos hi]
  · rw [if_neg (fun x => hi (s.1 x)), if_neg hi]
theorem atS_eq (j : Id) : atS R ω (st R A ω key sd) j = R.onS (vw ω j) j (tr R A ω key sd j) := by
  unfold atS; rw [H.view]; rfl
theorem atW_eq (j : Id) : atW R ω (st R A ω key sd) j = R.onW (vw ω j) j (tr R A ω key sd j) := by
  unfold atW; rw [H.view]; rfl
theorem atQ_eq (j : Id) : atQ R ω (st R A ω key sd) j = R.onQ (vw ω j) j (tr R A ω key sd j) := by
  unfold atQ; rw [H.view]; rfl
omit H in
theorem defs : cs R A ω key sd = (play R A ω key sd 17).cs ∧ hs R A ω key sd = (play R A ω key sd 17).h ∧ ∀ j, tr R A ω key sd j = (play R A ω key sd 17).tr j := ⟨rfl, rfl, fun _ => rfl⟩
omit H in
theorem st_tr : (st R A ω key sd).tr = tr R A ω key sd := rfl
attribute [irreducible] cs hs tr
omit H in
theorem not_rare (nr : ¬ RareP R A ω key sd) : (∀ u g, u < R.task.R → g < R.kap → op R A ω key sd 3 u g ≠ 0) ∧ R.pCoin (cs R A ω key sd) 10 1 ≠ 0 ∧
    ∀ j, 1 ≤ j → j ≤ R.task.M2 → R.pCoin (cs R A ω key sd) 14 0 ≠ (R.lay (cs R A ω key sd)).Φ.e2 j := by
  unfold RareP at nr
  simp only [← (defs (R := R) (A := A) (ω := ω) (key := key) (sd := sd)).1, ← (defs (R := R) (A := A) (ω := ω) (key := key) (sd := sd)).2.1] at nr
  exact ⟨fun u g a b e => nr (.inl ⟨u, g, a, b, e⟩), fun e => nr (.inr (.inl e)), fun j a b e => nr (.inr (.inr ⟨j, a, b, e⟩))⟩
end E2E.Hon.P
