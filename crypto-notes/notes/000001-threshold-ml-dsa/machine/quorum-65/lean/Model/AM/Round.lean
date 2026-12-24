import Model.AM.RoundA
import Model.PP.BatchGen
set_option linter.unusedSectionVars false
namespace E2E.AD.MK
open Lean.Grind MM Fields Classical E2E.PE
attribute [local instance] Semiring.natCast Ring.intCast

def swB (un : Nat → Bool) (i k : Id) (b : Bx → Fin (2 ^ 128)) : Bx → Fin (2 ^ 128) :=
  fun x => b (if un x.2.1.val then swp i k x.1 else x.1, x.2)
theorem swB_swB (un : Nat → Bool) (i k : Id) (b : Bx → Fin (2 ^ 128)) : swB un i k (swB un i k b) = b := by
  funext x; unfold swB
  by_cases c : un x.2.1.val = true <;> simp only [c, if_true, swp_swp, Bool.false_eq_true, if_false]
section
variable (R : Par) (t : RunSt) (L : Nat) (un : Nat → Bool) (i : Id)
/-- The place whose additive share j takes at place n. -/
def swAt (j : Id) (n : Nat) : Id := if un (n / 2816) then swp i (partner R i) j else j
def gX (ω : Om) (j : Id) (n : Nat) : FP := R.addShare (R.viewAt ω t j) j (R.xsh ω t j) n
def gR (ω : Om) (j : Id) (n : Nat) : Fq := R.rounded (R.viewAt ω t j) j (R.xsh ω t j) n
def rndP (dP : Id → Nat → FP) (ω : Om) : Amt FP := fun l a b n => if l = .round ∧ n < L then
  star (R.hon R.D) (fun j => gX R t ω (swAt R un i j n) n - gX R t ω j n - R.wt ptP j * dP j n) a b else 0
def rndQ (dQ : Id → Nat → Fq) (ω : Om) : Amt Fq := fun l a b n => if l = .round ∧ n < L then
  star (R.hon R.D) (fun j => gR R t ω j n - gR R t ω (swAt R un i j n) n + R.wt ptQ j * dQ j n) a b else 0
structure Rnd (dP : Id → Nat → FP) (dQ : Id → Nat → Fq) (ω0 ω1 : Om) : Prop where
  p : ∀ x : Ix, x.2.1 = .round → ω1.1 x = ω0.1 x + rndP R t L un i dP ω0 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.val
  q : ∀ x : Ix, x.2.1 = .round → ω1.2.1 x = ω0.2.1 x + rndQ R t L un i dQ ω0 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.val
  blk : ω1.2.2 = swB un i (partner R i) ω0.2.2
  xs : ∀ j ∈ R.hon R.D, ∀ n, n < L → R.xsh ω1 t j (.inr n) = R.xsh ω0 t j (.inr n) + dP j n
  sP : ∀ n, n < L → lsum (R.hon R.D) (fun j => R.wt ptP j * dP j n) = 0
  sQ : ∀ n, n < L → lsum (R.hon R.D) (fun j => R.wt ptQ j * dQ j n) = 0
end

variable {R : Par} {t : RunSt} {L : Nat} {un : Nat → Bool} {i : Id} {dP dP' : Id → Nat → FP} {dQ dQ' : Id → Nat → Fq} {ω0 ω1 : Om}
theorem rndP_off (ω : Om) {l : Lab} (hl : l ≠ .round) (a b : Id) (n : Nat) : rndP R t L un i dP ω l a b n = 0 := if_neg fun x => hl x.1
theorem rndQ_off (ω : Om) {l : Lab} (hl : l ≠ .round) (a b : Id) (n : Nat) : rndQ R t L un i dQ ω l a b n = 0 := if_neg fun x => hl x.1
theorem rndP_quiet (hL : L ≤ 2816 * 64) (ω : Om) : Quiet R.C (rndP R t L un i dP ω) := fun l a b n x => by
  unfold rndP; split
  · rename_i c; exact star_hon R _ _ (by rcases x with x | x | x; exact .inl x; exact .inr x; omega)
  · rfl
theorem rndQ_quiet (hL : L ≤ 2816 * 64) (ω : Om) : Quiet R.C (rndQ R t L un i dQ ω) := fun l a b n x => by
  unfold rndQ; split
  · rename_i c; exact star_hon R _ _ (by rcases x with x | x | x; exact .inl x; exact .inr x; omega)
  · rfl
theorem swAt_swAt (j : Id) (n : Nat) : swAt R un i (swAt R un i j n) n = j := by
  unfold swAt; split
  · exact swp_swp _ _ _
  · rfl
theorem blk_swB (e : ω1.2.2 = swB un i (partner R i) ω0.2.2) (j : Id) (c : Nat) :
    (R.viewAt ω1 t j).blk c = (R.viewAt ω0 t (if un c then swp i (partner R i) j else j)).blk c := by
  funext n k; simp only [Par.viewAt, view, e, swB]
theorem Rnd.blk_off (m : Rnd R t L un i dP dQ ω0 ω1) (j : Id) {c : Nat} (hc : un c = false) :
    (R.viewAt ω1 t j).blk c = (R.viewAt ω0 t j).blk c := by rw [blk_swB m.blk, hc]; rfl

variable (h : R.Ok) (h' : (R.addC i).Ok) (hL : L ≤ 2816 * 64)
include h h'
theorem swB_cor (b : Bx → Fin (2 ^ 128)) (x : Bx) (hx : R.C x.1 = true) : swB un i (partner R i) b x = b x := by
  unfold swB; rw [swp_cor h h' hx, ite_self]
theorem swAt_mem {j : Id} (hj : j ∈ R.hon R.D) (n : Nat) : swAt R un i j n ∈ R.hon R.D := by
  unfold swAt; split
  · exact swp_mem (partner_ok h h') hj
  · exact hj
theorem lsum_swAt {F : Type} [Field F] (g : Id → F) (n : Nat) : lsum (R.hon R.D) (fun j => g (swAt R un i j n)) = lsum (R.hon R.D) g := by
  unfold swAt
  by_cases c : un (n / 2816) = true
  · simp only [c, if_true]; exact lsum_swp (honD_nodup h) (partner_ok h h') g
  · simp only [c, if_false, Bool.false_eq_true]
include hL
theorem Rnd.pads (m : Rnd R t L un i dP dQ ω0 ω1) {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < L) :
    padAt (R.viewAt ω1 t j).s.p .round R.D j n = padAt (R.viewAt ω0 t j).s.p .round R.D j n +
      (gX R t ω0 (swAt R un i j n) n - gX R t ω0 j n - R.wt ptP j * dP j n) ∧
    padAt (R.viewAt ω1 t j).s.q .round R.D j n = padAt (R.viewAt ω0 t j).s.q .round R.D j n +
      (gR R t ω0 j n - gR R t ω0 (swAt R un i j n) n + R.wt ptQ j * dQ j n) := by
  have v := view_tr (d := ⟨rndP R t L un i dP ω0, rndQ R t L un i dQ ω0⟩) (rndP_quiet hL ω0) (rndQ_quiet hL ω0) ω0 j
    ((t.join j).getD ⟨fun _ => false, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩)
  have eP : (fun a b => rndP R t L un i dP ω0 .round a b n) = star (R.hon R.D) fun j =>
      gX R t ω0 (swAt R un i j n) n - gX R t ω0 j n - R.wt ptP j * dP j n := by funext a b; exact if_pos ⟨rfl, hn⟩
  have eQ : (fun a b => rndQ R t L un i dQ ω0 .round a b n) = star (R.hon R.D) fun j =>
      gR R t ω0 j n - gR R t ω0 (swAt R un i j n) n + R.wt ptQ j * dQ j n := by funext a b; exact if_pos ⟨rfl, hn⟩
  constructor
  · have a := padAt_sh v.1 (l := .round) trivial R.D n
    rw [eP, star_hon_spec R (D_nodup h) (by
      rw [lsum_sub, lsum_sub, lsum_swAt h h' (fun j => gX R t ω0 j n), m.sP n hn]; grind) j hj] at a
    exact (PP.B.padAt_mix _ (fun x hx => m.p x hx) _ _).trans a
  · have a := padAt_sh v.2.1 (l := .round) trivial R.D n
    rw [eQ, star_hon_spec R (D_nodup h) (by
      rw [lsum_add, lsum_sub, lsum_swAt h h' (fun j => gR R t ω0 j n), m.sQ n hn]; grind) j hj] at a
    exact (PP.B.padAt_mix _ (fun x hx => m.q x hx) _ _).trans a
theorem Rnd.gX (m : Rnd R t L un i dP dQ ω0 ω1) {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < L) :
    gX R t ω1 j n = gX R t ω0 (swAt R un i j n) n := by
  have e3 : MK.gX R t ω0 j n = R.wt ptP j * R.xsh ω0 t j (.inr n) + padAt (R.viewAt ω0 t j).s.p .round R.D j n := rfl
  show R.wt ptP j * R.xsh ω1 t j (.inr n) + padAt _ .round R.D j n = _
  rw [m.xs j hj n hn, (m.pads h h' hL hj hn).1, e3]; grind
theorem Rnd.gR (m : Rnd R t L un i dP dQ ω0 ω1) {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < L) :
    gR R t ω1 j n = gR R t ω0 (swAt R un i j n) n := by
  have e : R.dither (R.viewAt ω1 t j) n = R.dither (R.viewAt ω0 t (swAt R un i j n)) n := by
    unfold Par.dither; rw [blk_swB m.blk]; rfl
  have x := m.gX h h' hL hj hn
  unfold MK.gX at x
  unfold MK.gR Par.rounded; rw [e, x]
theorem Rnd.msg (m : Rnd R t L un i dP dQ ω0 ω1) {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < L) {y0 y1 : Fq}
    (e : y1 = y0 + dQ j n) : MK.gR R t ω1 j n - R.wt ptQ j * y1 + padAt (R.viewAt ω1 t j).s.q .round R.D j n =
      MK.gR R t ω0 j n - R.wt ptQ j * y0 + padAt (R.viewAt ω0 t j).s.q .round R.D j n := by
  rw [m.gR h h' hL hj hn, (m.pads h h' hL hj hn).2, e]; grind
theorem Rnd.kn (m : Rnd R t L un i dP dQ ω0 ω1) {cs : List Common}
    (hp : ∀ a, a < R.K → un (R.prs cs a) = true ∧ 2816 * (R.prs cs a + 1) ≤ L) (a : Sec) :
    xkOf R ω1 t R.H0 cs a = xkOf R ω0 t (R.addC i).H0 cs a ∧ ykOf R ω1 t R.H0 cs a = ykOf R ω0 t (R.addC i).H0 cs a := by
  have key : ∀ n, n < 2816 * R.K → 2816 * R.prs cs (n / 2816) + n % 2816 < L ∧
      ∀ j, swAt R un i j (2816 * R.prs cs (n / 2816) + n % 2816) = swp i (partner R i) j := fun n hn => by
    obtain ⟨a1, a2⟩ := hp (n / 2816) (by omega)
    refine ⟨by omega, fun j => ?_⟩
    unfold swAt; rw [show (2816 * R.prs cs (n / 2816) + n % 2816) / 2816 = R.prs cs (n / 2816) by omega, if_pos a1]
  constructor <;> funext n
  · unfold xkOf; split
    · rename_i c; obtain ⟨k1, k2⟩ := key n c.2
      rw [← lsum_H0 h h' fun j => R.addShare (R.viewAt ω0 t j) j (R.xsh ω0 t j) (2816 * R.prs cs (n / 2816) + n % 2816)]
      congr 1
      exact lsum_congr fun j hj => (m.gX h h' hL (H0_sub hj) k1).trans (by rw [k2]; rfl)
    · rfl
  · unfold ykOf; split
    · rename_i c; obtain ⟨k1, k2⟩ := key n c.2
      rw [← lsum_H0 h h' fun j => R.rounded (R.viewAt ω0 t j) j (R.xsh ω0 t j) (2816 * R.prs cs (n / 2816) + n % 2816)]
      congr 1
      exact lsum_congr fun j hj => (m.gR h h' hL (H0_sub hj) k1).trans (by rw [k2]; rfl)
    · rfl
theorem Rnd.cancel (m : Rnd R t L un i dP dQ ω0 ω1) (eP : ∀ j ∈ R.hon R.D, ∀ n, n < L → dP j n + dP' j n = 0)
    (eQ : ∀ j ∈ R.hon R.D, ∀ n, n < L → dQ j n + dQ' j n = 0) (l : Lab) (a b : Id) (n : Nat) :
    rndP R t L un i dP ω0 l a b n + rndP R t L un i dP' ω1 l a b n = 0 ∧
    rndQ R t L un i dQ ω0 l a b n + rndQ R t L un i dQ' ω1 l a b n = 0 := by
  unfold rndP rndQ
  by_cases c : l = .round ∧ n < L
  · simp only [if_pos c]
    constructor
    · refine star_cancel _ (fun j hj => ?_) a b
      rw [m.gX h h' hL (swAt_mem h h' hj n) c.2, m.gX h h' hL hj c.2, swAt_swAt]
      have := eP j hj n c.2; grind
    · refine star_cancel _ (fun j hj => ?_) a b
      rw [m.gR h h' hL (swAt_mem h h' hj n) c.2, m.gR h h' hL hj c.2, swAt_swAt]
      have := eQ j hj n c.2; grind
  · simp only [if_neg c]; constructor <;> grind

end E2E.AD.MK
