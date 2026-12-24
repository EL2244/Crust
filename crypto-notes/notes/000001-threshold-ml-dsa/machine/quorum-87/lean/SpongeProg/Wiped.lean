import SpongeProg.Rep
import Moulin.Fits
/-! The stores are wiped, and their state byte follows the process. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.Moulin.Ora
variable [Kit]

section
variable {size plan first next : Lang.Proc} (E : Engine (fun _ => True) size plan first next) (W : Num → Com) (U : Setup) (o : Ops)
theorem staged {P : SP} {pub sec : Vec} (h : State0 E W U o P pub sec) :
    let st := rd pub 0; let R := U.par P.hd
    1 ≤ st ∧ st ≤ 6 ∧ (P.rid.isSome → 2 ≤ st) ∧ (P.cs.isSome → 3 ≤ st) ∧
    (P.dead = true → 5 ≤ st ∨ st = 4) ∧ (st = 4 → P.hd.kind = .batch ∧ P.i ∈ R.S ∧ P.round = R.k + 10) ∧
    (P.rid.isSome → P.cs = none → (P.t.dead P.i = true ∨ R.stop P.i ≤ (P.t.tr P.i).length) → 5 ≤ st ∨ P.dead = true) ∧
    (st ≤ 4 → word pub 9016 = outEnd R ∧ word pub 9024 = outEnd R + E.es R ∧ rd pub 8741 = R.K ∧ rd pub 8743 = R.S.length) ∧
    (∀ cs, P.cs = some cs → P.hd.kind = .batch → cs.length = R.k + 9 → 4 ≤ st) := by
  intro st R
  rcases h with ⟨-, x, -⟩ | ⟨pb, h⟩
  · exact ⟨by omega, by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ _ _ => by omega, fun _ => by omega,
      fun _ _ _ _ => by omega⟩
  have w : word pub 9016 = outEnd R ∧ word pub 9024 = outEnd R + E.es R ∧ rd pub 8741 = R.K ∧ rd pub 8743 = R.S.length := by
    have a := pb.hdr.eng
    have b := pb.hdr.par
    rw [word_hdOf (by omega), word_hdOf (by omega)] at a
    exact ⟨a.1, a.1 ▸ a.2.1, (rd_hdOf (n := 5) (by omega)).symm.trans b.2.2.2.2.1, (rd_hdOf (n := 7) (by omega)).symm.trans b.2.2.2.2.2.2.1⟩
  rcases h with ⟨x, l, -, y⟩ | ⟨x, l, -, rid, J, -, y⟩ | ⟨x, l, -, rid, cs, -, y⟩ | ⟨x, b, g, y⟩
  · refine ⟨by omega, by omega, fun c => ?_, fun c => ?_, fun c => ?_, fun _ => by omega, fun c => ?_, fun _ => w, fun _ c => ?_⟩
    · rw [y.fresh.1] at c; cases c
    · rw [y.fresh.2.1] at c; cases c
    · rw [l.alive.1] at c; cases c
    · rw [y.fresh.1] at c; cases c
    · rw [y.fresh.2.1] at c; cases c
  · refine ⟨by omega, by omega, fun _ => by omega, fun c => ?_, fun c => ?_, fun _ => by omega, fun _ _ c => ?_, fun _ => w, fun _ c => ?_⟩
    · rw [y.state.1] at c; cases c
    · rw [l.alive.1] at c; cases c
    · rcases c with c | c
      · rw [y.state.2.1] at c; cases c
      · exact absurd y.round.2 (Nat.not_lt.2 c)
    · rw [y.state.1] at c; cases c
  · refine ⟨by omega, by omega, fun _ => by omega, fun _ => by omega, fun c => ?_, fun _ => by omega, fun _ c => ?_, fun _ => w, fun cs' c b n => ?_⟩
    · rw [l.alive.1] at c; cases c
    · rw [y.post.cs_eq] at c; cases c
    · have z := y.post.len
      rw [y.post.cs_eq] at c; cases c
      rw [b] at z
      have : cs.length = R.k + 7 ∨ cs.length = R.k + 8 := z
      omega
  · refine ⟨by omega, by omega, fun _ => by omega, fun _ => by omega, fun _ => .inr x, fun _ => ⟨b, g⟩, fun _ c _ => ?_, fun _ => w, fun _ _ _ _ => by omega⟩
    rcases y with ⟨-, rid, -, r⟩ | ⟨d, -⟩
    · obtain ⟨-, cs, k, e, -⟩ := r.batch
      rw [e] at c; cases c
    · exact .inr d
end
theorem wiped_of {W U o P s} (h : Rep eng W U o P s) : Wiped s := by
  obtain ⟨a, b⟩ := s
  have r0 : a.headD 0 = rd a.toArray 0 := by cases a <;> rfl
  have g : ∀ (b : List Nat) n, b.getD n 0 = rd b.toArray n := fun b n => by rw [← getD_toList]
  have w : ∀ x, ((a.drop x).take 8).foldr (fun x a => x + 256 * a) 0 = word a.toArray x := fun x => fold_le a 8 x
  cases P with
  | none =>
    have e : a.headD 0 = 0 := h.1
    exact ⟨fun c => by dsimp only at c; omega, fun c => by dsimp only at c; omega, fun _ => h.2⟩
  | some P =>
    have c : Clean a.toArray b.toArray := h.2
    have s : State0 eng W U o P a.toArray b.toArray := h.1
    have z : rd a.toArray 0 ≠ 0 := by
      rcases s with ⟨-, x, -⟩ | ⟨-, ⟨x, -⟩ | ⟨x, -⟩ | ⟨x, -⟩ | ⟨x, -⟩⟩ <;> omega
    unfold Wiped Moulin.Zero
    simp only [r0, g, w]
    exact ⟨c.kem, fun x => ⟨(c.run x).1, (c.run x).2.1, (c.run x).2.2.1, fun n a _ => (c.run x).2.2.2 n a⟩, fun x n _ _ => c.all (x.resolve_left z) n⟩
theorem staged_of {W U o P s} (h : Rep eng W U o P s) : Staged U P s := by
  obtain ⟨a, b⟩ := s
  have r0 : a.headD 0 = rd a.toArray 0 := by cases a <;> rfl
  have w : ∀ x, ((a.drop x).take 8).foldr (fun x a => x + 256 * a) 0 = word a.toArray x := fun x => fold_le a 8 x
  cases P with
  | none => exact h.1
  | some P =>
    have g : ∀ n, a.getD n 0 = rd a.toArray n := fun n => by rw [← getD_toList]
    unfold Staged
    simp only [r0, w, g, ← needs_eq]
    exact staged eng W U o h.1
end Threshold.JPf.Ora
