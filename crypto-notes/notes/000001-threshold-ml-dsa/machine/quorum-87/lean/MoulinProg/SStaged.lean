import MoulinProg.SFrame
/-! The state byte and the bounds of the room follow the process of the specification. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical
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
end Threshold.JPf
