import Refine.RimeStamped.Statement
import Rime.Mldsa87.Proof.HashBytes.Idle
/-! # The premises of the numbers hold for an adversary that makes no call -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Witness
open Common
/-- Hard holds for this adversary at all functions, caps, openers and widths. The other premises of Small, apart from the laws
on outside calls, hold at once at 2 of 3 and the full caps, for each F and ML-KEM and a scheme that signs nothing. -/
def Idle : Prop := (∀ (φ : Fns) (e : Num.Sheet) (κ : Caps e.row.n) (U : PieceSet (G φ κ)) i (Cn : Type) [Fintype Cn] [Nonempty Cn]
    (O : Opener e.row Cn) v (out : Model.Output e.row (φ.world87 κ)),
    Model.Hard (w := wire φ κ) U i O v (toModel (φ := φ) (κ := κ) fun _ => .ret out)) ∧
  ∀ φ : Fns, (∀ k c m r, φ.sign k c m r = none) → ∃ e₀ ∈ Num.table, let e := e₀.upTo (2 ^ 64)
    ∃ (κ : Caps e.row.n) (U : PieceSet (G φ κ)) (i : _) (n : ℕ) (O : Opener e.row (Fin (n + 1))) (k : Model.Counts),
      κ.C.card = 1 ∧ Bound.Fit U i ∧ Bound.Capped (φ.world87 κ) ∧ Model.Covers (φ.world87 κ) k ∧ Bound.Close O ∧
      1 / 2 ≤ Box.passRate (G φ κ) ∧ Bound.Inside (2 * 2 ^ 119) (2 ^ 30) (2 * 2 ^ 89) (2 * 2 ^ 92) ∧ k.qG = 1 ∧ k.qS = 2 ^ 64 - 1
theorem idle : Idle := by
  refine ⟨fun φ e κ U i Cn _ _ O v out => ?_, fun φ hs => ?_⟩
  · have h := Joined.Idle.hard (wire φ κ) true U i ⟨out.recoveryData, out.ctx, out.msg, out.sig, out.sig⟩ (Bound.chosen e.high O v)
    have e₁ : StampedTie.Model.inner (w := wire φ κ) (whole := true) (toModel (φ := φ) (κ := κ) fun _ => .ret out) =
        fun _ => .ret ⟨out.recoveryData, out.ctx, out.msg, out.sig, out.sig⟩ := rfl
    unfold StampedTie.Model.Hard
    rw [e₁]
    have p (n : ℕ) : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
    obtain ⟨⟨a, b⟩, c, d⟩ := h
    exact ⟨⟨fun j => (a j).trans (p _), fun r hr => ⟨fun j k => ((b r hr).1 j k).trans (p _), fun j => ((b r hr).2 j).trans (p _)⟩⟩,
      fun j => (c j).trans (p _), fun r hr => let ⟨x1, x2, x3, x4, x5, x6⟩ := d r hr
        ⟨x1.trans (p _), x2.trans (p _), x3.trans (p _), fun b => (x4 b).trans (p _), x5.trans (p _), x6.trans (p _)⟩⟩
  · obtain ⟨e, he, t2, n3⟩ : ∃ e ∈ Num.table, e.row.t = 2 ∧ e.row.n = 3 := by decide +kernel
    obtain ⟨n, x, ok, -, -, -, -, -, sh, f1, f2, f3⟩ := Bound.chosen_of Box.Wit.openers e he 0 (1 / 2 ^ 382) 10 (by positivity) le_rfl
    obtain ⟨C, h, hc, hh⟩ : ∃ (C : Finset (Fin e.row.n)) (h : Fin e.row.n), C.card = 1 ∧ h ∉ C := by
      rw [n3]; exact ⟨{1}, 0, rfl, by decide⟩
    let κ : Caps (e.upTo (2 ^ 64)).row.n := ⟨C, h, 1, 2 ^ 24, 2 ^ 92, 2 ^ 68, 2 ^ 64⟩
    let U : PieceSet (G φ κ) := ⟨C, by show C.card = e.row.t - 1; rw [hc, t2]⟩
    obtain ⟨ld, l⟩ := Bound.lead_some U ⟨h, hh⟩
    refine ⟨e, he, κ, U, ld, n, ⟨x.O.gad, x.O.serves, x.O.φ, x.O.one, x.O.sum⟩, ⟨0, 2 ^ 24, 1, 2 ^ 91 - 1, 2 ^ 68, 2 ^ 64 - 1⟩, hc,
      ⟨hh, subset_rfl, l, by show 2 ^ 24 ≤ _; norm_num, ⟨by show 1 ≤ 2 ^ 68; norm_num, le_rfl⟩, fun a c m r s e => ?_⟩,
      ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl, show 2 * (2 ^ 91 - 1) + 1 ≤ 2 ^ 92 by norm_num, le_rfl, show 2 ^ 64 - 1 < 2 ^ 64 by norm_num⟩,
      ⟨ok.2.2.2.1, sh, f1, f2, f3.trans_le (by positivity)⟩, ?_, by norm_num [Bound.Inside], rfl, rfl⟩
    · exact absurd (show φ.sign _ c m r = some s from e) (by rw [hs]; simp)
    · have : Box.passRate (G φ κ) = 1 := if_pos (.inl (by show e.row.t < e.row.n; omega))
      rw [this]; norm_num
end Rime.Mldsa87.StampedTie.Witness
