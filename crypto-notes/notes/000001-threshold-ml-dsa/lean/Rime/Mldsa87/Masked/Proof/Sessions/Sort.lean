import Common.Hops.Statement.Solver
import Rime.Mldsa87.Masked.Proof.Sessions.PlanSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share
open Classical Shared.Games Common
def Sorts : Prop := ∀ (ρ : Row) (W : World ρ.n) (G : Type) [AddCommGroup G] (enc : (x : Dealt.Call (Sg ρ W)) → x.Reply → G)
  (enc' : (y : Sums.Call ρ W) → y.Reply → G) (side : (z : Low ρ W) → z.Ans → G) (j : ℕ), 2 ≤ j →
  (∀ y r, enc (.f y) r = enc' (.f y) r) →
  (∀ gid i sd d, ∃ b, ∀ p, enc (.s (.commit gid i sd)) (d, p) = b + side (.pad gid i d) p) →
  Sorted isOra Sums.Call.isOra enc enc' side ans j
theorem sorts : Sorts := by
  intro ρ W G _ enc enc' side j hj hf hc cells x hx
  have one (z : Low ρ W) (k : z.Ans → G) : Ends (onSide fun _ => true) (codes enc' side)
      (.ask (Sum.inr z) fun r => .ret (k r) : U ρ W G) j := ⟨rfl, by rw [if_neg (by omega)]; exact ⟨by omega, fun _ => trivial⟩⟩
  cases x with
  | f y => exact .inl ⟨.f y, id, rfl, rfl, hf y⟩
  | s x =>
    refine .inr ?_
    cases x with
    | commit gid i sd =>
      simp only [ans, reads]
      cases cells ((gid, i), sd) with
      | some v => trivial
      | none =>
        refine ⟨rfl, ?_⟩
        rw [if_neg (by omega)]
        refine ⟨by omega, fun v => ⟨rfl, ?_⟩⟩
        split_ifs
        · obtain ⟨b, hb⟩ := hc gid i sd v.1
          exact ⟨b, fun p => congrArg Prog.ret (hb p)⟩
        · exact ⟨by omega, fun _ => trivial⟩
    | _ => exact one _ _
  | _ => cases hx
theorem coded (ρ : Row) (W : World ρ.n) (j : ℕ) (hj : 2 ≤ j) : Coded (isOra (ρ := ρ) (W := W)) Sums.Call.isOra ans j := by
  intro G _ code
  refine ⟨fun | .pad _ _ d => fun p => code (Dig × Masked.Wraps ρ) (d, p) | z => code z.Ans, fun h z h' => ?_,
    sorts ρ W G _ _ _ j hj (fun _ _ => rfl) fun _ _ _ _ => ⟨0, fun _ => (zero_add _).symm⟩⟩
  cases z with
  | pad gid i d => exact fun p p' e => (Prod.mk.inj (h (.s (.commit gid i 0)) rfl e)).2
  | _ => exact h'
theorem terms_mono (ρ : Row) (W : World ρ.n) (v : Gains) (N : ℕ) {a y y' : ℝ} (ha : 1 < a)
    (hx : 0 ≤ v.hideX 1 (mine ρ N) (W.qC / 2 ^ 384)) (h0 : 0 ≤ y) (h : y ≤ y') : terms ρ W v N a y ≤ terms ρ W v N a y' := by
  have e0 : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have m0 : 0 ≤ maskMoment a ^ (drawn ρ W / a) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h e0) m0
  simp only [terms]
  gcongr
end Rime.Mldsa87.MaskedForm.Share
