import MoulinUnaided.Proof.Joined.Values
import Common.Laws
/-! # The free draws of the engine's programs are those of `Prep`, in another order -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Moulin Finset Classical Function
open MoulinUnaided.Layout (Lab entryFrom moveFrom teeFrom)
open scoped ENNReal
attribute [local irreducible] basis coords

theorem mean_drop {α β γ : Type} {j : Fintype α} [Nonempty α] [Fintype β] [Nonempty β] {i : Fintype γ} [Nonempty γ] (e : α × β ≃ γ)
    {g : γ → ℝ≥0∞} {g' : α → ℝ≥0∞} (h : ∀ a b, g (e (a, b)) = g' a) : mean (unif γ) g = mean (unif α) g' := by
  rw [← mean_unif_congr e, mean_unif_prod]
  simp only [h, mean_const]
theorem mean_two {α β : Type} {i : Fintype α} {j : Fintype β} [Nonempty α] [Nonempty β] (g : α → β → ℝ≥0∞) :
    mean (unif α) (fun a => mean (unif β) (g a)) = mean (unif (α × β)) fun c => g c.1 c.2 := (mean_unif_prod fun c => g c.1 c.2).symm
theorem mean_over {α γ : Type} {i : Fintype α} {j : Fintype γ} [Nonempty α] [Nonempty γ] (e : α ≃ γ) {g : γ → ℝ≥0∞} {g' : α → ℝ≥0∞}
    (h : ∀ a, g (e a) = g' a) : mean (unif γ) g = mean (unif α) g' := by
  rw [← mean_unif_congr e, funext h]
theorem mean_each_pair {α β : Type} (p : PMF α) (p' : PMF β) : ∀ (n : ℕ) (g : (Fin n → α × β) → ℝ≥0∞),
    mean (each n fun _ => do pure (← p, ← p')) g =
      mean (each n fun _ => p) fun a => mean (each n fun _ => p') fun b => g fun i => (a i, b i)
  | 0, g => by simp only [each, mean_pure']; exact congrArg g (Subsingleton.elim _ _)
  | n + 1, g => by
    simp only [each, mean_bind', mean_pure', mean_each_pair p p' n]
    refine congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun v => congrArg _ (funext fun b =>
      congrArg _ (funext fun w => congrArg g (funext fun i => ?_))))))
    cases i using Fin.cases <;> rfl

/-! ## A batch -/
def keysEquiv : Box.Keys ≃ Keys AttemptRow where
  toFun n := (fun | .digit g => n.2.2.1 g | .test => n.1 | .cell => n.2.1, n.2.2.2.2, n.2.2.2.1)
  invFun K := (K.1 .test, K.1 .cell, fun g => K.1 (.digit g), K.2.2, K.2.1)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun ρ => by cases ρ <;> rfl) rfl
def freeEquiv : Box.Free ≃ (Fin 8 → Block × (Fin 4 → Coin × Fp)) × Auth × (Fin 982 → F) × (Slot → (Fin 768 → Fp) × Keys AttemptRow) where
  toFun d := (d.2.2.1, authEquiv d.1, d.2.1, fun a => (flat rfl (d.2.2.2 a).1, keysEquiv (d.2.2.2 a).2))
  invFun x := (authEquiv.symm x.2.1, x.2.2.1, x.1, fun a => ((flat rfl).symm (x.2.2.2 a).1, keysEquiv.symm (x.2.2.2 a).2))
  left_inv d := by simp only [LinearEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv x := by simp only [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem batch_mean (k : Size) (H : BatchShare → (Slot → Pair) → ℝ≥0∞) :
    mean (Batch.law k) (fun x => H (x.total k.row) fun a => (x.tries a).e) = mean (unif Box.Free) fun d =>
      mean (each 8 fun _ => each 4 fun _ => k.dither) fun e => H ((freeBatch d).total k.row) (uncurry e) := by
  simp only [Batch.law, mean_bind', mean_pure', mean_each_pair, ← unif_pi]
  exact (congrArg _ (funext fun _ => mean_comm ..)).trans ((mean_two _).trans (mean_over freeEquiv fun _ => rfl))

/-! ## Resharing and key generation -/
theorem extra_mean (k : Size) (H : (Fin 127 → Auth) → (Fin 127 → Wide Fq) → (Fin 129 → Pads) → (Fin 129 → Fin 8 → Fin 4 → Pair) → ℝ≥0∞) :
    mean (Extra.law k) (fun x => H x.1.1 x.1.2.1 x.1.2.2 x.2) = mean (unif (Fin 127 → Auth)) fun ψ =>
      mean (unif (Fin 127 → Wide Fq)) fun ψ' => mean (Extra.law k) fun x => H ψ ψ' x.1.2.2 x.2 := by
  simp only [Extra.law, mean_bind', mean_pure', mean_unif_prod, mean_const]
abbrev Drawn := (Fin 21 → Fp) × LateSeed × QuotientMask × KeyingKeys
abbrev HandFree := Box.Auth Fp × (Fin 982 → F) × (Fin 127 → Box.Auth Fp) × Box.Moving
def handEquiv : HandFree × QuotientMask × F × (Fin 256 × Fin 2 → F) ≃ Drawn × Auth × (Fin 127 → Auth) where
  toFun x := let m := x.1.2.2.2
    ((flat rfl m.1, flat rfl m.2.1, x.2.1, x.1.2.1, m.2.2.1, m.2.2.2, x.2.2), authEquiv x.1.1, fun e => authEquiv (x.1.2.2.1 e))
  invFun y := let Δ := y.1.2.2.2
    ((authEquiv.symm y.2.1, Δ.1, fun e => authEquiv.symm (y.2.2 e), (flat rfl).symm y.1.1, (flat rfl).symm y.1.2.1, Δ.2.1, Δ.2.2.1),
      y.1.2.2.1, Δ.2.2.2)
  left_inv d := by simp only [LinearEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv x := by simp only [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
def trimH (x : KeyingShare) : KeyingShare := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, 0, 0)
def handConv (e : Box.Loading Fp) (m : Box.Conversion Fp) : KeyingShare :=
  (auth e.k, fun b => keyRow true (e.key b), fun g => held true (m.tie g), fun g => held true (m.ω g), 0, 0)
theorem keying_order (M : PMF Auth) (H : Keying → (Fin 127 → Auth) → ℝ≥0∞) :
    mean (Keying.law M) (fun x => mean (unif (Fin 127 → Auth)) (H x)) = mean (unif Drawn) fun d => mean M fun m =>
      mean (unif (Fin 127 → Auth)) fun ψ => mean (IdealSigner.wide _) fun wm => mean (IdealSigner.wide _) fun wb =>
        H ⟨m, d.1, d.2.1, d.2.2.1, d.2.2.2, wm, wb⟩ ψ := by
  simp only [Keying.law, mean_bind', mean_pure']
  exact congrArg _ (funext fun d => congrArg _ (funext fun m =>
    (congrArg _ (funext fun wm => mean_comm ..)).trans (mean_comm ..)))
attribute [local irreducible] mean IdealSigner.wide
theorem hand_mean (sh : Lab → Fp) (s : Pair) (H : KeyingShare → Wide ℤ → (Fin 127 → Auth) → ℝ≥0∞) :
    mean (Keying.law (unif Auth)) (fun x => mean (unif (Fin 127 → Auth)) (H (trimH (x.total s)) x.wide)) =
      mean (unif HandFree) fun d => mean (IdealSigner.wide _) fun wm => mean (IdealSigner.wide _) fun wb => let m := d.2.2.2
        H (handConv ((entryFrom sh 0).plus d.1 d.2.1) ((moveFrom sh 0).plus d.1.v.s.1 m.1 m.2.1 m.2.2.1 m.2.2.2)) (wm, wb)
          fun e => auth (d.2.2.1 e) := by
  simp only [keying_order, mean_two]
  refine mean_drop handEquiv fun a b => congrArg (mean _) (funext fun wm => congrArg (mean _) (funext fun wb => ?_))
  obtain ⟨k, β, ψ, mb, ω, α, α'⟩ := a
  obtain ⟨κ, γ, γ'⟩ := b
  obtain ⟨e₁, e₂⟩ := entry_row sh k β
  obtain ⟨e₃, e₄⟩ := move_row sh mb ω α α' (auth k) κ β γ γ' (wm, wb) s
  rw [s1_auth] at e₃ e₄
  dsimp only
  rw [handConv, e₁, e₂, e₃, e₄]
  rfl
abbrev MakeFree := Proof.Signs × Proof.Quotient × (Fin 3 → Fp) × (Fin 127 → Box.Auth Fp) × Box.Moving × F × (Fin 256 × Fin 2 → F)
def makeEquiv : MakeFree × (Fin 982 → F) ≃ Proof.Signs × Drawn × F × (Fin 127 → Auth) where
  toFun x := let m := x.1.2.2.2.2.1
    (x.1.1, (flat rfl m.1, flat rfl m.2.1, x.1.2.1, x.2, m.2.2.1, m.2.2.2, x.1.2.2.2.2.2), coords.symm x.1.2.2.1,
      fun e => authEquiv (x.1.2.2.2.1 e))
  invFun y := let d := y.2.1; let Δ := d.2.2.2
    ((y.1, d.2.2.1, coords y.2.2.1, fun e => authEquiv.symm (y.2.2.2 e),
      ((flat rfl).symm d.1, (flat rfl).symm d.2.1, Δ.2.1, Δ.2.2.1), Δ.2.2.2), Δ.1)
  left_inv d := by simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv x := by simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
def makeConv (m : Box.Conversion Fp) (y : Box.Image Fp) : KeyingShare :=
  (0, 0, fun g => held true (m.tie g), fun g => held true (m.ω g), held true y.bits, fun g => held true (y.tz g))
theorem key_mean (g : Pair → ℝ≥0∞) : mean Stock.key g = mean (unif Proof.Signs) fun e => g (Proof.keyOf e) := by
  simp only [Stock.key, boxInt, mean_bind', mean_pure', mean_map', mean_unif_prod]
  exact congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg g
    (Prod.ext (funext fun _ => neg_add_eq_sub _ _) (funext fun _ => neg_add_eq_sub _ _))))
theorem make_mean (sh : Lab → Fp) (H : Auth → KeyingShare → Wide ℤ → (Fin 127 → Auth) → ℝ≥0∞) :
    mean Stock.key (fun s => mean (Keying.law (authOf s <$> unif F)) fun x =>
      mean (unif (Fin 127 → Auth)) (H x.M (0, 0, (x.total s).2.2) x.wide)) =
    mean (unif MakeFree) fun d => mean (IdealSigner.wide _) fun wm => mean (IdealSigner.wide _) fun wb =>
      let s := Proof.keyOf d.1; let m := d.2.2.2.2.1; let r := Proof.Class.c128.row
      H (auth (Box.whole r s d.2.2.1)) (makeConv ((moveFrom sh 0).plus (Proof.modP s).1 m.1 m.2.1 m.2.2.1 m.2.2.2)
        ((teeFrom sh 0).plus r s d.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2)) (wm, wb) fun e => auth (d.2.2.2.1 e) := by
  simp only [key_mean, keying_order, mean_map', mean_two]
  refine mean_drop makeEquiv fun a δ => congrArg (mean _) (funext fun wm => congrArg (mean _) (funext fun wb => ?_))
  obtain ⟨e, κ, tk, ψ, ⟨mb, ω, α, α'⟩, β, β'⟩ := a
  obtain ⟨e₃, e₄⟩ := move_row sh mb ω α α' (authOf (Proof.keyOf e) (coords.symm tk)) κ δ β β' (wm, wb) (Proof.keyOf e)
  have e₅ := tee_row sh (authOf (Proof.keyOf e) (coords.symm tk)) (flat rfl mb) (flat rfl ω) δ α α' (wm, wb) (Proof.keyOf e) κ β β'
  rw [s1_authOf] at e₃ e₄
  dsimp only at e₅ ⊢
  rw [makeConv, e₃, e₄, e₅, auth_whole]
  rfl
end MoulinUnaided.Joined
