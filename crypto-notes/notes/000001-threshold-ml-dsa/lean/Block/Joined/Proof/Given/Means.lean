import Block.Joined.Proof.Given.Values
import MoulinUnaided.Proof.Joined.Means
/-! # The free draws of the engine's programs are those of `Prep`, in another order -/
noncomputable section
namespace Block.Joined
open Common Moulin MoulinUnaided Finset Classical Function
open Block.Joined.Layout (Lab entryFrom moveFrom teeFrom)
open MoulinUnaided.Joined (held keyRow auth authEquiv flat mean_drop mean_two mean_over keysEquiv Drawn HandFree handEquiv MakeFree makeEquiv
  key_mean s1_auth s1_authOf auth_whole)
open MoulinTracked.Signer (row)
open scoped ENNReal
variable [p : Params]
attribute [local irreducible] basis coords

/-! ## A block -/
def freeEquiv : Box.Free ≃ (kit.Sec × (Slot → Coin × Fp)) × Auth × (Fin 982 → F) × (Slot → (Fin 768 → Fp) × Keys AttemptRow) where
  toFun d := ((d.2.2.1, fun a => (d.2.2.2 a).1), authEquiv d.1, d.2.1, fun a => (flat rfl (d.2.2.2 a).2.1, keysEquiv (d.2.2.2 a).2.2))
  invFun x := (authEquiv.symm x.2.1, x.2.2.1, x.1.1, fun a => (x.1.2 a, (flat rfl).symm (x.2.2.2 a).1, keysEquiv.symm (x.2.2.2 a).2))
  left_inv d := by simp only [LinearEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv x := by simp only [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem block_mean (k : kit.Pub) (H : BatchShare → (Slot → Pair) → ℝ≥0∞) :
    mean (Batch.law k) (fun x => H (x.total row) fun a => (x.tries a).e) = mean (unif Box.Free) fun d =>
      mean (each kit.m fun _ => dither kit.d₁ kit.d₂) fun e => H ((freeBatch k d).total row) e := by
  simp only [Batch.law, mean_bind', mean_pure']
  exact (congrArg _ (funext fun _ => mean_comm ..)).trans ((mean_two _).trans (mean_over freeEquiv fun _ => rfl))

/-! ## Resharing and key generation -/
theorem extra_mean (H : (Fin 127 → Auth) → (Fin 127 → Wide Fq) → (Fin 129 → Pads) → (Fin 129 → Slot → Pair) → ℝ≥0∞) :
    mean Extra.law (fun x => H x.1.1 x.1.2.1 x.1.2.2 x.2) = mean (unif (Fin 127 → Auth)) fun ψ =>
      mean (unif (Fin 127 → Wide Fq)) fun ψ' => mean Extra.law fun x => H ψ ψ' x.1.2.2 x.2 := by
  simp only [Extra.law, mean_bind', mean_pure', mean_unif_prod, mean_const]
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
def makeConv (m : Box.Conversion Fp) (y : Box.Image Fp) : KeyingShare :=
  (0, 0, fun g => held true (m.tie g), fun g => held true (m.ω g), held true y.bits, fun g => held true (y.tz g))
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
end Block.Joined
