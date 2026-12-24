import Quantum.Borrow.Proof.Near
/-! # Witnesses and a control for borrowed oracles -/
noncomputable section
namespace Quantum.Borrow.Witness
open Classical Common Function

/-- One private oracle on byte strings, with values of two blocks: the point z and the block's number name a string. -/
def twoNames : Bytes × Fin 2 ↪ Bytes := ⟨fun c => c.2.castLE (by omega) :: c.1, fun _ _ e =>
  Prod.ext (List.cons.inj e).2 (Fin.castLE_injective _ (List.cons.inj e).1)⟩
def wide : Room Bytes Out Bytes fun _ => Fin 2 → Out := inBytes twoNames (fun _ v => v) (spacious _ twoNames)
/-- Its values are uniform on 512 bytes, and public keys, challenge seeds and strings μ ‖ w₁ stay in place. -/
def Fits : Prop := (∀ z, wide.cell (unif Out) z = unif (Fin 2 → Out)) ∧
  ∀ x : Bytes, x.length = 1952 ∨ x.length = 48 ∨ x.length = 832 → wide.move x = x
theorem fits : Fits := ⟨fun _ => (id_map _).trans unif_pi.symm, fun _ h => longer_short (by omega)⟩
/-- The program compares the oracle at a point with a private value. -/
def compare : Prog (Unit ⊕ Unit) (Two (fun _ => Bool) fun _ => Bool) Prop :=
  .ask (.inl ()) fun a => .ask (.inr ()) fun b => .ret (a = b)
/-- If a private value is read at a point that the adversary also reads, the two values always agree, and with a private
oracle they agree with chance 1/2. So the points must lie apart. -/
def NeedsApart : Prop := (Env.random fun _ : Unit => unif Bool).Pr (compare.via fun | .inl x => call x | .inr z => call z) = 1 ∧
  (Env.random fun _ : Unit => unif Bool).Pr (aside (fun _ => unif Bool) compare) = 1 / 2
theorem needsApart : NeedsApart := by
  constructor <;> rw [Env.Pr, Ladder.law_random]
  · have : lazy (V := fun _ : Unit => Bool) (fun _ => unif Bool) (compare.via fun | .inl x => call x | .inr z => call z)
        (fun _ => none) = (unif Bool).bind fun _ => .pure True := by
      refine (lazy_ask_none (V := fun _ : Unit => Bool) _ rfl).trans (congrArg _ (funext fun a => ?_))
      refine (lazy_ask_some (V := fun _ : Unit => Bool) (z := ()) (v := a) _ (by simp)).trans ?_
      exact congrArg PMF.pure (eq_true (rfl : a = a))
    rw [this, PMF.bind_const]; simp
  · have : lazy (V := fun _ : Unit => Bool) (fun _ => unif Bool) (aside (fun _ => unif Bool) compare) (fun _ => none) =
        (unif Bool).bind fun a => (unif Bool).bind fun b => .pure (a = b) := rfl
    rw [this]
    simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, ENNReal.toReal_add]
/-- The digits of a number in base q, as a matrix. -/
def digits : Fin (((q ^ 256) ^ 5) ^ 6) ≃ Mat := finFunctionFinEquiv.symm.trans (.piCongrRight fun _ => finFunctionFinEquiv.symm.trans
  (.piCongrRight fun _ => finFunctionFinEquiv.symm.trans (.piCongrRight fun _ => (ZMod.finEquiv q).toEquiv)))
def seedNames : Rho × Fin 87 ↪ Bytes := ⟨fun c => c.2.castLE (by omega) :: List.ofFn c.1, fun _ _ e =>
  Prod.ext (List.ofFn_injective (List.cons.inj e).2) (Fin.castLE_injective _ (List.cons.inj e).1)⟩
instance : NeZero (((q ^ 256) ^ 5) ^ 6) := ⟨pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))⟩
def matrices : Room Bytes Out Rho fun _ => Mat := inBytes seedNames (fun _ => residue digits) (spacious _ seedNames)
/-- ExpandA as a random oracle onto whole matrices is borrowed at the share 2^-1536. -/
def Expands : Prop := Share (fun _ : Rho => unif Mat) (matrices.cell (unif Out)) fun D => 2 * D * (1 / 2 ^ 1536)
theorem share_residue {T : Type} [Fintype T] [Nonempty T] {M k : ℕ} [NeZero M] (e : Fin M ≃ T) (name : Rho × Fin k ↪ Bytes) {δ : ℝ}
    (h0 : 0 ≤ δ) (h : (Fintype.card T / (256 ^ 256) ^ k : ℝ) ≤ δ) : Share (fun _ : Rho => unif T)
      ((inBytes name (fun _ => residue e) (spacious _ name)).cell (unif Out)) fun D => 2 * D * δ :=
  .inl ⟨δ, h0, fun _ v => (readers.1 T M k e v).trans (mul_le_mul_of_nonneg_right
    (by rwa [← Fintype.card_congr e, Fintype.card_fin] at h) ENNReal.toReal_nonneg), rfl⟩
theorem expands : Expands := share_residue digits seedNames (by positivity) readers.2
/-- With k = 0 a reading may be any function g, and a distinguisher with one call becomes g itself. So readings need a price. -/
def FreeReading : Prop := ∀ (g : (Rho × Mat) × Vec 6 Fq → Prop) (name : ((Rho × Mat) × Vec 6 Fq) × Fin 0 ↪ Bytes) (χ : PMF Pair),
  let ρ : Room Bytes Out _ fun _ => Prop := inBytes name (fun z _ => g z) (spacious _ name)
  (World.romWith (ρ.cell (unif Out))).mlwe χ (fun a t => call (R := Two (fun _ => Out) fun _ => Prop) (.inr (a, t))) =
    World.rom.mlwe χ fun a t => pure (g (a, t))
theorem freeReading : FreeReading := fun _ name χ => (problems _ _ 0 name _ (spacious _ name)).1 χ _
theorem witnesses : Fits ∧ NeedsApart ∧ Expands ∧ FreeReading := ⟨fits, needsApart, expands, freeReading⟩
end Quantum.Borrow.Witness
