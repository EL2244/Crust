import MoulinHelped.Statement
import MoulinHelped.Proof.ShortChallenge.Top
import MoulinHelped.Proof.CleanBoundOnBytes
import MoulinHelped.Proof.AllNames
import MoulinHelped.Proof.Check.All
import MoulinHelped.Proof.Combined.All
import MoulinHelped.Proof.Approvals.All
import MoulinMajority.Proof.KeyOnly.Law
import MoulinHelped.Proof.KeyOnly.RowTop
import MoulinHelped.Proof.LightSimulator.Top
import MoulinHelped.Proof.Correct.Top
import Common.Hops.Proof.Reduction
import Common.Ladder.Main
import Common.LowBits.Main
import Common.KeyOnly.Main
/-! # From the bound over key-only forgery to the forms of the statement -/
noncomputable section
namespace MoulinHelped.Forms
open Common Finset Real MoulinMajority

theorem nma_eq (B : Ladder.KeyOnly .rom) : KeyOnly.nma B = World.rom.nma65 true B := by
  have k : Moulin.Proof.keyLaw = Stock.key := MoulinMajority.KeyOnly.keyLaw_eq
  unfold KeyOnly.nma
  rw [Ladder.Main.olderForms.1, k]
  simp only [World.nma65, World.nma, SigScheme.nma, World.mldsa, World.Pr, bind_assoc, pure_bind]
  rfl
theorem bound_eq (G A e) : KeyOnly.bound G false A e = loss G fun κ => World.rom.nma65 true (forger G κ A) + e := by
  unfold KeyOnly.bound loss
  refine congrArg _ (sum_congr rfl fun κ _ => ?_)
  rw [KeyOnly.advantage, if_neg Bool.false_ne_true, add_zero]
  exact congrArg (fun x : ℝ => 1.07 * (x + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) (nma_eq _)
theorem loss_mono {G} {a b : ℕ → ℝ} (h0 : ∀ κ, 0 ≤ a κ) (h : ∀ κ, a κ ≤ b κ) : loss G a ≤ loss G b :=
  add_le_add le_rfl (sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow (h0 κ) (h κ) (by norm_num)) (by norm_num)) le_rfl)
theorem unforgeable : Unforgeable := fun G A n M ⟨ok, s, c, a, m⟩ =>
  bound_eq G A _ ▸ (KeyOnly.againstClassical G M n A ok s c a m false).2
theorem oneKey : UnforgeableOneKey := fun G A n M h r => (unforgeable G A n M h).trans_eq (by
  simp only [loss, r, range_one, sum_singleton]; ring)
theorem first_nonneg (G κ A) (n M : ℕ) : 0 ≤ World.rom.nma65 true (forger G κ A) + fixedPoint n M :=
  add_nonneg (nma_eq _ ▸ KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity)
theorem fromStock : UnforgeableFromStock := fun G A n M h L pre S l₁ l₂ => (unforgeable G A n M h).trans (add_le_add
  (loss_mono (first_nonneg G · A n M) fun κ => add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le
    ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans (add_le_add le_rfl LowBits.Main.total)) le_rfl) le_rfl)
theorem fromLattices : UnforgeableFromLattices := fun G A n M h => (unforgeable G A n M h).trans (add_le_add
  (loss_mono (first_nonneg G · A n M) fun κ => add_le_add
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl) le_rfl)
theorem quantum : UnforgeableQuantum := fun G A n d h M ok s c a m =>
  (KeyOnly.againstQuantum G M n d h A ok s c a m false).2.trans_eq (congrArg (· + _) (bound_eq G A.shadow _))
theorem recover_le (B) (pre : Bytes) : KeyOnly.recover B ≤
    World.rom.nma65 true (Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => B (k.1.2, k.2)) + 1 / 2 ^ 171 := by
  have k : Moulin.Proof.keyLaw = Stock.key := MoulinMajority.KeyOnly.keyLaw_eq
  have e : KeyOnly.recover B = Common.KeyOnly.recovery .rom Stock.key fun k => B (k.1.2, k.2) := by
    unfold KeyOnly.recover Common.KeyOnly.recovery
    rw [k]
    exact (Ladder.rom_matrix fun A => sample Stock.key >>= fun s => B (A, image A s) >>= fun x =>
      pure (Moulin.Proof.Box.Finds A (image A s) x)).symm.trans (by simp only [Moulin.Proof.Box.Finds, Moulin.Proof.InRange, and_assoc]; rfl)
  exact e.trans_le ((Common.KeyOnly.recovered_key_forges.1 _ pre _ _ LowBits.short_key).trans (add_le_add le_rfl (Common.KeyOnly.stock_signer_answers.2 pre)))
theorem secret : SecretFromKeyOnly := fun G A n M pre ⟨ok, s, c, a, m⟩ => by
  refine (KeyOnly.againstClassical G M n A ok s c a m true).2.trans (add_le_add ?_ le_rfl)
  unfold KeyOnly.bound loss
  refine add_le_add le_rfl (sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow ?_ ?_ (by norm_num)) (by norm_num)) le_rfl)
  · exact add_nonneg (add_nonneg (KeyOnly.nma_nonneg _) (KeyOnly.recover_nonneg _)) (by positivity)
  · exact add_le_add (add_le_add (nma_eq _).le (recover_le _ pre)) le_rfl
theorem algorithm : ForgerIsAlgorithm := fun G κ =>
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  let ⟨sm, f, _⟩ := KeyOnly.shapes G κ; let ⟨run, shape, u, fw⟩ := (f false).1
  Hop.Shaped.reduction shape run rfl u (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out) (.inr (.inr ⟨fw, le_rfl⟩))
theorem nma_same {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) (E : Env Q R) {B B' : Γ.PK → Prog Q R (Bytes × Γ.Sig)}
    (h : ∀ k, Quantum.Same (B k) (B' k)) : Γ.nma E B = Γ.nma E B' :=
  Ladder.Same.pr (p := Γ.keygen >>= _) (p' := Γ.keygen >>= _) ((Quantum.Same.refl _).bind fun k => (h k.1).bind fun _ => .refl _) E
theorem light : LightForger := by
  have same (G : Setup) (κ A k) (ok : G.Ok) : Quantum.Same (lightForger G κ A k) (forger G κ A k) :=
    (((LightSimulator.claims G ok).2.2 κ).1 false).1.1 A k
  have e (G : Setup) (ok : G.Ok) (κ A) : World.rom.nma65 true (lightForger G κ A) = World.rom.nma65 true (forger G κ A) :=
    nma_same _ _ fun k => same G κ A k ok
  refine ⟨same, fun G κ ok => ?_, fun G A n M h => ?_, fun G A n d h M ok s c a m => ?_⟩
  · have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
    obtain ⟨sm, -⟩ := KeyOnly.shapes G κ
    obtain ⟨run, shape, u, fw⟩ := (((LightSimulator.claims G ok).2.2 κ).1 false).1.2
    exact Hop.Shaped.reduction shape run rfl u (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out) (.inr (.inr ⟨fw, le_rfl⟩))
  · simp only [e G h.1]; exact unforgeable G A n M h
  · simp only [e G ok]; exact quantum G A n d h M ok s c a m
end MoulinHelped.Forms
