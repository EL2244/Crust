import Nunatak.Engine.Proof.Labels.Link
import Nunatak.Engine.Witness.Delivers
/-! # Witnesses for the claims on labelled streams

The fields that the claims take exist, and the step to the streams fails for a program that reads a slot that the engine never
reads. So the claims rest on what the engine reads. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Function Common Nunatak.Protocol Common.Channels
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- A field of the checks and a field of the tag on `η`, each with a bijection from strings of 32 bytes. -/
theorem fields_exist : ∃ (F : Field₂) (M : EtaMac), Nonempty (B32 ≃ F.E) ∧ Nonempty (B32 ≃ M.F) := by
  obtain ⟨F, hF⟩ := Delivery.field_exists
  have e : Nonempty (B32 ≃ F.E) := ⟨Fintype.equivOfCardEq (by rw [hF]; simp)⟩
  exact ⟨F, ⟨F.E, 1536, fun η j => F.nd ⟨(η j).val, (ZMod.val_lt _).trans (by norm_num)⟩, fun η η' h => funext fun j =>
    ZMod.val_injective _ (Fin.mk.inj (F.nd_inj (congrFun h j)))⟩, e, e⟩

/-- The solver reads 5,123,456 bytes for a seed. -/
theorem card_place : Fintype.card Place = 5123456 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  decide +kernel

variable {F : Field₂} {M : EtaMac}
/-- The program answers true on every path. -/
structure Sure {Q : Type} {R : Q → Type} (p : Prog Q R Prop) : Prop where all : Leaves (fun r => r) p
theorem Sure.pr {Q : Type} {R : Q → Type} {p : Prog Q R Prop} (h : Sure p) (E : Env Q R) : E.Pr p = 1 := by
  rw [E.pr_eq_mean, mean_congr _ (g' := fun _ => 1) fun s _ =>
    (mean_congr _ fun r hr => ind_pos (lawWith_leaves h.all s r hr)).trans (mean_const _ _), mean_const]
  rfl
theorem Sure.under {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R Prop} (h : Sure p)
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Sure (Prod.fst <$> p.serve k s) := by
  refine ⟨leaves_map ?_⟩
  obtain ⟨h⟩ := h
  induction p generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b s (h b)
  | ask x f ih => exact leaves_all fun r => ih r.1 r.2 (h r.1)
theorem sure_map {Q α : Type} {R : Q → Type} (p : Prog Q R α) {g : α → Prop} (h : ∀ a, g a) : Sure (g <$> p) :=
  ⟨by rw [map_eq_bind_pure_comp]; exact leaves_all h⟩
/-- One call for a seed, and the test that a slot with no plane is zero. -/
def peek : Prog (Empty ⊕ Party × Sid) (Two (fun _ => Unit) fun _ => Seed F M) Prop :=
  (fun v : Seed F M => v.halves .nonce 0 0 (.carry 0) = 0) <$> call (R := Two (fun _ => Unit) fun _ => Seed F M) (Sum.inr (0, 0))
/-- **The design's record is told from a uniform record by one call**, for every function in place of KMAC, while the solver on
the streams has no advantage. -/
theorem told (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (G : PairKey → Bytes × ℕ → Fin 256) :
    prfMany Env.closed (design e e' G) peek = 1 / 2 ∧ prfMany Env.closed G (toStreams e e' peek) = 0 := by
  have all : Sure (toStreams e e' (peek (F := F) (M := M))) := by
    unfold toStreams peek
    rw [serve_map, serve_call]
    simp only [answer, Functor.map_map]
    exact sure_map _ fun _ => .inl rfl
  refine ⟨?_, sub_eq_zero.2 (((all.under _ _).pr _).trans ((all.under _ _).pr _).symm)⟩
  have one : Env.closed.Pr (Prod.fst <$> peek.serve (underKeys (design e e' G)) fun _ => none) = 1 := by
    refine Sure.pr ?_ _
    unfold peek
    rw [serve_map, serve_call]
    simp only [underKeys, Functor.map_map]
    exact sure_map _ fun _ => rfl
  let flip : Seed F M → Seed F M := fun v => { v with halves := fun s k c l => v.halves s k c l + 1 }
  have inv : ∀ v, flip (flip v) = v := fun v => by
    simp only [flip, add_assoc, show (1 + 1 : Nunatak.Adder.Bit) = 0 from rfl, add_zero]
  have half : mean (unif (Seed F M)) (fun v => ind (v.halves .nonce 0 0 (.carry 0) = 0)) = 2⁻¹ := by
    have a := mean_unif_equiv (⟨flip, flip, inv, inv⟩ : Seed F M ≃ Seed F M) fun v => ind (v.halves .nonce 0 0 (.carry 0) = 0)
    have b := mean_ind_add_not (unif (Seed F M)) fun v => v.halves .nonce 0 0 (.carry 0) = 0
    have c : ∀ x : Nunatak.Adder.Bit, x + 1 = 0 ↔ ¬ x = 0 := by decide
    simp only [Equiv.coe_fn_mk, flip, c] at a
    rw [a, ← two_mul] at b
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at b)
  have two : Env.closed.Pr (aside (fun _ => unif (Seed F M)) peek) = 1 / 2 := by
    rw [Env.pr_eq_mean]
    simp only [aside, peek, mean_lawWith_map, mean_lawWith_serve, lawWith_call,
      under_keeps_none _ _ (T := fun _ : Party × Sid => (none : Option (Seed F M))) rfl, mean_map, half, mean_const]
    simp
  rw [prfMany, one, two]; norm_num
end Nunatak.Engine.Labels
