import Graupel.Flat.Proof.Ending.Parts
import Common.Tools.GaussVec
import Common.Tools.Mean
/-! # Flat Graupel: what a call changes, and the reply to an attempt that is shut -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover Held raised)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Proof.Hops.Keygen (leaves_fmap)
variable {Q Z β γ ρ δ σ : Type} {R : Q → Type} {V : Z → Type} (C : Caps)

/-! ## Uniform masks hide z -/
def shifting {ι : Type} (N D : ℕ) (a : ι → ℕ) : (ι → ZMod N) ≃ (ι → ZMod N) :=
  Equiv.addLeft fun i => ((a i * D : ℕ) : ZMod N)
theorem shifting_val {ι : Type} {N M D : ℕ} [NeZero N] (hN : N = M * D) (a : ι → ℕ) (b : ι → ZMod N) (i) :
    ∃ m : ℕ, ((shifting N D a b i).val : ℝ) = (b i).val + D * (a i - M * m) := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (a i * D + (b i).val) N)
  have v : (shifting N D a b i).val = (a i * D + (b i).val) % N := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  refine ⟨(a i * D + (b i).val) / N, ?_⟩
  rw [v]
  generalize (a i * D + (b i).val) % N = r at e ⊢
  generalize (a i * D + (b i).val) / N = n at e ⊢
  generalize (b i).val = y at e ⊢
  subst hN
  push_cast at e; linear_combination e
theorem shifting_law {n N M D K : ℕ} [NeZero N] (hN : N = M * D) {D' K' w : ℝ} (hD : D' = D) (hK : K' = K) (p : D' ≠ 0)
    (hw : w ≠ 0) (u : Fin n → ℝ) (a a' : Fin n → ℕ) (ha : ∀ i, a' i = 0) (b : Fin n → ZMod N) :
    ((each n fun i => gauss w (K' * (b i).val / D' - u i)).map fun e i => ((K * a i : ℕ) : ZMod (K * M)) + (e i : ℤ)) =
      (each n fun i => gauss w (K' * (shifting N D a b i).val / D' - u i)).map
        fun e i => ((K * a' i : ℕ) : ZMod (K * M)) + (e i : ℤ) := by
  choose m hm using shifting_val hN a b
  let s (i) : ℤ := (K * a i : ℕ) - (K * M : ℕ) * m i
  have centre (i) : K' * (shifting N D a b i).val / D' - u i = K' * (b i).val / D' - u i + s i := by
    rw [hm, ← hD, hK]
    simp only [s, Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  simp only [centre]
  rw [← Gauss.each_gauss_map_add (s := fun _ => w) (fun _ => hw) _ s, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun e => funext fun i => ?_)
  simp only [comp, Pi.add_apply, s, ha, mul_zero, Nat.cast_zero, zero_add, Int.cast_add,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
  exact add_comm ..
theorem covered_shift (x : Close) (z : Vec 5 Fq) (b : Masks C.bits) :
    covered C x z b = covered C x 0 (shifting _ (2 ^ C.bits * P4) (fun i => (z i).val) b) := by
  have := shifting_law (K := 2 ^ 8) (D' := 2 ^ C.bits * P4) (K' := 2 ^ 8) (Nat.mul_assoc q (2 ^ C.bits) P4)
    (by rw [Nat.cast_mul, Nat.cast_pow 2, Nat.cast_ofNat]) (by rw [Nat.cast_pow, Nat.cast_ofNat]) (by positivity) x.pos.2.ne' x.u'
    (fun i => (z i).val) (fun i => ((0 : Vec 5 Fq) i).val) (fun _ => ZMod.val_zero) b
  unfold covered raised
  exact this
theorem covered_unif (x : Close) (z : Vec 5 Fq) :
    (unif (Masks C.bits)).bind (covered C x z) = (unif (Masks C.bits)).bind (covered C x 0) := by
  obtain ⟨e, he⟩ : ∃ e : Masks C.bits ≃ Masks C.bits, ∀ b, covered C x z b = covered C x 0 (e b) :=
    ⟨shifting _ (2 ^ C.bits * P4) fun i => (z i).val, covered_shift C x z⟩
  have u := unif_map_equiv e
  rw [show covered C x z = covered C x 0 ∘ e from funext he, ← PMF.bind_map, u]
theorem unlocked_shut (M) {x : Close} {d d' : Try} (s : σ) (r : ¬ Released x d) (r' : ¬ Released x d')
    (h : d.held.isSome = d'.held.isSome) :
    (unlocked C M (unif _) x d s : Prog Q R _) = unlocked C M (unif _) x d' s := by
  rw [unlocked, unlocked, if_neg r, if_neg r', closing, closing]
  generalize d.held = a at h; generalize d'.held = a' at h
  rcases a with _ | a <;> rcases a' with _ | a'
  · rfl
  · cases h
  · cases h
  · simp only [Option.elim, covered_unif C x a.2.2, covered_unif C x a'.2.2]

/-! ## What a call changes -/
/-- The attempt that a call names. -/
def about : Call Z γ → Option Name
  | .use (.fix y) => y.τ | .use (.opens τ ..) => τ | .use (.tell τ _) => τ | .use (.close y) => y.τ | _ => none
def Moves (τ : Name) (x : Call Z γ) (t t' : Tries β δ) : Prop := t.freed ⊆ t'.freed ∧
  (about x ≠ some τ → t'.stage τ = t.stage τ) ∧ (t'.stage τ = t.stage τ ∨ (∃ y b, x = .use (.fix y) ∧ y.τ = τ ∧ Ready C y t b) ∨
    (t.stage τ ≠ .new ∧ t'.stage τ ≠ .new ∧ ∀ d, t'.stage τ ≠ .fixed d))
variable (c : Code R V β γ ρ δ σ) (pk : PK) (τ : Name)
theorem moves_put {x : Call Z γ} {t t' : Tries β δ} {τ' a} (f : t.freed ⊆ t'.freed) (e : t'.stage = (t.put τ' a).stage)
    (n : about x = some τ') (h : (∃ y b, x = .use (.fix y) ∧ y.τ = τ' ∧ Ready C y t b) ∨
      (t.stage τ' ≠ .new ∧ a ≠ .new ∧ ∀ d, a ≠ .fixed d)) : Moves C τ x t t' := by
  by_cases u : τ = τ'
  · subst u
    exact ⟨f, fun m => (m n).elim, .inr (h.imp_right fun h => by rw [e, put_self]; exact h)⟩
  · have := e ▸ put_ne t u a
    exact ⟨f, fun _ => this, .inl this⟩
theorem serve_moves (x) (t : Tries β δ) (s) : Leaves (fun r => Moves C τ x t r.2.1) (c.serve C pk x (t, s)) := by
  have same : Moves C τ x t t := ⟨List.Subset.refl _, fun _ => rfl, .inl rfl⟩
  cases view C t x with
  | ora z => exact leaves_map _ fun _ => same
  | more x => rw [serve_more]; exact leaves_map _ fun r => by cases r <;> exact same
  | fix x b h =>
    rw [serve_fix _ _ _ _ h]
    exact leaves_map _ fun _ => moves_put C τ (List.Subset.refl _) rfl rfl (.inl ⟨x, b, rfl, rfl, h⟩)
  | opens τ' msg W d h =>
    rw [serve_opens _ _ _ _ h]
    exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ =>
      moves_put C τ (List.Subset.refl _) rfl rfl (.inr ⟨h ▸ nofun, nofun, nofun⟩)
  | tell τ' y μ d h f =>
    rw [serve_tell _ _ _ _ h f]
    exact leaves_map _ fun r => moves_put C τ (List.Subset.refl _) rfl rfl (.inr ⟨h ▸ nofun, by cases r <;> exact ⟨nofun, nofun⟩⟩)
  | close x μ d h =>
    rw [serve_close _ _ _ _ h]
    refine leaves_map _ fun _ => moves_put C τ ?_ rfl rfl (.inr ⟨h ▸ nofun, nofun, nofun⟩)
    simp only [closedAt]; split_ifs
    exacts [List.subset_cons_self .., List.Subset.refl _]
  | refused u h => rw [serve_refused _ _ _ _ h]; exact same
theorem put_comm (t : Tries β δ) {τ τ'} (n : τ' ≠ τ) (a b) : (t.put τ a).put τ' b = (t.put τ' b).put τ a :=
  congrArg (fun f => ({ t with stage := f } : Tries β δ)) (update_comm n.symm ..)
/-- A call that names another attempt does not read the stage of τ. -/
theorem serve_off (x) (n : about x ≠ some τ) (t : Tries β δ) (a s) : c.serve C pk x (t.put τ a, s) =
    (fun r => (r.1, r.2.1.put τ a, r.2.2)) <$> c.serve C pk x (t, s) := by
  have ne {τ'} (h : some τ' ≠ some τ) : τ' ≠ τ := fun e => h (congrArg some e)
  cases view C t x with
  | ora z => rw [serve_ora, serve_ora, Functor.map_map]
  | more x =>
    rw [serve_more, serve_more, Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => by cases r <;> rfl)
  | fix x b h =>
    rw [serve_fix _ _ _ _ h, serve_fix (t := t.put τ a) _ _ _ _ ⟨h.1, (put_ne t (ne n) a).trans h.2.1, h.2.2⟩, Functor.map_map]
    simp only [fixedAt, put_comm t (ne n)]; rfl
  | opens τ' msg W d h =>
    rw [serve_opens _ _ _ _ h, serve_opens _ _ _ _ ((put_ne t (ne n) a).trans h), _root_.map_bind]
    simp only [Functor.map_map, put_comm t (ne n)]
  | tell τ' y μ d h f =>
    rw [serve_tell _ _ _ _ h f, serve_tell _ _ _ _ ((put_ne t (ne n) a).trans h) f, Functor.map_map]
    simp only [put_comm t (ne n)]
  | close x μ d h =>
    rw [serve_close _ _ _ _ h, serve_close _ _ _ _ ((put_ne t (ne n) a).trans h), Functor.map_map]
    simp only [closedAt, put_comm t (ne n)]; rfl
  | refused u h =>
    rw [serve_refused _ _ _ _ h, serve_refused (t := t.put τ a) _ _ _ _ ?_]; · rfl
    rcases u with x | _ | _ | x <;> simp only [Refused, Ready, put_ne t (ne n)] at h ⊢ <;> exact h
end Graupel.Flat.Signer.End
