import Seed.Statement.PhaseKeys
import Seed.Proof.LockBatchForms
/-! # Varve keys' maps meet the phase's premises -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Phase
open Classical Seed.Keys Seed.Setup
variable {A : Kinds} {K G Col I Root U C : Type} {k f : ℕ} (L : SquareSlots U Col f) (m : Timelock.Kem C)
  (y : Fin (f + 1) × Col → Zp) (ω : U × Fin 44 → Zp)

theorem unsign_lin (y : Fin 8224 → Zp) (c : Zp) (a b : Fin 2 → Keys.Vec) :
    unsign y (c • a + b) = c • unsign y a + unsign y b := by
  unfold unsign
  split_ifs
  · funext u
    simp only [Pi.add_apply, Pi.smul_apply, Function.extend_def, smul_eq_mul]
    split_ifs
    · ring
    · simp
  · simp
theorem app_zero (M : Mat) : app M 0 = 0 := by simpa using Bt.app_smul M 0 0
theorem keyEntries_congr {t t' : KeyPoints U} {u : U} (h1 : (valsOf t.1 u).1 = (valsOf t'.1 u).1)
    (h2 : ∀ g, t.2 (u, g) = t'.2 (u, g)) : keyEntries L m y ω t u = keyEntries L m y ω t' u := by
  simp only [keyEntries, forms, h1, h2]
theorem aims : Aims L m := fun y ω t u z => funext fun u' => by
  by_cases h : u' = u
  · subst h
    rw [Function.update_self, keyEntries]
    split_ifs with c
    · obtain ⟨a, ha⟩ := c.2
      have e : (valsOf (aimAt L y t u' z).1 u').1 = unsign (fun x => y (L (u', x))) ![0, z.1] :=
        funext fun x => by simp only [valsOf, aimAt, if_true, Sum.elim_inl]
      have s : signs (fun x => y (L (u', x))) (unsign (fun x => y (L (u', x))) ![0, z.1]) = ![0, z.1] := by
        rw [ha]; exact Bt.signs_unsign (ha ▸ c.1) _
      have e' : ∀ g, (aimAt L y t u' z).2 (u', g) = pack 0 g - z.2 g := fun g => if_pos rfl
      simp only [forms, e, e', s, Matrix.cons_val_zero, Matrix.cons_val_one, app_zero, zero_add, sub_sub_cancel]
    · rfl
  · rw [Function.update_of_ne h]
    exact keyEntries_congr L m y ω (funext fun x => if_neg h) fun g => if_neg h

variable {L m} [Fintype U] [Fintype Col]
variable {w : KeyGame A K G Col I Root U k f} (h : Keyish L m w.toCore)
include h
theorem Keyish.squares (a u) : (fun x => w.squaresOf a (L (u, x))) = (valsOf a u).1 * (valsOf a u).1 := funext
    fun x => by
  rw [Game.squaresOf, h.square, L.injective.extend_apply]
  exact sq _
theorem Keyish.gives : Gives L m w := fun a τ u => by
  have k : Keyed L (w.squaresOf a) u ↔ HasKey ((valsOf a u).1 * (valsOf a u).1) := by
    rw [Keyed, h.squares]; exact and_iff_left ⟨_, rfl⟩
  by_cases hk : HasKey ((valsOf a u).1 * (valsOf a u).1)
  · refine ⟨iff_of_true (k.2 hk) (by rw [secret_pos hk]; rfl), fun x hx => ?_⟩
    have e : signs ((valsOf a u).1 * (valsOf a u).1) (valsOf a u).1 = x := by
      rw [secret_pos hk] at hx
      rw [Bt.signs_pos hk]
      exact Option.some.inj hx
    simp only [keyEntries, if_pos (k.2 hk), h.squares, forms, e, h.digit]
    rfl
  · refine ⟨iff_of_false (mt k.1 hk) (by rw [secret_neg hk]; exact nofun), fun x hx => ?_⟩
    rw [secret_neg hk] at hx
    cases hx

variable [Fintype K] [Fintype G] [Nonempty G] [Fintype I]
omit h
def signed (a : KeyV U → Zp) (ε : KeyV U → Bool) (u : U) (x : Fin 8224) : Zp :=
  if ε (u, .inl x) then - a (u, .inl x) else a (u, .inl x)
theorem signed_sq (a ε) (u : U) : signed a ε u * signed a ε u = (valsOf a u).1 * (valsOf a u).1 := funext fun x => by
  simp only [signed, valsOf, Pi.mul_apply]
  split_ifs <;> ring
/-- The flips that give the values n, where a is not 0. -/
def flipTo (a : KeyV U → Zp) (ε : KeyV U → Bool) (n : U → Fin 8224 → Zp) (v : KeyV U) : Bool :=
  v.2.elim (fun x => if a v = 0 then ε v else Decidable.decide (n v.1 x ≠ a v)) fun _ => ε v
theorem signed_flipTo {a : KeyV U → Zp} {ε n u} (hn : n u * n u = (valsOf a u).1 * (valsOf a u).1) :
    signed a (flipTo a ε n) u = n u := funext fun x => by
  have e : n u x = a (u, .inl x) ∨ n u x = - a (u, .inl x) := mul_self_eq_mul_self_iff.1 (congrFun hn x)
  simp only [signed, flipTo, Sum.elim_inl]
  by_cases h0 : a (u, .inl x) = 0
  · simp only [h0, neg_zero, or_self, ite_self] at e ⊢
    exact e.symm
  · by_cases c : n u x = a (u, .inl x)
    · simp [h0, c]
    · simp [h0, c, ← e.resolve_left c]
theorem flipTo_back (a : KeyV U → Zp) (ε n) : flipTo a (flipTo a ε n) (signed a ε) = ε := funext fun ⟨u, o⟩ => by
  cases o with
  | inr l => rfl
  | inl x =>
    by_cases h0 : a (u, .inl x) = 0
    · simp [flipTo, h0]
    · cases c : ε (u, .inl x) <;> simp [flipTo, signed, c, h0, ne_neg h0]
attribute [local irreducible] resign
/-- The signs trade places with the bits. -/
def swapSigns (a : KeyV U → Zp) (z : w.Draws × (U → Fin 8192 → Bool)) : w.Draws × (U → Fin 8192 → Bool) :=
  ({ z.1 with flip := flipTo a z.1.flip fun u => (resign (signed a z.1.flip u, z.2 u)).1 },
    fun u => (resign (signed a z.1.flip u, z.2 u)).2)
theorem signed_swap (a : KeyV U → Zp) (z : w.Draws × (U → Fin 8192 → Bool)) (u : U) :
    signed a (swapSigns a z).1.flip u = (resign (signed a z.1.flip u, z.2 u)).1 :=
  signed_flipTo (n := fun u => (resign (signed a z.1.flip u, z.2 u)).1)
      ((resign_sq (signed a z.1.flip u, z.2 u)).trans (signed_sq a _ u))
theorem swap_swap (a : KeyV U → Zp) (z : w.Draws × (U → Fin 8192 → Bool)) : swapSigns a (swapSigns a z) = z := by
  have e : ∀ u, resign (signed a (swapSigns a z).1.flip u, (swapSigns a z).2 u) = (signed a z.1.flip u, z.2 u) :=
    fun u => by rw [signed_swap]; exact resign_resign (signed a z.1.flip u, z.2 u)
  refine Prod.ext ?_ (funext fun u => congrArg Prod.snd (e u))
  have : (swapSigns a (swapSigns a z)).1.flip = z.1.flip := by
    rw [swapSigns, funext fun u => congrArg Prod.fst (e u)]
    exact flipTo_back a z.1.flip fun u => (resign (signed a z.1.flip u, z.2 u)).1
  exact (congrArg (fun g => ({ z.1 with flip := g } : w.Draws)) this : _)
include h
theorem Keyish.fresh : FreshKeys w := fun a D => by
  have e : ∀ (z : w.Draws) u, (valsOf (Game.target (w := w) z a) u).1 = signed a z.flip u := fun z u => funext fun x =>
    if_pos ⟨L (u, x), by rw [h.square, L.injective.extend_apply]⟩
  simp only [e]
  rw [← share_fst (Ω' := U → Fin 8192 → Bool), ← share_invol (swapSigns a) (swap_swap a),
    ← share_fst (Ω := U → Fin 8192 → Bool) (Ω' := w.Draws), ← share_equiv (Equiv.prodComm w.Draws _)]
  refine congrArg share (funext fun z => congrArg D (funext fun u => ?_))
  rw [signed_swap, secret_resign]
  by_cases c : HasKey ((valsOf a u).1 * (valsOf a u).1)
  · rw [secret_pos c, secret_pos (a := signed a z.1.flip u) (by rw [signed_sq]; exact c)]; rfl
  · rw [secret_neg c, secret_neg (a := signed a z.1.flip u) (by rw [signed_sq]; exact c)]; rfl
omit h
variable (L m A K G I Root k) in
theorem keysClaim : KeysClaim A K G I Root k L m := ⟨aims L m, fun _ h => ⟨h.gives, h.fresh⟩⟩
end Seed.Phase
