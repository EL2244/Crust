import Gyre.Party.Bridge.Proof.Mirror
import Gyre.Party.Bridge.Proof.Tables
import Common.LowBits.Proof.Prog
import Common.Tools.Mean
import Gyre.Party.Proof.AlgebraLists
/-! # The seeds of the service, from the seeds of the game with drawn secrets -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds)

/-! ## Bits and bytes -/
theorem bit_cast (v : ℕ) : ((v : ZMod 2)).val = v % 2 := ZMod.val_natCast 2 v
theorem bitsOf_injective : Function.Injective bitsOf := fun b b' e => by
  have := congrArg bytesOf e
  rw [bytesOf_bitsOf, bytesOf_bitsOf] at this
  exact List.ofFn_injective this
theorem bitsOf_bijective : Function.Bijective bitsOf :=
  (Fintype.bijective_iff_injective_and_card bitsOf).2 ⟨bitsOf_injective, by simp [Fintype.card_fun, Fintype.card_fin, ZMod.card]⟩
def bitsEquiv : Seed32 ≃ Key := Equiv.ofBijective bitsOf bitsOf_bijective

/-! ## Uniform seeds -/
section Unif
variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
theorem mean_equiv' (e : α ≃ β) (G : β → ℝ≥0∞) : mean (unif α) (fun a => G (e a)) = mean (unif β) G := by
  rw [← mean_map, unif_map_equiv]
theorem mean_fst (G : α → ℝ≥0∞) : mean (unif (α × β)) (fun x => G x.1) = mean (unif α) G := by
  rw [unif_prod, mean_bind]
  exact congrArg _ (funext fun a => by rw [mean_map]; exact mean_const (unif β) (G a))
end Unif
/-- The first 32 bytes of a seed. -/
def half (s : Seed) : Seed32 := fun j => s ⟨j.val, by omega⟩
theorem take_ofFn (s : Seed) : (List.ofFn s).take 32 = List.ofFn (half s) :=
  List.ext_getElem (by simp) fun k h1 h2 => by simp [half]
def splitSeed : Seed ≃ Seed32 × Seed32 where
  toFun s := (half s, fun j => s ⟨j.val + 32, by omega⟩)
  invFun x := fun j => if h : j.val < 32 then x.1 ⟨j.val, h⟩ else x.2 ⟨j.val - 32, by omega⟩
  left_inv s := by funext j; by_cases h : j.val < 32 <;> simp [h, half]; congr 1; ext; simp; omega
  right_inv x := by ext j <;> simp [half]
theorem mean_half {n : ℕ} (G : (Fin n → Seed32) → ℝ≥0∞) :
    mean (unif (Fin n → Seed)) (fun ids => G fun i => half (ids i)) = mean (unif (Fin n → Seed32)) G := by
  rw [← mean_equiv' ((Equiv.arrowCongr (Equiv.refl _) splitSeed).trans (Equiv.arrowProdEquivProdArrow _ _ _)).symm]
  refine Eq.trans ?_ (mean_fst (α := Fin n → Seed32) (β := Fin n → Seed32) G)
  refine congrArg _ (funext fun x => congrArg G (funext fun i => ?_))
  funext j; simp [splitSeed, half, Equiv.arrowProdEquivProdArrow]
theorem fixed_sample'' {Q : Type} {R : Q → Type} (g : (x : Q) → R x) {α : Type} (l : PMF α) : fixed g (sample l : Prog Q R α) = l :=
  PMF.bind_pure l
theorem fixed_each_sample {Q : Type} {R : Q → Type} (g : (x : Q) → R x) {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    fixed g (each n fun _ => (sample (unif α) : Prog Q R α)) = unif (Fin n → α) := by
  rw [Common.LowBits.fixed_each, unif_pi]; simp only [fixed_sample'']

/-! ## The seeds of the service -/
section Seeds
variable (κ : Fixed)
theorem mean_keygens (n : ℕ) (G : (Fin n → (prims κ).sig.PK × (prims κ).sig.SK) → ℝ≥0∞) :
    mean (fixed (fun _ => ()) (each n fun _ => (prims κ).sig.keygen : Prog Empty Gyre.Keyed.Nil _)) G =
      mean (unif (Fin n → Seed32)) fun v => G fun i => κ.keygen (List.ofFn (v i)) := by
  show mean (fixed (fun _ => ()) (each n fun _ => ((fun s : Seed32 => κ.keygen (List.ofFn s)) <$> sample (unif Seed32) :
    Prog Empty Gyre.Keyed.Nil (Bytes × Bytes)))) G = _
  rw [each_map (fun _ => sample (unif Seed32)) fun _ s => κ.keygen (List.ofFn s), Common.LowBits.fixed_map, fixed_each_sample]
  exact mean_map _ _ _
theorem mean_kemgens (n : ℕ) (G : (Fin n → (prims κ).kem.EK × (prims κ).kem.DK) → ℝ≥0∞) :
    mean (fixed (fun _ => ()) (each n fun _ => (prims κ).kem.keygen : Prog Empty Gyre.Keyed.Nil _)) G =
      mean (unif (Fin n → Seed)) fun v => G fun i => (κ.kemKey (List.ofFn (v i)), List.ofFn (v i)) := by
  show mean (fixed (fun _ => ()) (each n fun _ => ((fun s : Seed => (κ.kemKey (List.ofFn s), List.ofFn s)) <$> sample (unif Seed) :
    Prog Empty Gyre.Keyed.Nil (Bytes × Bytes)))) G = _
  rw [each_map (fun _ => sample (unif Seed)) fun _ s => (κ.kemKey (List.ofFn s), List.ofFn s), Common.LowBits.fixed_map, fixed_each_sample]
  exact mean_map _ _ _
theorem mean_linkgens (n : ℕ) (ek : Fin n → (prims κ).kem.EK) (G : (Fin n → Fin n → (prims κ).kem.CT × Key) → ℝ≥0∞) :
    mean (fixed (fun _ => ()) (each n fun _ => each n fun l => (prims κ).kem.encaps (ek l) : Prog Empty Gyre.Keyed.Nil _)) G =
      mean (unif (Fin n → Fin n → Key)) fun c => G fun i l => (prims κ).wrap (ek l) (c i l) := by
  let w : Fin n → Key → Bytes × Key := fun l k => (prims κ).wrap (ek l) k
  show mean (fixed (fun _ => ()) (each n fun _ => each n fun l => (w l <$> sample (unif Key) : Prog Empty Gyre.Keyed.Nil (Bytes × Key)))) G = _
  have inner : (fun _ : Fin n => (each n fun l => (w l <$> sample (unif Key) : Prog Empty Gyre.Keyed.Nil (Bytes × Key)))) =
      fun _ => (fun v (l : Fin n) => w l (v l)) <$> each n fun _ => (sample (unif Key) : Prog Empty Gyre.Keyed.Nil Key) :=
    funext fun _ => each_map (fun _ => sample (unif Key)) w
  rw [inner, each_map (fun _ => each n fun _ => (sample (unif Key) : Prog Empty Gyre.Keyed.Nil Key)) fun _ v l => w l (v l),
    Common.LowBits.fixed_map, Common.LowBits.fixed_each]
  simp only [fixed_each_sample, ← unif_pi]
  exact mean_map _ _ _
theorem seeded : Seeded := by
  intro p κ F
  rw [Env.closed, Env.law_fixed]
  simp only [Gyre.Keyed.seeds, Common.LowBits.fixed_bind, Common.LowBits.fixed_pure, Common.LowBits.fixed_sample]
  rw [mean_bind, mean_keygens, ← mean_half]
  refine congrArg _ (funext fun ids => ?_)
  rw [mean_bind, mean_kemgens]
  refine congrArg _ (funext fun kem => ?_)
  rw [mean_bind, mean_linkgens, ← mean_equiv' (Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) bitsEquiv))]
  refine congrArg _ (funext fun coins => ?_)
  rw [mean_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [mean_pure]
  simp only [seedsOf, take_ofFn]
  rfl
end Seeds
end Gyre.Party.Bridge
