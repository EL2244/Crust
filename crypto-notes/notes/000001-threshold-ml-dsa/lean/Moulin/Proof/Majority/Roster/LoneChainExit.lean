import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Engine.TossLaw
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Roster.LoneKey
open _root_.Common Moulin.Engine MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical
open Finset hiding val
open Function (update)
open scoped ENNReal
open _root_.Common (avg)
open Shared.Gauss.Tool.Hyb (avg_map avg_bind' avg_mono avg_comm avg_const avg_add avg_le_one)
variable {G : Setup} {α β : Type} {D : Finset (Fin 256)}

theorem avg_equiv [Fintype β] [Nonempty β] (e : β × β ≃ β × β) (g : β → ℝ≥0∞) :
    avg (unif β) (fun a => avg (unif β) fun b => g (e (a, b)).1) = avg (unif β) g := by
  have two (ψ : β × β → ℝ≥0∞) : avg (unif β) (fun a => avg (unif β) fun b => ψ (a, b)) =
      ∑ z, (Fintype.card β : ℝ≥0∞)⁻¹ * ((Fintype.card β : ℝ≥0∞)⁻¹ * ψ z) := by
    simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [two fun z => g (e z).1, e.sum_comp fun z => _ * (_ * g z.1), ← two fun z => g z.1]
  simp only [avg_const]
theorem avg_mix (P : Fin 256 → Prop) {_ : DecidablePred P} (g : Block → ℝ≥0∞) : avg (unif Block) (fun a => avg (unif Block) fun b =>
    g fun x => if P x then a x else b x) = avg (unif Block) g :=
  avg_equiv (Function.Involutive.toPerm (fun z : Block × Block =>
    (fun x => if P x then z.1 x else z.2 x, fun x => if P x then z.2 x else z.1 x)) fun z =>
      Prod.ext (funext fun x => by dsimp only; split_ifs <;> rfl) (funext fun x => by dsimp only; split_ifs <;> rfl)) g
theorem family_flat {ι γ Q : Type} {R : Q → Type} [Fintype ι] [Fintype γ] [Nonempty γ] [Fintype (ι → γ)] (a : (x : Q) → PMF (R x))
    (p : ι → Coin.Prog Q R β) (f : β → γ) (h : ∀ i, (lawOf a (p i)).map f = PMF.uniformOfFintype γ) :
    ((lawOf a (family p)).map fun v i => f (v i)) = PMF.uniformOfFintype (ι → γ) := flat_of_const _ fun b => by
  rw [← lawOf_family_map a (fun _ => f), lawOf_family]
  simp only [lawOf_map, h, PMF.uniformOfFintype_apply]
  rfl
attribute [local irreducible] comKey family rows cellsOf
theorem keys_law [Fintype (Party G → Cells)] :
    ((distM 0 (comKeys (G := G) 0)).map fun k x => cellsOf (k.1 x)) = PMF.uniformOfFintype (Party G → Cells) := by
  have e : (fun j : Party G => comKey (j ∈ G.C ∧ j.val < 0)) = fun _ => comKey False :=
    funext fun j => congrArg _ (eq_false fun h => Nat.not_lt_zero _ h.2)
  have h := cells_law
  rw [lawM_eq] at h
  rw [lawM_eq, comKeys, lawOf_map, PMF.map_comp, e,
    ← family_flat (ι := Party G) (γ := Cells) _ (fun _ => comKey False) (fun k : ComKey × (Fin 6 → O) => cellsOf k.1) fun _ => h]
  rfl
theorem row_law : (distM 0 (comKeys (G := numbers univ) 0)).map (fun k x => cellsOf (k.1 x)) = unif Block :=
  @keys_law (numbers univ) (inferInstanceAs (Fintype Block))
theorem avg_row (g : Block → ℝ≥0∞) :
    avg (distM 0 (comKeys (G := numbers univ) 0)) (fun k => g fun x => cellsOf (k.1 x)) = avg (unif Block) g := by
  rw [← row_law, avg_map]
theorem flat_secret {k} (h : k ∈ (distM 0 (comKeys (G := G) 0)).support) : k.2 = 0 := funext fun j => by
  have := mem_keys h j
  rw [eq_false fun h : j ∈ G.C ∧ j.val < 0 => Nat.not_lt_zero _ h.2, lawM_comKey, keyP] at this
  simp only [if_false, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
  obtain ⟨_, -, _, -, e⟩ := this
  exact congrArg Prod.snd e

def again (k : Store D G) (i : Fin G.R) (c : Rows) : Store D G := { k with blocks := update k.blocks i c }
abbrev flatRows : PMF Rows := distM 0 (rows (comKeys 0))
variable {c : Rows}
theorem avg_rows (g : Block → Block → ℝ≥0∞) : avg flatRows (fun c => g (fun x => cellsOf (c.1.1 x)) fun x => cellsOf (c.2.1 x)) =
    avg (unif Block) fun a => avg (unif Block) (g a) := by
  have h := avg_row
  rw [← Toss.mean_avg flatRows, mean_rows]
  generalize distM 0 (comKeys (G := numbers univ) 0) = μ at h ⊢
  generalize unif Block = ν at h ⊢
  rw [← h]
  exact congrArg _ (funext fun a => h (g fun x => cellsOf (a.1 x)))
end MoulinUnaided.Whole.KeyStore.Chain
