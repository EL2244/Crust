import SelfTarget.End
import SelfTarget.PermStmt
import SelfTarget.PermDef
import SelfTarget.Rare
/-! The second form, from the switch between a uniform function and a uniform injection. -/
namespace Threshold.Target
open Skel Skel.Q Skel.Dist Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT succSTM)
open MM (univ card)
open Fields (Fq)
attribute [local irreducible] MM.FinT.elems MM.card unifT matLaw flatT inj pay Fills Good chal replant
variable {J : Type} [MM.FinT J] [Nonempty J] {D : Dist (Maps J)} {F : Rat}

theorem full_tree (ζ M t x y) : Tree 1 1 (full ζ M t x y) :=
  .read (cut y) (fun s _ => ind (decide (Fills s ∧ Good ζ M t (chal s) x))) fun _ => .leaf 0 (ind_nonneg _) (ind_le_one _)
theorem inv_le {m n x : Rat} (p : 0 < m) (s : m ≤ n) (h : 0 ≤ x) : x / n ≤ x / m := by
  have n0 : 0 < n := by grind
  have i := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.2 n0) (Rat.inv_pos.2 p)))
  have e1 : n⁻¹ * m⁻¹ * m = n⁻¹ := by rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
  have e2 : n⁻¹ * m⁻¹ * n = m⁻¹ := by rw [Rat.mul_comm n⁻¹, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
  rw [e1, e2] at i
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_left i h
theorem div_slot (hD : Mixes D F) {x : Rat} (h : 0 ≤ x) : x / card (Slot J) ≤ x / 2 ^ 384 :=
  inv_le (by decide +kernel) (card_key ▸ Rat.natCast_le_natCast.2 hD.room) h
theorem chain {x y z w b e : Rat} (h1 : x ≤ y + b) (h2 : y ≤ z + e) (h3 : z ≤ w) : x ≤ w + (e + b) := by grind
theorem mixes_le (h : Mixes D F) (φ : Sb → Rat) (V : Plan J → Rat) (h1 : Test φ) {b : Rat} (hb : 0 ≤ b)
    (hsw : ∀ s : Sb, (unifT (Key → Slot J)).E (fun ι => φ fun k => replant (s k) (ι k).1) ≤
      (inj Classical.ofNonempty (univ Key) (univ (Slot J))).E (fun ι => φ fun k => replant (s k) (ι k).1) + b)
    (hsim : ∀ P : Plan J, Inverse P.ι P.inv → φ P.table ≤ F * V P) :
    (unifT Sb).E φ ≤ F * (planLaw D).E V + (1 / 2 ^ 400 + b) := by
  rw [table_law J φ]
  refine chain (E_add_le _ hb fun s _ => hsw s) (le_of_eq' (E_comm ..) |> fun a => Rat.le_trans a (h.near
    (fun ι => (unifT Sb).E fun s => φ fun k => replant (s k) (ι k).1) fun _ => ⟨E_test_nonneg _ fun _ => h1 _, E_test_le_one _ fun _ => h1 _⟩)) ?_
  rw [planLaw, E_bind, E_map, ← E_mul_left]
  refine E_mono_supp fun ι hι => ?_
  rw [E_map, ← E_mul_left]
  exact E_mono _ fun s => table_eq ι s ▸ hsim ⟨ι.1, ι.2, s⟩ (h.one ι hι)
theorem mixes_inj (h1 : card Key ≤ card (Slot J)) (h2 : (card (Slot J) : Rat) ≤ F * card Key) :
    Mixes ((inj Classical.ofNonempty (univ Key) (univ (Slot J))).map fun ι => (ι, seek ι)) F :=
  ⟨fun _ h => by obtain ⟨ι, s, rfl⟩ := supp_map h; exact seek_inverse (inj_injective _ s),
    (Close.of_eqv fun g => by rw [E_map, E_map]).mono (by decide +kernel), h1, h2⟩
theorem arC (q u e r : Rat) : (q + 1) * (1 * e) + (1 * e + 1 * ((u + 1) * (u + 1 - 1) / 2 * r)) = (q + 2) * e + (u + 1) * u * (r / 2) := by
  grind
variable {ζ : Nat} (hζ : 1 ≤ ζ) (hD : Mixes D F)
include hζ hD
theorem perm_le (B : Sb → Mat → List Fq → Prog Bytes Y Sol) (q u : Nat) (h : ∀ sb M t, (B sb M t).Budget (fun _ => 1) q)
    (hu : ∀ M t, Uses u fun sb => (.ofProg (B sb M t) : QP still Bytes Y Sol)) :
    variant ζ B ≤ F * succ ζ (reduce D B) + lossU q u := by
  have q0 : (0 : Rat) ≤ (q : Rat) + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have n0 : (0 : Rat) ≤ ((u + 1 : Nat) : Rat) * (((u + 1 : Nat) : Rat) - 1) / 2 := by
    have : (0 : Rat) ≤ u := Rat.natCast_nonneg
    have := Rat.mul_nonneg this this
    rw [Rat.natCast_add]
    simp only [Rat.natCast_ofNat]
    grind
  have b0 := Rat.mul_nonneg (show (0 : Rat) ≤ 1 by decide) (div_nonneg' n0 (show (0 : Rat) ≤ 2 ^ 384 by decide +kernel))
  have a := assemble (ζ := ζ) D B (onPlan ζ B) (Rat.mul_nonneg q0 (by decide +kernel)) (Rat.add_nonneg (by decide +kernel) b0)
    (fun M t => out_le q0 fun sb => pay_rareC (h sb M t) _ Rat.le_refl)
    fun A => mixes_le hD _ _ (fun _ => pay_test _ fun _ _ => ⟨ind_nonneg _, ind_le_one _⟩) b0
      (fun s => Rat.le_trans (switchC _ hD.room ((pay_tree (hu _ _) (full_tree ζ _ _)).comp fun k (v : Slot J) => replant (s k) v.1))
        (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (div_slot hD n0) (by decide))))
      fun P hι => simC hζ A hι hD.size _
  rw [succ_reduce]
  refine Rat.le_trans a (Rat.add_le_add_left.2 (le_of_eq' ?_))
  rw [lossU, Rat.natCast_add, Rat.div_def _ (2 ^ 400), Rat.div_def _ (2 ^ 400), Rat.div_def _ (2 ^ 384), Rat.div_def _ (2 ^ 385),
    show ((2 : Rat) ^ 385)⁻¹ = ((2 : Rat) ^ 384)⁻¹ / 2 by decide +kernel]
  exact arC ..
omit hζ
/-- **With a map near a uniform injection.** -/
theorem tightU : TightU F (reduce D) := fun B q u b c => ⟨succSTM_eq B ▸ perm_le (by decide) hD B q u b c, reduce_budget b⟩
end Threshold.Target
