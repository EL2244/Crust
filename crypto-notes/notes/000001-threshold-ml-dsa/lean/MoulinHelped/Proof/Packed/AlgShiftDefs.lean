import MoulinHelped.Proof.AlgPad
import MoulinHelped.Proof.Packed.AlgZs
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G}

def leadL (t : Task G) (H : Finset (Party G)) (i : Party G) (g : ℕ) : Vals →ₗ[Twin] Twin where
  toFun v := lead H G.point (width t) v i g
  map_add' v v' := lead_add H G.point (width t) v v' i g
  map_smul' a v := lead_smul H G.point (width t) a v i g
def dealMove (t : Task G) (H : Finset (Party G)) (δ : Bool → Vals) (b : Bool) (i : Party G) (e : ℕ) : Vals :=
  fun g => leadL t H i g (raw t δ b e)
def coverMove (t : Task G) (H : Finset (Party G)) (D : ℕ → Vals) (i : Party G) (e : ℕ) : Vals :=
  fun g => leadL t H i g (D e)
variable {H : Finset (Party G)}
theorem dealMove_add (δ δ' : Bool → Vals) (b : Bool) (i : Party G) (e : ℕ) :
    dealMove t H (δ + δ') b i e = dealMove t H δ b i e + dealMove t H δ' b i e := by
  funext g; simp only [dealMove, Pi.add_apply, ← rawL_apply, map_add]
theorem dealMove_smul (a : Twin) (δ : Bool → Vals) (b : Bool) (i : Party G) (e : ℕ) :
    dealMove t H (a • δ) b i e = a • dealMove t H δ b i e := by
  funext g; simp only [dealMove, Pi.smul_apply, ← rawL_apply, map_smul]
theorem coverMove_add (D D' : ℕ → Vals) (i : Party G) (e : ℕ) :
    coverMove t H (D + D') i e = coverMove t H D i e + coverMove t H D' i e := by
  funext g; simp only [coverMove, Pi.add_apply, map_add]
theorem coverMove_smul (a : Twin) (D : ℕ → Vals) (i : Party G) (e : ℕ) :
    coverMove t H (a • D) i e = a • coverMove t H D i e := by
  funext g; simp only [coverMove, Pi.smul_apply, map_smul]

def shiftArcP (t : Task G) (H : Finset (Party G)) (δ : Bool → Vals) (i j : Party G) : PairStreams := fun u => match u with
  | .point b => if i ∈ H ∧ j ≠ i then toArc (dealMove t H δ b i (G.point j)) else 0
  | _ => 0
def veilArcP (t : Task G) (H : Finset (Party G)) (D : ℕ → Vals) (i j : Party G) : PairStreams := fun u => match u with
  | .deal false => if i ∈ H ∧ j ≠ i then toArc (coverMove t H D i (G.point j)) else 0
  | _ => 0
def shiftP (t : Task G) (H : Finset (Party G)) : (Bool → Vals) →ₗ[Twin] Table G where
  toFun δ := shiftArcP t H δ
  map_add' δ δ' := by
    funext i j u; cases u <;> simp only [shiftArcP, Pi.add_apply] <;> (try split_ifs) <;> simp [dealMove_add, toArc_add]
  map_smul' a δ := by
    funext i j u; cases u <;> simp only [shiftArcP, Pi.smul_apply, RingHom.id_apply] <;> (try split_ifs) <;>
      simp [dealMove_smul, toArc_smul]
def veilP (t : Task G) (H : Finset (Party G)) : (ℕ → Vals) →ₗ[Twin] Table G where
  toFun D := veilArcP t H D
  map_add' D D' := by
    funext i j u; rcases u with _ | (_ | _) | _ | _ | _ <;> simp only [veilArcP, Pi.add_apply] <;> (try split_ifs) <;>
      simp [coverMove_add, toArc_add]
  map_smul' a D := by
    funext i j u; rcases u with _ | (_ | _) | _ | _ | _ <;> simp only [veilArcP, Pi.smul_apply, RingHom.id_apply] <;>
      (try split_ifs) <;> simp [coverMove_smul, toArc_smul]
end MoulinHelped.Packed
