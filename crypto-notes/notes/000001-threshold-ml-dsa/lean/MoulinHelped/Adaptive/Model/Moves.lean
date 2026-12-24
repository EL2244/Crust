import MoulinHelped.Adaptive.Static.Model.Steps
import MoulinMajority.Proof.AlgFit
/-! # Moves of streams

The patch at a fall adds tables to the streams of a session. Each table below but lateOf is a linear function of the move that it is to bring
about, so it reads no stream. The effects stated hold under premises that the patch meets: movePads needs h honest and in s, no named
stream among the honest parties of s, and values within 2^21 places; shiftL, shiftP and veilP need as many honest dealers as a dealing has
outputs, and no named stream among the honest parties of the session; veilP needs a move of degree below the number of parties that is 0 at corrupt points and
in the slots. The short lemmas show that these functions are linear. One definition lies in a shared file: coefW x s k a in
`MoulinMajority/Proof/AlgFit` is the coefficient of degree k of the Lagrange polynomial of the point x a among the points of s. -/
open Common Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup}

/-- The first 2^21 values, as a stream. -/
def toArc (x : Vals) : Fin (2 ^ 21) → Twin := fun g => x g
theorem toArc_add (x y : Vals) : toArc (x + y) = toArc x + toArc y := rfl
theorem toArc_smul (c : Twin) (x : Vals) : toArc (c • x) = c • toArc x := rfl

/-! ## Pads -/

/-- The move of the stream from a to b. Only streams of use u between h and another honest party of s move. -/
def moveArc (s : Finset (Party G)) (u : Use) (h : Party G) (v : Party G → Vals) (a b : Party G) : PairStreams := fun u' =>
  if u' = u then (if b = h ∧ a ∈ (s \ G.corrupt).erase h ∧ a < h then toArc (v a)
    else if a = h ∧ b ∈ (s \ G.corrupt).erase h ∧ h < b then -toArc (v b) else 0) else 0
/-- The pad of use u over s moves by v i at each honest party i of s other than h, and by the negative of their sum at h. -/
def movePads (s : Finset (Party G)) (u : Use) (h : Party G) : (Party G → Vals) →ₗ[Twin] Table G where
  toFun v := moveArc s u h v
  map_add' v v' := by
    funext a b u'; simp only [moveArc, Pi.add_apply]
    split_ifs <;> simp [toArc_add, add_comm]
  map_smul' c v := by
    funext a b u'; simp only [moveArc, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [toArc_smul]
/-- The streams of π that give pads after the commit point, and 0 for all other uses. -/
def lateOf (π : Table G) : Table G := fun i j u => if u = .online then π i j u else 0

/-! ## Weights -/

/-- The polynomial that is 1 at 0 and 0 at the corrupt members of committee ρ, at the point e. -/
def zAt (G : Setup) (ρ e : ℕ) : Twin := ∏ c ∈ G.members ρ ∩ G.corrupt, (1 - (e : Twin) * (G.point c : Twin)⁻¹)
section
variable {ι V : Type} [AddCommGroup V] [Module Twin V]
/-- The part of dealer j in dealing g. If K has w dealers and each adds its part, then the w outputs of the dealing move by δ (w g) to
δ (w g + w - 1). The weights invert the Vandermonde matrix of the extraction. -/
def lead (K : Finset ι) (x : ι → ℕ) (w : ℕ) (δ : ℕ → V) (j : ι) (g : ℕ) : V :=
  ∑ r ∈ range w, coefW x K r j • δ (w * g + r)
theorem lead_add (K : Finset ι) (x : ι → ℕ) (w : ℕ) (δ δ' : ℕ → V) (j : ι) (g : ℕ) :
    lead K x w (δ + δ') j g = lead K x w δ j g + lead K x w δ' j g := by
  simp only [lead, Pi.add_apply, smul_add, sum_add_distrib]
theorem lead_smul (K : Finset ι) (x : ι → ℕ) (w : ℕ) (a : Twin) (δ : ℕ → V) (j : ι) (g : ℕ) :
    lead K x w (a • δ) j g = a • lead K x w δ j g := by
  simp only [lead, Pi.smul_apply, smul_sum, smul_comm a]
end

/-! ## Deals of a key generation or plain batch -/
section
variable {t : Task G} {b : Bool}
/-- The move of dealer j's polynomials of deal b at party s: its part of δ times the polynomial that is 0 at the corrupt parties. -/
def mv (t : Task G) (b : Bool) (K : Finset (Party G)) (δ : Vals) (j s : Party G) : Vals :=
  fun g => lead K G.point t.width δ j g * vanishing (t.land b) s
/-- The move of the stream from dealer j to party s. A point that comes from the stream moves with it. For a point that is sent, the pad
takes the opposite move, so the message stays. -/
def shiftArc (t : Task G) (b : Bool) (K : Finset (Party G)) (δ : Vals) (j s : Party G) : PairStreams := fun u =>
  if j ∈ K ∧ s ≠ j then
    (if u = .point b then (if s ∈ t.seeded b j then toArc (mv t b K δ j s) else 0)
      else if u = .deal b then (if t.Unseeded b j s then -toArc (mv t b K δ j s) else 0) else 0)
  else 0
theorem mv_add (K : Finset (Party G)) (δ δ' : Vals) (j s : Party G) : mv t b K (δ + δ') j s = mv t b K δ j s + mv t b K δ' j s := by
  funext g; simp only [mv, lead_add, Pi.add_apply, add_mul]
theorem mv_smul (K : Finset (Party G)) (c : Twin) (δ : Vals) (j s : Party G) : mv t b K (c • δ) j s = c • mv t b K δ j s := by
  funext g; simp only [mv, lead_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
/-- The dealers of K move the values of deal b by δ. -/
def shiftL (t : Task G) (b : Bool) (K : Finset (Party G)) : Vals →ₗ[Twin] Table G where
  toFun δ := shiftArc t b K δ
  map_add' δ δ' := by
    funext j s u; simp only [shiftArc, Pi.add_apply, mv_add, toArc_add]
    split_ifs <;> simp [add_comm]
  map_smul' c δ := by
    funext j s u; simp only [shiftArc, Pi.smul_apply, mv_smul, toArc_smul, RingHom.id_apply]
    split_ifs <;> simp
end

/-! ## Deals and covers of a packed batch -/
namespace Packed
variable {t : Task G}
/-- The polynomial that is 1 in slot s, 0 in the other slots and 0 at the corrupt members of the committee, at the point e. -/
def Zs (t : Task G) (s e : ℕ) : Twin := weight slotAt (range t.slots) s e * zAt G t.committee e * (zAt G t.committee (slotAt s))⁻¹
/-- The move of the values of deal b at the point e. A kept value moves by δ at 0, and a plain value by δ in each slot. -/
def raw (t : Task G) (δ : Bool → Vals) (b : Bool) (e : ℕ) : Vals :=
  if b then zAt G t.committee e • δ true else fun n => ∑ s ∈ range t.slots, Zs t s e * δ false (t.slots * n + s)
/-- The part of dealer i in dealing g, where the dealers of H carry the move. -/
def leadL (t : Task G) (H : Finset (Party G)) (i : Party G) (g : ℕ) : Vals →ₗ[Twin] Twin where
  toFun v := lead H G.point (width t) v i g
  map_add' v v' := lead_add H G.point (width t) v v' i g
  map_smul' a v := lead_smul H G.point (width t) a v i g
/-- The move of dealer i's polynomials of deal b at the point e. -/
def dealMove (t : Task G) (H : Finset (Party G)) (δ : Bool → Vals) (b : Bool) (i : Party G) (e : ℕ) : Vals :=
  fun g => leadL t H i g (raw t δ b e)
/-- The move of dealer i's covers at the point e, where D e is the move of all covers at e. -/
def coverMove (t : Task G) (H : Finset (Party G)) (D : ℕ → Vals) (i : Party G) (e : ℕ) : Vals :=
  fun g => leadL t H i g (D e)
variable {H : Finset (Party G)}
theorem raw_add (δ δ' : Bool → Vals) (b : Bool) (e : ℕ) : raw t (δ + δ') b e = raw t δ b e + raw t δ' b e := by
  unfold raw; cases b
  · funext n; simp [mul_add, sum_add_distrib]
  · simp [smul_add]
theorem raw_smul (a : Twin) (δ : Bool → Vals) (b : Bool) (e : ℕ) : raw t (a • δ) b e = a • raw t δ b e := by
  unfold raw; cases b
  · funext n; simp [mul_sum, mul_left_comm]
  · simp [smul_comm a]
theorem dealMove_add (δ δ' : Bool → Vals) (b : Bool) (i : Party G) (e : ℕ) :
    dealMove t H (δ + δ') b i e = dealMove t H δ b i e + dealMove t H δ' b i e := by
  funext g; simp only [dealMove, raw_add, map_add]; rfl
theorem dealMove_smul (a : Twin) (δ : Bool → Vals) (b : Bool) (i : Party G) (e : ℕ) :
    dealMove t H (a • δ) b i e = a • dealMove t H δ b i e := by
  funext g; simp only [dealMove, raw_smul, map_smul]; rfl
theorem coverMove_add (D D' : ℕ → Vals) (i : Party G) (e : ℕ) :
    coverMove t H (D + D') i e = coverMove t H D i e + coverMove t H D' i e := by
  funext g; simp only [coverMove, Pi.add_apply, map_add]
theorem coverMove_smul (a : Twin) (D : ℕ → Vals) (i : Party G) (e : ℕ) :
    coverMove t H (a • D) i e = a • coverMove t H D i e := by
  funext g; simp only [coverMove, Pi.smul_apply, map_smul]
/-- The move of the streams from dealer i to party j that fix i's polynomials. -/
def shiftArcP (t : Task G) (H : Finset (Party G)) (δ : Bool → Vals) (i j : Party G) : PairStreams := fun u => match u with
  | .point b => if i ∈ H ∧ j ≠ i then toArc (dealMove t H δ b i (G.point j)) else 0
  | _ => 0
/-- The move of the stream from dealer i to party j that fixes i's covers. -/
def veilArcP (t : Task G) (H : Finset (Party G)) (D : ℕ → Vals) (i j : Party G) : PairStreams := fun u => match u with
  | .deal false => if i ∈ H ∧ j ≠ i then toArc (coverMove t H D i (G.point j)) else 0
  | _ => 0
/-- The dealers of H move the values of both deals by δ. -/
def shiftP (t : Task G) (H : Finset (Party G)) : (Bool → Vals) →ₗ[Twin] Table G where
  toFun δ := shiftArcP t H δ
  map_add' δ δ' := by
    funext i j u; cases u <;> simp only [shiftArcP, Pi.add_apply] <;> (try split_ifs) <;> simp [dealMove_add, toArc_add]
  map_smul' a δ := by
    funext i j u; cases u <;> simp only [shiftArcP, Pi.smul_apply, RingHom.id_apply] <;> (try split_ifs) <;>
      simp [dealMove_smul, toArc_smul]
/-- The dealers of H move the covers by D e at each point e. -/
def veilP (t : Task G) (H : Finset (Party G)) : (ℕ → Vals) →ₗ[Twin] Table G where
  toFun D := veilArcP t H D
  map_add' D D' := by
    funext i j u; rcases u with _ | (_ | _) | _ | _ | _ <;> simp only [veilArcP, Pi.add_apply] <;> (try split_ifs) <;>
      simp [coverMove_add, toArc_add]
  map_smul' a D := by
    funext i j u; rcases u with _ | (_ | _) | _ | _ | _ <;> simp only [veilArcP, Pi.smul_apply, RingHom.id_apply] <;>
      (try split_ifs) <;> simp [coverMove_smul, toArc_smul]
end Packed
end MoulinHelped.Adaptive
