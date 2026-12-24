import Refine.GlazeJoined.Statement.Model
import Refine.GlazeJoined.Statement.Steer
import Fips204.Statement.Model
/-! # Steering and the values of the verifier against the model of Glaze/Joined

At ML-DSA-65 the steering of the text is the rule SteerJ of the model. At 192 bits the verifier computes the values of the model's verifier, from the
combined laws to the values in a leaf. The hashes, the draws of points and positions and the tree are not joined. -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Classical Finset
open Common (Bytes Fq Pad)
open Common.KeyOnly (Public)
open Fips204 (R Rq real)
open _root_.JointTest (Chal)
open _root_.Glaze.Game.Joined (Rules Setting Spoken KeyClaim Kind Form Mix Quotients Values Lines Degree spot pointAt offset)
open Glaze (F)
open Glaze.Steering (keyOf image challenge)

/-- The polynomials of a flat vector, and the rows of a matrix in one list. -/
def polys {n : ℕ} (v : Common.Vec n ℤ) : List R := List.ofFn fun r => .ofFn fun t => v (finProdFinEquiv (r, t))
def flat {α : Type} {m n : ℕ} (x : Fin m → Fin n → α) : List α := (List.ofFn fun i => List.ofFn (x i)).flatten

/-- **Steering.** On the same matrix, t0, file and cells, the offset, W + A U, the moves, the costs and the 1,024 challenges are the model's. SampleInBall is
cut after 256 bytes in both. The model refuses a challenge that the cut leaves short of 49 entries, and the text tests it like any other. So the
pick is the model's if no challenge is short. -/
def Steers : Prop := ∀ (k : Public) (A : Vector (Vector Rq 5) 6) (t0 : List R) (T dev : ℕ) (file mu : Bytes) (x : Pad 11),
  (∀ r s i, (Fips204.intt (A[r])[s])[i] = k.1.2 r s i) → (∀ i : Fin (6 * 256), (t0[i.val / 256]!)[i.val % 256]! = Common.low k.2 i) →
  let S := keyOf .MlDsa65 A t0 dev 4092; let Φ := Glaze.Centred.decode file; let Q := Rules.joined T dev (.read file)
  let cells := List.ofFn fun i => (x i).val; let p := placedAt S Φ (image S cells T); let lo (a b : ℕ) := Fips204.lowBits S.P (p.2 a b)
  let ct (j : Fin 1024) := real.h (mu ++ Common.w1Encode (Q.high k x j)) 48; let c (j : Fin 1024) : Chal := Common.sampleInBall (real.out (ct j))
  p.1 = polys (Q.offset k x) ∧ (∀ i : Fin (6 * 256), (p.2 (i.val / 256) (i.val % 256) : Fq) = Q.point k x i) ∧
  (∀ (j : Fin 1024) (i : Fin (6 * 256)), move S lo j (i.val / 256) (i.val % 256) = Q.move k x j i) ∧
  (∀ (j : Fin 1024) (y : Chal), hints S lo j (.ofFn y) = Q.cost k x j y) ∧ (∀ j, challenge S (ct j ++ zeros 16) = .ofFn (c j)) ∧
  ((∀ j, ∑ t, c j t ^ 2 = 49) → steer S Φ mu cells T = (Q.pick k x c).map fun j =>
    ⟨polys (Q.offset k x), polys fun i => (Q.high k x j i).val, ct j ++ zeros 16, .ofFn (c j), (Q.cost k x j (c j)).toNat⟩)

/-- The sizes and the pairs of a kind. -/
def sizes : Kind → Sizes | .block => narrow.block | .key => narrow.key
def pairsOf : Kind → List (ℕ × ℕ) | .block => narrow.pairs | .key => keyPairs
/-- **The combined laws**, for coefficients in the order of the text. -/
def Mixes : Prop := ∀ Γ : Setting,
  (∀ t s G m (γ : Mix .block), Says (Γ.line t.shown.row) t s G m →
    form .block narrow.pairs (mixed (laws narrow s G m) (order.map γ)) = Glaze.Game.Joined.mixed Γ (κ := .block) t γ) ∧
  ∀ (s : KeyClaim) (γ : Mix .key), form .key keyPairs (mixed (keyLaws (List.ofFn fun j => List.ofFn (s.Υ j)) s.t)
    (((List.finRange 1286).map Sum.inl ++ (List.finRange 4).map Sum.inr).map γ)) = Glaze.Game.Joined.mixed Γ (κ := .key) s γ
/-- The list v holds the values V of the columns at the five points. The columns that fill the last layer are zero. -/
def Columns (κ : Kind) (v : List F) (V : Fin 5 → Fin κ.cols → F) : Prop :=
  ∀ i g, V i g = if g.val < (sizes κ).columns then v.getD (i.val * (sizes κ).columns + g.val) 0 else 0
/-- **The values at the points.** On the combined laws and offsets of the statement s, the same polynomials, points and sent values, solved gives the model's
values of all columns. -/
def Solves : Prop := ∀ (Γ : Setting) κ (s : κ.Says) (γ : Fin 5 → Mix κ) (g : Fin 5 → Law) off (q : Quotients) (e : Fin 5 → F) sent (V : Fin 5 → Fin κ.cols → F),
  let S := sizes κ
  (∀ j, form κ (pairsOf κ) (g j) = Glaze.Game.Joined.mixed Γ s (γ j)) → (∀ p < 17 * κ.rows, off p = offset s (spot p)) →
  (∀ i c, c.val ∈ S.sent → V i c = List.getD sent (i.val * S.sent.length + S.sent.idxOf c.val) 0) →
  Columns κ (solved S (pairsOf κ) off (List.ofFn fun j => List.ofFn (q j)) (List.ofFn e) (List.ofFn g) sent)
    fun i => Glaze.Game.Joined.solved Γ s γ q (e i) (V i)
/-- **The values in a leaf.** On the same challenge, test, points, values and opened lines, leafValues gives the model's values at each position. -/
def Leaves : Prop := ∀ κ (γ : Fin 17 → Lines κ) (t : Degree κ) (e : Fin 5 → F) v (V : Values κ) (p : Fin 16384) (top : Fin κ.layers → Fin 17 → F),
  Columns κ v V.1 → let y := Glaze.Game.Joined.leafValues γ t e V p top
  point p = pointAt p ∧ leafValues (sizes κ) (List.ofFn fun j => flat (γ j)) (List.ofFn e) (flat t) v (List.ofFn fun i => flat (V.2 i)).flatten (flat top) (point p) =
    flat y.1 ++ List.ofFn y.2

end Refine.GlazeJoined.Model
