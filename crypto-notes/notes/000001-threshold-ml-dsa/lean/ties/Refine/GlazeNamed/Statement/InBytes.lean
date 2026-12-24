import Refine.GlazeNamed.Statement.Recoded
import Refine.GlazeNamed.Statement.Written
/-! # The bounds with proofs in the crate's bytes

Calls in Statement/Carried writes proofs in a form that reads back with no table, and the crate's bytes are no such form. Here the
premise names the crate's bytes: Crated holds functions whose prover gives the game's proofs as crateBytes writes them, with shared
paths, and whose verifier accepts just where the proof rebuilt from such bytes passes the game's check (Vets; Vetted shows this of the
text of the crate's verifier). The form is then the reduction's own. The game's prover stops its work after 2^20 tries and then shows no
position, where the crate's loop has no cap. All other limits are those of Statement/Carried. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Prog Pair Dig fixed lawWith)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup}

/-- The laws of ReadsAll, with proofs in the crate's bytes. -/
structure ReadsCrate (X : Outer) (g : Y.Tables) (B : Order Y.G) : Prop where
  gives : ∀ z, Gives X B z (g (.inl z))
  steers : ∀ k mu w, (X.steer k mu (padList B.rules.ten w)).map (·.c) = (picked g B.rules k mu w).map chal
  views : ∀ k mu w, ∀ p ∈ X.steer k mu w, ∀ ct c, p.c = chal c →
    digest X.H "glaze/pick-view" [str ct, p.ct.take 48] = str (g (.inr (.view ct c)))
  commits : ∀ (b : Name Y.G) seed κ f, Short κ → b.2.2 < 2 ^ 16 → fixed (argued g) ((sealedAt g b seed κ).commit b) = .pure f →
    X.blockCommit (named b) (str seed) (.ofFn κ) = some (some (str (widen f.digest)))
  opens : ∀ (b : Name Y.G) seed (x : Leaf), b.2.2 < 2 ^ 16 → X.leaf (named b) (str seed) (before x) =
    some (if x.1.Fits then some (leafList fun c => x.entries c - held (sealedAt g b seed x.1.κ).col c.1) else none)
  proves : ∀ k (r : Root Y.G) (s : FullClaim Y.G) seed seed' (m : Glaze.Game.Made) f (radius : ℕ) (o : Option Opening),
    let b : Name Y.G := (r.1, r.2.1, s.n / B.K); let x := m.values s.n; let z := sealedAt g b seed x.1.κ
    b.2.2 < 2 ^ 16 → s.size = B.row → m.B.K = B.K → s.n < m.B.size → m.block b.2.2 = some (z, f) → fixed (argued g) (z.commit b) = .pure f →
    (m.leaf s.n).1 = (fun c => x.entries c - held z.col c.1) →
    fixed (argued g) (feed (fun _ => g (.inl (.inr (.start seed' b (s.n % B.K))))) (m.prove r.1 r.2.1 s radius) 0) = .pure o →
    X.prove (statement (Y.numbers X k B) r s (str (widen f.digest)) (leafList (m.leaf s.n).1)) (before x) radius (str seed) (str seed') =
      some (o.map fun o => Argument.crateBytes o.proof)
  verifies : Vets g B X.verify
/-- Functions that read each table, and whose proofs have fewer than 2^24 bytes. -/
structure Crated (Y : Setup) where
  X : Y.Tables → Order Y.G → Outer
  reads : ∀ g B, Y.Drawn g → ReadsCrate (X g B) g B
  short : ∀ g B st x r s s', ∀ y ∈ ((X g B).prove st x r s s').join, y.length < 2 ^ 24
/-- The form in which the reduction keeps proofs: the written form after 2^24 zeros. No signer reads or writes it. -/
def Form.Own (φ : Form) : Prop := (∀ π, φ.enc π = List.replicate (2 ^ 24) 0 ++ writeProof π) ∧
  ∀ b, φ.dec b = if 2 ^ 24 ≤ b.length then readProof (b.drop (2 ^ 24)) else none

/-- **The text forges no more often than the game behind the rewriting and the front**, on each table of values that the oracles can
give, and in the mean. They add at most 2^17 calls of oracles and one move to a move. -/
def CarriedInBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ (Y : Setup) (C : Crated Y) (A : Player Y) R, Y.ρ ∈ rows → Y.Δ.OnRows → Y.Δ.Sound R →
  Y.C.card < Y.ρ.T → let F : Funs Y := ⟨φ, C.X⟩; let D := toModel F (recoded φ A)
  (∀ g, Y.Drawn g → wins F g A ≤ fixed g (Y.model.game Y.C (Y.model.unapproved 0) D) True) ∧
  chance F A ≤ Streams.advantage₈ Y.C Y.n Y.Qr D ∧
  ∀ q M, Counted₅ A q M → ∀ x, Common.Law.Calls Common.Threshold.Move.isOracle (D x) (q + 2 ^ 17 * M) ∧
    Common.Law.Calls (!·.isOracle) (D x) (2 * M)
/-- **The bound of Secure holds with proofs in the crate's bytes**, if the count of calls holds 2^17 more for each move. -/
def SecureInBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ (Y : Setup) (C : Crated Y) (A : Player Y) (U : PieceSet Y.ρ) j q M,
  Y.G.Specified Y.n.unnamed → Y.C ⊆ U.1 → (∀ r, Y.Δ.Uses r → (Y.shape r).Sharp (Y.Δ.row r)) → Counted₅ A q M → q + 2 ^ 17 * M ≤ Y.n.q →
  2 * M ≤ Y.n.qM → Y.n.unnamed.total ≤ 2 ^ 180 →
  let F : Funs Y := ⟨φ, C.X⟩; let B := Streams.forging₈ Y.C Y.n Y.Qr U j (toModel F (recoded φ A))
  chance F A ≤ Streams.bound₈ (Γ := Y.G) Y.C Y.n Y.Qr (2 ^ (-44.2 : ℝ)) (hardness (Γ := Y.G) U B) ∧
  ∀ o k, Common.Law.Calls (fun _ => true) (B o k) (Y.n.unnamed.total + 2 ^ 22 * Y.n.Qa)
/-- **The bound with the choices of Setup.listing**, for q calls of oracles and M moves. The functions P, the length L, the cut and the two starts
stay free, and the starts must have 21 bits. 1/R is the chance that a deal passes KeyCheck on all rests, and no claim bounds R. If the total
q + (2^25 + 2^21 + 2^17) M + 2^23 + 2^18 Qa is at most 2^128 and Qr at most 2^64, the terms that R does not multiply are below 2^-63. -/
def ClosedInBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ l : Listing ρ, l.Checks →
  ∀ cut L C (R : ℝ) Qa Qs Qr q M, let Y := Setup.listing l cut reciprocal root L C (.proved R Qa Qs (q + 2 ^ 17 * M) (2 * M)) Qr
  ((deal ρ).toOuterMeasure {d | Y.Δ.pass d}).toReal * R = 1 → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → Y.n.unnamed.total ≤ 2 ^ 180 →
  ∀ (P : Crated Y) (A : Player Y) (U : PieceSet Y.ρ) j, Y.C ⊆ U.1 → Counted₅ A q M →
  let F : Funs Y := ⟨φ, P.X⟩; let B := Streams.forging₈ Y.C Y.n Y.Qr U j (toModel F (recoded φ A)); let x := hardness (Γ := Y.G) U B
  chance F A ≤ Streams.bound₈ (Γ := Y.G) Y.C Y.n Y.Qr (2 ^ (-44.2 : ℝ)) x ∧
  (Y.n.unnamed.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → chance F A ≤ 2⁻¹ ^ 63 + 2 ^ (0.585 : ℝ) * R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)) ∧
  ∀ o k, Common.Law.Calls (fun _ => true) (B o k) (Y.n.unnamed.total + 2 ^ 22 * Qa)
/-- **The text and the game behind the rewriting and the front reply alike**, the same blocks are answered, and each call of the text ends. -/
def RepliesInBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ (Y : Setup) (C : Crated Y) R, Y.ρ ∈ rows → Y.Δ.OnRows → Y.Δ.Sound R → ∀ g, Y.Drawn g → ∀ (α : Type)
  (A : (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Replies Y) α),
  (played ⟨φ, C.X⟩ g A).map (fun z => (z.2.1, z.2.2.broke, z.2.2.answered)) =
  (fixed g (Y.model.play Y.C fun x => Prod.fst <$> (recoded φ A x).serve (front φ x.1.1) {})).map fun z => (z.1, false,
    z.2.log.events.filterMap fun | .step _ _ (.inr (.other (.answer id b _, _))) (.inner (.inner (.response _), _)) _ => some (str id, b) | _ => none)

/-- Witness: at one centred row, with a sound dealer and on one drawn table, an honest signer with an installed file answers a block with positive chance, for
all functions that read the table. The host does not read φ. The setup of the proof meets neither Sharp nor Specified, so no reply is shown where the bounds hold. -/
def ReachesInBytes : Prop := ∃ (Y : Setup) (R : ℝ) (g : Y.Tables), Y.ρ ∈ rows ∧ Y.Δ.OnRows ∧ Y.Δ.Sound R ∧ Y.C.card < Y.ρ.T ∧ Y.Drawn g ∧
  (∀ S r, Y.Δ.listed S r → (Y.Δ.row r).Centred) ∧
  ∀ (C : Crated Y) (φ : Form), ∃ A : Player Y, ∃ d ∈ (fixed g Y.S.setup).support, ∃ z ∈ (lawWith (host ⟨φ, C.X⟩ g fun i => (d.2.1 i).1.1.1.1)
    (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).support, z.2.broke = false ∧ z.2.answered ≠ []
/-- Witness: such functions exist. -/
def CratedMet : Prop := ∀ Y : Setup, Y.ρ ∈ rows → Y.Δ.OnRows → Nonempty (Crated Y)
/-- Witness: some such functions verify proofs and digest leaves by the text of the crate's programs, at the hash that the signers read. -/
def OwnVerifierMet : Prop := ∀ Y : Setup, Y.ρ ∈ rows → Y.Δ.OnRows → ∃ C : Crated Y, ∀ g B, Y.Drawn g →
  (C.X g B).verify = Argument.accepts (C.X g B).H Argument.level192 ∧ (C.X g B).leafDigest = Argument.leafDigest (C.X g B).H Argument.level192
/-- Witness: the premises of ClosedInBytes, with those of its second clause, hold for each class with some list, T - 1 corrupt parties, 2^127 calls and 2^99 moves.
R has no bound here, so the bound may be void at this list. In the proof the cut is zero, the list names all sets and the adversary makes no call. -/
def ClosedMet : Prop := ∀ ρ ∈ rows, ∃ a b, Starts a b ∧ ∃ l : Listing ρ, l.Checks ∧ ∃ cut R, ∃ U : PieceSet ρ,
  let Y := Setup.listing l cut a b (2 ^ 40) U.1 (.proved R (2 ^ 72) (2 ^ 64) (2 ^ 127 + 2 ^ 17 * 2 ^ 99) (2 * 2 ^ 99)) (2 ^ 64)
  ((deal ρ).toOuterMeasure {d | Y.Δ.pass d}).toReal * R = 1 ∧ Nonempty (Crated Y) ∧ Y.n.unnamed.total ≤ 2 ^ 128 ∧
  (∃ i S x, HasSigner (Y := Y) i (S, some x)) ∧ ∃ A : Player Y, Counted₅ A (2 ^ 127) (2 ^ 99)

end Refine.Glaze.Play
