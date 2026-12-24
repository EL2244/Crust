import Refine.Nunatak.Statement.Adder
import Rust.Nunatak.Funs.Engine
import Nunatak.Engine.Statement.Adder
import Nunatak.Engine.Statement.Check
/-!
# The relations of the proofs of the adder

Each bit that a party deals or sends in the adder is checked by a distributed proof of relations of degree two
(Nunatak.Engine.Statement.Adder, Relations; Statement.Check). Each verifier forms its part of each relation, its
factors and its constant, from its own values. This file says that src/adder.rs forms exactly the model's parts, coordinate by
coordinate, and that src/engine.rs lays them out in the lane-major tables of the check, so that the check's relations hold
exactly when the model's relations hold at every coordinate. With the model's claims (HonestHolds, DealerFixed, SignerFixed,
RelRounds), honest parties pass, and a party whose relations hold dealt or sent honest bits.

A part of the crate holds one plane for each factor and one for each constant; coordinate c of plane p is bitAt P p c.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak.Adder
open nunatak.adder (Side Planes Shares)
open _root_.Nunatak.Engine.Adder (dealerRel₁ dealerRel₂ signerRel₁ signerRel₂ local₁ local₂ dealt sent)

/-! ## Parts -/

/-- The factors of a list of relation parts, in order, and their constants. -/
def factorsOf (rels : List (List Bit × Bit)) : List Bit := (rels.map (·.1)).flatten
def constsOf (rels : List (List Bit × Bit)) : List Bit := rels.map (·.2)
/-- At each coordinate c, the part holds the relation parts rels c: its factor planes the factors in order, and its
linear planes the constants. -/
def IsPart (P : nunatak.adder.Part) (words : ℕ) (rels : ℕ → List (List Bit × Bit)) : Prop :=
  Shaped P.factors (factorsOf (rels 0)).length words ∧ Shaped P.linear (rels 0).length words ∧
  ∀ c < 64 * words, (∀ s, bitAt P.factors s c = (factorsOf (rels c)).getD s 0) ∧
    ∀ j, bitAt P.linear j c = (constsOf (rels c)).getD j 0
/-- The numbers of products of the relations of one coordinate: 2 for each of the dealer's, and for a signer's 7 in the
first step, 2 in each later binary step and 3 at each top place. -/
def products (side : Side) : nunatak.adder.Proof → List ℕ
  | .Dealer => List.replicate (dealtCount side) 2
  | _ => 7 :: List.replicate ((shape side).b - 4) 2 ++ List.replicate ((shape side).n - (shape side).b) 3
/-- The bits of a plane of places, read by place: place p of coordinate c is plane p - 3, for places from 3. -/
def byPlace (P : Planes) (c : ℕ) : ℕ → Bit := fun p => if 3 ≤ p then bitAt P (p - 3) c else 0
/-- The signer of a proof: 0 for E₁, 1 for E₂. -/
def signerOf (first : Bool) : Fin 2 := if first then 0 else 1

/-! ## Tables -/

/-- Lane x of a part's planes of count planes: coordinate x + 16 k for each k, then each of its planes. -/
def laneOf (P : Planes) (count x : ℕ) : List Bit :=
  (List.range (4 * P.words.val)).flatMap fun k => (List.range count).map fun s => bitAt P s (x + 16 * k)
/-- A lane-major table: lane 0 to lane 15, each with the nonce side's entries, if any, and then the commitment side's. -/
def tableOf (nonce : Option (Planes × ℕ)) (commit : Planes × ℕ) : List Bit :=
  (List.range 16).flatMap fun x => (nonce.elim [] fun n => laneOf n.1 n.2 x) ++ laneOf commit.1 commit.2 x
/-- A table of bits as a sequence of the check's ring, with zeros after its end. -/
def seqOf (l : List Bit) : ℕ → ZMod 2 := fun i => l.getD i 0
/-- The products of one lane of a proof: those of each fresh nonce's 80 coordinates in the lane, then each attempt's 96. -/
def laneProducts (proof : nunatak.adder.Proof) (fresh attempts : ℕ) : List ℕ :=
  (List.replicate (80 * fresh) (products .Nonce proof)).flatten ++ (List.replicate (96 * attempts) (products .Commit proof)).flatten

/-! ## The claims -/

/-- **The parts of the proofs** for a side with words of 64 coordinates, under 2^20 of them. A table has under 2^24 planes
times words, which real batches keep (under 2^18). -/
structure Relations : Prop where
  counts : ∀ side proof, nunatak.adder.shape side proof ⦃ v => nats v.val = products side proof ⦄
  /-- The parts of the dealer's proof: for E₁ (v_side false) from its index A, the carries of seed A and its halves; for
  E₂ (v_side true) from its index B, the dealt carries and its halves. -/
  dealer : ∀ side words (index carry : Planes) (s : Shares) (L : ℕ → Local (shape side).n) (v : Bool), words < 2 ^ 20 →
    Shaped index (shape side).n words → Shaped carry (shape side).n words → HoldsLocal side words L s →
    (∀ c < 64 * words, ∀ i < (shape side).n, bitAt index i c = (L c).own i ∧ bitAt carry i c = carryAt (L c).half i) →
    nunatak.adder.dealer_part side index carry s v ⦃ P =>
      IsPart P words fun c => if v then dealerRel₂ (shape side) (L c) else dealerRel₁ (shape side) (L c) ⦄
  /-- The dealer's part of a signer's proof, from that signer's halves. -/
  signerDealer : ∀ side words (s : Shares) (L : ℕ → Local (shape side).n) (ε : Fin 2), words < 2 ^ 20 →
    HoldsLocal side words L s → nunatak.adder.signer_dealer side s ⦃ P => IsPart P words fun c => signerRel₁ (shape side) ε (L c) ⦄
  /-- The other signer's part of a signer's proof, from r, the opened bits and the bits received from the prover. -/
  signerPeer : ∀ side words (first : Bool) (r opened received : Planes) (R : ℕ → ℕ), words < 2 ^ 20 →
    Sliced r (shape side).n words R → Shaped opened ((shape side).n - 3) words → Shaped received ((shape side).n - 3) words →
    nunatak.adder.signer_peer side first r opened received ⦃ P => IsPart P words fun c =>
      signerRel₂ (shape side) (signerOf first) (bit (R c)) (byPlace opened c) (byPlace received c) ⦄
  /-- The lane-major tables and the products of a lane. A plane with no word would divide by zero in Planes.count, and a
  batch has at least one attempt, so the commitment side has words. -/
  table : ∀ (nonce : Option Planes) (commit : Planes) (cn cc wn wc : ℕ), wn < 2 ^ 20 → wc < 2 ^ 20 → 0 < wc →
    cn * wn + cc * wc < 2 ^ 24 →
    (∀ p ∈ nonce, 0 < wn ∧ Shaped p cn wn) → Shaped commit cc wc → nunatak.engine.table nonce commit ⦃ out =>
      nats out.val.val = (tableOf (nonce.map (·, cn)) (commit, cc)).map (·.val) ⦄
  laneShape : ∀ proof (fresh attempts : Usize), fresh.val ≤ 64 → attempts.val ≤ 64 →
    nunatak.engine.lane_shape proof fresh attempts ⦃ sh => nats sh.products.val = laneProducts proof fresh.val attempts.val ⦄
  tables : ∀ (nonce : Option nunatak.adder.Part) (commit : nunatak.adder.Part) (fn ln fc lc wn wc : ℕ), wn < 2 ^ 20 →
    wc < 2 ^ 20 → 0 < wc → fn * wn + fc * wc < 2 ^ 24 → ln * wn + lc * wc < 2 ^ 24 →
    (∀ p ∈ nonce, 0 < wn ∧ Shaped p.factors fn wn ∧ Shaped p.linear ln wn) → Shaped commit.factors fc wc →
    Shaped commit.linear lc wc → nunatak.engine.tables nonce commit ⦃ t =>
      nats t.1.val.val = (tableOf (nonce.map (·.factors, fn)) (commit.factors, fc)).map (·.val) ∧
      nats t.2.val.val = (tableOf (nonce.map (·.linear, ln)) (commit.linear, lc)).map (·.val) ⦄

/-- **The check's relations are the model's.** For parts of the two verifiers that hold the model's parts of the relations
of each coordinate (rels₁ for the first verifier, rels₂ for the second), with the numbers of products of the proof, the
relations of the check on their tables hold exactly when the model's relations hold at every coordinate. -/
def Assembles : Prop := ∀ (proof : nunatak.adder.Proof) (fresh attempts : ℕ) (n₁ n₂ : Option nunatak.adder.Part)
    (c₁ c₂ : nunatak.adder.Part) (r₁ r₂ : Side → ℕ → List (List Bit × Bit)),
  fresh ≤ 64 → attempts ≤ 64 → (n₁.isSome ↔ 0 < fresh) → (n₂.isSome ↔ 0 < fresh) →
  (∀ P ∈ n₁, IsPart P (20 * fresh) (r₁ .Nonce)) → (∀ P ∈ n₂, IsPart P (20 * fresh) (r₂ .Nonce)) →
  IsPart c₁ (24 * attempts) (r₁ .Commit) → IsPart c₂ (24 * attempts) (r₂ .Commit) →
  (∀ side c, (r₁ side c).map (·.1.length) = products side proof ∧ (r₂ side c).map (·.1.length) = products side proof) →
  let cnt (side : Side) := (factorsOf (r₁ side 0)).length
  let len (side : Side) := (r₁ side 0).length
  (Nunatak.Engine.Check.Holds (laneProducts proof fresh attempts)
    (seqOf (tableOf (n₁.map (·.factors, cnt .Nonce)) (c₁.factors, cnt .Commit)))
    (seqOf (tableOf (n₂.map (·.factors, cnt .Nonce)) (c₂.factors, cnt .Commit)))
    (seqOf (tableOf (n₁.map (·.linear, len .Nonce)) (c₁.linear, len .Commit)))
    (seqOf (tableOf (n₂.map (·.linear, len .Nonce)) (c₂.linear, len .Commit))) ↔
   (0 < fresh → ∀ c < 1280 * fresh, List.Forall₂ Nunatak.Engine.Adder.Holds (r₁ .Nonce c) (r₂ .Nonce c)) ∧
   ∀ c < 1536 * attempts, List.Forall₂ Nunatak.Engine.Adder.Holds (r₁ .Commit c) (r₂ .Commit c))

/-- The two signers' parts of the dealer's proof, from E₁'s draw d, and from E₂'s masks m and the halves x that it received. -/
def dealerParts (side : Side) (ia ib : Planes) (d : nunatak.adder.Draw) (x : nunatak.adder.Dealt) (m : Planes) :
    Result (nunatak.adder.Part × nunatak.adder.Part) := do
  let s₁ ← Shares.first side ia d
  let s₂ ← Shares.second side ib x m
  let P₁ ← nunatak.adder.dealer_part side ia d.carry s₁ false
  let P₂ ← nunatak.adder.dealer_part side ib x.carry s₂ true
  ok (P₁, P₂)
/-- **The dealer's relations bind its halves.** For any halves that E₂ received, the signers' parts are the model's, and their
relations hold at a coordinate exactly when E₂ received the honest dealer's halves there. -/
def Binds : Prop := ∀ side words iA iB ia ib d x m, words < 2 ^ 20 → Sliced ia (shape side).n words iA →
  Sliced ib (shape side).n words iB → DrawOk side words d → DealtOk side words x → Shaped m (shape side).b words →
  let r₁ (c : ℕ) := dealerRel₁ (shape side) (local₁ (iA c) (seedA d c))
  let r₂ (c : ℕ) := dealerRel₂ (shape side) (local₂ (iB c) (seedB m c) (dealtAt x c))
  dealerParts side ia ib d x m ⦃ P => IsPart P.1 words r₁ ∧ IsPart P.2 words r₂ ∧ ∀ c < 64 * words,
    List.Forall₂ Nunatak.Engine.Adder.Holds (r₁ c) (r₂ c) ↔
      dealtAt x c = dealt (shape side) (iA c) (iB c) (seedA d c) (seedB m c) ⦄

/-- The dealer's and the other signer's parts of a signer's proof. -/
def signerParts (side : Side) (first : Bool) (s : Shares) (r opened received : Planes) :
    Result (nunatak.adder.Part × nunatak.adder.Part) := do
  let P₁ ← nunatak.adder.signer_dealer side s
  let P₂ ← nunatak.adder.signer_peer side first r opened received
  ok (P₁, P₂)
/-- **A signer's relations bind its bits.** For any opened and received bits, the relations of a signer with the values L hold
at a coordinate exactly when it sent, at each place, the bit of an honest signer that reads the other signer's bits. -/
def BindsSigner : Prop := ∀ side words (first : Bool) (s : Shares) (L : ℕ → Local (shape side).n) (r opened received : Planes)
    (R : ℕ → ℕ), words < 2 ^ 20 → HoldsLocal side words L s → (∀ c, (L c).one = if first then 1 else 0) →
  Sliced r (shape side).n words R → Shaped opened ((shape side).n - 3) words → Shaped received ((shape side).n - 3) words →
  let r₁ (c : ℕ) := signerRel₁ (shape side) (signerOf first) (L c)
  let r₂ (c : ℕ) := signerRel₂ (shape side) (signerOf first) (bit (R c)) (byPlace opened c) (byPlace received c)
  signerParts side first s r opened received ⦃ P => IsPart P.1 words r₁ ∧ IsPart P.2 words r₂ ∧ ∀ c,
    List.Forall₂ Nunatak.Engine.Adder.Holds (r₁ c) (r₂ c) ↔ ∀ p, 3 ≤ p → p < (shape side).n →
      byPlace received c p = sent (shape side) (L c) (bit (R c)) (fun q => byPlace opened c q + byPlace received c q) p ⦄

/-- The relations of the proofs, as the crate forms and lays them out. -/
def Tied : Prop := Relations ∧ Assembles ∧ Binds ∧ BindsSigner

end Refine.Nunatak
