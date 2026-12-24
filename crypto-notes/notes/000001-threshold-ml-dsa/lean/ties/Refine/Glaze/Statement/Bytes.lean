import Refine.Glaze.Statement.Reasons
import Refine.GlazeProof.Statement.Exact
/-! # The hash as a random function to streams of bytes

In Statement/Carried the oracles are typed. Here the hash H is a table of independent uniform streams, one for each label and
input. The text reads it as it reads cSHAKE256, but for the bytes of a Commit past L, which are drawn at the call. The adversary
sees the first L bytes of each stream that it names, so L should pass what signers read: about 2^26 bytes at a Commit, 2^29
at Pool1 and 2^23 for the coefficients of the MAC check. Draws by rejection can pass each L, and then signers read bytes that
the adversary does not see. The claims say that it forges no more often than toModel (mute (filled A)) does with typed oracles whose masks come from 80 bits,
up to q/2^256 for q calls: filled answers a stream of Pool1 by bytes of its own, which costs a guess of the seed. filled keeps the
counts but for 2^16 calls for each call at the label of the coefficients. It finds the point of a stream by choice, and draws up to 3 L bytes
a call from a conditional law for which no program is given. Unbiased prices the masks by a divergence for each mask that the
adversary or a signer reads, which is void from about 2^112 masks at a chance of 2^-63. Statement/Pairs counts those of signers alone, and Statement/Crate
states the bound.

No label of Steps or of the crate's verifier stays typed. Prover and verifier are still the game's, and they call their oracles on
the values that the crate's verifier reads from the streams. Points with no byte form, SHAKE256, the pads of the coins and the
prover's secrets at its seeds stay as they are. Lifted is a step, with proofs in the form of the reduction, and OnTapes in
Statement/Crate has the crate's bytes. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Prog Two Pair fixed lawWith call sample)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-- A label and an input. -/
abbrev Spot := String × Bytes
instance : MeasurableSpace (Fin 256) := ⊤
/-- Tables of uniform streams. -/
def streams : Measure (Spot → Flow) := Measure.infinitePi fun _ => flows
/-- The names of parties and blocks in proofs. -/
def naming (Y : Setup) : Argument.Naming Y.G := ⟨(two ·), named, fun _ _ => 0⟩
/-- The streams from which the text reads the value at a point. The list is empty at a point that stays typed, at one that has no
byte form, and at Pool1, where one stream serves each count of blocks. -/
def spots : Y.Point → List Spot :=
  let at' (ok : Prop) (l : String) (parts : List Bytes) : List Spot := if ok then [(l, Glaze.strings parts)] else []
  fun
  | .inl (.inr (.inl (.inl z))) => match z with
    | .padCommit id i b s => at' (b < 2 ^ 16) "glaze/pad-commit" [str id, two i, two b, str s]
    | .cellPad id i b s k => at' (b < 2 ^ 16) "glaze/cell-pad" [str id, two i, two b, str s, eight k]
    | .content id tag b mu cms sums => at' (b < 2 ^ 16 ∧ (given cms).length = Y.ρ.T ∧ mu.length = 64) "glaze/content"
        ([str id, str tag, two b] ++ (given cms).map (two ·.1) ++ [mu] ++ (given cms).map (str ·.2) ++ [padded sums])
    | .mask key ct n => at' (n < 2 ^ 64) "glaze/mask" [str key, str ct, eight n]
  | .inl (.inr (.inl (.inr z))) => match z with
    | .tossCommit id i s => at' True "glaze/toss-commit" [str id, two i, str s]
    | .checkCommit id i s => at' True "glaze/check-toss-commit" [str id, two i, str s]
    | .toss tr id l => at' (tr.length = 64) "glaze/toss" ([tr, str id] ++ (given l).flatMap fun (j, x) => [two j, str x.1, str x.2.1, str x.2.2])
    | .link seed => at' True "glaze/link" [str seed]
    | .tossOut seed i n => let parts := [str seed, eight i, eight n]
      at' (n < 2 ^ 64) "glaze/toss-out" parts ++ at' (n < 2 ^ 64) "glaze/rotation" parts ++
        at' (n < 2 ^ 64) "glaze/rotation-round" [parts.flatMap fun b => eight b.length ++ b]
    | .checkSeed id seed l => at' True "glaze/check" ([str id, str seed] ++ (given l).flatMap fun (j, x) => [two j, str x.1, str x.2])
    | .weights seed n => at' (n < 2 ^ 16) "glaze/check-coefficients" [str seed]
    | .view seed seed' links => at' (links.length < 2 ^ 16) "glaze/check-view" [str seed, str seed', putFours (links.map four)]
    | .checkPad key id view i l => at' (i < l) "glaze/check-pad" [str key, str id, str view, two i, two l]
    | .shareCommit id i x salt => at' True "glaze/check-commit" [str id, two i, putF3 (ext x), str salt]
    | _ => []
  | .inl (.inr (.inr (.tree l r))) => [("glaze/tree", str l ++ str r)]
  | .inl (.inr (.inr z)) => if Argument.Formed z then Argument.streamsOf (naming Y) z else []
  | .inr (.salt seed id i) => at' True "glaze/check-salt" [str seed, str id, two i]
  | .inr (.commit seed b) => at' (b.2.2 < 2 ^ 16) "glaze/commit" [str seed, str b.1, two b.2.1, two b.2.2]
  | .inr (.score seed b) => at' (b.2.2 < 2 ^ 16) "glaze/score" [str seed, str b.1, two b.2.1, two b.2.2]
  | _ => []
/-- The functions X with the table h as their hash, and with the crate's digest of a leaf. -/
def Outer.over (X : Outer) (h : Spot → Flow) : Outer :=
  { X with H := curry h, leafDigest := Argument.leafDigest (curry h) Argument.level192 }
/-- What the streams leave open: the challenges of the 43 rows with no rule. The adversary does not see them, and they multiply zero. -/
def unruled : (z : Ora₃ Y.G) → z.Ans → Fin 5 → Fin 146 → Score
  | .mix _, v => fun j r => if Argument.Ruled (.inl r) then 0 else v j (.inl r)
  | _, _ => 0
/-- The table g with the values that the streams give to the oracles of the argument. -/
def reread (h : Spot → Flow) (g : Y.Tables) : Y.Tables
  | .inl (.inr (.inr z)) => let w := g (.inl (.inr (.inr z)))
    (anyOf fun v => Argument.Formed z ∧ Argument.Answers (curry h) (naming Y) z v ∧ unruled z v = unruled z w).getD w
  | z => g z
def Funs.over (K : Funs Y) (h : Spot → Flow) : Funs Y := ⟨K.φ, fun g B => (K.X (reread h g) B).over h⟩

/-! ## The game -/

def atPool : Y.Point → Bool | .inr (.pool ..) => true | _ => false
/-- The adversary calls a typed oracle at a point with no stream, names a stream, or moves. -/
abbrev Asked (Y : Setup) := ({z : Y.Point // spots z = [] ∧ atPool z = false} ⊕ Spot) ⊕ Move Y
abbrev Shown₆ (Y : Setup) : Asked Y → Type := Two (Two (fun z => Streams.Hashes₅ Y.N z.1) fun _ => Fin Y.L → Fin 256) Move.Told
abbrev Reader (Y : Setup) := (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Asked Y) (Shown₆ Y) (Bytes × Bytes)
variable (K : Funs Y) (A : Reader Y)
def hostBytes (h : Spot → Flow) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) :
    (y : Asked Y) → Hosted Y → PMF (Shown₆ Y y × Hosted Y)
  | .inl (.inl z), s => .pure (g z.1, s)
  | .inl (.inr y), s => .pure (string Y.L (h y) 0, s)
  | .inr m, s => hostTold (K.over h) g dealt (.inr m) s
def winsBytes (t : (Spot → Flow) × Y.Tables) : ENNReal := ((fixed t.2 Y.S.setup).bind fun d =>
  (lawWith (hostBytes K t.1 t.2 fun i => (d.2.1 i).1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z =>
    Wins t.2 d.1.1 z.1 z.2) True
def chanceBytes : ℝ := (⨅ (u : (Spot → Flow) × Y.Tables → ENNReal) (_ : Measurable u) (_ : winsBytes K A ≤ u),
  ∫⁻ t, u t ∂streams.prod (Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure)).toReal

/-! ## The adversary with typed oracles -/

/-- The two words of a kept pair, the pairs of a kept vector on m coordinates, and those of all vectors, as Rotation.expand reads them. -/
def pairWords : Flow → ℕ → Option (Spec.Words × ℕ) := firstKept 16 fun b =>
  if 2 ^ 28 ≤ number (b.take 8) then some (Fin.ofNat _ (number (b.take 8)), Fin.ofNat _ (number (b.drop 8))) else none
def entriesFrom (m : ℕ) (x : List Spec.Words) : List ℤ := ((x.flatMap fun w => [(Spec.pair w).1, (Spec.pair w).2]).map (roundedUp · 20)).take m
def vectorWords (m : ℕ) (f : Flow) (i : ℕ) : Option (List Spec.Words × ℕ) :=
  retry (draws (pairWords f) ((m + 1) / 2)) (fun x => m * 2 ^ 56 ≤ 4 * Glaze.sq (entriesFrom m x)) i
def turnWords (f : Flow) (i : ℕ) : Option (List (List Spec.Words) × ℕ) :=
  (List.range 257).foldlM (fun p t => (vectorWords (257 - t) f p.2).map fun x => (p.1 ++ [x.1], x.2)) ([], i)
/-- The streams a, b and c give the shifts, the pairs that each vector reads, and the coins of the twist v. -/
def Twisted (a b c : Flow) (v : Twist .spec) : Prop :=
  (v.shift.val, v.shift'.val) = (number (Mldsa.read a 0 8) % 32, number (Mldsa.read a 8 8) % 32) ∧
  (∃ j, turnWords b 0 = some (.ofFn fun t : Fin 257 => (List.ofFn (v.word t)).take ((257 - t.val + 1) / 2), j)) ∧
  ∀ r s, (v.coins r s).val = number (Mldsa.read c (4 * (r.val * 257 + s.val)) 4) % 2 ^ 26
/-- The streams of the point z in the table h give the value v. -/
def Exact (h : Spot → Flow) : (z : Y.Point) → Streams.Hashes₅ Y.N z → Prop
  | .inl (.inr (.inl (.inr (.tossOut seed i n)))), v => let y := spots (Y := Y) (.inl (.inr (.inl (.inr (.tossOut seed i n)))))
    Twisted (h y[0]!) (h y[1]!) (h y[2]!) v
  | .inl (.inr (.inr (.tree l r))), v => str v = node (curry h) (str l) (str r)
  | .inl (.inr (.inr z)), v => Argument.Answers (curry h) (naming Y) z v
  | z, v => ∀ X : Outer, (∀ y ∈ spots z, X.H y.1 y.2 = h y) → Gives X 0 z v
/-- The law of the first L bytes of the streams l, given the event E. -/
def leading (L : ℕ) (l : List Spot) (E : Set (Spot → Flow)) : PMF (List (Fin L → Fin 256)) :=
  let m (x : List (Fin L → Fin 256)) := streams (E ∩ {h | l.map (fun y => string L (h y) 0) = x}) / streams E
  if h : HasSum m 1 then ⟨m, h⟩ else .pure []
def behind (z : Y.Point) (v : Streams.Hashes₅ Y.N z) : PMF (List (Fin Y.L → Fin 256)) := leading Y.L (spots z) {h | Exact h z v}
/-- A point, or the weights of all attempts at one seed of the MAC check, which one stream serves. -/
abbrev Place (Y : Setup) := Y.Point ⊕ Common.Dig
abbrev weightAt (seed : Common.Dig) (n : ℕ) : Y.Point := .inl (.inr (.inl (.inr (.weights seed n))))
def Place.spots : Place Y → List Spot
  | .inl (.inl (.inr (.inl (.inr (.weights ..))))) => []
  | .inl z => Play.spots z
  | .inr seed => Play.spots (Y := Y) (weightAt seed 0)
/-- The first bytes of the streams of a place, drawn after its values. -/
def Place.drawn : Place Y → Prog (Y.Point ⊕ Move Y) (Tells Y) (List (Fin Y.L → Fin 256))
  | .inl z => call (R := Tells Y) (.inl z) >>= fun v => sample (behind z v)
  | .inr seed => Common.each (2 ^ 16) (fun n => call (R := Tells Y) (.inl (weightAt seed n))) >>= fun v =>
      sample (leading Y.L (Place.spots (Y := Y) (.inr seed)) {h | ∀ n : Fin (2 ^ 16), Exact (Y := Y) h (weightAt seed n) (v n)})
/-- A stream of a place is answered from the values there, and each other stream by uniform bytes. Both are kept. -/
def filling : (y : Asked Y) → (Place Y → Option (List (Fin Y.L → Fin 256))) × (Spot → Option (Fin Y.L → Fin 256)) →
    Prog (Y.Point ⊕ Move Y) (Tells Y) (Shown₆ Y y × (Place Y → Option (List (Fin Y.L → Fin 256))) × (Spot → Option (Fin Y.L → Fin 256)))
  | .inl (.inl z), t => (·, t) <$> call (R := Tells Y) (.inl z.1)
  | .inl (.inr y), t => match anyOf fun c : Place Y => y ∈ c.spots with
    | some c => do
      let x ← (t.1 c).elim c.drawn pure
      pure (x.getD (c.spots.idxOf y) 0, update t.1 c (some x), t.2)
    | none => (fun x => (x, t.1, update t.2 y (some x))) <$> (t.2 y).elim (sample (Common.unif _)) pure
  | .inr m, t => (·, t) <$> call (R := Tells Y) (.inr m)
def filled : Listener Y := fun x => Prod.fst <$> (A x).serve filling (fun _ => none, fun _ => none)

/-- The laws of the oracles, where each value of a mask is a number of 80 bits modulo q. -/
def biased : (z : Y.Point) → PMF (Streams.Hashes₅ Y.N z)
  | .inl (.inr (.inl (.inl (.mask _ _ n)))) => if n < 2 ^ 64 then
      Common.indep fun _ => (Common.unif (Fin (2 ^ 80))).map fun x => (x.val : Common.Fq) else Common.unif Response
  | z => Streams.oracles Y.N z
def atMask : Y.Point → Bool | .inl (.inr (.inl (.inl (.mask ..)))) => true | _ => false
def Asked.isMask : Asked Y → Bool | .inl (.inl z) => atMask z.1 | .inl (.inr y) => y.1 = "glaze/mask" | _ => false
def Asked.isWeight : Asked Y → Bool | .inl (.inr y) => y.1 = "glaze/check-coefficients" | _ => false
def masks₅ : Common.Threshold.Move Y.S → Bool | .oracle z => atMask z | _ => false

/-- **Streams of bytes give way to typed oracles**, up to guesses of the seeds of Pool1. A stream of coefficients costs 2^16 calls. -/
def Lifted : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Reader Y) R, Y.ρ ∈ rows → Y.Δ.Sound R → Y.C.card < Y.ρ.T →
  (∀ q w M : ℕ, (∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Asked.isWeight (A x) w ∧ Common.Law.Calls Sum.isRight (A x) M) →
    chanceBytes K A ≤ Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) (toModel K (mute K (filled A))) + q / 2 ^ 256 ∧
    ∀ x, Common.Law.Calls Sum.isLeft (filled A x) (q + 2 ^ 16 * w) ∧ Common.Law.Calls Sum.isRight (filled A x) M) ∧
  ∀ m, (∀ x, Common.Law.Calls Asked.isMask (A x) m) → ∀ x, Common.Law.Calls masks₅ (toModel K (mute K (filled A)) x) m
/-- **Prover and verifier call what the crate's verifier reads**, on almost each table of streams. They do not call the pool's tree. -/
def Rereads : Prop := ∀ Y : Setup, ∀ᵐ h ∂streams, ∀ g : Y.Tables,
  Argument.ReadsArgument (curry h) (naming Y) (argued (reread h g)) ∧ (Y.Drawn g → Y.Drawn (reread h g))
/-- **Masks of 80 bits give way to uniform masks**, at each order a up to 2^14, for m calls of masks and M other moves. -/
def Unbiased : Prop := ∀ (Y : Setup) (B : Common.Threshold.Adversary Y.S _) (m M : ℕ) (a : ℝ), Y.ρ ∈ rows → 1 < a → a ≤ 2 ^ 14 →
  (∀ x, Common.Law.Calls masks₅ (B x) m ∧ Common.Law.Calls (!·.isOracle) (B x) M) →
  Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) B ≤ Real.exp ((m + 19 * M) * a / 2 ^ (108.8 : ℝ)) *
    Y.model.adv (.random (Streams.oracles Y.N)) Y.C (Y.model.unapproved 0) B ^ (1 - 1 / a)

end Refine.Glaze.Play
