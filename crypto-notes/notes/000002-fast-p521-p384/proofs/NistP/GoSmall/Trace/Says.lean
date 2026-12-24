import NistP.GoSmall.Trace.Ideal
import NistP.GoSmall.Check.TraceSecret
import NistP.GoSmall.Check.TraceExpect
import NistP.GoSmall.Check.SsaRun
/-! # The statements -/
namespace NistP.GoSmall.Trace
open Classical Ssa

/-! ## On the parts -/

/-- The last loop of VerifyRaw has no bound in the text, so checks are read 20 forks deep (Follows.same: another number gives no other result), all else to the end.
The tree has the calls of the entry `main`, and these are all good. -/
def Ssa.Source.Tree (files : Source) (F : Forms) (main : String) (t : Tree) : Prop :=
  Follows (link F.prims files.whole files.package) (if main ∈ ["verify", "verifyOnce", "verifyDER", "verifyDEROnce", "wholeVerify", "wholeVerifyOnce"] then some 20 else none) (start files.package ("main_" ++ main)) t ∧ t.calls.all files.good

variable (C : Curve) (R : ℕ) (files : Source) (F : Forms) (U : Use)

/-- The inputs from `a` on are the tables of `P`, at scale `E`. -/
def HasTables (ι : ℕ → List ℕ) (a secret : ℕ) (E : C.F) (P : C.Point) : Prop :=
  ∃ t, Tables U.shape E P t ∧ ∀ m < U.shape.count, ι (a + m) = tableOf secret (U.len m) (t.getD m [])

/-- Input `b` is the head: a table with 2P at scale `E`, and E² and E³. -/
def HasHead (ι : ℕ → List ℕ) (b : ℕ) (E : C.F) (P : C.Point) : Prop := ∃ h, Starts E P h ∧ ι b = tableOf 0 U.headLen [h.1, h.2]
/-- The comb of G. -/
def HasBase (ι : ℕ → List ℕ) (secret : ℕ) : Prop := HasTables C U ι U.first secret 1 C.G ∧ HasHead C U ι U.head 1 C.G
def Use.base (U : Use) : List ℕ := U.head :: U.tables U.first

/-- The inputs from `a` on are the bytes `b`. -/
def Holding (ι : ℕ → List ℕ) (a : ℕ) (b : Bytes) : Prop := ∀ i (hi : i < b.length), ι (a + i) = [b[i].toNat]
def span (a n : ℕ) : List ℕ := (List.range n).map (a + ·)

/-- `main` is read, and over primitives that meet their contracts it gives a result with the property `Q`. -/
def Reads (D : Ideal) (main : String) (keep out : List Src) (inputs : List ℕ) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  ∃ t, files.Tree F main t ∧ ∀ I : Impl C.p, I.toLayout = F.layout → Gives I D t keep out inputs ι Q

/-- For digests of up to 128 bytes, and the combs that `newComb` makes of `G` and of the key. -/
def Verifies : Prop :=
  ∀ Q ≠ 0, ∀ (digest sig : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes sig → ι 6 = bytes (C.encodeU Q) → ι 999 = [] → HasBase C U ι 0 → HasTables C U ι 200 0 1 Q → HasHead C U ι 310 1 Q →
    Reads C files F (ideal C R Q ⟨U.shape, none⟩) "verify" U.keep U.keep ([0, 1, 6, 310, 999] ++ U.base ++ U.tables 200) ι
      (· = [[if digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C Q digest sig then 1 else 0]])

/-- The point of the curve whose uncompressed form is q, or else zero. -/
noncomputable def pointOf (q : Bytes) : C.Point := if h : ∃ P ≠ 0, q = C.encodeU P then h.choose else 0

/-- `VerifyBytes`, in a workspace for the use `once`: what is not a point of the curve is refused. -/
def VerifiesOnce (once : Use) : Prop :=
  ∀ (q digest sig : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes sig → ι 6 = bytes q → ι 999 = [] → HasBase C U ι 0 →
    Reads C files F (ideal C R (pointOf C q) ⟨U.shape, once.shape⟩) "verifyOnce" once.keep once.keep ([0, 1, 6, 999] ++ U.base) ι
      (· = [[if pointOf C q ≠ 0 ∧ digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C (pointOf C q) digest sig then 1 else 0]])

/-- The forks of `point`, on an encoding and on G's. -/
def decoding : List String := ["", "", "", "!"]
def checking : List String := ["", "!"]

/-- The result is the signature and no error, or nil and an error, and this only if the nonce is out of range or gives no signature. -/
def Signs : Prop :=
  (∃ t, files.Tree F "sign" t ∧ t.steady ["modulus.inRange", "|"]) ∧
  ∀ (nonce e d : ℕ) (key : C.S) ι, ι 0 = [nonce] → ι 1 = [e] → ι 2 = [d] → ι 999 = [] → e < C.n → d < C.n → (d : C.S) = key * R → HasBase C U ι 1 →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "sign" U.keep U.keep ([0, 1, 2, 999] ++ U.base) ι fun out =>
      (∃ r σ, r < C.n ∧ σ < C.n ∧ 0 < nonce ∧ nonce < C.n ∧ C.EcdsaSigns key nonce e r σ ∧
          out = [2 * C.bytes] :: (beBytes C.bytes r ++ beBytes C.bytes σ).map ([·.toNat]) ++ [[0]]) ∨
        out = [[0], [1]] ∧ ¬ (0 < nonce ∧ nonce < C.n ∧ ∃ r σ, C.EcdsaSigns key nonce e r σ)

/-- What the entries return of the digits, to show them cleared. -/
def cleared : List (List ℕ) := [256] :: .replicate 256 [0]

/-- From a workspace that is clear, `signWith` leaves it so, whatever it returns. -/
def SignClears : Prop :=
  ∀ (nonce e d : ℕ) ι, ι 0 = [nonce] → ι 1 = [e] → ι 2 = [d] → ι 999 = [] → e < C.n → d < C.n → HasBase C U ι 1 →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "signClears" U.keep U.wiped ([0, 1, 2, 999] ++ U.base) ι (· = cleared)

/-- The shared secret for the peer `P`; afterwards the elements of the workspace stand for zero and the digits are zero. -/
def Shares : Prop :=
  (∃ t, files.Tree F "ecdhKept" t ∧ t.steady ["words.isZero"]) ∧
  ∀ P ≠ 0, ∀ E : C.F, E ≠ 0 → ∀ (d : Bytes) ι, ι 0 = bytes d → ι 999 = [] → d.length = C.bytes → 0 < beNat d → beNat d < C.n → HasTables C U ι 200 1 E P → HasHead C U ι 310 E P →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "ecdhKept" U.keep U.wiped ([0, 310, 999] ++ U.tables 200) ι fun out => ∃ x : C.F, C.EcdhSecret (beNat d : ℕ) P x ∧
      out = [C.bytes] :: (beBytes C.bytes x.val).map ([·.toNat]) ++ [0] :: cleared

/-- The same for a peer that is seen once, whatever bytes are drawn for the random scale.  `wiped` has the table too. -/
def SharesOnce : Prop :=
  (∃ t, files.Tree F "ecdhOnce" t ∧ t.discreet F.layout (0 :: span 500 32) (decoding ++ ["words.isZero"])) ∧
  ∀ P ≠ 0, ∀ (d random : Bytes) ι, random.length = 32 → ι 0 = bytes d → ι 6 = bytes (C.encodeU P) → ι 999 = [] → Holding ι 500 random → d.length = C.bytes → 0 < beNat d → beNat d < C.n →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "ecdhOnce" U.keep U.wiped ([0, 6, 999] ++ span 500 32) ι fun out => ∃ x : C.F, C.EcdhSecret (beNat d : ℕ) P x ∧
      out = [C.bytes] :: (beBytes C.bytes x.val).map ([·.toNat]) ++ [0] :: cleared

def MakesPoint : Prop :=
  (∃ t, files.Tree F "point" t ∧ t.steady []) ∧
  ∀ (d : Bytes) ι, ι 0 = bytes d → ι 999 = [] → d.length = C.bytes → 0 < beNat d → beNat d < C.n → HasBase C U ι 1 →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "point" U.keep U.wiped (0 :: 999 :: U.base) ι
      (· = [1 + 2 * C.bytes] :: (C.encodeU (((beNat d : ℕ) : C.S) • C.G)).map ([·.toNat]) ++ cleared)

/-- A private key of another length is refused. -/
def Parses : Prop := ∀ (d : Bytes) ι, ι 0 = bytes d → d.length ≠ C.bytes → Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "parse" [] [] [0] ι (· = [[1]])

/-- What an entry returns of a comb of P at scale E. -/
def IsComb (secret : ℕ) (E : C.F) (P : C.Point) (out : List (List ℕ)) : Prop :=
  out[0]? = some [U.entry] ∧ out[2]? = some [U.shape.count] ∧ out.length = U.shape.count + 3 ∧ HasHead C U (out.getD · []) 1 E P ∧ HasTables C U (out.getD · []) 3 secret E P

/-- `newComb`; if `blind`, with a random scale, on which the calls do not depend. -/
def MakesTables (main : String) (secret : ℕ) (blind : Bool) : Prop :=
  (∃ t, files.Tree F main t ∧ t.discreet F.layout [7] decoding) ∧
  ∀ P ≠ 0, ∀ (a : ℕ) ι, 0 < a → a < C.p → ι 6 = bytes (C.encodeU P) → ι 7 = [a] → ι 999 = [] →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main U.both U.both [6, 7, 999] ι (IsComb C U secret (if blind then a else 1) P)

/-- `seen`; for secret scalars the calls do not depend on the random scale. -/
def Sees (main : String) (secret : ℕ) : Prop :=
  (∃ t, files.Tree F main t ∧ t.discreet F.layout [7] decoding) ∧
  ∀ P ≠ 0, ∀ (a : ℕ) ι, 0 < a → a < C.p → ι 6 = bytes (C.encodeU P) → ι 7 = [a] → ι 999 = [] →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main U.keep U.keep [6, 7, 999] ι fun out =>
      ∃ E ≠ 0, ∃ h, Starts E P h ∧ out.take 7 = [[U.entry], [4], [h.1.1.val], [h.1.2.val], [h.2.1.val], [h.2.2.val], [1]] ∧ out.length = 8 ∧ HasTables C U (out.getD · []) 7 secret E P

/-- The first candidate of RFC 6979, section 3.2, with further bytes as in section 3.6. -/
def candidate (h d : ℕ) (digest further : Bytes) : ℕ :=
  let s := Exec.Rfc6979.initWith C.toParams (Api.hmacSha h) h d digest further
  Exec.bits2int C.toParams (Exec.Rfc6979.draw (Api.hmacSha h) s.K ((C.bits + 8 * h - 1) / (8 * h)) s.V).1

/-- The generator is zero again. -/
def MakesNonce (h : ℕ) : Prop :=
  (∃ t, files.Tree F "nonce" t ∧ t.steady []) ∧
  ∀ (d : ℕ) (digest further : Bytes) ι, further.length = 32 → ι 0 = [Exec.bits2int C.toParams digest % C.n] → ι 999 = [] →
    Holding ι 400 (beBytes C.bytes d) → Holding ι 500 further →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "nonce" [] [] ([0, 999] ++ span 400 C.bytes ++ span 500 32) ι
      (· = [candidate C h d digest further] :: [2] :: [204, 204, 204, 64, 64, 176, 264].flatMap fun n => [n] :: .replicate n [0])

/-! ## On the exported functions, from the keys as they are handed in; G's tables are made on the way -/
variable (plain : Source) (h : ℕ)

/-- `NewPublicKey`, then `VerifyRaw`; or the function `VerifyRaw`, which returns no error.  `refused`: crypto/ecdsa refuses the key, whose X and Y are not nil. -/
def Checks (main : String) (error : Bool) (once : Option Use := none) : Prop :=
  ∀ Q ≠ 0, ∀ (refused : Bool) (digest sig : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes sig → ι 5 = [refused.toNat] →
    (¬ refused → ι 6 = bytes (C.encodeU Q)) → ι 999 = [] → Reads C files F (ideal C R Q ⟨U.shape, once.map (·.shape)⟩) main (once.getD U).both (once.getD U).both [0, 1, 5, 6, 999] ι
      (· = [if ¬ refused ∧ digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C Q digest sig then 1 else 0] :: if error then [[refused.toNat]] else [])

/-- `ParsePrivateKey`, then `SignRaw`; a workspace that was clear is clear again. -/
def SignsDigests : Prop :=
  (∃ t, plain.Tree F "wholeSign" t ∧ t.steady ["modulus.inRange", "len", "modulus.inRange", "|"]) ∧
  ∀ d < 256 ^ C.bytes, ∀ (digest random : Bytes) ι, digest.length ≤ 128 → random.length = 32 → ι 0 = bytes digest → ι 999 = [] →
    Holding ι 400 (beBytes C.bytes d) → Holding ι 500 random →
    let good (r σ : C.S) := (0 < d ∧ d < C.n) ∧ digest ≠ [] ∧ (0 < candidate C h d digest random ∧ candidate C h d digest random < C.n) ∧
      C.EcdsaSigns d (candidate C h d digest random) (Exec.bits2int C.toParams digest : ℕ) r σ
    ∀ e ∈ [("wholeSign", U.both), ("wholeSignClears", U.clean)], Reads C files F (ideal C R 0 ⟨U.shape, none⟩) e.1 U.both e.2 ([0, 999] ++ span 400 C.bytes ++ span 500 32) ι fun out =>
      (∃ r < C.n, ∃ σ < C.n, good r σ ∧ out = [2 * C.bytes] :: (beBytes C.bytes r ++ beBytes C.bytes σ).map ([·.toNat]) ++ [[0]]) ∨ out = [[0], [1]] ∧ ¬ ∃ r σ, good r σ

/-- The method `VerifyASN1`, for all bytes in place of a signature. -/
def VerifiesDER : Prop :=
  ∀ Q ≠ 0, ∀ (digest der : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes der → ι 6 = bytes (C.encodeU Q) → ι 999 = [] → HasBase C U ι 0 → HasTables C U ι 200 0 1 Q → HasHead C U ι 310 1 Q →
    Reads C files F (ideal C R Q ⟨U.shape, none⟩) "verifyDER" U.keep U.keep ([0, 1, 6, 310, 999] ++ U.base ++ U.tables 200) ι
      (· = [[if digest ≠ [] ∧ ∃ r < C.n, ∃ σ < C.n, der = Der.signature r σ ∧ C.EcdsaValid Q (Exec.bits2int C.toParams digest : ℕ) r σ then 1 else 0]])

/-- The function `VerifyASN1`. -/
def ChecksDER (once : Use) : Prop :=
  ∀ Q ≠ 0, ∀ (refused : Bool) (digest der : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes der → ι 5 = [refused.toNat] → (¬ refused → ι 6 = bytes (C.encodeU Q)) → ι 999 = [] → HasBase C U ι 0 →
    Reads C files F (ideal C R Q ⟨U.shape, once.shape⟩) "verifyDEROnce" once.keep once.keep ([0, 1, 5, 6, 999] ++ U.base) ι
      (· = [[if ¬ refused ∧ digest ≠ [] ∧ ∃ r < C.n, ∃ σ < C.n, der = Der.signature r σ ∧ C.EcdsaValid Q (Exec.bits2int C.toParams digest : ℕ) r σ then 1 else 0]])

/-- `ParsePrivateKey`, then `Sign`: with a source of randomness and no options, or without one (`fixed`) for the curve's hash function.  The signature is public when it is encoded.
Neither key nor nonce reaches the pool of `newComb`; with `out` as `U.clean`, a workspace that was clear is clear again. -/
def SignsDER (fixed : Bool) (main : String) (out := U.both) : Prop :=
  (∃ t, files.Tree F main t ∧ (t.upTo ["writeDER", "bytes", "cut"]).steady ["modulus.inRange", "len", "modulus.inRange", "|"] ∧ t.spares U.room (.of (span 400 200))) ∧
  ∀ d < 256 ^ C.bytes, ∀ (digest random : Bytes) ι, digest.length ≤ 128 → random.length = (if fixed then 0 else 32) → ι 0 = bytes digest → ι 999 = [] →
    Holding ι 400 (beBytes C.bytes d) → Holding ι 500 random → HasBase C U ι 1 →
    let good (r σ : C.S) := (0 < d ∧ d < C.n) ∧ (if fixed then digest.length = h else digest ≠ []) ∧ (0 < candidate C h d digest random ∧ candidate C h d digest random < C.n) ∧
      C.EcdsaSigns d (candidate C h d digest random) (Exec.bits2int C.toParams digest : ℕ) r σ
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main U.both out ([0, 999] ++ U.base ++ span 400 C.bytes ++ span 500 32) ι fun out =>
      (∃ r < C.n, ∃ σ < C.n, good r σ ∧ out = [bytes (Der.signature r σ), [0]]) ∨ out = [[0], [1]] ∧ ¬ ∃ r σ, good r σ

/-- `Equal` is false for a key of another type or curve, and else compares the scalars. -/
def Compares : Prop :=
  (∃ t, files.Tree F "equal" t ∧ t.tells "words.isZero") ∧
  ∀ (a b : Bytes) ι, a.length = C.bytes → b.length = C.bytes → ι 0 = bytes a → ι 1 = bytes b →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "equal" [] [] [0, 1] ι (· = [[0], [0], [if a = b then 1 else 0]])

/-- `ParsePrivateKey`, then `ECDH`, or `NewPeer` and `ECDHWith`, whatever bytes are drawn for the random scale; these enter the tables.  With `out` as `U.clean`: a workspace that was clear is clear again. -/
def Exchanges (main : String) (out := U.both) : Prop :=
  (∃ t, files.Tree F main t ∧ t.discreet F.layout (span 400 C.bytes ++ span 500 32) ("modulus.inRange" :: decoding ++ ["words.isZero"]) ∧
    t.blinded F.layout ⟨.of (span 500 32), 0⟩) ∧
  ∀ d < 256 ^ C.bytes, ∀ P ≠ 0, ∀ (random : Bytes) ι, random.length = 32 → ι 6 = bytes (C.encodeU P) → ι 999 = [] → Holding ι 400 (beBytes C.bytes d) → Holding ι 500 random →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main U.both out ([6, 999] ++ span 400 C.bytes ++ span 500 32) ι fun out =>
      if 0 < d ∧ d < C.n then ∃ x : C.F, C.EcdhSecret d P x ∧ out = [C.bytes] :: (beBytes C.bytes x.val).map ([·.toNat]) ++ [[0]] else out = [[0], [1]]

/-- `ParsePrivateKey`, then `ECDHBytes`: what is not a point of the curve is refused. -/
def ExchangesBytes : Prop :=
  (∃ t, files.Tree F "wholeEcdhBytes" t ∧ t.discreet F.layout (span 400 C.bytes ++ span 500 32) ("modulus.inRange" :: decoding ++ ["words.isZero"]) ∧
    t.blinded F.layout ⟨.of (span 500 32), 0⟩) ∧
  ∀ d < 256 ^ C.bytes, ∀ (q random : Bytes) ι, random.length = 32 → ι 6 = bytes q → ι 999 = [] → Holding ι 400 (beBytes C.bytes d) → Holding ι 500 random →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "wholeEcdhBytes" U.both U.both ([6, 999] ++ span 400 C.bytes ++ span 500 32) ι fun out =>
      if (0 < d ∧ d < C.n) ∧ pointOf C q ≠ 0 then ∃ x : C.F, C.EcdhSecret d (pointOf C q) x ∧ out = [C.bytes] :: (beBytes C.bytes x.val).map ([·.toNat]) ++ [[0]] else out = [[0], [1]]

/-- `ParsePrivateKey`, then `PublicKey`: the bytes that crypto/ecdsa is given; or `PublicKeyBytes`. -/
def Publishes (main := "wholePublic") (out := U.both) : Prop :=
  (∃ t, files.Tree F main t ∧ t.discreet F.layout (span 400 C.bytes) (checking ++ ["modulus.inRange", "uint8"])) ∧
  ∀ d < 256 ^ C.bytes, ∀ ι, ι 999 = [] → Holding ι 400 (beBytes C.bytes d) →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main U.both out (999 :: span 400 C.bytes) ι
      (· = if 0 < d ∧ d < C.n then [1 + 2 * C.bytes] :: (C.encodeU ((d : C.S) • C.G)).map ([·.toNat]) else [[0]])

/-- The workspace in which `newComb` works is not cleared.  What follows from the key, or from the random bytes of a signature, does not reach it. -/
def Spares (once : Use) : Prop :=
  ∀ e ∈ [("wholeSign", U, 200), ("wholePublic", U, 100), ("wholePoint", U, 100), ("wholeEcdh", U, 100), ("wholeEcdhOnce", once, 100), ("wholeEcdhBytes", once, 100)],
    ∃ t, files.Tree F e.1 t ∧ t.spares e.2.1.room (.of (span 400 e.2.2))

/-- This and `Spares` rest on the statements above for the same entries, which show that no run reaches what is not followed.  Where a workspace is shown cleared, nothing is put into the cells that `wiped` and `clean` leave out: planes that the curve does not use, and gaps. -/
def Stays (once : Use) : Prop :=
  (∀ e ∈ [("signClears", U), ("ecdhKept", U), ("ecdhOnce", once), ("point", U), ("generate", U), ("generateReplaced", U)], ∃ t, files.Tree F e.1 t ∧ t.keeps F.layout (outside 0 e.2.size e.2.wiped)) ∧
  (∀ e ∈ ["signFixedClears", "signerClears"], ∃ t, files.Tree F e t ∧ t.keeps F.layout (outside U.room U.size U.clean)) ∧
  ∀ e ∈ [("wholeSignClears", U), ("wholeEcdhClears", U), ("wholeEcdhOnceClears", once), ("wholePublicClears", U), ("wholePointClears", U)],
    ∃ t, { files with whole := true }.Tree F e.1 t ∧ t.keeps F.layout (outside e.2.room e.2.size e.2.clean)

/-- Where a key is copied, it reaches no workspace of field elements. -/
def SparesAll : Prop := ∃ t, files.Tree F "copied" t ∧ t.spares (2 ^ 40) (.of (span 400 100))

/-- The scalar times R, what `Bytes` returns, no error, and the nonce that the key's saved states lead to. -/
def stored (digest further : Bytes) (d : ℕ) : List (List ℕ) :=
  [((d : C.S) * R).val] :: [C.bytes] :: (beBytes C.bytes d).map ([·.toNat]) ++ [[0], [candidate C h d digest further]]
def ForNonce (ι : ℕ → List ℕ) (digest further : Bytes) : Prop :=
  further.length = 32 ∧ ι 0 = [Exec.bits2int C.toParams digest % C.n] ∧ ι 999 = [] ∧ Holding ι 800 further

/-- `NewPrivateKey`, for a positive scalar of a length that the entry chooses. -/
def Copies (main : String) : Prop :=
  (∃ t, files.Tree F main t ∧ t.discreet F.layout (span 400 C.bytes ++ span 800 32) ["", "modulus.inRange"]) ∧
  ∀ d < 256 ^ C.bytes, ∀ (refused : Bool) ι digest further, ForNonce C ι digest further → ι 5 = [refused.toNat] → (¬ refused → Holding ι 400 (beBytes C.bytes d)) →
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main [] [] ([0, 5, 999] ++ span 400 C.bytes ++ span 800 32) ι
      (· = if ¬ refused ∧ 0 < d ∧ d < C.n then stored C R h digest further d else [[0], [0], [1], [0]])

/-- `NewPrivateKey` refuses the scalar of the entry, which is negative, zero or longer than the order. -/
def RefusesKey (main : String) : Prop :=
  ∀ (refused : Bool) ι, ι 5 = [refused.toNat] → Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main [] [] [5, 6] ι (· = [[0], [0], [1], [0]])

/-- `GenerateKey` keeps the first draw whose low bits are in [1, n − 1]; three draws are followed.  It has the encoding of [d]G, and the workspace is clear. -/
def Generates (main : String) : Prop :=
  (∃ t, files.Tree F main t ∧ t.draws 3) ∧
  ∀ (draw : ℕ → Bytes) ι digest further, ForNonce C ι digest further → HasBase C U ι 1 → (∀ j < 3, (draw j).length = C.bytes ∧ Holding ι (500 + 100 * j) (draw j)) →
    let d (j : ℕ) := beNat (draw j) % 2 ^ C.bits
    ∀ j < 3, (0 < d j ∧ d j < C.n) → (∀ i < j, ¬ (0 < d i ∧ d i < C.n)) →
      Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main U.keep U.wiped ([0, 999] ++ U.base ++ span 500 C.bytes ++ span 600 C.bytes ++ span 700 C.bytes ++ span 800 32) ι
        (· = stored C R h digest further (d j) ++ [1 + 2 * C.bytes] :: (C.encodeU ((d j : C.S) • C.G)).map ([·.toNat]))

/-- Ten ways to hand in a key on P-256, or a peer on the other curve, end in a refusal. -/
def Refuses : Prop := ∀ ι, Reads C files F (ideal C R 0 ⟨U.shape, none⟩) "others" [] [] [0, 1, 5, 6] ι (· = .replicate 10 [1])

end NistP.GoSmall.Trace
