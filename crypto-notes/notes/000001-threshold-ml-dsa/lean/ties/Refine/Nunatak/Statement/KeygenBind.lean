import Refine.Nunatak.Statement.Import
/-!
# The calls that bind key generation to its run

A party starts as a Listed, which holds the three identity keys that its own seed read, and gives them to round 1 (Listing).
The calls new, import and bind of Keygen are private, and BindCalls speaks of this bind. That a caller has no other way to round 1
is Rust's privacy, which the translation does not see.
Rounds 0 and 1 have no pair key, so nothing of the crate tags them. Round 1 is bind: the party takes its step, hashes the
roles, the three identity keys and the three broadcasts of round 0 as it heard them, and sends a head with its number and this
digest before its ciphertexts. The caller authenticates that reply whole. Round 2 is checked, which refuses a reply of another
length (Malformed) or with another head than its sender's number and the party's own digest (Order), and else takes its step on
the ciphertexts. round refuses steps 1 and 2. The steps are those of advance, which Statement.Keygen and Statement.Import tie.
Equal digests come from equal bytes of the roles, keys and broadcasts, or from a collision of the hash (Names), which is any
function here and SHA3-512 by Statement.KeygenBodies. The byte names the roles, and is never the import's 0 (Apart). Identity keys have under
2^30 bytes. sid gives none on the states before round 2 (Late), which no public call can ask, and then the run's name unless that is zero. The caller's authentication is not in the crate, and no claim here covers it.
-/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable (H : Hashes)
/-- What the digest of a run hashes: the label, the byte of the roles (0 for an import), each key after its length, and the
three broadcasts of round 0. -/
def runInput (b : ℕ) (keys heard : Party → Bytes) : Bytes :=
  ascii "nunatak/keygen-run" ++ [.ofNat 256 b] ++ (List.finRange 3).flatMap (fun p => le 8 (keys p).length ++ keys p) ++
    (List.finRange 3).flatMap heard
/-- The byte of the roles in a generation. -/
def roleByte (ρ : Roles) : ℕ := 3 * ρ 0 + ρ 1
/-- The digest of the run as the state st heard it. -/
def digestOf (b : ℕ) (keys : Party → Bytes) (st : State H) : Bytes :=
  H.sha (runInput b keys fun p => helloBytes H ((st.heard₀ p).getD default))
/-- The head of party p's reply of round 1. -/
def headOf (p : Party) (d : Bytes) : Bytes := ascii "nunatak/keygen-bound" ++ [.ofNat 256 p] ++ d
/-- The test of the reply x of party p, which holds n bytes of ciphertexts, against the digest d. -/
def named (p : Party) (n : ℕ) (d x : Bytes) : Except Abort Unit :=
  if x.length ≠ 85 + n then .error .Malformed else if x.take 85 = headOf p d then .ok () else .error .Order
/-- The two other parties, in increasing order. -/
def lower (p : Party) : Party := if p = 0 then 1 else 0
def higher (p : Party) : Party := if p = 2 then 1 else 2
/-- The input of round 2 that two replies give party p, once both pass. -/
def unbound (p : Party) (d x y : Bytes) : Except Abort Bytes := do
  named (lower p) ((lower p).val * 1568) d x
  named (higher p) ((higher p).val * 1568) d y
  pure (2 :: (x.drop 85 ++ y.drop 85))
/-- **The four calls**, for a relation At between a Keygen and a state, the step of that state on an input, the last stage
and the byte of the roles. -/
structure BindCalls [nunatak.Ext] (At : nunatak.keygen.Keygen → State H → Prop)
    (step : nunatak.keygen.Keygen → State H → Bytes → Except Abort (Outbox field (kem H) × State H)) (last : ℕ)
    (b : State H → ℕ) : Prop where
  round : ∀ x st incoming, At x st → nunatak.keygen.Keygen.round x incoming ⦃ r =>
    Gives r (if st.stage = 1 ∨ st.stage = 2 ∨ st.stage = last then .error .Order else step x st (bytes incoming.val)) fun y z =>
      At y.1 z.2 ∧ bytes y.2.val = sealed H z.2 st.stage z.1 ⦄
  bind : ∀ x st keys incoming, At x st → (∀ p, (identityKeys keys p).length < 2 ^ 30) → nunatak.keygen.Keygen.bind x keys incoming ⦃ r =>
    Gives r (if st.stage ≠ 1 then .error .Order else if ¬ Distinct (identityKeys keys) then .error .Malformed
      else step x st (bytes incoming.val)) fun y z => At y.1.state z.2 ∧ z.2.stage = 2 ∧
        bytes y.1.digest.val = digestOf H (b st) (identityKeys keys) z.2 ∧
        bytes y.2.val = headOf st.me (bytes y.1.digest.val) ++ sealed H z.2 1 z.1 ⦄
  checked : ∀ (y : nunatak.keygen.Bound) st first second, At y.state st → st.stage = 2 →
    nunatak.keygen.Bound.checked y first second ⦃ r =>
      Gives r (unbound st.me (bytes y.digest.val) (bytes first.val) (bytes second.val) >>= step y.state st) fun y' z =>
        At y'.1 z.2 ∧ bytes y'.2.val = sealed H z.2 2 z.1 ⦄
  sid : ∀ x st, At x st → 3 ≤ st.stage → nunatak.keygen.Keygen.impl.sid x ⦃ r =>
    r.map (bytes ·.val) = if str64 st.sid = List.replicate 64 0 then none else some (str64 st.sid) ⦄
/-- **The input of the digest names the run**: the byte of the roles, the keys and the broadcasts. -/
def Names : Prop := ∀ (b b' : ℕ) (keys keys' : Party → Bytes) (hs hs' : Party → Hello (kem H)), b < 256 → b' < 256 →
  (∀ p, (keys p).length < 2 ^ 30 ∧ (keys' p).length < 2 ^ 30) →
  (∀ p : Party, (hs p).2.length = 2 - p.val ∧ (hs' p).2.length = 2 - p.val) →
  runInput b keys (helloBytes H <| hs ·) = runInput b' keys' (helloBytes H <| hs' ·) → b = b' ∧ keys = keys' ∧ hs = hs'
/-- relay on the replies of round r, and then the rest on the inputs that it gives. -/
def relayThen [nunatak.Ext] {α : Type} (job : nunatak.keygen.Job) (r : ℕ) (replies : List (alloc.vec.Vec U8))
    (rest : List (alloc.vec.Vec U8) → Result (Option α)) : Result (Option α) := do
  let v ← vecOf replies
  let next ← nunatak.keygen.relay job ⟨BitVec.ofNat _ r⟩ (alloc.vec.Vec.deref v)
  match next with
  | .Ok next => rest next.val
  | .Err _ => ok none
/-- A call f on each item, and then the rest if no call refuses. -/
def eachThen {α β γ : Type} (l : List α) (f : α → Result (core.result.Result β Abort)) (rest : List β → Result (Option γ)) :
    Result (Option γ) := do
  let rs ← l.mapM f
  match allOk rs with
  | some ys => rest ys
  | none => ok none
/-- Three parties on the public calls, from the states xs on the list keys: round 0, relay, bind, checked on the others' replies,
and then round and relay up to last, and finish. -/
def inPublic [nunatak.Ext] (job : nunatak.keygen.Job) (last : ℕ) (keys : Std.Array (alloc.vec.Vec U8) 3#usize)
    (xs : List nunatak.keygen.Keygen) : Result (Option (List nunatak.keygen.Share)) :=
  eachThen xs (fun x => nunatak.keygen.Listed.round ⟨x, keys⟩ (alloc.vec.Vec.deref (alloc.vec.Vec.new U8))) fun ys =>
  relayThen job 0 (ys.map (·.2)) fun ins =>
  eachThen ((ys.map (·.1)).zip ins) (fun y => nunatak.keygen.Listed.bind y.1 (alloc.vec.Vec.deref y.2)) fun bs =>
  let reply (p : Party) := alloc.vec.Vec.deref ((bs.map (·.2))[p.val]!)
  eachThen ((bs.map (·.1)).zip (List.finRange 3))
    (fun y => nunatak.keygen.Bound.checked y.1 (reply (lower y.2)) (reply (higher y.2))) fun zs =>
  relayThen job 2 (zs.map (·.2)) (togetherBy nunatak.keygen.Keygen.round job last (last - 2) (zs.map (·.1)))
/-- **The public calls run as advance does.** Under distinct keys, if ML-KEM takes the parties' keys and decapsulation gives the encapsulated secret, three
honest parties end with the shares that Completes and
ImportCompletes describe. -/
def Drives [nunatak.Ext] : Prop := ∀ (own : Party → Bytes) (x : Party → nunatak.keygen.Keygen) (fresh : Party → Str32) keys,
  Distinct (identityKeys keys) → (∀ p, (identityKeys keys p).length < 2 ^ 30) → KemAgrees H own →
  (∀ roles ρ, IsRoles roles ρ → (∀ p, Holds H (own p) (x p) (.init p ρ (fresh p))) →
    inPublic (.Generate roles) 8 keys (.ofFn x) = together (.Generate roles) 9 (.ofFn x) (List.replicate 3 (alloc.vec.Vec.new U8))) ∧
  ∀ K : Dealing, tOf (expandA K.rho) (∑ p, K.piece p) = K.t → (∀ p, HoldsImport H (own p) K (x p) (.init p (.refl _) (fresh p))) →
    inPublic .Import 3 keys (.ofFn x) = togetherTo .Import 3 4 (.ofFn x) (List.replicate 3 (alloc.vec.Vec.new U8))
/-- **The binding of a run**, in key generation and in an import. -/
def Bound : Prop := Words64 → ∀ [nunatak.Ext] (H : Hashes), Runs H →
  (∀ own, BindCalls H (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles) ∧
  (∀ own K, BindCalls H (HoldsImport H own K) (fun _ st => importNext H own K st) 4 fun _ => 0) ∧ Names H ∧ Drives H
/-- **The input of a generation's digest names its roles, and is no import's.** The byte of the roles is never the import's 0. -/
def Apart : Prop := ∀ (H : Hashes) (ρ : Roles) (keys keys' : Party → Bytes) (hs hs' : Party → Hello (kem H)),
  (∀ p, (keys p).length < 2 ^ 30 ∧ (keys' p).length < 2 ^ 30) →
  (∀ p : Party, (hs p).2.length = 2 - p.val ∧ (hs' p).2.length = 2 - p.val) →
  let input := runInput (roleByte ρ) keys (helloBytes H <| hs ·)
  input ≠ runInput 0 keys' (helloBytes H <| hs' ·) ∧
    ∀ ρ', input = runInput (roleByte ρ') keys' (helloBytes H <| hs' ·) → ρ = ρ' ∧ keys = keys' ∧ hs = hs'
/-- sid gives none. -/
def Unnamed [nunatak.Ext] (x : nunatak.keygen.Keygen) : Prop := nunatak.keygen.Keygen.impl.sid x = ok none
/-- **No sid before round 2 has run.** new and import start with none, and round 0 and bind keep it so. -/
def Late : Prop := Words64 → ∀ [nunatak.Ext] (H : Hashes), Runs H →
  (∀ party roles keys seed identity clock y,
    nunatak.keygen.Listed.new party roles keys seed identity clock = ok (some y) → Unnamed y.state) ∧
  (∀ party dealt keys seed identity clock y,
    nunatak.keygen.Listed.import party dealt keys seed identity clock = ok (.Ok y) → Unnamed y.state) ∧
  ∀ own x st, (Holds H own x st ∨ ∃ K, HoldsImport H own K x st) → Unnamed x →
    (∀ incoming y, st.stage = 0 → nunatak.keygen.Keygen.round x incoming = ok (.Ok y) → Unnamed y.1) ∧
    ∀ keys incoming y, nunatak.keygen.Keygen.bind x keys incoming = ok (.Ok y) → Unnamed y.1.state

/-! ## The list in the own seed -/

/-- What a party hashes for its own seed: the label, the fresh seed, the byte of the roles (0 for an import), its number, and each
key after its length. -/
def ownInput (seed : Bytes) (b : ℕ) (p : Party) (keys : Party → Bytes) : Bytes :=
  label "identity" ++ seed ++ [.ofNat 256 b, .ofNat 256 p] ++ (List.finRange 3).flatMap fun j => le 8 (keys j).length ++ keys j
/-- The own seed, under the secret of the party's identity. -/
def ownSeed (identity seed : Bytes) (b : ℕ) (p : Party) (keys : Party → Bytes) : Bytes :=
  (H.digest identity (ownInput seed b p keys)).take 32
/-- **The calls of Listed.** new and import form the own seed from the job and the list and keep the list, round 0 keeps it, and
bind takes it. -/
structure Lists [nunatak.Ext] : Prop where
  new : ∀ party roles keys seed identity clock, (∀ p, (identityKeys keys p).length < 2 ^ 30) →
    nunatak.keygen.Listed.new party roles keys seed identity clock ⦃ r => match r with
    | none => ¬ (party.val < 3 ∧ ∃ ρ, IsRoles roles ρ)
    | some y => ∃ (p : Party) (ρ : Roles), party.val = p ∧ IsRoles roles ρ ∧ y.keys = keys ∧
        let own := ownSeed H (bytes identity.val) (bytes seed.val) (roleByte ρ) p (identityKeys keys)
        Holds H own y.state (.init p ρ (freshOf H own clock.val)) ⦄
  start : ∀ party (dealt : Slice U8) keys seed identity clock, (∀ p, (identityKeys keys p).length < 2 ^ 30) →
    nunatak.keygen.Listed.import party dealt keys seed identity clock ⦃ r => match r with
    | .Err e => e = .Malformed ∧ ¬ ∃ (p : Party) (K : Dealing), party.val = p ∧ bytes dealt.val = K.handed H p
    | .Ok y => ∃ (p : Party) (K : Dealing), party.val = p ∧ bytes dealt.val = K.handed H p ∧ y.keys = keys ∧
        let own := ownSeed H (bytes identity.val) (bytes seed.val) 0 p (identityKeys keys)
        HoldsImport H own K y.state (.init p (.refl _) (freshOf H own clock.val)) ⦄
  round : ∀ (y : nunatak.keygen.Listed) incoming r, nunatak.keygen.Keygen.round y.state incoming = ok r →
    nunatak.keygen.Listed.round y incoming = ok (match r with
      | .Ok z => .Ok (⟨z.1, y.keys⟩, z.2)
      | .Err e => .Err e)
  bind : ∀ (y : nunatak.keygen.Listed) incoming,
    nunatak.keygen.Listed.bind y incoming = nunatak.keygen.Keygen.bind y.state y.keys incoming
/-- **The input of the own seed fixes its four fields**: the fresh seed, the byte of the roles, the number and the keys. The byte
names the roles, and is never the import's 0. The input does not read the dealing of an import. -/
def NamesJob : Prop := (∀ ρ, 0 < roleByte ρ ∧ roleByte ρ < 256 ∧ ∀ ρ', roleByte ρ = roleByte ρ' → ρ = ρ') ∧
  ∀ (seed seed' : Bytes) (b b' : ℕ) (p p' : Party) (keys keys' : Party → Bytes), seed.length = seed'.length → b < 256 → b' < 256 → (∀ j, (keys j).length < 2 ^ 30 ∧ (keys' j).length < 2 ^ 30) →
  ownInput seed b p keys = ownInput seed' b' p' keys' → seed = seed' ∧ b = b' ∧ p = p' ∧ keys = keys'
/-- **The starts hash job and list into the own seed, and round 1 takes that list.** No claim says that other inputs give another
seed, and none covers copies of a party, for which this rule is made. -/
def Listing : Prop := (Words64 → ∀ [nunatak.Ext] (H : Hashes), Runs H → Lists H) ∧ NamesJob

end Refine.Nunatak.Keygen
