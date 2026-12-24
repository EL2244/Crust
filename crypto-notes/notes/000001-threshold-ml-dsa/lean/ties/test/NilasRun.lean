import Replay
import Rust.Nilas.Funs
import Rust.NilasHash.Funs
/-! The translated crate nilas on the first run of code/nilas/vectors/nilas.txt: key generation at 2 of 3 and two
signatures, with the translated hashes and ML-DSA as outside calls. -/
open Aeneas Aeneas.Std Replay nilas

instance : Ext := ⟨nilas_hash.ext.keygen, nilas_hash.ext.sign, nilas_hash.ext.verify, nilas_hash.ext.verify_stock, nilas_hash.hash.h,
  nilas_hash.hash.g_mod_q, nilas_hash.hash.g, nilas_hash.hash.matrix⟩

def filled (b : UInt8) : Std.Array U8 32#usize := .repeat _ (byte b)
def digest (b : Slice U8) : Play ByteArray :=
  ofArray <$> call (mldsa.keccak.Xof.shake256 >>= (·.with b) >>= (·.digest32))
def parties : List Nat := [1, 3]
def show_ (label : String) (replies : List (alloc.vec.Vec U8)) : Play Unit :=
  (parties.zip replies).forM fun (i, r) => expect s!"{label} {i}" (ofVec r)
/-- One step of each party, which changes its state. -/
def each {σ α β ε} (what : String) (states : List σ) (args : List α) (f : σ → α → Result (core.result.Result β ε × σ)) :
    Play (List β × List σ) :=
  List.unzip <$> (states.zip args).mapM fun (s, a) => do let (r, s) ← call (f s a); return (← unwrap what r, s)

def session : Play Unit := do
  let ids ← [1, 2, 3].mapM fun i => do
    given "keygen" (← call (certificate.Identity.from_seed .MlDsa65 (array _ (← input s!"identity seed {i}"))))
  let keys ← call (list.List.encode .MlDsa65 2#usize 1000#u64 (sliceOf (ids.map (·.public))))
  expect "list head" ((ofVec keys).extract 0 11)
  let group ← must "group" (list.Group.new keys.deref (filled 9))
  expect "list hash" (ofArray group.list.hash)
  expect "rho" (ofArray group.basis.rho)
  let terms : certificate.Terms := ⟨100#u64, 200#u64, vec "note".toUTF8⟩
  expect "terms" (ofVec (← call terms.encode))
  let signers := slice ⟨#[1, 3]⟩
  let (offers, sent) ← List.unzip <$> parties.mapM fun i => do
    let seed ← input s!"share seed {i}"
    must "offer" (party.Offer.new group (byte i.toUInt8) (array _ seed) (array _ (← input s!"lasting {i}")))
  show_ "offer" sent
  let (opening, request) ← must "opening" (coordinator.Opening.new group signers (sliceOf sent) (filled 1) terms)
  expect "open request" (ofVec request)
  let (opened, openings) ← List.unzip <$> offers.mapM fun o => must "open" (o.open group request.deref terms)
  show_ "share opening" openings
  let (key, request) ← must "finish" (opening.finish group (sliceOf openings))
  expect "public key" (ofVec key.pk)
  let (states, statements) ← List.unzip <$> opened.mapM fun o => must "finish" (o.finish group request.deref)
  expect "statement digest" (← digest (← given "statement" statements.head?).bytes.deref)
  let vouches ← (statements.zip (ids.eraseIdx 1)).mapM fun (s, id) => must "vouch" (s.vouch group id (filled 0))
  expect "certificate with zero rnd digest" (← digest (← must "certificate" (key.certificate group (sliceOf vouches))).deref)
  let mut key := key
  let mut states := states
  for k in [0, 1] do
    let ctx := slice (← input "context")
    let message := slice (← input "message")
    let seeds ← parties.mapM fun i => input s!"nonce seed {k} {i}"
    let (made, next) ← each "commit" states seeds fun s seed => s.commit group (array _ seed)
    show_ "commitment" (made.map (·.2))
    let (session, request) ← must "reveal" (key.reveal group (sliceOf (made.map (·.2))) (filled (2 + k.toUInt8)) ctx message)
    expect "reveal request" (ofVec request)
    let (bound, next) ← each "reveal" next (made.map (·.1)) fun s y => s.reveal group y request.deref ctx message
    show_ "nonce opening" (bound.map (·.2))
    let (asked, request) ← must "answer" (session.answer group key (sliceOf (bound.map (·.2))))
    let (responses, next) ← each "answer" next (bound.map (·.1)) fun s b => s.answer group b request.deref
    show_ "response" responses
    let (signature, after) ← call (key.combine group asked (sliceOf responses))
    let signature ← given "combine" (← unwrap "combine" signature)
    expect "signature" (ofVec signature)
    unless ← call (mldsa.verify.verify .MlDsa65 key.pk.deref ctx message signature.deref) do throw "Verify refused"
    key := after
    states := next

def main (args : List String) : IO UInt32 := play session args
