import Refine.Graupel.Statement.Coordinator
import Graupel.Statement.Resharing.Game
import Rust.GraupelReshare.Funs
/-! # Resharing on bytes, and the calls that leave the crate

The functions of src/hash.rs and src/ext.rs are fields of graupel_reshare.Ext. Kems, Hashes, Prfs and Weighs say that
they return, and answer on encoded inputs as ML-KEM, the model's hash and PRF, and the oracle of the weights do. -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
variable {E : Evaluator} {L : Line}

/-! ## Bytes -/
/-- An encapsulation key or a capsule of ML-KEM-1024, and the seed of a key pair. -/
abbrev Capsule := Fin 1568 → Fin 256
abbrev Host := Fin 64 → Fin 256
/-- The participant k of the model has the number k + 1. -/
abbrev Counts (n : Usize) (k : Number) : Prop := n.val = k.val + 1
/-- n values modulo Q: their residues modulo each prime in turn, in 28 bits each. -/
def limbBytes (n : ℕ) (x : ℕ → ZQ) : Bytes :=
  pack (2 ^ 28) ((List.range 6).flatMap fun i => (List.range n).map fun k => (x k).val % prime i)
/-- The 15,360 coefficients of the share, and then the 40 blinds. -/
def flat (p : Point) (k : ℕ) : ZQ := if k < 15360 then coefficient p.1 k else p.2 (.ofNat 40 (k - 15360))
def pointsBytes (x : ByParty Point) : Bytes := (entries x).flatMap fun p => limbBytes 15400 (flat p)
def listBytes (v : Values) : Bytes := limbBytes 40 fun k => v (.ofNat 40 k)
def listsBytes (l : ByParty Values) : Bytes := (entries l).flatMap listBytes
/-- A request, where named r is the hash of committee r. -/
def taskOf (named : L.Place → Digest) (q : Request L) : Bytes :=
  List.ofFn q.handle ++ List.ofFn (named q.old) ++ List.ofFn (named q.new) ++ numbers q.signers
/-- The bytes of a reply. A dealing lists its tags before its points. A refusal and a failed test send nothing. -/
def said : Reply Capsule → Option Bytes
  | .refused | .dropped => none
  | .greeting nonce capsules => some (List.ofFn nonce ++ row (entries capsules))
  | .tags t | .stored t => some (row (entries t))
  | .points x t => some (row (entries t) ++ pointsBytes x)
  | .bytes b => some (List.ofFn b)
  | .list v => some (listBytes v)
def tagName : TagName → String | .joined => "joined" | .dealt => "dealt" | .weights => "weights" | .stored => "stored"
/-- The use that a draw names. The bytes toward the weights are drawn under the word weights, apart from the oracle. -/
def drawName : Draw → String | .nonce => "nonce" | .blinds => "blinds" | .bytes => "weights"
def drawBytes : (d : Draw) → d.Ans → Bytes
  | .nonce, c | .bytes, c => List.ofFn c
  | .blinds, c => (List.ofFn c).flatMap fun u => row (List.ofFn u)

/-! ## ML-KEM -/
/-- The internal functions of FIPS 203, and the crate's test of an encapsulation key: the checks of FIPS 203 and the test for blank keys. -/
structure Mlkem where
  (ek : Host → Capsule) (valid : Capsule → Prop) (encaps : Capsule → Key → Capsule × Key) (decaps : Host → Capsule → Key)
abbrev Mlkem.kem (M : Mlkem) : Reshare.Kem := ⟨Capsule, Host, Capsule, (unif Host).map fun s => (M.ek s, s), M.encaps, M.decaps, List.ofFn⟩
structure Kems (X : graupel_reshare.Ext) (M : Mlkem) : Prop where
  public_key : ∀ s, X.ext_public_key s ⦃ v => Are v.val (M.ek (fixed 64 s.val)) ⦄
  valid_key : ∀ k ek, Are k.val ek → X.ext_valid_key k ⦃ b => (b ↔ M.valid ek) ⦄
  encapsulate : ∀ k c ek, Are k.val ek → M.valid ek → X.ext_encapsulate k c ⦃ y => ∃ ct s, y = some (ct, s) ∧
    Are ct.val (M.encaps ek (fixed 32 c.val)).1 ∧ Are s.val.val (M.encaps ek (fixed 32 c.val)).2 ⦄
  decapsulate : ∀ s c ct, Are c.val ct → X.ext_decapsulate s c ⦃ y => ∃ k, y = some k ∧
    Are k.val.val (M.decaps (fixed 64 s.val) ct) ⦄

/-! ## The hash, the oracle and the PRF -/
/-- The Rust committee is committee r of the line, with the keys ek. -/
def Seats (ek : Seat L → Capsule) (x : graupel_reshare.Committee) (r : L.Place) : Prop :=
  x.threshold.val = L.t r ∧ x.order.val = r.val ∧
  x.keys.val.map (bytes ·.val) = (List.range (L.n r)).map fun j => List.ofFn (ek (r, .ofNat 128 j))
/-- The hash H on the inputs of a run. -/
structure Hashes (X : graupel_reshare.Ext) (H : RunInput L → Digest) : Prop where
  committee : ∀ x : graupel_reshare.Committee, x.keys.length ≤ 2 ^ 10 → (∀ k ∈ x.keys.val, k.length ≤ 2 ^ 12) →
    X.hash_committee x.threshold x.order x.keys.deref ⦃ d =>
      dig d = H (.committee x.threshold.val x.keys.length x.order.val (x.keys.val.map (bytes ·.val))) ⦄
  task : ∀ x handle old new S, bytes x.val = List.ofFn handle ++ List.ofFn old ++ List.ofFn new ++ numbers S →
    X.hash_reshare_task x ⦃ d => dig d = H (.task handle old new S) ⦄
  run : ∀ tid s c (u : Number → Option Digest) n, On (·.val < n) (fun i : Party => u (newNo i)) → bytes s.val = numbers {j | (u (oldNo j)).isSome} →
    bytes c.val = row (entries u) → X.hash_reshare_id tid s c ⦃ d => dig d = H (.run (dig tid) u) ⦄
  view : ∀ rid c (x : ByParty Digest) n, On (·.val < n) x → bytes c.val = row (entries x) →
    X.hash_reshare_view rid c ⦃ d => dig d = H (.view (dig rid) x) ⦄
  handle : ∀ view c, c.length ≤ 2 ^ 24 →
    X.hash_reshare_handle view c ⦃ d => ∀ (l : ByParty Values) n, On (·.val < n) l →
      bytes c.val = listsBytes l → dig d = H (.handle (dig view) l) ⦄
  record : ∀ x c share (keys : ByParty Key) n, On (·.val < n) keys → bytes x.val = ringBytes share →
    bytes c.val = row (entries keys) → X.hash_record x c ⦃ d => dig d = H (.record share keys) ⦄
/-- The oracle of the weights, on a list from the first n parties. -/
def Weighs (X : graupel_reshare.Ext) (W : (z : Oracles) → z.Ans) : Prop :=
  ∀ rid c length (x : ByParty Digest) n, On (·.val < n) x → bytes c.val = row (entries x) → length.val = 40 * 46080 →
    X.hash_reshare_weights rid c length ⦃ v => bytes v.val = row (List.ofFn (W (.inr (dig rid, x)))) ⦄
structure Prfs (X : graupel_reshare.Ext) (f : Key → (x : PrfIn Capsule) → x.Ans) : Prop where
  draw : ∀ k n fresh word view length key me string d, Are k.val key → Counts n me → Are fresh.val string →
    bytes word.val = ascii (drawName d) → length.val = (drawBytes d (f key (.draw me string d (dig view)))).length →
    X.hash_reshare_draw k n fresh word 0#usize view length ⦃ v =>
      bytes v.val.val = drawBytes d (f key (.draw me string d (dig view))) ⦄
  capsule : ∀ k n fresh word m view key me string peer, Are k.val key → Counts n me → Are fresh.val string →
    bytes word.val = ascii "capsule" → Counts m peer → X.hash_reshare_draw k n fresh word m view 32#usize ⦃ v =>
      Are v.val.val (f key (.capsule me string peer (dig view))) ⦄
  pair : ∀ k m n tid low high key a b c c', Are k.val key → Counts m a → Counts n b → Are low.val c → Are high.val c' →
    X.hash_pair_key_part k m n tid low high ⦃ v => Are v.val (f key (.pair a b (dig tid) c c')) ⦄
  tag : ∀ k rid low high word sender view key (x : TagIn), Are k.val key → dig rid = x.rid → Counts low x.lo →
    Counts high x.hi → bytes word.val = ascii (tagName x.name) → Counts sender x.sender → dig view = x.view →
    X.hash_echo k rid low high word sender view ⦃ v => Are v.val (f key (.tag x)) ⦄
  point : ∀ k rid low high word i count p key lo hi (pad : Bool), Are k.val key → Counts low lo → Counts high hi →
    bytes word.val = ascii (if pad then "pad" else "point") → i.val < 6 → count.val = 15400 → p.val = prime i.val →
    X.hash_reshare_point k rid low high word i count p ⦃ v => nats v.val.val =
      (List.range 15400).map fun n => (flat (f key (.point (dig rid) lo hi pad)) n).val % prime i.val ⦄
  coin_key : ∀ k handle record key, Are k.val key →
    X.hash_reshare_coin_key k handle record ⦃ v => Are v.val.val (f key (.coinKey (dig handle) (dig record))) ⦄
  stored : ∀ k rid low high key (i j : Party), Are k.val key → low.val = i.val + 1 → high.val = j.val + 1 →
    X.hash_stored_pair_key k rid low high ⦃ v => Are v.val (f key (.stored (dig rid) i j)) ⦄
end Refine.GraupelReshare
