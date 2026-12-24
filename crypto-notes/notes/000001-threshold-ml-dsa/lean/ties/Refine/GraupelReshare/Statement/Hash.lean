import Refine.GraupelReshare.Statement.Calls
import Refine.Graupel.Statement.Hash
import Rust.GraupelReshareHash.Funs
/-! # The bodies of the hashes of resharing

The functions of src/hash.rs are SHA3-512, cSHAKE256 and KMACXOF256 on labelled, encoded inputs. So the premises on
hashes hold for the crate's own code. The four calls into ML-KEM are not translated and stay premises. -/
noncomputable section
namespace Refine.GraupelReshare.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Hash (Stream two start below xof hashBytes standardPrf)
open Fips204.Keccak (sha3 kmacXof256)
variable {L : Line}

/-- The crate's own hashes, those of the crate graupel, and the calls into ML-KEM of K. -/
def own (K : graupel_reshare.Ext) : graupel_reshare.Ext :=
  { K with
    toExt := Refine.Graupel.Hash.own
    hash_committee := graupel_reshare_hash.hash.committee
    hash_reshare_task := graupel_reshare_hash.hash.reshare_task
    hash_reshare_id := graupel_reshare_hash.hash.reshare_id
    hash_reshare_view := graupel_reshare_hash.hash.reshare_view
    hash_reshare_handle := graupel_reshare_hash.hash.reshare_handle
    hash_reshare_weights := graupel_reshare_hash.hash.reshare_weights
    hash_stored_pair_key := graupel_reshare_hash.hash.stored_pair_key
    hash_record := graupel_reshare_hash.hash.record
    hash_reshare_coin_key := graupel_reshare_hash.hash.reshare_coin_key
    hash_reshare_draw := graupel_reshare_hash.hash.reshare_draw
    hash_pair_key_part := graupel_reshare_hash.hash.pair_key_part
    hash_echo := graupel_reshare_hash.hash.echo
    hash_reshare_point := graupel_reshare_hash.hash.reshare_point }

/-- The number of a participant. -/
def counted (k : Number) : Bytes := two (k.val + 1)
/-- The bytes of the public key, which read ρ and the high bits of t. -/
def keyBytes (pub : Published) : Bytes := (⟨pub.ρ, 0, high pub.t⟩ : PK).encode
/-- The list comes from the first parties. -/
def First {α : Type} (x : ByParty α) : Prop := ∃ n, On (·.val < n) x
/-- The label and the parts of an input of SHA3-512. A group key is hashed by GroupKey::id of the crate graupel,
with the hash τ of its table. -/
def runInput (τ : Published → Digest) : RunInput L → Option (String × List Bytes)
  | .group pub T N handle => if T < 256 ∧ N < 256 then
      some ("graupel/key", [List.ofFn handle ++ [.ofNat 256 T, .ofNat 256 N] ++ keyBytes pub ++ List.ofFn (τ pub)]) else none
  | .committee T N order keys => if T < 2 ^ 16 ∧ N < 2 ^ 16 ∧ order < 2 ^ 64 ∧ ∀ k ∈ keys, k.length < 2 ^ 61 then
      some ("graupel/committee", two T :: two N :: le 8 order :: keys) else none
  | .task handle old new S => some ("graupel/reshare-task", [List.ofFn handle ++ List.ofFn old ++ List.ofFn new ++ numbers S])
  | .run tid u => if First fun i => u (newNo i) then
      some ("graupel/reshare-id", [List.ofFn tid, numbers {j | (u (oldNo j)).isSome}, row (entries u)]) else none
  | .view rid x => if First x then some ("graupel/reshare-view", [List.ofFn rid, row (entries x)]) else none
  | .handle view l => if First l then some ("graupel/reshare-handle", [List.ofFn view, listsBytes l]) else none
  | .record share keys => if First keys then some ("graupel/record", [ringBytes share, row (entries keys)]) else none
def StandardHash (τ : Published → Digest) (H : RunInput L → Digest) : Prop :=
  ∀ x, ∀ y ∈ runInput τ x, H x = fix 64 (sha3 64 (hashBytes y))
/-- The customization string and the parts of an input of KMACXOF256. A point reads one stream for each prime i. -/
def prfInput (i : ℕ) : PrfIn Capsule → String × List Bytes
  | .base x => Refine.Graupel.Hash.prfInput x
  | .pair a b tid c c' => ("graupel/pair", [counted a, counted b, List.ofFn tid, List.ofFn c, List.ofFn c'])
  | .tag x => ("graupel/echo",
      [List.ofFn x.rid, counted x.lo, counted x.hi, ascii (tagName x.name), counted x.sender, List.ofFn x.view])
  | .point rid lo hi pad => ("graupel/reshare-point",
      [List.ofFn rid, counted lo, counted hi, ascii (if pad then "pad" else "point"), two i])
  | .draw me fresh d view => ("graupel/reshare-draw", [counted me, List.ofFn fresh, ascii (drawName d), two 0, List.ofFn view])
  | .capsule me fresh k tid => ("graupel/reshare-draw", [counted me, List.ofFn fresh, ascii "capsule", counted k, List.ofFn tid])
  | .coinKey handle record => ("graupel/coin-key", [List.ofFn handle, List.ofFn record])
  | .stored rid a b => ("graupel/stored", [List.ofFn rid, two (a.val + 1), two (b.val + 1)])
def stream (k : Key) (x : PrfIn Capsule) (i : ℕ := 0) : Stream :=
  kmacXof256 (List.ofFn k) (Graupel.Hash.parts (prfInput i x).2) (ascii (prfInput i x).1)
def StandardPrf (f : Key → (x : PrfIn Capsule) → x.Ans) : Prop := ∀ k x, match x, f k x, stream k x with
  | .base x, y, _ => y = standardPrf k x
  | .pair .., y, s | .tag _, y, s | .capsule .., y, s | .coinKey .., y, s | .stored .., y, s => y = start s 32
  | .draw _ _ d _, y, s => drawBytes d y = Refine.Mldsa.read s 0 (drawBytes d y).length
  | .point rid lo hi pad, y, _ => ∀ i < 6, ∀ n : Fin 15400,
      (flat y n).val % prime i = (below (prime i) 15400 (stream k (.point rid lo hi pad) i) n).val
def StandardWeights (W : (z : Oracles) → z.Ans) : Prop := ∀ rid x, First x → ∀ l k,
  W (.inr (rid, x)) l k = xof "graupel/reshare-weights" [List.ofFn rid, row (entries x)] (46080 * l.val + k.val)

/-! ## The claims -/
/-- The crate's functions are the standard ones. -/
def Computes : Prop := (∃ f, StandardPrf f) ∧ ∀ K,
  (∀ (L : Line) τ (H : RunInput L → Digest), StandardHash τ H → Hashes (own K) H ∧
    ∀ (g : graupel.key.GroupKey) x (pub : Published), bytes g.public_key.val = keyBytes pub → dig g.table = τ pub →
      bytes x.val = groupBytes g → (own K).hash_key_id x ⦃ d => dig d = H (.group pub g.threshold.val g.parties.val (dig g.handle)) ⦄) ∧
  (∀ f, StandardPrf f → Prfs (own K) f) ∧ ∀ W, StandardWeights W → Weighs (own K) W
/-- Distinct inputs of the model's hash and PRF reach SHA3-512 and KMACXOF256 as distinct strings, where tables have
distinct hashes. Inputs of signing and inputs of resharing reach SHA3-512 as distinct strings. -/
def Separates : Prop :=
  (∀ (L : Line) τ (x x' : RunInput L), ∀ y ∈ runInput τ x, ∀ y' ∈ runInput τ x',
    hashBytes y = hashBytes y' → x = x' ∨ ∃ pub pub' T N h, x = .group pub T N h ∧ x' = .group pub' T N h ∧ τ pub = τ pub') ∧
  (∀ (L : Line) E (x : HashInput E) τ (x' : RunInput L), ∀ y ∈ Refine.Graupel.Hash.hashInput x, ∀ y' ∈ runInput τ x',
    hashBytes y ≠ hashBytes y') ∧
  ∀ i < 6, ∀ i' < 6, ∀ x x', (prfInput i x).1 = (prfInput i' x').1 → Graupel.Hash.parts (prfInput i x).2 = Graupel.Hash.parts (prfInput i' x').2 →
    x = x' ∧ ∀ rid lo hi pad, x = .point rid lo hi pad → i = i'
/-- Any table can stand for the oracle of the weights. -/
def Tables : Prop := ∀ (X : graupel_reshare.Ext) W, ∃ w, Weighs { X with hash_reshare_weights := w } W
def Claim : Prop := Computes ∧ Separates ∧ Tables
end Refine.GraupelReshare.Hash
