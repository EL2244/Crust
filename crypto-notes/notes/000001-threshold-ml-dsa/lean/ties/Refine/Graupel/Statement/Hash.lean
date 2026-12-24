import Refine.Graupel.Statement.Coordinator
import Rust.GraupelHash.Funs
import Fips204.Statement.Interface
/-! # The bodies of the crate's hashes

The translated functions of src/hash.rs (Statement/Stored has mark, stored and committee) are SHA3-512, cSHAKE256, KMACXOF256 and SHAKE on labelled, encoded inputs, as Fips204
defines these. So the premises of the other claims hold for the crate's own hashes. They also hold when the oracles
among them are replaced by any table. -/
noncomputable section
namespace Refine.Graupel.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset
open Fips204.Keccak hiding State

/-- The crate's own functions. -/
@[reducible] def own : graupel.Ext where
  hash_key_id := graupel_hash.hash.key_id
  hash_task := graupel_hash.hash.task
  hash_matrix := graupel_hash.hash.matrix
  hash_h := graupel_hash.hash.h
  hash_coin := graupel_hash.hash.coin
  hash_coin_piece := graupel_hash.hash.coin_piece
  hash_commit_coin := graupel_hash.hash.commit_coin
  hash_view_mask := graupel_hash.hash.view_mask
  hash_opening_view := graupel_hash.hash.opening_view
  hash_view_bodies := graupel_hash.hash.view_bodies
  hash_commit_w := graupel_hash.hash.commit_w
  hash_mask_z := graupel_hash.hash.mask_z
  ext_signature := graupel_hash.ext.signature
  hash_ciphertext := graupel_hash.hash.ciphertext
  hash_ciphertext_half := graupel_hash.hash.ciphertext_half
  hash_lock_ciphertexts := graupel_hash.hash.lock_ciphertexts
  hash_streams := graupel_hash.hash.streams
  hash_session := graupel_hash.hash.session
  hash_batch := graupel_hash.hash.batch
  hash_view_openers := graupel_hash.hash.view_openers
  hash_view_values := graupel_hash.hash.view_values
  hash_block_id := graupel_hash.hash.block_id
  hash_lock_matrix := graupel_hash.hash.lock_matrix
  hash_draw := graupel_hash.hash.draw
  hash_pad := graupel_hash.hash.pad
  hash_view_key := graupel_hash.hash.view_key
  hash_report := graupel_hash.hash.report

/-! ## Inputs and streams -/
abbrev Stream := ℕ → Fin 256
/-- Each part is written with its length, by encode_string of SP 800-185. -/
def parts (l : List Bytes) : Bytes := l.flatMap Fips204.Keccak.encodeString
/-- A number below 2 ^ 16, and the number of a party. -/
def two (n : ℕ) : Bytes := le 2 n
def party (j : Party) : Bytes := two (j.val + 1)
def start (f : Stream) (n : ℕ) : Fin n → Fin 256 := fun i => f i
/-- One value by rejection, from place i on: each try reads w bytes. It gives the value and the next place. -/
def draw (w : ℕ) (keep : ℕ → Option ℕ) (f : Stream) : ℕ → ℕ → ℕ × ℕ
  | 0, i => (0, i)
  | k + 1, i => (keep (number (Refine.Mldsa.read f i w))).elim (draw w keep f k (i + w)) (·, i + w)
/-- n values, each in at most 256 tries. -/
def draws (w : ℕ) (keep : ℕ → Option ℕ) (f : Stream) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, i => let r := draw w keep f 256 i; r.1 :: draws w keep f n r.2
/-- n values below m: a try keeps the low bits of whole bytes. -/
def below (m n : ℕ) (f : Stream) : Fin n → ZMod m :=
  let bits := (m - 1).size
  fun i => (draws ((bits + 7) / 8) (fun x => if x % 2 ^ bits < m then some (x % 2 ^ bits) else none) f n 0).getD i 0

/-! ## The oracles -/
def xof (label : String) (l : List Bytes) : Stream := cshake256 (ascii label) (parts l)
/-- The 512 residues of stream k of a block. -/
def residues (id : Seed) (k : ℕ) : List ℕ :=
  draws 2 (fun x => if x < 85 * 769 then some (x % 769) else none)
    (shake128 (ascii "graupel/generator" ++ List.ofFn id ++ [.ofNat _ (k / 384), .ofNat _ (k / 48 % 8), .ofNat _ (k % 48)])) 512 0
/-- The parts of an input of cSHAKE256. The oracles of FIPS 204 and the generator's streams are SHAKE on other strings. -/
@[reducible] def fields : Oracle → List Bytes
  | .H _ | .expandA _ | .halvesSk _ | .halvesOk _ | .streams _ => []
  | .coinCommit tid j r => [List.ofFn tid, party j, List.ofFn r]
  | .coin tid L pieces => [List.ofFn tid, numbers (support L), row (entries L), row pieces]
  | .blockId coin b => [List.ofFn coin, two b]
  | .wCommit rid a j r => [List.ofFn rid, two a, party j, List.ofFn r]
  | .gate view j κ a => [List.ofFn view, party j, List.ofFn κ, two a]
  | .lockMatrix rid a c tag => [List.ofFn rid, two a, List.ofFn c] ++ tag.elim [two 4] fun x => [two x.1, two x.2.val]
  | .zMask rid a j uk => [List.ofFn rid, two a, party j, List.ofFn uk]
/-- The table holds the standard functions, and the matrix is left free where ExpandA meets its cap. The halves c1 of the table's rows are read at loading, which is outside. -/
def Standard (σ : Reading) (O : (z : Oracle) → z.Ans) : Prop := ∀ z, match z, O z with
  | .H x, y => y = start (shake256 x) 256
  | .expandA ρ, y => ∀ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn ρ), y = Fips204.toMat A
  | .halvesSk _, _ | .halvesOk _, _ => True
  | .coinCommit tid j r, y => let l := fields (.coinCommit tid j r)
      y = (start (xof "graupel/commit-coin" l) 64, start (xof "graupel/coin-piece" l) 64)
  | .coin tid L pieces, y => y = start (xof "graupel/coin" (fields (.coin tid L pieces))) 64
  | .blockId coin b, y => y = start (xof "graupel/block" (fields (.blockId coin b))) 48
  | .streams id, y => y = σ fun n => (residues id (n / 512)).getD (n % 512) 0
  | .wCommit rid a j r, y => let l := fields (.wCommit rid a j r)
      y = (start (xof "graupel/commit-w" l) 64, below _ _ (xof "graupel/hide-w" l))
  | .gate view j κ a, y => y = start (xof "graupel/view-mask" (fields (.gate view j κ a))) 48
  | .lockMatrix rid a c tag, y => let v := below P (64 * 4 * 256) (xof "graupel/lock"
        (fields (.lockMatrix rid a c tag)))
      y = fun (r : Fin 64) (k : Fin 4) (i : Fin 256) => v (.ofNat _ (1024 * r + 256 * k + i)) - 384
  | .zMask rid a j uk, y => y = below _ _ (xof "graupel/mask-z" (fields (.zMask rid a j uk)))

/-! ## The hash and the PRF -/
variable {E : Evaluator}
/-- The label and the parts of an input of SHA3-512. Blocks and keys are hashed by the engine and by GroupKey::id. -/
def hashInput : HashInput E → Option (String × List Bytes)
  | .sharing .. | .block _ => none
  | .task handle t => some ("graupel/task", [taskBytes handle t])
  | .batch tid L coin => some ("graupel/session", [List.ofFn tid, numbers (support L), row (entries L), List.ofFn coin])
  | .blocks sid l => some ("graupel/batch", List.ofFn sid :: l.map List.ofFn)
  | .bodies view x => if h : ∃ t : Task, t.signers.Nonempty ∧ Shaped t x then
      some ("graupel/view-bodies", [List.ofFn view, numbers h.choose.signers, bodiesBytes h.choose x]) else none
  | .request view I μ =>
      if μ.length = 64 then some ("graupel/opening-view", [List.ofFn view, attemptBytes I, μ]) else none
  | .openers view x => let I : Finset Attempt := {a | ∃ j, (x a j).isSome}; let S : Finset Party := {j | ∃ a, (x a j).isSome}
      if ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a) then
        some ("graupel/view-openers", [List.ofFn view, attemptBytes I, numbers S, byParty x]) else none
  | .values view v => some ("graupel/view-values", [List.ofFn view, attemptBytes (support v), valuesBytes v])
  | .ciphertext ct => some ("graupel/ciphertext", [ringBytes ct.1, ringBytes ct.2])
  | .half c => some ("graupel/ciphertext-half", [ringBytes c])
  | .lock v halves => some ("graupel/lock-ciphertexts", List.ofFn v :: (List.ofFn halves).map List.ofFn)
def hashBytes (x : String × List Bytes) : Bytes := parts (ascii x.1 :: x.2)
def StandardHash (H : HashInput E → Digest) : Prop := ∀ x, ∀ y ∈ hashInput x, H x = fix 64 (sha3 64 (hashBytes y))
/-- The customization string and the parts of an input of KMACXOF256. -/
def prfInput : PrfInput → String × List Bytes
  | .pad i j m c => (padName m, [party i, party j, List.ofFn c.view, two c.attempt, List.ofFn c.ciphertexts])
  | .gate i j view l => ("graupel/view-key", [party i, party j, List.ofFn view, party l])
  | .coins i string u c => ("graupel/draw",
      [party i, List.ofFn string, ascii (useName u), two c.attempt, List.ofFn c.view, List.ofFn c.ciphertexts])
/-- The answer that a stream gives. -/
def prfAnswer : (x : PrfInput) → Stream → x.Ans
  | .pad _ _ .w _, f | .pad _ _ .lock _, f | .pad _ _ .response _, f => below _ _ f
  | .pad _ _ .value _, f => below _ 1 f 0
  | .gate .., f | .coins _ _ .coinOpener _, f | .coins _ _ .wOpener _, f | .coins _ _ .unlock _, f => start f _
  | .coins _ _ .wideNoise _, f | .coins _ _ .narrowNoise _, f | .coins _ _ .valueNoise _, f | .coins _ _ .lockNoise _, f
  | .coins _ _ .responseNoise _, f => fun i j b => f (320 * i + 16 * j + b)
def standardPrf (k : Key) (x : PrfInput) : x.Ans :=
  prfAnswer x (kmacXof256 (List.ofFn k) (parts (prfInput x).2) (ascii (prfInput x).1))

/-! ## The last call of the coordinator -/
/-- A flat vector as polynomials. -/
def polys {n : ℕ} {α : Type} (v : Vec n α) : Vector (Vector α 256) n :=
  Vector.ofFn fun i => Vector.ofFn fun k => v (finProdFinEquiv (i, k))
open Fips204 in
/-- The signature that Assemble forms from c~, z and w₁, if the verifier of FIPS 204 accepts it on μ. -/
def stock (pk μ : Bytes) (c : Seed) (z : Vec 5 ℤ) (w₁ : Vec 6 (ZMod 16)) : Option Bytes :=
  (assemble ml65 real Refine.Mldsa.used pk (List.ofFn c) (polys (Common.modq z)) (polys fun i => ((w₁ i).val : ℤ))).filter
    fun σ => verifyMu ml65 real Refine.Mldsa.used pk μ σ = some true

/-! ## The claims -/
/-- The crate's functions are the standard ones. -/
def Computes : Prop :=
  (∀ σ, ∃ O, Standard σ O ∧ Oracles own σ O) ∧ (∀ E (H : HashInput E → Digest), StandardHash H → Hashes own H) ∧
  Prfs own standardPrf ∧ Stock own stock ∧ (∀ x : Slice U8, x.length ≤ 2 ^ 24 →
    own.hash_key_id x ⦃ d => bytes d.val = sha3 64 (hashBytes ("graupel/key", [bytes x.val])) ⦄) ∧
  Reports own fun x => fix 64 (sha3 64 (hashBytes ("graupel/report", [x])))
/-- Distinct inputs of the model's hash and PRF reach SHA3-512 and KMACXOF256 as distinct strings. -/
def Separates : Prop :=
  (∀ E (x x' : HashInput E), ∀ y ∈ hashInput x, ∀ y' ∈ hashInput x', hashBytes y = hashBytes y' → x = x') ∧
  ∀ x x', (prfInput x).1 = (prfInput x').1 → parts (prfInput x).2 = parts (prfInput x').2 → x = x'
/-- The labels under which Standard reads an oracle's answer from cSHAKE256. -/
def oracleLabels : Oracle → List String
  | .H _ | .expandA _ | .halvesSk _ | .halvesOk _ | .streams _ => []
  | .coinCommit .. => ["graupel/commit-coin", "graupel/coin-piece"] | .coin .. => ["graupel/coin"]
  | .blockId .. => ["graupel/block"] | .wCommit .. => ["graupel/commit-w", "graupel/hide-w"]
  | .gate .. => ["graupel/view-mask"] | .lockMatrix .. => ["graupel/lock"] | .zMask .. => ["graupel/mask-z"]
/-- Each oracle has labels of its own, and under them distinct inputs reach cSHAKE256 as distinct strings. -/
def SeparatesOracles : Prop := (∀ z, ((oracleLabels z).map ascii).Nodup) ∧
  (∀ z z' : Oracle, z.ctorIdx ≠ z'.ctorIdx → ∀ a ∈ oracleLabels z, ∀ b ∈ oracleLabels z', ascii a ≠ ascii b) ∧
  ∀ z z' : Oracle, z.ctorIdx = z'.ctorIdx → fields z ≠ [] →
  (∀ a ∈ fields z ++ fields z', a.length < 2 ^ 61) → parts (fields z) = parts (fields z') → z = z'
/-- Any table can stand for the oracles, beside the crate's own hash, PRF and last call. -/
def Tables : Prop := ∀ σ O, ∃ X, Oracles X σ O ∧ (∀ E (H : HashInput E → Digest), Hashes own H → Hashes X H) ∧
  (∀ f, Prfs own f → Prfs X f) ∧ X.hash_key_id = own.hash_key_id ∧ X.hash_report = own.hash_report ∧
  X.ext_signature = own.ext_signature
def Claim : Prop := Computes ∧ Separates ∧ SeparatesOracles ∧ Tables
end Refine.Graupel.Hash
