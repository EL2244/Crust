import Refine.Graupel.Statement.Bytes
import Rust.Graupel.Funs
import Refine.Mldsa.Abs
import Fips204.Statement.Model
/-! # The crate's hashes as the model's oracles, hash and PRF

The functions of src/hash.rs are the fields of graupel.Ext, so the translated code is a function of X : Ext. Oracles,
Hashes and Prfs say that these fields return, and answer on encoded inputs as the model's O and F do. In
f x ⦃ r => P r ⦄ the call f x returns some r, with no panic and no overflow, for which P r holds. -/
noncomputable section
namespace Refine.Graupel
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel

abbrev Str (n : Usize) := Std.Array U8 n
/-- A digest of 64 bytes. -/
abbrev dig (d : Str 64#usize) : Digest := fixed 64 d.val
/-- The bytes are the string x. -/
abbrev Are {n : ℕ} (l : List U8) (x : Fin n → Fin 256) : Prop := bytes l = List.ofFn x
/-- The byte is the number of party j. -/
abbrev Names (i : U8) (j : Party) : Prop := i.val = j.val + 1
/-- The matrix in evaluation form holds A. -/
def IsMat (m : mldsa.ring.Matrix) (A : Mat) : Prop := ∃ B, Refine.Mldsa.IsMatrix m B ∧ Fips204.toMat B = A
/-- How the residues of a block's streams read as the generator's public values. The claims hold for each such reading. -/
abbrev Reading := (Fin (8 * 8 * 48 * 512) → ZP) ≃ Streams

/-- The random oracles. -/
structure Oracles (X : Ext) (σ : Reading) (O : (z : Oracle) → z.Ans) : Prop where
  h : ∀ x, X.hash_h x ⦃ o => Are o.val (O (.H (bytes x.val))) ⦄
  matrix : ∀ ρ, X.hash_matrix ρ ⦃ m => IsMat m (O (.expandA (fixed 32 ρ.val))) ⦄
  commit_coin : ∀ tid i r j o, Names i j → Are r.val o →
    X.hash_commit_coin tid i r ⦃ d => dig d = (O (.coinCommit (dig tid) j o)).1 ⦄
  coin_piece : ∀ tid i r j o, Names i j → Are r.val o →
    X.hash_coin_piece tid i r ⦃ d => dig d = (O (.coinCommit (dig tid) j o)).2 ⦄
  coin : ∀ tid s c y L pieces, bytes s.val = numbers (support L) → bytes c.val = row (entries L) →
    bytes y.val = row pieces → pieces.length ≤ 128 → X.hash_coin tid s c y ⦃ d => dig d = O (.coin (dig tid) L pieces) ⦄
  block_id : ∀ c j (b : Fin 8), j.val = b.val → X.hash_block_id c j ⦃ d => Are d.val (O (.blockId (dig c) b)) ⦄
  streams : ∀ id, X.hash_streams id 8#usize 8#usize 48#usize ⦃ v =>
    nats v.val = vals (σ.symm (O (.streams (fixed 48 id.val)))) ⦄
  commit_w : ∀ rid n i r (a : Attempt) j o, n.val = a.val → Names i j → Are r.val o →
    X.hash_commit_w rid n i r ⦃ y => dig y.1 = (O (.wCommit (dig rid) a j o)).1 ∧
      nats y.2.val.val = vals (O (.wCommit (dig rid) a j o)).2 ⦄
  view_mask : ∀ view i k n j κ (a : Attempt), Names i j → Are k.val κ → n.val = a.val →
    X.hash_view_mask view i k n ⦃ m => Are m.val (O (.gate (dig view) j κ a)) ⦄
  lock_matrix : ∀ rid n c k digit count (a : Attempt) ctilde (tag : LockTag), n.val = a.val → Are c.val ctilde →
    k.val = tag.elim 4 (·.1.val) → digit.map (·.val) = tag.map (·.2.val) → count.val ≤ 64 * 4 * 256 →
    X.hash_lock_matrix rid n c k digit count ⦃ v => (nats v.val.val).map (fun x : ℕ => (x : ℤ) - 384) =
      (matrixValues (O (.lockMatrix (dig rid) a ctilde tag))).take count.val ⦄
  mask_z : ∀ rid n i k m (a : Attempt) j uk, n.val = a.val → Names i j → Are k.val uk → m.val = 2 ^ 8 * q →
    X.hash_mask_z rid n i k m ⦃ v => nats v.val.val = vals (O (.zMask (dig rid) a j uk)) ⦄

variable {E : Evaluator}
/-- The collision-resistant hash. The hash of a block is a call of the engine, and that of the key stands in HoldsShare. -/
structure Hashes (X : Ext) (H : HashInput E → Digest) : Prop where
  task : ∀ x handle t, bytes x.val = taskBytes handle t → X.hash_task x ⦃ d => dig d = H (.task handle t) ⦄
  session : ∀ tid s c coin L, bytes s.val = numbers (support L) → bytes c.val = row (entries L) →
    X.hash_session tid s c coin ⦃ d => dig d = H (.batch (dig tid) L (dig coin)) ⦄
  batch : ∀ sid l, l.length ≤ 8 → X.hash_batch sid l ⦃ d => dig d = H (.blocks (dig sid) (l.val.map dig)) ⦄
  view_bodies : ∀ rid s y t x, t.signers.Nonempty → Shaped t x → bytes s.val = numbers t.signers →
    bytes y.val = bodiesBytes t x → X.hash_view_bodies rid s y ⦃ d => dig d = H (.bodies (dig rid) x) ⦄
  opening_view : ∀ view l μ I, bytes l.val = attemptBytes I →
    X.hash_opening_view view l μ ⦃ d => dig d = H (.request (dig view) I (bytes μ.val)) ⦄
  view_openers : ∀ view l s y (I : Finset Attempt) (S : Finset Party) x, I.Nonempty → S.Nonempty →
    (∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) → bytes l.val = attemptBytes I → bytes s.val = numbers S →
    bytes y.val = byParty x → X.hash_view_openers view l s y ⦃ d => dig d = H (.openers (dig view) x) ⦄
  view_values : ∀ view l y v, bytes l.val = attemptBytes (support v) → bytes y.val = valuesBytes v →
    X.hash_view_values view l y ⦃ d => dig d = H (.values (dig view) v) ⦄
  ciphertext : ∀ x y ct, bytes x.val = ringBytes ct.1 → bytes y.val = ringBytes ct.2 →
    X.hash_ciphertext x y ⦃ d => dig d = H (.ciphertext ct) ⦄
  half : ∀ x c, bytes x.val = ringBytes c → X.hash_ciphertext_half x ⦃ d => dig d = H (.half c) ⦄
  lock : ∀ v l (halves : Fin 5 → Digest), l.val.map dig = List.ofFn halves →
    X.hash_lock_ciphertexts v l ⦃ d => dig d = H (.lock (dig v) halves) ⦄

/-- The arguments name the context c. Where no ciphertext is named, the digest is 0. -/
def AtContext (view : Str 64#usize) (n : Usize) (source : Option (Str 64#usize)) (c : Context) : Prop :=
  dig view = c.view ∧ n.val = c.attempt.val ∧ source.elim 0 dig = c.ciphertexts
/-- The PRF. A call may ask for the start of an answer alone. -/
structure Prfs (X : Ext) (f : Key → (x : PrfInput) → x.Ans) : Prop where
  draw : ∀ k i fresh word n view source length key j string u c, Are k.val key → Names i j → Are fresh.val string →
    bytes word.val = ascii (useName u) → AtContext view n source c →
    length.val ≤ (coinBytes u (f key (.coins j string u c))).length →
    X.hash_draw k i fresh word n view source length ⦃ v =>
      bytes v.val.val = (coinBytes u (f key (.coins j string u c))).take length.val ⦄
  pad : ∀ k word low high view n source count modulus key i j m c, Are k.val key → bytes word.val = ascii (padName m) →
    Names low i → Names high j → AtContext view n source c → modulus.val = padModulus m →
    count.val ≤ (padValues m (f key (.pad i j m c))).length →
    X.hash_pad k word low high view n source count modulus ⦃ v =>
      nats v.val.val = (padValues m (f key (.pad i j m c))).take count.val ⦄
  view_key : ∀ k low high view target key i j l, Are k.val key → Names low i → Names high j → Names target l →
    X.hash_view_key k low high view target ⦃ v => Are v.val (f key (.gate i j (dig view) l)) ⦄

/-! ## Running the model's code -/
/-- The answers to the calls of a party with these keys. -/
def answers (O : (z : Oracle) → z.Ans) (F : Primitives E) (keys : Party → Key) : (x : Call E) → x.Ans
  | .oracle z => O z
  | .hash x => F.hash x
  | .prf j x => F.prf (keys j) x
open Classical in
/-- The value of a program whose calls are answered by g. A party draws at one place alone, a string of 48 bytes at
the start of a batch, and s is that string. -/
def value {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (s : Seed) : Prog Q R α → α
  | .ret a => a
  | .ask x k => value g s (k (g x))
  | .draw (β := β) p k => value g s (k (if h : Seed = β then h ▸ s else p.support_nonempty.some))
end Refine.Graupel
