import Rust.QuorumLock.Funs
import Rust.Std.Bytes
import QuorumLock.Statement.Dealt
import QuorumLock.Statement.Opening

/-! # The Rust crate computes the model of the quorum lock

Each claim on a call says that it returns, so it neither panics nor overflows, and those named `Refines` fix its whole
result. The hashes are any functions `H` that the outside calls `X` play, and `Statement.Hash` shows that the crate's own are
cSHAKE256. Parties are indexed from 0, and the party with index `i` has the number and the point `i + 1`. No claim of this
file bounds a chance. `Statement.Game` carries the bound on hiding to a game that runs the translated inner `deal` and `lock`.

What the claims leave out.
* Two hashes sample by rejection and may not return. A claim that needs one takes its result as a premise.
* The hashes take a digest of the instance and the message, so the code counts votes by digest. No claim bounds collisions of digests (`Statement.Game` states their cost).
* One use of a share is the caller's duty. Rust consumes a share at a lock, and the translation does not show this. A
  stored string loads any number of times. The inner calls of this file write and read rows and columns alone, under any
  instance and party. The public calls add a check that names both (`Statement.Stored`). It has no key, so a writer
  of the store can still give two slots the same polynomials, which the hiding game never draws.
* No bound on opening reaches the code. The premises on tags and on checks stay premises, and Lean bounds the one on tags
  nowhere. That the string at the place `i` comes from party `i` is the duty of the caller's links.
* The modules `field` and `search`, which the feature `parts` makes public, have no claim of their own. Calls on a vote that the
  caller built field by field are covered only if it has the form that `Sent` states, and only with reduced keys and rows. -/

namespace Refine.QuorumLock
open Aeneas Aeneas.Std Result Polynomial Finset Rust
open quorum_lock (Params Abort Ext)
open quorum_lock.vote (Vote)
open quorum_lock.share (Share)
open _root_.QuorumLock (mult)
open _root_.QuorumLock.Opening
open scoped Classical

/-! ## Values -/

abbrev Elem := Array U32 9#usize
abbrev Digest := Array U8 48#usize
abbrev Salt := Array U8 16#usize
abbrev Seed := Array U8 32#usize

/-- `F` is a field of characteristic `q` with a root `U` of `U^9 = 10`. It may be larger than the design's field of `q^9`
elements, which is the case where each element has nine words. -/
structure Root {F : Type} [Field F] (U : F) : Prop where
  char : CharP F 8380417
  pow : U ^ 9 = 10

variable {F : Type} [Field F] (U : F)

/-- The nine words are below `q`. -/
def Reduced (a : Elem) : Prop := ∀ k < 9, a.val[k]!.val < 8380417
/-- There are `n` elements, all reduced. -/
def AllReduced (l : List Elem) (n : ℕ) : Prop := l.length = n ∧ ∀ a ∈ l, Reduced a
/-- The field element that nine words stand for. -/
def elem (a : Elem) : F := ∑ k ∈ range 9, (a.val[k]!.val : F) * U ^ k
/-- The polynomial with these coefficients, lowest first. -/
noncomputable def poly (l : List Elem) : F[X] := ∑ e ∈ range l.length, C (elem U l[e]!) * X ^ e
/-- The point of the party with index `i`. -/
def pt (i : ℕ) : F := (i + 1 : ℕ)
/-- Two strings added bit by bit. -/
def xor (a b : List U8) : List U8 := List.zipWith (· ^^^ ·) a b
/-- Elements as bytes: 23 bits for each word and 26 bytes for each element, least first. -/
def elemBytes (l : List Elem) : Common.Bytes :=
  (l.map fun a => le 26 (∑ k ∈ range 9, a.val[k]!.val * 2 ^ (23 * k))).flatten

/-- The settings that the crate makes. Only those of `Params.new` are the design: with no multipliers hiding fails, and
empty tags reject no row. -/
structure Valid (p : Params) : Prop where
  pos : 0 < p.n.val
  most : p.n.val ≤ 200
  third : p.f.val = (p.n.val - 1) / 3
  terms : p.terms.val ≤ 5
  tag : p.tag.val ≤ 32
  payload : p.payload.val ≤ 2 ^ 20

/-- The hashes that do not sample, as functions on numbers of parties and on field elements. -/
structure Hashes (F : Type) where
  digest : Seed → List U8 → Digest
  salt : Seed → ℕ → Digest → List U8 → Salt
  tag : Digest → Salt → ℕ → ℕ → F → List U8
  check : Digest → Salt → ℕ → F → Array U8 24#usize
  pad : Digest → Salt → ℕ → F → List U8

/-- The outside calls `X` compute `H`, with tags and pads of the lengths that `p` sets. -/
structure Plays (X : Ext) (p : Params) (H : Hashes F) : Prop where
  digest : ∀ i m, X.hash_digest i m = ok (H.digest i m.val)
  salt : ∀ s i d x, X.hash_salt s i d x = ok (H.salt s i.val d x.val)
  tag : ∀ d s i j a, Reduced a →
    X.hash_tag d s i j a p.tag ⦃ r => r.val = H.tag d s i.val j.val (elem U a) ∧ r.val.length = p.tag.val ⦄
  check : ∀ d s i a, Reduced a → X.hash_check d s i a = ok (H.check d s i.val (elem U a))
  pad : ∀ d s i a, Reduced a →
    X.hash_pad d s i a p.payload ⦃ r => r.val = H.pad d s i.val (elem U a) ∧ r.val.length = p.payload.val ⦄

/-- The call for the multipliers of the digest `d` returns, and its first `K` values are `α`. -/
def Mults (X : Ext) (d : Digest) {K : ℕ} (α : Fin K → F) : Prop :=
  X.hash_multipliers d ⦃ a => ∀ k : Fin K, Reduced a.val[k.val]! ∧ elem U a.val[k.val]! = α k ⦄

/-- **Settings.** The call accepts the sizes within bounds, and the design has five multipliers and tags of 10 bytes. -/
def ParamsRefine : Prop :=
  (∀ n x k b, Params.weakened n x k b ⦃ r => match r with
    | .Ok p => Valid p ∧ p.n = n ∧ p.payload = x ∧ p.terms = k ∧ p.tag = b
    | .Err e => e = .Params ∧ ¬ (0 < n.val ∧ n.val ≤ 200 ∧ x.val ≤ 2 ^ 20 ∧ k.val ≤ 5 ∧ b.val ≤ 32) ⦄) ∧
  ∀ n x, Params.new n x = Params.weakened n x 5#usize 10#usize

/-! ## Dealing and locking -/

/-- The coefficients of `K + 1` polynomials of degree below `T` in the first variable and at most `f` in the second. -/
abbrev Coeffs (F : Type) (K T f : ℕ) := Fin (K + 1) → Fin T → Fin (f + 1) → F
variable {K T f : ℕ}

/-- `Φ₀ + ∑ αₖ Φₖ` at the point `(a, b)`. -/
def mixed (Φ : Coeffs F K T f) (α : Fin K → F) (a b : F) : F :=
  ∑ k, mult α k * ∑ l, ∑ e, Φ k l e * a ^ (l : ℕ) * b ^ (e : ℕ)

/-- A valid setting has these sizes. -/
def Sized (p : Params) (K T f : ℕ) : Prop := Valid p ∧ p.terms.val = K ∧ p.f.val = f ∧ p.n.val - f = T

/-- The share has the lengths of its setting, and reduced elements. -/
def Formed (s : Share) : Prop :=
  Valid s.params ∧ s.index.val < s.params.n.val ∧ AllReduced s.rows.val ((s.params.terms.val + 1) * (s.params.f.val + 1)) ∧
    AllReduced s.columns.val ((s.params.terms.val + 1) * (s.params.n.val - s.params.f.val))

/-- The share holds the rows and the columns of `Φ` at the point of its party. -/
structure Holds (s : Share) (Φ : Coeffs F K T f) : Prop where
  sized : Sized s.params K T f
  formed : Formed s
  rows : ∀ k e, elem U s.rows.val[k.val * (f + 1) + e.val]! = ∑ l, Φ k l e * pt s.index.val ^ (l : ℕ)
  columns : ∀ k l, elem U s.columns.val[k.val * T + l.val]! = ∑ e, Φ k l e * pt s.index.val ^ (e : ℕ)

/-- **The inner deal.** The shares hold the polynomials whose coefficients the dealer drew. -/
def DealRefines : Prop :=
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (K T f : ℕ) (p : Params) inst seed (c : alloc.vec.Vec Elem), Root U → Sized p K T f →
    (∀ count : Usize, count.val = (K + 1) * T * (f + 1) → X.hash_coefficients seed inst count = ok c) →
    AllReduced c.val ((K + 1) * T * (f + 1)) →
    quorum_lock.share.deal p inst seed ⦃ shares => shares.val.length = p.n.val ∧ ∀ i s, shares.val[i]? = some s →
      s.params = p ∧ s.instance = inst ∧ s.index.val = i ∧
        Holds U s fun (k : Fin (K + 1)) (l : Fin T) (e : Fin (f + 1)) => elem U c.val[(k.val * T + l.val) * (f + 1) + e.val]! ⦄

/-- **The inner store and load.** The body of a stored share is its rows and then its columns. The inner load accepts exactly these
strings, under any instance and any party of the setting. -/
def StoreRefines : Prop :=
  (∀ s, Formed s → Share.store s ⦃ b => bytes b.val = elemBytes (s.rows.val ++ s.columns.val) ⦄) ∧
  ∀ p inst i (b : Slice U8), Valid p → Share.load p inst i b ⦃ r => (∀ e, r = .Err e → e = .Malformed) ∧ ∀ s, r = .Ok s ↔
    s.params = p ∧ s.instance = inst ∧ s.index = i ∧ Formed s ∧ bytes b.val = elemBytes (s.rows.val ++ s.columns.val) ⦄

/-- The string `b` is the vote `v`, which has the lengths of the setting and a reduced row. -/
def Sent (p : Params) (b : List U8) (v : Vote) : Prop :=
  AllReduced v.row.val (p.f.val + 1) ∧ v.tags.val.length = p.tag.val * p.n.val ∧ v.ciphertext.val.length = p.payload.val ∧
    bytes b = bytes v.salt.val ++ bytes v.check.val ++ elemBytes v.row.val ++ bytes v.tags.val ++ bytes v.ciphertext.val

/-- The tag in `v` for the party with index `j`. -/
def tagAt (p : Params) (v : Vote) (j : ℕ) : List U8 := (v.tags.val.drop (j * p.tag.val)).take p.tag.val

/-- `v` is a vote of the party with index `i` for the digest `d` and the payload `x`, from the row `r` and the column `c`. -/
structure Casts (H : Hashes F) (p : Params) (r c : F → F) (d : Digest) (i : ℕ) (x : List U8) (v : Vote) : Prop where
  row : ∀ b, (poly U v.row.val).eval b = r b
  tags : ∀ j < p.n.val, tagAt p v j = H.tag d v.salt (i + 1) (j + 1) (c (pt j))
  check : v.check = H.check d v.salt (i + 1) (c 0)
  ciphertext : v.ciphertext.val = xor (H.pad d v.salt (i + 1) (c 0)) x

/-- The list `l` holds `K + 1` polynomials of `n` coefficients each. This is `l₀ + ∑ αₖ lₖ` at the point `b`. -/
def mixedAt (l : List Elem) (n : ℕ) (α : Fin K → F) (b : F) : F :=
  ∑ k, mult α k * ∑ e : Fin n, elem U l[k.val * n + e.val]! * b ^ (e : ℕ)

/-- `v` is the vote that the share `s` makes from its own rows and columns. -/
def Locks (H : Hashes F) (s : Share) (α : Fin K → F) (d : Digest) (x : List U8) (seed : Seed) (v : Vote) : Prop :=
  v.salt = H.salt seed (s.index.val + 1) d x ∧ Casts U H s.params (mixedAt U s.rows.val (s.params.f.val + 1) α)
    (mixedAt U s.columns.val (s.params.n.val - s.params.f.val) α) d s.index.val x v

/-- **Lock.** On each share that loads, whether a dealer made it or not, both calls refuse if the payload has another length or
the seed is all zeros. Else `vote` gives the vote of the share, and `lock` its string. -/
def LockRefines : Prop :=
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (H : Hashes F) (K : ℕ) (α : Fin K → F) (s : Share) (m x : Slice U8) (seed : Seed),
    Root U → Plays U X s.params H → Formed s → s.params.terms.val = K →
    let d := H.digest s.instance m.val
    Mults U X d α →
    s.vote m x seed ⦃ r => match r with
      | .Ok v => x.val.length = s.params.payload.val ∧ (∃ y ∈ seed.val, y ≠ 0#u8) ∧ (∃ b, Sent s.params b v) ∧
          Locks U H s α d x.val seed v
      | .Err e => e = .Malformed ∧ (x.val.length ≠ s.params.payload.val ∨ ∀ y ∈ seed.val, y = 0#u8) ⦄ ∧
    s.lock m x seed ⦃ r => match r with
      | .Ok b => x.val.length = s.params.payload.val ∧ (∃ y ∈ seed.val, y ≠ 0#u8) ∧
          ∃ v, Sent s.params b.val v ∧ Locks U H s α d x.val seed v
      | .Err e => e = .Malformed ∧ (x.val.length ≠ s.params.payload.val ∨ ∀ y ∈ seed.val, y = 0#u8) ⦄

/-- **A dealt share locks with the row and the column of `Φ₀ + ∑ αₖ Φₖ`** at the point of its party. -/
def ShareMixes : Prop :=
  ∀ (F : Type) [Field F] (U : F) (K T f : ℕ) (Φ : Coeffs F K T f) (α : Fin K → F) (s : Share), Holds U s Φ → ∀ b,
    mixedAt U s.rows.val (f + 1) α b = mixed Φ α (pt s.index.val) b ∧
      mixedAt U s.columns.val T α b = mixed Φ α b (pt s.index.val)

section Model
open _root_.QuorumLock hiding Params Vote
variable {P : _root_.QuorumLock.Params}

/-- How the model's parties, slots, seeds, salts and payloads read as values of the crate. The hashes see a digest, and
`names d` is the slot and the message of the model that the digest `d` stands for. -/
structure Reading (P : _root_.QuorumLock.Params) where
  index : P.Party → ℕ
  point : ∀ i, P.x i = pt (index i)
  inst : P.Slot → Seed
  names : Digest → P.Slot × P.Msg
  seed : P.Seed → Seed
  salt : P.Salt → Salt
  string : P.Payload → List U8
  add : ∀ a b, string (a + b) = xor (string b) (string a)

/-- The model's payload `x` is the crate's payload `y`, filled up with zeros. The model has one length for payloads, tags and
checks, which may so exceed that of `y`. -/
def Reading.Fills (R : Reading P) (p : Params) (x : P.Payload) (y : List U8) : Prop :=
  y.length = p.payload.val ∧ ∃ k, R.string x = y ++ List.replicate k 0#u8

/-- The entry of the model's table for a tag, check or pad at the digest `d`. -/
def Reading.entry (R : Reading P) (w : World P) (d : Digest) (σ : P.Salt) (i : P.Party) (k : P.Kind) (y : P.F) : List U8 :=
  R.string (w.T (.inr ((R.names d).1, (R.names d).2, σ, i, k, y))).2

/-- At the digest `d`, the hashes read the tables of `w` for the slot and the message that `d` names, cut to their lengths. -/
structure ReadsTable (U : P.F) (X : Ext) (R : Reading P) (H : Hashes P.F) (p : Params) (w : World P) (d : Digest) : Prop where
  mults : Mults U X d (w.H (R.names d))
  salt : ∀ σ i x y, R.Fills p x y →
    H.salt (R.seed σ) (R.index i + 1) d y = R.salt (w.T (.inl ((R.names d).1, σ, i, (R.names d).2, x))).1
  tag : ∀ σ i j y, H.tag d (R.salt σ) (R.index i + 1) (R.index j + 1) y = (R.entry w d σ i (.inl j) y).take p.tag.val
  check : ∀ σ i y, (H.check d (R.salt σ) (R.index i + 1) y).val = (R.entry w d σ i (.inr (.inl ())) y).take 24
  pad : ∀ σ i y, H.pad d (R.salt σ) (R.index i + 1) y = (R.entry w d σ i (.inr (.inr ())) y).take p.payload.val

/-- The string `b` is the model's vote `M` with the tags `t`, each value cut to its length. -/
def Shows (U : P.F) (R : Reading P) (p : Params) (b : List U8) (M : _root_.QuorumLock.Vote P) (t : P.Party → P.Payload) :
    Prop :=
  ∃ v, Sent p b v ∧ v.salt = R.salt M.salt ∧ (∀ y, (poly U v.row.val).eval y = M.row y) ∧
    v.check.val = (R.string M.check).take 24 ∧ v.ciphertext.val = (R.string M.ct).take p.payload.val ∧
    ∀ j, tagAt p v (R.index j) = (R.string (t j)).take p.tag.val

/-- **A first lock is the step of the hiding game.** Let the digest of the slot's instance and the string `m` name the slot
`s` and the message `g`, let the share hold the polynomials dealt for `s`, let the payload have the length of the setting, let the hashes read the game's tables
at this digest, let the game hold no vote of the party in `s`, and let the party's seed not be zero. Then the call
sends the vote and the tags that the real game with a dealer answers under the party's seed, each value cut to its length. Two strings with one digest count as one message.
That the share was not used before is a premise on the game's state, which the call does not test. The premises need
strings of 24 bytes or more in the model, and `Fills` lets shorter payloads in. -/
def LockIsStep : Prop :=
  ∀ (P : _root_.QuorumLock.Params) (U : P.F) [X : Ext] (H : Hashes P.F) (R : Reading P) (w : World P) (st : State P)
    (Φ : Polys P) (s : P.Slot) (i : P.Honest) (g : P.Msg) (x : P.Payload) (share : Share) (m payload : Slice U8),
    Root U → Plays U X share.params H → Holds U share Φ → share.instance = R.inst s → share.index.val = R.index i →
    (∀ j, R.index j < share.params.n.val) → R.Fills share.params x payload.val →
    w.φ = 0 → st.ψ s = some (asFunctions Φ) → st.voted s i = none → (∃ y ∈ (R.seed (w.seed i)).val, y ≠ 0#u8) →
    let d := H.digest (R.inst s) m.val
    R.names d = (s, g) → ReadsTable U X R H share.params w d →
    share.lock m payload (R.seed (w.seed i)) ⦃ r => ∃ b M, r = .Ok b ∧ (w.step st (.lock s i g x)).1.vote = some M ∧
      Shows U R share.params b.val M fun j => (w.step (w.step st (.lock s i g x)).2 (.tag s i j)).1.out ⦄

/-- The reading of parties, seeds, salts and payloads loses nothing, the model's strings are long enough to be cut, and each field element has its words. -/
structure Fits (U : P.F) (R : Reading P) (p : Params) : Prop where
  index : R.index.Injective
  seed : R.seed.Injective
  salt : R.salt.Injective
  string : R.string.Injective
  long : ∀ x, 32 ≤ (R.string x).length ∧ p.payload.val ≤ (R.string x).length
  onto : ∀ y, ∃ a, Reduced a ∧ elem U a = y

/-- **Some outside calls read the tables of each world**, at all digests and beside any function `D` for digests, if the setting is `Valid`, the reading `Fits`
and the model has at most five multipliers. Next, let
`msg` write the model's messages as strings, and let no two pairs of a set `S` of slots and messages share a digest under
`D`. Then some choice of `names` gives each pair of `S` back. The claim shows that premises can be met and is no reduction:
the calls are chosen after the world and the names after `S`, and the dealer's hash is left free. -/
def TablesPlay : Prop :=
  ∀ (P : _root_.QuorumLock.Params) (U : P.F) (R : Reading P) (p : Params) (D : Seed → List U8 → Digest),
    Valid p → P.K ≤ 5 → Fits U R p →
    (∀ w, ∃ X H, Plays U X p H ∧ H.digest = D ∧ ∀ d, ReadsTable U X R H p w d) ∧
    ∀ (msg : P.Msg → List U8) (S : Set (P.Slot × P.Msg)), S.InjOn (fun t => D (R.inst t.1) (msg t.2)) →
      ∃ names : Digest → P.Slot × P.Msg, ∀ t ∈ S, names (D (R.inst t.1) (msg t.2)) = t
end Model

/-! ## Opening -/

section Search
variable {n : ℕ} (rej : Fin n → Fin n → Prop) (T ρ : ℕ)

/-- The lowest party with a property. -/
noncomputable def least (p : Fin n → Prop) : Option (Fin n) := (List.finRange n).find? fun u => decide (p u)
/-- The `T` lowest parties of `W`. -/
def lowest (W : Finset (Fin n)) : Finset (Fin n) := W.filter fun i => (W.filter (· < i)).card < T
/-- Trimming, where each of at most `k` steps removes the lowest party that may go. -/
noncomputable def trim : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, W => W
  | k + 1, W =>
    match least fun u => T ≤ W.card ∧ u ∈ W ∧ (rej u u ∨ W.card < T + (conflicts rej W u).card) with
    | none => W
    | some u => trim k (W.erase u)
/-- The set that a leaf tests, if any. -/
noncomputable def finish (W : Finset (Fin n)) : List (Finset (Fin n)) :=
  if T ≤ (W \ accusers rej W).card then [lowest T (W \ accusers rej W)] else []
/-- The loop of at most `k` turns, each on the lowest party with `ρ` rejecters. -/
noncomputable def turns : ℕ → Finset (Fin n) → List (Finset (Fin n))
  | 0, W => finish rej T W
  | k + 1, W =>
    match least fun u => T ≤ W.card ∧ u ∈ W ∧ ρ ≤ (rejecters rej W u).card with
    | none => finish rej T W
    | some u => finish rej T (trim rej T n (W \ conflicts rej W u)) ++ turns k (trim rej T n (W.erase u))
/-- The sets that the search tests, in order. -/
noncomputable def sets (W0 : Finset (Fin n)) : List (Finset (Fin n)) := lowest T W0 :: turns rej T ρ n (trim rej T n W0)
end Search

/-- **These choices give a run of the model's search**. -/
def SearchIsRun : Prop :=
  ∀ (n T ρ : ℕ) (rej : Fin n → Fin n → Prop) (W0 : Finset (Fin n)), T ≤ W0.card → Run rej T ρ W0 (sets rej T ρ W0)

section Votes
variable (H : Hashes F) (p : Params) (d : Digest) (votes : Fin p.n.val → Option Vote)

/-- `votes` lists the vote in each string of `sent`, or none where the string is no vote. -/
def Lists (sent : List (alloc.vec.Vec U8)) : Prop := ∀ i b, sent[i.val]? = some b → ∀ v, Sent p b.val v ↔ votes i = some v
/-- The parties whose string is a vote. -/
def voters : Finset (Fin p.n.val) := univ.filter fun i => (votes i).isSome
/-- The row that a party sent. -/
noncomputable def rowOf (j : Fin p.n.val) : F[X] := (votes j).elim 0 fun v => poly U v.row.val
/-- The row of `j` does not fit the tag of `i`. -/
def Rejects (i j : Fin p.n.val) : Prop := ∃ v, votes i = some v ∧ (votes j).isSome ∧
  tagAt p v j ≠ H.tag d v.salt (i + 1) (j + 1) ((rowOf U p votes j).eval (pt i))
/-- The check of `i` passes under `y`. -/
def Passes (i : Fin p.n.val) (y : F) : Prop := ∃ v, votes i = some v ∧ v.check = H.check d v.salt (i + 1) y
/-- The rows of `J`, interpolated at 0. -/
noncomputable def guess (J : Finset (Fin p.n.val)) : F[X] := interp J (fun i => pt i.val) (rowOf U p votes)
/-- The test on `J` keeps its polynomial. -/
def Keeps (J : Finset (Fin p.n.val)) : Prop :=
  Kept (p.n.val - p.f.val) (fun i => pt i.val) (Passes H p d votes) (voters p votes) (guess U p votes J)
/-- The sets that Open tests on these votes. -/
noncomputable def tested : List (Finset (Fin p.n.val)) :=
  sets (Rejects U H p d votes) (p.n.val - p.f.val) (p.f.val / 2 + 1) (voters p votes)
/-- What the key `y` opens in the vote of `i`. -/
noncomputable def payloadOf (i : Fin p.n.val) (y : F) : Option (List U8) :=
  (votes i).bind fun v => if Passes H p d votes i y then some (xor (H.pad d v.salt (i + 1) y) v.ciphertext.val) else none
end Votes

/-- **Open.** On any strings, the call keeps the polynomial of the first tested set that passes, counts the tests and
opens each payload whose check passes. It fails if there are fewer than `T` votes or no set passes. -/
def OpenRefines : Prop :=
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (H : Hashes F) (p : Params) inst (m : Slice U8) (sent : Slice (alloc.vec.Vec U8))
    (votes : Fin p.n.val → Option Vote), Root U → Valid p → Plays U X p H → Lists p votes sent.val →
    let d := H.digest inst m.val
    quorum_lock.open.open p inst m sent ⦃ r => match r with
      | .Ok o => sent.val.length = p.n.val ∧ p.n.val - p.f.val ≤ (voters p votes).card ∧ ∃ before J after,
          tested U H p d votes = before ++ J :: after ∧ (∀ J' ∈ before, ¬ Keeps U H p d votes J') ∧ Keeps U H p d votes J ∧
          o.tests.val = before.length + 1 ∧ AllReduced o.keys.val (p.f.val + 1) ∧ poly U o.keys.val = guess U p votes J ∧
          o.payloads.val.map (·.map (·.val)) = List.ofFn fun i => payloadOf H p d votes i ((guess U p votes J).eval (pt i))
      | .Err e => if sent.val.length = p.n.val then e = .Closed ∧ ((voters p votes).card < p.n.val - p.f.val ∨
          ∀ J ∈ tested U H p d votes, ¬ Keeps U H p d votes J) else e = .Malformed ⦄

/-- **A single vote.** Decoding accepts the strings that are votes, and a polynomial of keys opens a vote that comes late. -/
def VoteRefines : Prop :=
  (∀ p (b : Slice U8), Valid p → Vote.decode p b ⦃ r => (∀ e, r = .Err e → e = .Malformed) ∧ ∀ v, Sent p b.val v ↔ r = .Ok v ⦄) ∧
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (H : Hashes F) (p : Params) b (v : Vote) d (i : Usize) (keys : Slice Elem),
    Root U → Plays U X p H → Sent p b v → (∀ a ∈ keys.val, Reduced a) →
    let y := (poly U keys.val).eval (pt i.val)
    v.decrypt d i keys ⦃ o => o.map (·.val) = if i.val < 200 ∧ v.check = H.check d v.salt (i.val + 1) y then
      some (xor (H.pad d v.salt (i.val + 1) y) v.ciphertext.val) else none ⦄

/-- Any strings have such a list of votes. -/
def ListsExist : Prop := ∀ (p : Params) (sent : List (alloc.vec.Vec U8)), Valid p → ∃ votes, Lists p votes sent

/-- **The smaller calls**: sizes, the string of a vote, and the two tests that a receiver makes on a vote. -/
def PartsRefine : Prop :=
  (∀ p, Valid p → Params.impl.n p = ok p.n ∧ Params.impl.f p = ok p.f ∧ p.t ⦃ r => r.val = p.n.val - p.f.val ⦄ ∧
    p.vote_len ⦃ r => r.val = 40 + 26 * (p.f.val + 1) + p.tag.val * p.n.val + p.payload.val ⦄ ∧
    p.share_len ⦃ r => r.val = 26 * (p.terms.val + 1) * (p.n.val + 1) ⦄) ∧
  (∀ p b (v : Vote), Valid p → Sent p b v → v.encode ⦃ r => r.val = b ⦄) ∧
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (H : Hashes F) (p : Params) b (v : Vote) d (i j : Usize) (l : Slice Elem),
    Root U → Valid p → Plays U X p H → Sent p b v → (∀ a ∈ l.val, Reduced a) →
    let y := (poly U l.val).eval (pt i.val)
    v.passes d i l ⦃ r => r = true ↔ i.val < 200 ∧ v.check = H.check d v.salt (i.val + 1) y ⦄ ∧
    v.rejects p d i j l ⦃ r => r = false ↔
      i.val < p.n.val ∧ j.val < p.n.val ∧ tagAt p v j.val = H.tag d v.salt (i.val + 1) (j.val + 1) y ⦄

/-- The string at the place `i` is what `lock` gave for `m` and `x`, on the share of `Φ` for this party and instance. -/
def SentLock [Ext] (Φ : Coeffs F K T f) (p : Params) (inst : Seed) (m x : Slice U8) (sent : List (alloc.vec.Vec U8)) (i : ℕ) :
    Prop :=
  ∃ s seed b, Holds U s Φ ∧ s.params = p ∧ s.instance = inst ∧ s.index.val = i ∧ s.lock m x seed = ok (.Ok b) ∧ sent[i]? = some b

/-- **Open gives no false key and no false payload, however few honest parties vote for the message.** The parties of
`Locked` sent their locks on `m`, at most `f` parties are corrupt, and the others may be silent or vote for other messages.
The one premise is on the test that passes: outside the corrupt set, a check passes only for a party of `Locked` and under
its own key. `ChecksBind` bounds a second key in a game of its own, which no claim joins to the code, and Lean does not
bound a vote for another message that passes. Then a result `Ok` means that locks and corrupt parties make a quorum. It
holds `Φ(0, ·)`, the true payload of each party of `Locked`, and nothing for the other honest parties. -/
def OpenIsSafe : Prop :=
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (H : Hashes F) (K T f : ℕ) (Φ : Coeffs F K T f) (α : Fin K → F) (p : Params) inst
    (m : Slice U8) (sent : Slice (alloc.vec.Vec U8)) (votes : Fin p.n.val → Option Vote) (Corrupt Locked : Finset (Fin p.n.val))
    (x : Fin p.n.val → Slice U8), Root U → Sized p K T f → Plays U X p H → Lists p votes sent.val →
    let d := H.digest inst m.val
    Mults U X d α → Corrupt.card ≤ f → (∀ i ∈ Locked, SentLock U Φ p inst m (x i) sent.val i) →
    (∀ (before : List _) J after, tested U H p d votes = before ++ J :: after → (∀ J' ∈ before, ¬ Keeps U H p d votes J') →
      Keeps U H p d votes J → ∀ i ∉ Corrupt, Passes H p d votes i ((guess U p votes J).eval (pt i)) →
        i ∈ Locked ∧ (guess U p votes J).eval (pt i) = mixed Φ α 0 (pt i)) →
    quorum_lock.open.open p inst m sent ⦃ r => ∀ o, r = .Ok o → T ≤ (Locked ∪ Corrupt).card ∧
      (∀ y, (poly U o.keys.val).eval y = mixed Φ α 0 y) ∧
      (∀ i ∈ Locked, (o.payloads.val[i.val]?.bind id).map (·.val) = some (x i).val) ∧
      ∀ i ∉ Locked ∪ Corrupt, o.payloads.val[i.val]? = some none ⦄

/-- **A quorum opens, whatever corrupt parties send.** Let all voters but `f` send what `lock` gave them for `m` on a share of
`Φ`, and let `T` of them do so. At `N = 3f + 1` with `f` corrupt parties these are all honest parties. The premise on tags is
the model's, and its chance is bounded by Lemma 3 of proofs/quorum-lock.md and not in Lean. The premise on checks is asked only at the tests that run, up to the
first that passes. Then the call finds `Φ(0, ·)` within `⌈f/2⌉ + 2` tests, and gives each honest voter's true payload. -/
def LocksOpen : Prop :=
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (H : Hashes F) (K T f : ℕ) (Φ : Coeffs F K T f) (α : Fin K → F) (p : Params) inst
    (m : Slice U8) (sent : Slice (alloc.vec.Vec U8)) (votes : Fin p.n.val → Option Vote) (Corrupt : Finset (Fin p.n.val))
    (x : Fin p.n.val → Slice U8), Root U → Sized p K T f → Plays U X p H → sent.val.length = p.n.val → Lists p votes sent.val →
    let d := H.digest inst m.val
    let key (i : Fin p.n.val) := mixed Φ α 0 (pt i)
    Mults U X d α → Corrupt.card ≤ f → T ≤ (voters p votes \ Corrupt).card →
    (∀ i ∈ voters p votes \ Corrupt, SentLock U Φ p inst m (x i) sent.val i) →
    (∀ j ∈ voters p votes, (∃ y, (rowOf U p votes j).eval y ≠ mixed Φ α (pt j) y) →
      ((voters p votes \ Corrupt).filter fun i => ¬ Rejects U H p d votes i j).card + (f / 2 + 1) ≤ T) →
    (∀ (before : List _) J after, tested U H p d votes = before ++ J :: after → (∀ J' ∈ before, ¬ Keeps U H p d votes J') →
      ∀ i ∈ voters p votes \ Corrupt, Passes H p d votes i ((guess U p votes J).eval (pt i)) →
        (guess U p votes J).eval (pt i) = key i) →
    quorum_lock.open.open p inst m sent ⦃ r => ∃ o, r = .Ok o ∧ (∀ y, (poly U o.keys.val).eval y = mixed Φ α 0 y) ∧
      o.tests.val ≤ (f + 1) / 2 + 2 ∧
      ∀ i ∈ voters p votes \ Corrupt, (o.payloads.val[i.val]?.bind id).map (·.val) = some (x i).val ⦄

end Refine.QuorumLock
