import Refine.GlazeDealer.Statement.Groups
import Refine.Glaze.Statement.GameShape
import Refine.Glaze.Statement.Public
/-! # The dealer's calls (section 5 of specs/glaze.md and section 3 of specs/glaze-centred.md) -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes)
open Fips204 (R Rq real modq matrixVector untransform power2Round pkEncode pkDecode)
open Mldsa (par read used matrixOf)
open Play (Keeps)
open List (range Forall₂)

/-! ## Shares that add up modulo q -/

/-- A x_1 + x_2 modulo q, where the first l polynomials of x are x_1. -/
def image {k l : ℕ} (A : Vector (Vector Rq l) k) (x : ℕ → R) : Vector Rq k :=
  Fips204.add (matrixVector (untransform A) (modq (.ofFn fun j => x j))) (modq (.ofFn fun i => x (l + i)))
/-- The sum of the shares, less D u_0. -/
def total (D : ℤ) (u : Option (List R)) (shares : List (List R)) (j : ℕ) : R :=
  .ofFn fun c => (shares.map fun x => (x[j]!)[c]).sum - D * u.elim 0 fun u => (u[j]!)[c]
/-- The sum of the shares less D u_0 has the image D t modulo q, for t = 2^13 t1 + t0. The preimage need not be short, and anyone
can form such shares from t, so the test finds faults only. -/
def AddsUp {k l : ℕ} (A : Vector (Vector Rq l) k) (t1 : Vector R k) (t0 : List R) (D : ℤ) (u : Option (List R))
    (shares : List (List R)) : Prop :=
  image A (total D u shares) = modq (.ofFn fun i => .ofFn fun c => D * (2 ^ 13 * t1[i][c] + (t0[i.val]!)[c]))
/-- D = lcm(1, ..., N - T + 1). -/
def scaleOf (r : params.Row) : ℕ := (Finset.Icc 1 (r.n.val - r.t.val + 1)).lcm id
def ids (M : List dealer.Member) : List ℕ := M.map (·.id.val)
def restOf (m : dealer.Member) : key.Rest := ⟨m.rest, m.scale⟩
/-- Two members hold a key alike just at both ends of their pair. -/
def Cross (a b : dealer.Member) : Prop := ∀ x < a.pairs.val.length, ∀ y < b.pairs.val.length,
  (strs a.pairs.val)[x]! = (strs b.pairs.val)[y]! ↔ x = b.id.val ∧ y = a.id.val
/-- The members rise below N, have the lengths and the scale of the row, pair keys with all other parties that are not zero and differ, and an own key apart from
these, and hold
shares below 2^40 that add up and, at N = T, are the rests. Each two members meet Cross, and a zero rest has a zero share. At N > T nothing else ties a rest to its share. -/
structure Whole (r : params.Row) (p : fips.Public) (A : Matrix r.format) (u : Option (List Ints)) (M : List dealer.Member) : Prop where
  placed : (ids M).Pairwise (· < ·) ∧ ∀ i ∈ ids M, i < r.n.val
  sized : ∀ m ∈ M, m.share.length = polys r ∧ m.rest.length = polys r ∧ m.pairs.length = r.n.val
  apart : ∀ m ∈ M, m.scale.val = scaleOf r ∧ let x := others (strs m.pairs.val) (range r.n.val) m.id.val; .replicate 32 0 ∉ x ∧ x.Nodup
  own : ∀ m ∈ M, OwnApart (strs m.pairs.val) m.id.val
  short : ∀ m ∈ M, ∀ x ∈ m.share.val, Small 40 (ip x)
  adds : AddsUp A (pkDecode _ (text p.pk)).2 (p.t0.val.map ip) (scaleOf r) (u.map (·.map ip)) (M.map (·.share.val.map ip))
  rests : r.n = r.t → ∀ m ∈ M, m.share = m.rest
  paired : M.Pairwise Cross
  filled : ∀ m ∈ M, (∀ a ∈ m.rest.val, ip a = 0) → ∀ a ∈ m.share.val, ip a = 0
/-- The kappa of each member, or the first check that fails. -/
def checked (verdict : key.Rest → Except key.KeyCheck (R × R)) (M : List dealer.Member) : Except dealer.Dealing (List R) :=
  M.mapM fun m => ((verdict (restOf m)).map (·.1)).mapError .Check
/-- The same refusal, or values in the relation. -/
def Told {α β : Type} (S : α → β → Prop) : core.result.Result α dealer.Dealing → Except dealer.Dealing β → Prop
  | .Ok a, .ok b => S a b
  | .Err e, .error e' => e = e'
  | _, _ => False
/-- The name g of the public key. -/
def nameOf (p : fips.Public) : Bytes := digest cshake "glaze/pool-group" [text p.pk]

/-! ## entries -/

def entries (l : list.List) (r : params.Row) (d : params.Derived) (p : fips.Public) (A : Matrix r.format) (u : Option (List Ints))
    (M : List dealer.Member) : Except dealer.Dealing (List R) :=
  if (r.number ∈ l.rows.val ∧ M.length = r.signers.val ∧ (l.sets.val = [] ∨ setMask (ids M) ∈ nats l.sets.val)) ∧ Suits r p u ∧
    Whole r p A u M then checked (Listed.verdict d) M else .error .Unsupported
/-- The entry holds the values of the member m, half of kappa, the digest of all these, and the version 1. -/
def IsEntry (r : params.Row) (p : fips.Public) (M : List dealer.Member) (e : list.Entry) (x : dealer.Member × R) : Prop :=
  (e.id, e.share, e.rest, e.scale, e.pairs) = (x.1.id, x.1.share, x.1.rest, x.1.scale, x.1.pairs) ∧ e.row = r.number ∧
  nats e.set.val = ids M ∧ ints e.kappa.val = x.2.toList.take 128 ∧ bytes e.digest.val = Listed.stamp (nameOf p) e ∧
  e.version.val = 1
def AreEntries (r : params.Row) (p : fips.Public) (M : List dealer.Member) (E : Vec list.Entry) (κ : List R) : Prop :=
  Forall₂ (IsEntry r p M) E.val (M.zip κ)
/-- **entries** never panics, on any members, and gives the entries or the refusal of the text, for one set at one row. -/
def Entries : Prop := ∀ [Ext] l n p (u : Option (Slice Ints)) (M : Slice dealer.Member), Words64 →
  ((∀ r, IsListed r → r.number ≠ n) → dealer.entries l n p u M = .ok (.Err .Unsupported)) ∧
  ∀ r d A, IsListed r → r.number = n → params.derive r = .ok d → Given r p A →
    dealer.entries l n p u M ⦃ y => Told (AreEntries r p M.val) y (entries l r d p A (u.map (·.val)) M.val) ⦄

/-! ## assemble -/

def assembled (r : params.Row) (d : params.Derived) (π : Params) (p : fips.Public) (A : Matrix r.format)
    (u : Option (List Ints)) (M : List dealer.Member) : Except dealer.Dealing (List R) :=
  if M.length = r.signers.val ∧ Suits r p u ∧ Proved π ∧ Whole r p A u M then checked (Listed.designed r d) M
  else .error .Unsupported
/-- The key holds the values of the member m, the set, the name of the public key, kappa and what key::shape forms. -/
def IsKey (r : params.Row) (d : params.Derived) (p : fips.Public) (M : List dealer.Member)
    (K : session.Key) (x : dealer.Member × R) : Prop :=
  (K.id, K.share, K.scale, K.pairs) = (x.1.id, x.1.share, x.1.scale, x.1.pairs) ∧ nats K.set.val = ids M ∧
  bytes K.group.val = nameOf p ∧ K.list = none ∧ ip K.tested.kappa = x.2 ∧ Keeps Start.reciprocal Start.root r d (restOf x.1) K.tested.kappa K.tested
def AreKeys [Ext] (r : params.Row) (d : params.Derived) (π : Params) (p : fips.Public) (A : Matrix r.format)
    (u : Option (Vec Ints)) (M : List dealer.Member) (y : alloc.sync.Arc session.Group × Vec session.Key) (κ : List R) : Prop :=
  (∃ t s L, y.1 = ⟨group r π p u d t s none⟩ ∧ Made (group r π p u d t s none) A L) ∧
  Forall₂ (IsKey r d p M) y.2.val (M.zip κ)
/-- **assemble** refuses another count of members and each row outside the crate's 31 with no number. On these it never
panics and gives the group and the keys, or the refusal, of the text. -/
def Assembles : Prop := ∀ [Ext] (r : params.Row) π p (u : Option (Vec Ints)) (M : Vec dealer.Member),
  (M.length ≠ r.signers.val ∨ ¬ IsRow r → dealer.assemble r π p u M = .ok (.Err .Unsupported)) ∧
  ∀ d A, Words64 → IsRow r → params.derive r = .ok d → Given r p A →
    dealer.assemble r π p u M ⦃ y => Told (AreKeys r d π p A u M.val) y (assembled r d π p A (u.map (·.val)) M.val) ⦄

/-! ## The deal at N = T -/

/-- The variances of a piece on the two parts, as fractions. -/
def variances (r : params.Row) : (ℕ × ℕ) × ℕ × ℕ :=
  if ints r.widths.val = [7200, 1475] then ((5184, 100), 2175625, 10 ^ 6)
  else (((ints r.widths.val)[0]!.natAbs ^ 2, 10 ^ 6), (ints r.widths.val)[1]!.natAbs ^ 2, 10 ^ 6)
/-- The stream names the format, T, N, the width of the argument's hash and the variances. -/
def form (r : params.Row) (hash : ℕ) : Bytes := let v := variances r
  label (match r.format with | .MlDsa65 => "ML-DSA-65" | .MlDsa87 => "ML-DSA-87") ++
    [r.t.val, r.n.val, hash, v.1.1, v.1.2, v.2.1, v.2.2].flatMap (le 8)
structure Deal where
  pieces : List (List R)
  rho : Bytes
  pair : ℕ → ℕ → Bytes
/-- The pairs i < j of n parties, in order. -/
def couples (n : ℕ) : List (ℕ × ℕ) := (range n ×ˢ range n).filter fun x => x.1 < x.2
/-- One piece for each party by Rime's sampler, then rho, a key for each pair, and an own key for each party. No value means that a draw never ends. -/
def deal (r : params.Row) (hash : ℕ) (seed : Bytes) : Option Deal := do
  let f := stream cshake "glaze/deal" [seed, form r hash]; let v := variances r
  let (x, i) ← draws (Nonce.draw₂ (par (setOf r.format)).l (par (setOf r.format)).k ⟨[], 1, 0, 0, v.1, v.2, v.2⟩ f) r.n.val 0
  pure ⟨x, read f i 32, fun a b => if a = b then read f (i + 32 + 32 * ((couples r.n.val).length + a)) 32
    else read f (i + 32 + 32 * (couples r.n.val).idxOf (min a b, max a b)) 32⟩
def Deal.matrix (y : Deal) (f : params.Format) : Matrix f := matrixOf (par (setOf f)) real used y.rho
/-- The public part is that of the sum of the pieces, and party i holds piece i as its share and its rest. -/
structure Deal.Held (y : Deal) (r : params.Row) (p : fips.Public) (M : List dealer.Member) : Prop where
  key : p.format = r.format ∧ KeyIs r.format p (y.matrix r.format) ∧ bytes p.rho.val = y.rho
  low : Low r.format p
  t : let t := image (y.matrix r.format) (total 0 none y.pieces)
    text p.pk = pkEncode _ y.rho (t.map (·.map fun x => (power2Round x).1)) ∧
    p.t0.val.map ip = (t.map (·.map fun x => (power2Round x).2)).toList
  members : M.map (fun m => (m.id.val, m.share.val.map ip, m.rest.val.map ip, m.scale.val, strs m.pairs.val)) =
    y.pieces.mapIdx fun i x => (i, x, x, 1, (range r.n.val).map (y.pair i))
/-- All N parties sign, and the argument has one of its two sets. -/
def Dealable (r : params.Row) (π : Params) : Prop := r.t = r.n ∧ r.signers = r.n ∧ Proved π

/-- **deal_for** refuses unless the row is one of the crate's 31 with no number, all N = T parties sign and the argument has one of its sets, and it is then assemble on the deal of the text.
**deal** is deal_for at the row of Table 1 with T = N. -/
def Deals : Prop := ∀ [Ext] π seed, Words64 →
  (∀ r, (¬ IsRow r ∨ ¬ Dealable r π → dealer.deal_for r π seed = .ok (.Err .Unsupported)) ∧ (IsRow r → Dealable r π →
    match deal r π.hash_bytes.val (bytes seed.val) with
    | none => dealer.deal_for r π seed = .div
    | some y => ∃ p, ∃ M : Vec dealer.Member, y.Held r p M.val ∧ dealer.deal_for r π seed = dealer.assemble r π p none M)) ∧
  ∀ a, params.ROWS = .ok a → ∀ t n, (∀ r ∈ a.val, r.t = t → r.n = n → t = n → dealer.deal t n π seed = dealer.deal_for r π seed) ∧
    ((t ≠ n ∨ ∀ r ∈ a.val, ¬ (r.t = t ∧ r.n = n)) → dealer.deal t n π seed = .ok (.Err .Unsupported))
/-- **deal_listed**, on a list that passes CheckList, refuses at N > T or another argument. Else it deals from the seed of the list at the class
of the key, and gives the entries of all parties at each row of the list, or the first refusal. -/
def DealsListed : Prop := ∀ [Ext] (l : list.List) π seed c (row : U8 → params.Row) (d : U8 → params.Derived), Words64 →
  Listed.CheckList c (nats l.rows.val) (nats l.sets.val) →
  (∀ n ∈ l.rows.val, IsListed (row n) ∧ (row n).number = n ∧ params.derive (row n) = .ok (d n)) →
  let r := row l.rows.val[0]!
  let seed' := (digest cshake "glaze/deal-list" [bytes seed.val, le 1 l.rows.length ++ bytes l.rows.val,
    le 4 l.sets.length ++ (nats l.sets.val).flatMap (le 4)]).take 32
  if Dealable r π then match deal r π.hash_bytes.val seed' with
    | none => dealer.deal_listed l π seed = .div
    | some y => ∃ p M, y.Held r p M ∧ dealer.deal_listed l π seed ⦃ x => Told
        (fun a κ => a.1 = p ∧ Forall₂ (fun E (z : U8 × List R) => AreEntries (row z.1) p M E z.2) a.2.val (l.rows.val.zip κ)) x
        (l.rows.val.mapM fun n => entries l (row n) (d n) p (y.matrix _) none M) ⦄
  else dealer.deal_listed l π seed = .ok (.Err .Unsupported)

end Refine.Glaze.Dealer
