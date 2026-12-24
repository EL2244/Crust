import Refine.GlazeJoined.Statement.Calls
import Refine.GlazeJoined.Statement.Check
import Refine.GlazeJoined.Statement.Shape
/-! # Lists, entries, the deal, the load and the group (section 3 of specs/glaze-joined.md), in the plain kind

The key check is that of Refine.Glaze.Listed on the numbers of this form. Deals has content at the rows 206 and 207 alone, where N = T. At N > T the
members come from outside, and nothing ties a rest to its share. -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R Rq real modq matrixVector untransform power2Round pkEncode pkDecode)
open Mldsa (par read used matrixOf)
open List (Forall₂)
open Glaze (Words64 Small Ints Vec cshake digest stream draws ip text strs setOf setMask rounded)
open Glaze.Listed (signed verdict)
open Glaze.Dealer (Matrix KeyIs Low polys)
open Glaze.Nonce (wideOf)
open Glaze.Start (reciprocal root)
open glaze.dealer (Member)

/-! ## Lists -/

/-- The row with the number n in the form f. -/
def RowAt (f : form.Form) (n : ℕ) (r : rows.Row) : Prop := IsRow r ∧ r.core.number.val = n ∧ r.form = f
/-- CheckList: the rows rise and are of one class, and the sets rise and have listed sizes. A set has bit i for party i. -/
def CheckList (f : form.Form) (named sets : List ℕ) : Prop := named ≠ [] ∧ named.Pairwise (· < ·) ∧ sets.Pairwise (· < ·) ∧ ∃ c : rows.Row,
  (∀ n ∈ named, ∃ r, RowAt f n r ∧ r.core.format = c.core.format ∧ r.core.widths = c.core.widths ∧ r.core.t = c.core.t ∧ r.core.n = c.core.n ∧
    groupSize r = groupSize c) ∧
  ∀ s ∈ sets, s < 2 ^ c.core.n.val ∧ ∃ n ∈ named, ∃ r, RowAt f n r ∧ r.core.signers.val = #{i ∈ range 32 | s.testBit i}
def Checked (l : keys.List) : Prop := CheckList l.form (nats l.rows.val) (nats l.sets.val)
def Serves (l : keys.List) (r : rows.Row) (set : List ℕ) : Prop :=
  r.core.number ∈ l.rows.val ∧ r.form = l.form ∧ set.length = r.core.signers.val ∧ (l.sets.val = [] ∨ setMask set ∈ nats l.sets.val)
/-- The seed of a deal, where row gives the row of each number. -/
def dealSeed (l : keys.List) (row : U8 → rows.Row) (fresh : Bytes) : Bytes :=
  digest cshake "glaze-joined/deal-list" [fresh, l.rows.val.flatMap (record ∘ row), (nats l.sets.val).flatMap (le 4)]
/-- **The calls on lists.** -/
def Lists : Prop := Words64 →
  (∀ f (rows : Slice U8) (sets : Slice U32), keys.List.formed f rows sets ⦃ o => o.map (fun l => (l.form, l.rows.val, l.sets.val)) =
    if CheckList f (nats rows.val) (nats sets.val) then some (f, rows.val, sets.val) else none ⦄ ∧
    keys.List.new rows sets = keys.List.formed ⟨1#u8, 192#u8⟩ rows sets) ∧
  ∀ l : keys.List, (∀ n, l.row n ⦃ o => ∀ r, o = some r ↔ n ∈ l.rows.val ∧ RowAt l.form n.val r ⦄) ∧
    (∀ r (set : Slice Usize), l.serves r set ⦃ b => b = true ↔ Serves l r (nats set.val) ⦄) ∧
    ∀ row fresh out, Checked l → l.sets.length < 2 ^ 32 → (∀ n ∈ l.rows.val, RowAt l.form n.val (row n)) →
      l.seed fresh out ⦃ y => bytes y.val = dealSeed l row (bytes fresh.val) ⦄

/-! ## Tests on a member -/
variable (r : rows.Row)
/-- The set rises below N and holds the party, and lengths and scale are those of the row. -/
def Sized (set : List ℕ) (id : ℕ) (share rest : List Ints) (pairs : ℕ) (D : ℤ) : Prop := id ∈ set ∧ set.Pairwise (· < ·) ∧
  (∀ i ∈ set, i < r.core.n.val) ∧ share.length = polys r.core ∧ rest.length = polys r.core ∧ pairs = r.core.n.val ∧ D = scaleOf r
/-- No entry of the share passes most in size, and at N = T the share is the rest. -/
def Short (share rest : List Ints) (most : ℤ) : Prop := (∀ x ∈ share, ∀ v ∈ ip x, |v| ≤ most) ∧ (r.core.n = r.core.t → share = rest)
/-- H_entry under the key named g, at version 1, which load alone tests; no claim is on another version, or on a build raising it. -/
def stamp (g : Bytes) (e : keys.Entry) : Bytes := digest cshake "glaze-joined/entry" [g, le 1 1, le 1 e.id.val, record r, le 4 (setMask (nats e.set.val)),
  signed 4 [e.scale.val], signed 8 (e.share.val.flatMap (ints ·.val)), signed 8 (e.rest.val.flatMap (ints ·.val)), signed 4 (ints e.kappa.val),
  (nats e.set.val).flatMap ((strs e.pairs.val)[·]!)]

/-! ## The dealer -/

def ids (M : List Member) : List ℕ := M.map (·.id.val)
/-- The name g of the public key. -/
def nameOf (p : glaze.fips.Public) : Bytes := digest cshake "glaze/pool-group" [text p.pk]
/-- A x_1 + x_2 modulo q, where the first l polynomials of x are x_1. -/
def image {k l : ℕ} (A : Vector (Vector Rq l) k) (x : ℕ → R) : Vector Rq k :=
  Fips204.add (matrixVector (untransform A) (modq (.ofFn fun j => x j))) (modq (.ofFn fun i => x (l + i)))
/-- The floor on the squared length of a part of j polynomials and width w. It is zero for keys that are not recentred. -/
def floor (j : ℕ) (w : ℤ) : ℤ := if r.core.t.val < r.core.n.val ∧ 13 ≤ r.core.t.val then j * 256 * w * w / 20000 else 0
/-- The shares add up over the integers to D (s + u_0), for a vector s with entries in [-2^13, 2^13), parts that reach the floor, and the image t. -/
def AddsUp (p : glaze.fips.Public) (A : Matrix p.format) (u : Option (List Ints)) (M : List Member) : Prop := ∃ s : ℕ → R,
  (∀ j < polys r.core, ∀ c : Fin 256, -2 ^ 13 ≤ (s j)[c] ∧ (s j)[c] < 2 ^ 13 ∧
    (M.map fun m => (ip m.share.val[j]!)[c]).sum = scaleOf r * ((s j)[c] + u.elim 0 fun u => (ip u[j]!)[c])) ∧
  (let P := par (setOf r.core.format); floor r P.l (ints r.core.widths.val)[0]! ≤ ∑ j ∈ range P.l, Glaze.sq (s j).toList ∧
    floor r P.k (ints r.core.widths.val)[1]! ≤ ∑ j ∈ range P.k, Glaze.sq (s (P.l + j)).toList) ∧
  image A s = modq (.ofFn fun i => .ofFn fun c => 2 ^ 13 * (pkDecode _ (text p.pk)).2[i][c] + (ip p.t0.val[i.val]!)[c])
/-- The keys that the members hold toward the parties outside their set. -/
def outside (M : List Member) : List Bytes :=
  M.flatMap fun a => ((List.range a.pairs.length).filter (· ∉ ids M)).map ((strs a.pairs.val)[·]!)
/-- Each pair of members holds one key, and these keys, the own keys and the keys toward other parties are not zero and differ. -/
def Agree (M : List Member) : Prop := let key (a b : Member) := (strs a.pairs.val)[b.id.val]!
  (∀ a ∈ M, ∀ b ∈ M, key a b = key b a) ∧
  let x := (M.zipIdx.flatMap fun (a, i) => (M.drop i).map (key a)) ++ outside M; zeros 32 ∉ x ∧ x.Nodup
def entries (l : keys.List) (d : glaze.params.Derived) (p : glaze.fips.Public) (A : Matrix p.format) (u : Option (List Ints)) (M : List Member) :
    Except keys.Dealing (List R) :=
  if Serves l r (ids M) ∧ groupSize r = 0 ∧ KeyFits r p ∧ CentreFits r u ∧ (∀ m ∈ M, Sized r (ids M) m.id.val m.share.val m.rest.val m.pairs.length m.scale.val ∧
    Short r m.share.val m.rest.val (2 ^ 40 - 1)) ∧ Agree M ∧ AddsUp r p A u M then
    M.mapM fun m => match verdict d ⟨m.rest, m.scale⟩ with
      | .error e => .error (.Check e)
      | .ok y => if Thin r (m.rest.val.map ip) m.scale.val then .error .Unsupported else .ok y.1
  else .error .Unsupported
/-- The entry holds the values of the member, the share as centred residues modulo the prime, half of kappa, and the digest of all these. -/
def IsEntry (p : glaze.fips.Public) (M : List Member) (e : keys.Entry) (x : Member × R) : Prop :=
  (e.id, e.rest, e.scale, e.pairs) = (x.1.id, x.1.rest, x.1.scale, x.1.pairs) ∧ e.row = r.core.number ∧ e.form = r.form ∧ nats e.set.val = ids M ∧
  e.share.val.map ip = x.1.share.val.map (fun a => (ip a).map fun v : ℤ => ZMod.valMinAbs (v : Residue)) ∧
  ints e.kappa.val = x.2.toList.take 128 ∧ bytes e.digest.val = stamp r (nameOf p) e
def Told {α β ε : Type} (S : α → β → Prop) : core.result.Result α ε → Except ε β → Prop
  | .Ok a, .ok b => S a b
  | .Err e, .error e' => e = e'
  | _, _ => False
def AreEntries (p : glaze.fips.Public) (M : List Member) (E : Vec keys.Entry) (κ : List R) : Prop := Forall₂ (IsEntry r p M) E.val (M.zip κ)
/-- **entries** never panics, on any members, and gives the entries or the refusal of the text. -/
def Entries : Prop := ∀ [Ext] (l : keys.List) n p A (u : Option (Slice Ints)) (M : Slice Member), Words64 → KeyIs p.format p A →
  (l.row n = .ok none → keys.entries l n p u M = .ok (.Err .Unsupported)) ∧ ∀ r f, l.row n = .ok (some r) → Plain r.form → Follows r f →
    keys.entries l n p u M ⦃ y => Told (AreEntries r p M.val) y (entries r l f.check p A (u.map (·.val)) M.val) ⦄
structure Deal where (pieces : List (List R)) (rho : Bytes) (pair : ℕ → ℕ → Bytes)
def Deal.matrix (y : Deal) (f : glaze.params.Format) : Matrix f := matrixOf (par (setOf f)) real used y.rho
/-- The public part is that of the sum of the pieces, and party i holds piece i as its share and its rest. -/
structure Deal.Held (y : Deal) (r : glaze.params.Row) (p : glaze.fips.Public) (M : List Member) : Prop where
  key : p.format = r.format ∧ KeyIs r.format p (y.matrix r.format) ∧ bytes p.rho.val = y.rho ∧ Low r.format p
  t : let t := image (y.matrix r.format) fun j => .ofFn fun c => (y.pieces.map fun x => (x[j]!)[c]).sum
    text p.pk = pkEncode _ y.rho (t.map (·.map fun x => (power2Round x).1)) ∧ p.t0.val.map ip = (t.map (·.map fun x => (power2Round x).2)).toList
  members : M.map (fun m => (m.id.val, m.share.val.map ip, m.rest.val.map ip, m.scale.val, strs m.pairs.val)) =
    y.pieces.mapIdx fun i x => (i, x, x, 1, (List.range r.n.val).map (y.pair i))
/-- The variances of a piece on the two parts, as fractions. -/
def pieceVariances : (ℕ × ℕ) × ℕ × ℕ := let w := ints r.core.widths.val
  if w = [7200, 1475] then ((5184, 100), 2175625, 10 ^ 6) else ((w[0]!.natAbs ^ 2, 10 ^ 6), w[1]!.natAbs ^ 2, 10 ^ 6)
/-- The deal at N = T: one piece for each party, then rho, then a key for each pair i ≤ l in order. -/
def deal (seed : Bytes) : Option Deal := do
  let f := stream cshake "glaze-joined/deal" [seed]; let v := pieceVariances r; let P := par (setOf r.core.format); let n := r.core.n.val
  let (x, i) ← draws (Glaze.Nonce.draw₂ P.l P.k ⟨[], 1, 0, 0, v.1, v.2, v.2⟩ f) n 0
  let order := (List.range n ×ˢ List.range n).filter fun y => y.1 ≤ y.2
  pure ⟨x, read f i 32, fun a b => read f (i + 32 + 32 * order.idxOf (min a b, max a b)) 32⟩
/-- **deal**, on a list that passes CheckList, refuses at N > T and on bytes that are all zero. Else it deals from the seed of the list, and gives the entries of all parties at
each row of the list, or the first refusal. -/
def Deals : Prop := ∀ [Ext] (l : keys.List) fresh (row : U8 → rows.Row) (f : U8 → rows.Follows), Words64 → Checked l → Plain l.form →
  l.sets.length < 2 ^ 32 → (∀ n ∈ l.rows.val, RowAt l.form n.val (row n) ∧ Follows (row n) (f n)) → let r := row l.rows.val[0]!
  if r.core.t = r.core.n ∧ ∃ b ∈ bytes fresh.val, b ≠ 0 then match deal r (dealSeed l row (bytes fresh.val)) with
    | none => keys.deal l fresh = .div
    | some y => ∃ p M, y.Held r.core p M ∧ keys.deal l fresh ⦃ x => Told
        (fun a κ => a.1 = p ∧ Forall₂ (fun E (z : U8 × List R) => AreEntries (row z.1) p M E z.2) a.2.val (l.rows.val.zip κ)) x
        (l.rows.val.mapM fun n => entries (row n) l (f n).check p (y.matrix _) none M) ⦄
  else keys.deal l fresh = .ok (.Err .Unsupported)

/-! ## The key check and the load -/
/-- T holds what key::shape keeps on the numbers of the check, with each coefficient of kappa^-1 times sqrt(1 + t). -/
def Widened (reciprocal root : Start) (f : rows.Follows) (rest : glaze.key.Rest) (T : glaze.key.Tested) : Prop := ∃ T₀, Shapes reciprocal root r.core f.check rest T.kappa T₀ ∧
  T = { T₀ with inverse := T.inverse } ∧ wideOf T.inverse = (wideOf T₀.inverse).map fun v => rounded (v * f.root.val) 96
/-- **design and tested** compute the check on each rest. -/
def Checks : Prop := ∀ [Ext] r f rest, Words64 → IsRow r → Plain r.form → Follows r f →
  keys.design r rest ⦃ y => Told (fun a κ => ints a.val = κ.toList.take 128) y (passed r f.check rest) ⦄ ∧
  keys.tested r rest ⦃ y => Told (fun T κ => ip T.kappa = κ ∧ Widened r reciprocal root f rest T) y (passed r f.check rest) ⦄
/-- The kappa of an entry that loads under the name g. If sealed holds, rows on groups are refused, and after the tests on list and lengths a failed digest gives a refusal of its own, before the other tests; the digest leaves out the keys of parties outside the set. -/
def loaded (l : keys.List) (d : glaze.params.Derived) (g : Bytes) (e : keys.Entry) (sealed : Prop) : Except keys.Load R :=
  if ¬ (e.form = r.form ∧ (sealed → groupSize r = 0) ∧ Serves l r (nats e.set.val) ∧ Sized r (nats e.set.val) e.id.val e.share.val e.rest.val e.pairs.length e.scale.val) then .error .Unlisted else
  if sealed ∧ stamp r g e ≠ bytes e.digest.val then .error .Damaged else
  if Short r e.share.val e.rest.val 524286 ∧ Apart (strs e.pairs.val) (nats e.set.val) e.id.val then
    match passed r d ⟨e.rest, e.scale⟩ with
    | .ok κ => if κ.toList.take 128 = ints e.kappa.val then .ok κ else .error .Faulty
    | .error _ => .error .Faulty
  else .error .Faulty
/-- **load and checked** never panic, on any entry. A key that they give holds the values of the entry and meets the premise of the claims on a signer. -/
def Loads : Prop := ∀ [Ext] g (l : keys.List) (e : keys.Entry), Words64 →
  (l.row e.row = .ok none → keys.load g l e = .ok (.Err .Unlisted) ∧ keys.checked g l e = .ok (.Err .Unlisted)) ∧
  ∀ r f, l.row e.row = .ok (some r) → Plain r.form → Follows r f →
    let Is (K : keys.Key) (κ : R) := (K.id, K.share, K.scale, K.row, K.form, K.pairs, K.set, K.group) = (e.id, e.share, e.scale, e.row, r.form, e.pairs, e.set, g) ∧
      ip K.tested.kappa = κ ∧ Widened r reciprocal root f ⟨e.rest, e.scale⟩ K.tested ∧ Tested r K
    keys.load g l e ⦃ y => Told Is y (loaded r l f.check (bytes g.val) e True) ⦄ ∧
    keys.checked g l e ⦃ y => Told Is y (loaded r l f.check (bytes g.val) e False) ⦄
/-- **group**, on tables that Install gave for this public part, refuses a u_0 that does not fit. Else it gives a group that is Made. On other
tables it never panics, and it refuses another tr, t0, row, key or u_0. -/
def Groups : Prop := ∀ [Ext] p A (u : Option (Vec Ints)) (x : install.Installed), Words64 → KeyIs p.format p A → Plain x.form →
  keys.group p u x ⦃ y => (∀ g, y = .Ok g → (g.public, g.centre, g.steering, g.«name») = (p, u, x.table, x.«name») ∧ x.tr = p.tr ∧ x.t0 = p.t0 ∧
      RowAt x.form x.«name».val[0]!.val g.row ∧ KeyFits g.row p ∧ CentreFits g.row (u.map (·.val))) ∧
    ∀ r file bd pd, IsRow r → KeyFits r p → InstalledAs x r p A file bd pd → if CentreFits r (u.map (·.val)) then
      ∃ g : keys.Group, y = .Ok g ∧ g.row = r ∧ ∀ h : g.public = p, Made g (h ▸ A) (Glaze.Centred.decode file) else y = .Err .Unsupported ⦄
/-- **The numbers of the check lie in the ranges** in which Refine.Glaze.Listed.Computes holds. -/
def InRange : Prop := ∀ r f, IsRow r → Follows r f → (Glaze.Listed.rowOf f.check).In

end Refine.GlazeJoined
