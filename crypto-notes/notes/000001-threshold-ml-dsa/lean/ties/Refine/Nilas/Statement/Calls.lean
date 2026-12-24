import Refine.Nilas.Statement.Oracles
import ShortLived.Statement.Rows
import Nilas.Statement.Coordinator
/-!
# Claims on the parts that call the oracles

Commitments, key identifiers and rotations (commit.rs), the challenge (challenge.rs), and the list, basis and group
(list.rs), for every `X` and `O` with `Runs X O`.
-/
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas

variable (O : Oracles)

/-- The input of G for a party's commitment in a scope. -/
def stemOf (scope : Bytes) (i : ℕ) (op : Bytes) : Bytes := scope ++ Nilas.le 1 i ++ op
/-- The sum `∑_j X^(g_j) v_j` over the first `T` entries. -/
def turnedBy {n : ℕ} {S : Type} [CommRing S] (T : ℕ) (g : ℕ → ℕ) (v : ℕ → Vec n S) : Vec n S :=
  ∑ j ∈ Finset.range T, rot (g j : ZMod 512) (v j)
/-- The parameters that a row and a threshold give, with any laws of shares and nonces. -/
def paramsOf (w : params.Row) (T : ℕ) (share nonce : PMF Common.Pair) : Nilas.Params :=
  ⟨T, w.cap.val, w.budget.val, w.w_bits.val, w.radius.val, share, nonce⟩
/-- The committee that well-formed list bytes give, and their parameter set. -/
def listOf (x : Bytes) : Nilas.Committee Bytes × ℕ :=
  let len := if (x.getD 0 0).val = 65 then 1952 else 2592
  let n := (x.getD 2 0).val
  (⟨(x.getD 1 0).val, n, number ((x.drop 3).take 8), (List.range n).map fun j => ((x.drop (11 + len * j)).take len)⟩,
    (x.getD 0 0).val)
/-- List bytes are well formed: ML-DSA-65 or -87 keys, `2 ≤ T ≤ N ≤ 128`, and the length that `N` keys take. -/
def ListWf (x : Bytes) : Prop :=
  11 ≤ x.length ∧ ((x.getD 0 0).val = 65 ∨ (x.getD 0 0).val = 87) ∧ 2 ≤ (x.getD 1 0).val ∧
  (x.getD 1 0).val ≤ (x.getD 2 0).val ∧ (x.getD 2 0).val ≤ 128 ∧
  x.length = 11 + (x.getD 2 0).val * (if (x.getD 0 0).val = 65 then 1952 else 2592)
/-- List bytes that `Group::new` and the test of certificates take: well formed, with no key twice. -/
def ListGood (x : Bytes) : Prop := ListWf x ∧ (listOf x).1.keys.Nodup

/-- The weights before the first zero. -/
def inUse (w : Std.Array I32 6#usize) : List ℤ := (w.val.map (·.val)).takeWhile (· ≠ 0)
/-- The Rust row holds the model's row. -/
def RowIs (w : params.Row) (m : ShortLived.Row) : Prop :=
  w.t_max.val = m.tMax ∧ inUse w.s1 = m.s1.map (↑) ∧ inUse w.s2 = m.s2.map (↑) ∧ inUse w.y1 = m.y1.map (↑) ∧
  inUse w.y2 = m.y2.map (↑) ∧ w.w_bits.val = m.b ∧ w.budget.val = m.B ∧ w.cap.val = m.cap ∧ (w.radius.val : ℤ) = m.R
/-- What a row holds besides: the bits of a value of a response, and the six bounds of the test of a response. -/
def further (w : params.Row) : List ℕ := [w.z_bits, w.z_sup, w.z_poly, w.e_sup, w.e_norm, w.v0, w.vs].map (·.val)
/-- These numbers by the largest threshold of the row, from the model's table. -/
def furtherTable : List (ℕ × List ℕ) := Nilas.testRows.map fun r =>
  (r.1, [r.2.1, r.2.2.zSup, r.2.2.zPoly, r.2.2.eSup, r.2.2.eNorm, r.2.2.v0, r.2.2.vs])
/-- The row is the first row of specs/nilas.md that serves the threshold `T`. -/
def RowFor (w : params.Row) (T : ℕ) : Prop :=
  ∃ m, ShortLived.rows.find? (T ≤ ·.tMax) = some m ∧ RowIs w m ∧ (m.tMax, further w) ∈ furtherTable

/-- Slices of bytes, commitments, key identifiers and rotations. -/
def Commitments : Prop :=
  (∀ (x : Slice U8) (a : Usize), a.val + 64 ≤ x.val.length →
    commit.digest_from x a ⦃ r => Rust.fixed 64 r.val = fix 64 ((bytes x.val).drop a.val) ⦄) ∧
  (∀ (x : Slice U8) (a : Usize), a.val + 48 ≤ x.val.length →
    commit.opening_from x a ⦃ r => Rust.fixed 48 r.val = fix 48 ((bytes x.val).drop a.val) ⦄) ∧
  (∀ (x : Slice U8) (a : Usize), a.val + 32 ≤ x.val.length →
    commit.salt_from x a ⦃ r => Rust.fixed 32 r.val = fix 32 ((bytes x.val).drop a.val) ⦄) ∧
  (∀ (x : Slice U8) (a : Usize) (d : Std.Array U8 64#usize), a.val + 64 ≤ x.val.length →
    commit.digest_at x a d ⦃ r => r = true ↔ fix 64 ((bytes x.val).drop a.val) = Rust.fixed 64 d.val ⦄) ∧
  (∀ (scope : Std.Array U8 64#usize) (i : U8) (op : Slice U8), 65 + op.val.length ≤ Usize.max →
    commit.stem scope i op ⦃ r => bytes r.val = stemOf (bytes scope.val) i.val (bytes op.val) ⦄) ∧
  (∀ (X : nilas.Ext) (l : Slice U8) (scope : Std.Array U8 64#usize) (i : U8) (op : Slice U8), Runs X O → IsLabel l →
    65 + op.val.length ≤ Usize.max → @commit.pad_mod_q X l scope i op ⦃ r =>
      let y := O.gq (bytes l.val) (stemOf (bytes scope.val) i.val (bytes op.val))
      Rust.fixed 64 r.1.val = y.1 ∧ Within q 6 r.2.val ∧ modQ 6 r.2.val = y.2 ⦄) ∧
  (∀ (X : nilas.Ext) (l : Slice U8) (scope : Std.Array U8 64#usize) (i : U8) (op : Slice U8) (b : U32),
    Runs X O → IsLabel l →
    65 + op.val.length ≤ Usize.max → 1 ≤ b.val → b.val ≤ 23 → @commit.pad_bits X l scope i op b ⦃ r =>
      let s := O.g (bytes l.val) (stemOf (bytes scope.val) i.val (bytes op.val))
      Rust.fixed 64 r.1.val = fix 64 (first s 64) ∧ Within (2 ^ b.val) 6 r.2.val ∧ modB b.val 6 r.2.val = padOf b.val s ⦄) ∧
  (∀ (X : nilas.Ext) (l x : Slice U8) (n : Usize), Runs X O → IsLabel l → ∀ _ : n.val ≤ 128,
    @commit.exponents X l x n ⦃ r =>
      r.val.length = n.val ∧ ∀ j : Fin n.val, (r.val[j.val]!).val < 512 ∧
        ((r.val[j.val]!).val : ZMod 512) = words (O.g (bytes l.val) (bytes x.val)) ⟨j.val, by omega⟩ ⦄) ∧
  (∀ (X : nilas.Ext) (l : Slice U8) (h : Std.Array U8 64#usize) (S ds : Slice U8) (salt : Std.Array U8 32#usize)
    (τ : Slice U8), Runs X O → IsLabel l → S.val.length < 256 →
    64 + 1 + S.val.length + ds.val.length + 32 + τ.val.length ≤ Usize.max →
    @commit.key_id X l h S ds salt τ ⦃ r => List.ofFn (Rust.fixed 64 r.val) = first (O.g (bytes l.val)
      (bytes h.val ++ Nilas.le 1 S.val.length ++ bytes S.val ++ bytes ds.val ++ bytes salt.val ++ bytes τ.val)) 64 ⦄) ∧
  (∀ (X : nilas.Ext) (l S ds ops : Slice U8) (scope : Std.Array U8 64#usize) (g : Slice U16) (sum : WordsK),
    Runs X O → IsLabel l → ds.val.length = 64 * S.val.length →
    ops.val.length = 48 * S.val.length → g.val.length = S.val.length →
    (∀ x ∈ g.val, x.val < 512) → Within q 6 sum.val → @commit.open_sum X l scope S ds ops g sum ⦃ r =>
      let y := fun j => O.gq (bytes l.val) (stemOf (bytes scope.val) (nats S.val)[j]! (((bytes ops.val).drop (48 * j)).take 48))
      (r.isSome ↔ ∀ j < S.val.length, (y j).1 = fix 64 ((bytes ds.val).drop (64 * j))) ∧
      ∀ v ∈ r, Within q 6 v.val ∧
        modQ 6 v.val = modQ 6 sum.val - turnedBy S.val.length (fun j => (nats g.val)[j]!) (fun j => (y j).2) ⦄) ∧
  ∀ (X : nilas.Ext) (l S ds ops : Slice U8) (scope : Std.Array U8 64#usize) (g : Slice U16) (sum : WordsK) (b : U32),
    Runs X O → IsLabel l → ds.val.length = 64 * S.val.length →
    ops.val.length = 48 * S.val.length → g.val.length = S.val.length →
    (∀ x ∈ g.val, x.val < 512) → 1 ≤ b.val → b.val ≤ 23 → Within (2 ^ b.val) 6 sum.val →
    @commit.open_sum_bits X l scope S ds ops g sum b ⦃ r =>
      let s := fun j => O.g (bytes l.val) (stemOf (bytes scope.val) (nats S.val)[j]! (((bytes ops.val).drop (48 * j)).take 48))
      (r.isSome ↔ ∀ j < S.val.length, fix 64 (first (s j) 64) = fix 64 ((bytes ds.val).drop (64 * j))) ∧
      ∀ v ∈ r, Within (2 ^ b.val) 6 v.val ∧
        modB b.val 6 v.val = modB b.val 6 sum.val - turnedBy S.val.length (fun j => (nats g.val)[j]!) (fun j => padOf b.val (s j)) ⦄

/-- The challenge: the first column, the steering, the hashes of FIPS 204 on `H`, and SampleInBall. -/
def Challenges : Prop :=
  (∀ (m : mldsa.ring.Matrix) (A : Mat), IsMat m A →
    challenge.first_column m ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = ShortLived.column A ⦄) ∧
  (∀ (w col : WordsK) (κ : U16), Within q 6 w.val → Within q 6 col.val → κ.val < 512 →
    challenge.shifted w col κ ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = modQ 6 w.val + rot (κ.val : ZMod 512) (modQ 6 col.val) ⦄) ∧
  (∀ (w : WordsK) (R : U32), Within q 6 w.val → R.val < 2 ^ 20 →
    challenge.score w R ⦃ r => (r.val : ℤ) = ShortLived.score R.val (modQ 6 w.val) ⦄) ∧
  (∀ (w col : WordsK) (R : U32) (A : Mat), Within q 6 w.val → Within q 6 col.val → modQ 6 col.val = ShortLived.column A →
    R.val < 2 ^ 20 → challenge.steer w col R ⦃ r => r.val = (ShortLived.pick R.val A (modQ 6 w.val)).val ⦄) ∧
  (∀ (X : nilas.Ext) (pk : Slice U8), Runs X O →
    @challenge.key_hash X pk ⦃ r => List.ofFn (Rust.fixed 64 r.val) = take 64 (O.h (bytes pk.val)) ⦄) ∧
  (∀ (X : nilas.Ext) (tr : Std.Array U8 64#usize) (ctx M : Slice U8), Runs X O →
    64 + 2 + ctx.val.length + M.val.length ≤ Usize.max → @challenge.message_hash X tr ctx M ⦃ r =>
      if ctx.val.length ≤ 255 then (r.map fun (d : Std.Array U8 64#usize) => List.ofFn (Rust.fixed 64 d.val)) =
        some (take 64 (O.h (bytes tr.val ++ Nilas.formatted (bytes ctx.val) (bytes M.val))))
      else r = none ⦄) ∧
  (∀ x : Std.Array U8 256#usize, challenge.ball x ⦃ c => Within q 1 [c] ∧
    signs c = sampleInBall (Rust.fixed 256 x.val) ∧ ∀ k, (coeffs c k : ℤ) = sampleInBall (Rust.fixed 256 x.val) k % q ⦄) ∧
  ∀ (X : nilas.Ext) (w col : WordsK) (R : U32) (mu : Std.Array U8 64#usize) (A : Mat), Runs X O →
    Within q 6 w.val → Within q 6 col.val → modQ 6 col.val = ShortLived.column A → R.val < 2 ^ 20 →
    @challenge.Challenge.new X w col R mu ⦃ ch =>
      let x := (eval O.h (challengeOf (fun y => (call y : Prog Bytes (fun _ => Out) Out)) (bytes mu.val)
        (ShortLived.steered R.val A (modQ 6 w.val)))).getD ([], 0)
      ch.kappa.val = (ShortLived.pick R.val A (modQ 6 w.val)).val ∧ Within 16 6 ch.w1.val ∧
      (fun i : Fin (6 * 256) => (nat ch.w1.val i : ZMod 16)) = ShortLived.steered R.val A (modQ 6 w.val) ∧
      bytes ch.c_tilde.val = x.1 ∧ Within q 1 [ch.c] ∧ signs ch.c = x.2 ∧ ∀ k, (coeffs ch.c k : ℤ) = x.2 k % q ⦄

/-- The member list, the group of list bytes in which a key may stand twice (`Group::of`), the matrix, the group of list bytes
in which no key does (`Group::new`). -/
def Groups : Prop :=
  ((∀ (X : nilas.Ext) (l x : Slice U8), Runs X O → IsLabel l → @list.List.decode_under X l x ⦃ r => match r with
    | .Ok v => ListWf (bytes x.val) ∧ bytes v.bytes.val = bytes x.val ∧ setNo v.set = (listOf (bytes x.val)).2 ∧
        v.t.val = (listOf (bytes x.val)).1.t ∧ v.n.val = (listOf (bytes x.val)).1.n ∧
        v.not_after.val = (listOf (bytes x.val)).1.last ∧ List.ofFn (Rust.fixed 64 v.hash.val) = first (O.g (bytes l.val) (bytes x.val)) 64
    | .Err k => k = .Malformed ∧ ¬ ListWf (bytes x.val) ⦄) ∧
  ∀ (X : nilas.Ext) (x : Slice U8) (d : Std.Array U8 32#usize), Runs X O → Rust.fixed 32 d.val = O.domain →
    @list.Group.of X x d ⦃ r => match r with
    | .Ok grp => @list.List.decode X x = ok (.Ok grp.list) ∧ RowFor grp.row (listOf (bytes x.val)).1.t ∧
      ∀ share nonce, GroupIs O grp (paramsOf grp.row (listOf (bytes x.val)).1.t share nonce) (listOf (bytes x.val)).1
        (listOf (bytes x.val)).2
    | .Err k => k = .Malformed ∧ ¬ ListWf (bytes x.val) ⦄) ∧
  (∀ (X : nilas.Ext) (l d : Slice U8), Runs X O → IsLabel l → @list.Basis.under X l d ⦃ b =>
    Rust.fixed 32 b.rho.val = fix 32 (first (O.g (bytes l.val) (bytes d.val)) 32) ∧ IsMat b.a (O.mat (Rust.fixed 32 b.rho.val)) ∧
    Within q 6 b.column.val ∧ modQ 6 b.column.val = ShortLived.column (O.mat (Rust.fixed 32 b.rho.val)) ⦄) ∧
  ∀ (X : nilas.Ext) (x : Slice U8) (d : Std.Array U8 32#usize), Runs X O → Rust.fixed 32 d.val = O.domain →
    @list.Group.new X x d ⦃ r => match r with
    | .Ok grp => ListGood (bytes x.val) ∧ RowFor grp.row (listOf (bytes x.val)).1.t ∧ ∀ share nonce, GroupIs O grp
        (paramsOf grp.row (listOf (bytes x.val)).1.t share nonce) (listOf (bytes x.val)).1 (listOf (bytes x.val)).2
    | .Err k => k = .Malformed ∧ ¬ ListGood (bytes x.val) ⦄
/-- The three calls that read a group give its parts. -/
def Reads : Prop := ∀ grp : list.Group, list.Group.impl.list grp = ok grp.list ∧ list.Group.impl.row grp = ok grp.row ∧
  list.Group.impl.basis grp = ok grp.basis

/-- The rotations of a key and of a session, and the list under Nilas's own label. -/
def Derived : Prop :=
  (∀ (X : nilas.Ext) (l : Slice U8) (kid : Std.Array U8 64#usize) (n : Usize), Runs X O → IsLabel l → n.val ≤ 128 →
    @commit.turns X l kid n ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, (r.val[j]!).val < 512 ∧
      ((r.val[j]!).val : ZMod 512) = Nilas.turn (words (O.g (bytes l.val) (bytes kid.val))) j ⦄) ∧
  (∀ (X : nilas.Ext) (l : Slice U8) (kid mu : Std.Array U8 64#usize) (salt : Std.Array U8 32#usize) (ds : Slice U8),
    Runs X O → IsLabel l → ds.val.length ≤ 64 * 128 →
    @commit.spins X l kid mu salt ds ⦃ r => r.val.length = ds.val.length / 64 ∧
      ∀ j < ds.val.length / 64, (r.val[j]!).val < 512 ∧ ((r.val[j]!).val : ZMod 512) =
        Nilas.turn (words (O.g (bytes l.val) (bytes kid.val ++ bytes mu.val ++ bytes salt.val ++ bytes ds.val))) j ⦄) ∧
  ∀ (X : nilas.Ext) (x : Slice U8), ∃ l : Slice U8, bytes l.val = label "nilas/list" ∧
    @list.List.decode X x = @list.List.decode_under X l x

end Refine.Nilas
