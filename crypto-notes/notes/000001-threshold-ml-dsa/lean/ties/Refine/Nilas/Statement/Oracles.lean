import Refine.Nilas.Statement.Parts
import Nilas.Statement.Game
/-!
# The crate nilas refines Nilas's parties

The crate's calls that leave the translated code are the fields of `nilas.Ext`: the hashes of `src/hash.rs` and the
stock ML-DSA of `src/ext.rs`. `Runs X O` says that they answer as the functions `O` do; every claim holds for every
such pair. `ans O` answers the model's oracles from `O`, on the crate's byte forms, and
`eval` runs a step of the model that draws nothing against those answers. The claims then say, for each public step
of a party: on any request bytes, the Rust call returns (no panic, no overflow), and its reply, its refusal and its new
state are the model step's, with the model's drawn values taken from the crate's own draw bytes.
-/
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas

/-! ## Oracles -/

/-- What the crate's outside calls answer. `g` is the byte stream of G under a label; `gq` is G read as a digest and six
uniform polynomials mod q; `h` is H; `mat` is ExpandA; `sign` and `verify` are stock ML-DSA of the parameter set
44, 65 or 87 on a formatted message `M'`, where `verify` is for listed keys, and under the number 0 for the key of a group; `keygen` gives a public and a secret key from a seed. `domain` is no
call: it is the deployment's string, from which the matrix follows. -/
structure Oracles where
  (g : Bytes → Bytes → ℕ → Fin 256) (gq : Bytes → Bytes → Dig × Vec 6 Fq) (h : Bytes → Out) (mat : Rho → Mat)
  (keygen : ℕ → (Fin 32 → Fin 256) → Option (Bytes × Bytes))
  (sign : ℕ → Bytes → Bytes → (Fin 32 → Fin 256) → Option Bytes) (verify : ℕ → Bytes → Bytes → Bytes → Bool)
  (domain : Fin 32 → Fin 256)

/-- The first `n` bytes of a stream. -/
def first (s : ℕ → Fin 256) (n : ℕ) : Bytes := List.ofFn fun i : Fin n => s i
/-- The number of a parameter set. -/
abbrev setNo := setNum

/-- A label of G has 1 to 64 bytes. -/
def IsLabel (l : Slice U8) : Prop := l.val ≠ [] ∧ l.val.length ≤ 64
/-- The calls of `X` return, and answer as `O`: G under a label returns the first `n` bytes of its stream, and stock ML-DSA
formats the message under its context and refuses a context over 255 bytes. -/
def Runs (X : nilas.Ext) (O : Oracles) : Prop :=
  (∀ (l x : Slice U8) (n : Usize), IsLabel l →
    ∃ v, X.hash_g l x n = ok v ∧ bytes v.val = first (O.g (bytes l.val) (bytes x.val)) n.val) ∧
  (∀ l x : Slice U8, IsLabel l → ∃ d w, X.hash_g_mod_q l x = ok (d, w) ∧
    fixed 64 d.val = (O.gq (bytes l.val) (bytes x.val)).1 ∧
    Within q 6 w.val ∧ modQ 6 w.val = (O.gq (bytes l.val) (bytes x.val)).2) ∧
  (∀ x : Slice U8, ∃ o, X.hash_h x = ok o ∧ fixed 256 o.val = O.h (bytes x.val)) ∧
  (∀ ρ : Std.Array U8 32#usize, ∃ m, X.hash_matrix ρ = ok m ∧ IsMat m (O.mat (fixed 32 ρ.val))) ∧
  (∀ set (seed : Std.Array U8 32#usize), ∃ r, X.ext_keygen set seed = ok r ∧
    r.map (fun k => (bytes k.1.val, bytes k.2.val)) = O.keygen (setNo set) (fixed 32 seed.val)) ∧
  (∀ set (sk ctx m : Slice U8) (rnd : Std.Array U8 32#usize), ∃ r, X.ext_sign set sk ctx m rnd = ok r ∧
    r.map (fun s => bytes s.val) = if ctx.val.length ≤ 255 then
      O.sign (setNo set) (bytes sk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val)) (fixed 32 rnd.val) else none) ∧
  (∀ set (pk ctx m σ : Slice U8), X.ext_verify set pk ctx m σ = ok (decide (ctx.val.length ≤ 255) &&
    O.verify (setNo set) (bytes pk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val)) (bytes σ.val))) ∧
  ∀ pk ctx m σ : Slice U8, X.ext_verify_stock pk ctx m σ = ok (decide (ctx.val.length ≤ 255) &&
    O.verify 0 (bytes pk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val)) (bytes σ.val))

/-- A label as bytes. -/
def label (s : String) : Bytes := s.toList.map fun c => Fin.ofNat 256 c.toNat
/-- 128 rotations from a stream: word `j` is bytes `2j` and `2j + 1`, low end first, mod 512. -/
def words (s : ℕ → Fin 256) : Fin 128 → ZMod 512 := fun j => (((s (2 * j.val)).val + 256 * (s (2 * j.val + 1)).val : ℕ) : ZMod 512)
/-- A nonce's pad: 1,536 values of `b` bits from byte 64 of the stream on. -/
def padOf (b : ℕ) (s : ℕ → Fin 256) : Pad b := fun i => (field b ((first s (64 + 192 * b)).drop 64) i : ZMod (2 ^ b))
/-- A committee on bytes, as list.rs encodes it: the parameter set, `T`, `N`, the last date and the keys. -/
def encodeList (set : ℕ) (L : Nilas.Committee Bytes) : Bytes :=
  Nilas.le 1 set ++ Nilas.le 1 L.t ++ Nilas.le 1 L.n ++ Nilas.le 8 L.last ++ L.keys.flatten
/-- Digests one after the other. -/
def joined (ds : List Dig) : Bytes := (ds.map List.ofFn).flatten
/-- Numbers below 256 as bytes. -/
def byteList (S : List ℕ) : Bytes := S.map (Fin.ofNat 256)

/-- The model's oracles, answered from `O` on the crate's byte forms. -/
def ans (O : Oracles) (set b : ℕ) : (x : Nilas.Point Bytes b) → x.Ans
  | .h x => O.h x
  | .list L => fix 64 (first (O.g (label "nilas/list") (encodeList set L)) 64)
  | .share h i op => O.gq (label "nilas/share") (List.ofFn h ++ Nilas.le 1 i ++ List.ofFn op)
  | .key h S ds salt τ => fix 64 (first (O.g (label "nilas/key")
      (List.ofFn h ++ Nilas.le 1 S.length ++ byteList S ++ joined ds ++ List.ofFn salt ++ τ.bytes)) 64)
  | .turn kid => words (O.g (label "nilas/turn") (List.ofFn kid))
  | .nonce kid i op => let s := O.g (label "nilas/nonce") (List.ofFn kid ++ Nilas.le 1 i ++ List.ofFn op)
      (fix 64 (first s 64), padOf b s)
  | .spin kid mu salt ds => words (O.g (label "nilas/spin") (List.ofFn kid ++ mu ++ List.ofFn salt ++ joined ds))

/-- The value of a step that draws nothing, with its calls answered by `f`. -/
def eval {Q α : Type} {R : Q → Type} (f : (x : Q) → R x) : Prog Q R α → Option α
  | .ret a => some a
  | .draw .. => none
  | .ask x k => eval f (k (f x))

/-- The seed `ρ = G_rho(domain)` and the matrix ExpandA(`ρ`). -/
def aOf (O : Oracles) : Rho × Mat :=
  let ρ := fix 32 (first (O.g (label "nilas/rho") (List.ofFn O.domain)) 32)
  (ρ, O.mat ρ)

/-! ## Groups, rows and draws -/

/-- The bounds on a row that the steps rely on; every row of suite.rs meets them. -/
def RowOk (w : params.Row) : Prop :=
  1 ≤ w.w_bits.val ∧ w.w_bits.val ≤ 23 ∧ 1 ≤ w.z_bits.val ∧ w.z_bits.val ≤ 23 ∧ w.budget.val < 2 ^ 20 ∧
  w.cap.val < 2 ^ 20 ∧ w.radius.val < 2 ^ 20 ∧
  ∀ m, (weights w.s1 m).natAbs ≤ 2 ^ 13 ∧ (weights w.s2 m).natAbs ≤ 2 ^ 13 ∧ (weights w.y1 m).natAbs ≤ 2 ^ 13 ∧
    (weights w.y2 m).natAbs ≤ 2 ^ 13

/-- The Rust group holds the committee `L` under parameter set `set`, the parameters `P` and the matrix of `O`. -/
def GroupIs (O : Oracles) (grp : list.Group) (P : Nilas.Params) (L : Nilas.Committee Bytes) (set : ℕ) : Prop :=
  L.Ok ∧ (set = 65 ∨ set = 87) ∧ setNo grp.list.set = set ∧ bytes grp.list.bytes.val = encodeList set L ∧
  (∀ k ∈ L.keys, k.length = if set = 65 then 1952 else 2592) ∧
  grp.list.t.val = L.t ∧ grp.list.n.val = L.n ∧ grp.list.not_after.val = L.last ∧
  fixed 64 grp.list.hash.val = ans O set P.b (.list L) ∧
  P.T = L.t ∧ P.cap = grp.row.cap.val ∧ P.B = grp.row.budget.val ∧ P.b = grp.row.w_bits.val ∧ P.R = grp.row.radius.val ∧
  RowOk grp.row ∧ fixed 32 grp.basis.rho.val = (aOf O).1 ∧ IsMat grp.basis.a (aOf O).2 ∧
  Within q 6 grp.basis.column.val ∧ modQ 6 grp.basis.column.val = ShortLived.column (aOf O).2

/-- The share and opening that Offer draws: the stream of G_draw-share on the seed, the lasting secret, the list's hash
and the party gives the opening (48 bytes), the hedge (64), then `s₁` and `s₂`. -/
def shareDraw (O : Oracles) (w : params.Row) (seed lasting : Bytes) (h : Dig) (i : ℕ) : Common.Pair × Seed × Dig :=
  let s := O.g (label "nilas/draw-share") (seed ++ lasting ++ List.ofFn h ++ Nilas.le 1 i)
  let x := first s (112 + 4096 * used (weights w.s1) * 5 + 4096 * used (weights w.s2) * 6)
  ((drawnVec 5 (weights w.s1) x 112, drawnVec 6 (weights w.s2) x (112 + 4096 * used (weights w.s1) * 5)),
    fix 48 x, fun j => x.getD (48 + j.val) 0)
/-- The nonce and opening that Commit number `made` draws under the key id, with the run's hedge. -/
def nonceDraw (O : Oracles) (w : params.Row) (seed hedge : Bytes) (kid : Dig) (made : ℕ) : Common.Pair × Seed :=
  let s := O.g (label "nilas/draw-nonce") (seed ++ hedge ++ List.ofFn kid ++ Nilas.le 4 made)
  let x := first s (48 + 4096 * used (weights w.y1) * 5 + 4096 * used (weights w.y2) * 6)
  ((drawnVec 5 (weights w.y1) x 48, drawnVec 6 (weights w.y2) x (48 + 4096 * used (weights w.y1) * 5)), fix 48 x)

end Refine.Nilas
