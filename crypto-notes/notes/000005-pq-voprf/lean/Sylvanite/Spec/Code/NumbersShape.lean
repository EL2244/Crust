import Sylvanite.Spec.Code.NumbersJson
import Sylvanite.Spec.Code.ProtoNew
import Sylvanite.Spec.Code.NizkClientParams
import Sylvanite.Spec.Code.NizkPkParams
import Meta.Num
/-!
What SPEC 2, 5, 7 and 8 say about the constants, stated for a Rust suite (`Shape`), and the agreement of its fields
with the constants of the Lean specification (`Same`).
-/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Numbers
open Suites Nizk PrimeCert

/-! ### The least primitive root -/

def LeastPrimitive (q g : ℕ) : Prop :=
  IsPrimitiveRoot (g : ZMod q) (q - 1) ∧ ∀ x < g, ¬ IsPrimitiveRoot (x : ZMod q) (q - 1)

/-! ### Shapes -/

/-- Bits of the key certificate. -/
def certBits (S : params.Suite) : ℕ :=
  (S.pk.groups.val.map fun g => g.fb.val + g.nb.val * (S.deg.val / 2)).sum

/-- The conditions on the constants of a suite: those of SPEC 2.2, 5, 7 and 8, and the ranges on which the code relies. -/
structure Shape (S : params.Suite) : Prop where
  ring : S.deg.val ∣ 512 ∧ S.deg.val = S.s.val * S.d.val ∧ (S.d.val = 256 ∨ S.d.val = 64)
  slots : S.slots.val = S.cts.val * S.m.val * S.s.val
  modulus : S.qb.val = Nat.size S.q.val ∧ 2 ^ 17 ∣ S.q.val - 1 ∧
    2 * 2 ^ S.client.log_d.val ∣ S.q.val - 1 ∧ 2 * 2 ^ S.pk.log_d.val ∣ S.q.val - 1 ∧
    S.du.val < S.qb.val ∧ S.dv.val < S.qb.val ∧ 2 ^ num(level + 1) ≤ S.q.val ^ S.e.val
  widths : ∀ zb ∈ [S.zb1.val, S.zb2.val, S.pk.zbg.val], 2 ^ (zb - 1) ≤ (S.q.val - 1) / 2
  rows : ∀ J ∈ [S.j1.val, S.j2.val, S.pk.jg.val], 8 ∣ J
  tags : (S.tau.val = 1 ∧ S.fh_sq.val = 0) ∨ (S.tau.val = 2 ∧ 0 < S.fh_sq.val)
  mode : (S.mode = params.MODE_PLAIN ∧ S.slots.val = 1 ∧ S.n_main.val = 1 ∧ S.reps.val = 0) ∨
    (S.mode = params.MODE_VERIFIABLE ∧ S.n_main.val = 1 ∧ 39 ≤ S.slots.val - 1 ∧ S.reps.val = 0) ∨
    (S.mode = params.MODE_BATCH ∧ S.fold.val = 1 ∧ 0 < S.reps.val ∧
      S.n_main.val + S.n_main.val * S.reps.val + S.reps.val ≤ S.slots.val)
  fold : 1 ≤ S.fold.val ∧ S.fold.val ≤ 25
  /-- `rows` (nr in SPEC) is the least number of rows, and `mu` (nu in SPEC) the least number of rounds. -/
  client : S.client.rows.val = (S.cts.val * S.deg.val * (S.n.val + S.tau.val * S.m.val) + S.j1.val
      + S.j2.val + S.client.k.val - 1) / S.client.k.val ∧
    S.client.rows.val + 2 * S.client.mu.val ≤ 2 ^ S.client.mu.val ∧
    (∀ u < S.client.mu.val, 2 ^ u < S.client.rows.val + 2 * u) ∧ 2 * S.client.mu.val ≤ S.client.k.val
  groups : S.pk.groups.val.map (fun g => (g.first.val, g.count.val, g.spectral)) =
    [(0, 2 * S.n.val * S.tau.val * S.m.val, true),
      (2 * S.n.val * S.tau.val * S.m.val, S.tau.val * S.m.val ^ 2, false),
      (2 * S.n.val * S.tau.val * S.m.val + S.tau.val * S.m.val ^ 2, S.tau.val, false)] ∧
    ∀ g ∈ S.pk.groups.val, g.f2.val < 2 ^ g.fb.val ∧ (g.spectral = false → g.nb.val = 0)
  key : S.pk.k.val ∣ S.deg.val / 2 ∧ S.pk.rows.val =
    ((2 * S.n.val * S.tau.val * S.m.val + S.tau.val * S.m.val ^ 2 + S.tau.val) * S.deg.val
      + S.deg.val / 2 + S.pk.jg.val + S.pk.k.val - 1) / S.pk.k.val
      + (certBits S + S.pk.k.val - 1) / S.pk.k.val
  /-- Columns of the three Bin matrices. -/
  columns : ∀ c ∈ [S.cts.val * S.deg.val * (2 * S.n.val + 2 * S.tau.val * S.m.val + (S.tau.val - 1) * S.m.val),
      S.cts.val * S.m.val * S.deg.val,
      (2 * S.n.val * S.tau.val * S.m.val + S.tau.val * S.m.val ^ 2 + S.tau.val) * S.deg.val],
    8 ∣ c ∧ c * S.q.val < 2 ^ 65
  ranges : 1 < S.pk.ell.val ∧ S.pk.ell.val ≤ S.pk.k.val + 1 ∧ 3 * S.pk.k.val + 2 * S.pk.ell.val ≤ 1024 ∧
    S.client.k.val + S.client.ell.val + 1 ≤ 1024 ∧ S.client.grind.val ≤ 24 ∧ S.pk.grind.val ≤ 24 ∧
    S.e.val ≤ 8 ∧ 2 ^ 27 < S.q.val ∧ (S.q.val < 2 ^ 32 ∨ (S.q.val % 2 ^ 32 = 1 ∧ S.q.val < 2 ^ 48)) ∧
    Cat3.p % S.q.val ≠ 0 ∧
    (∀ x ∈ [S.t1_sq.val, S.t2_sq.val, S.b_sq.val, S.w_sq.val, S.lc_sq.val], x < 2 ^ 120) ∧
    ∀ g ∈ S.pk.groups.val, g.f2.val < S.q.val ∧
      ∀ b ∈ g.bd.val, g.spectral → b.val + (S.deg.val / 2 * g.f2.val + 1) / 2 < S.q.val
  /-- The array entries that `json` leaves out are zero. -/
  padding : (∀ x ∈ S.t.val.drop S.d.val, x.val = 0) ∧
    (∀ g ∈ S.pk.groups.val, ∀ x ∈ g.bd.val.drop (if g.spectral then S.d.val / 2 else 0), x.val = 0) ∧
    ∀ l ∈ [S.lad_r, S.lad_w, S.lad_y1, S.lad_y2, S.lad_beta, S.pk.lad_g],
      ∀ z ∈ l.steps.val.drop l.len.val, z.1.val = 0 ∧ z.2.val = 0
  gen : LeastPrimitive S.q.val S.prim.val

/-- Every field of the Rust suite equals the constant that the theorems are about. -/
structure Same (S : params.Suite) {P : Params} (C : Consts P) {e : ℕ} [NeZero e] {β : ZMod P.q}
    [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] (c : ClientCfg P (Kx e β))
    (k : KeyCfg P) : Prop where
  /-- id, shape, q, du, dv, L, Bd, Wd, CL, Fh2, pd, J, ladders, lp, gp. -/
  base : Agrees S C
  /-- p, t, y0, t', roots. -/
  field : NewOk S C
  /-- The client proof, T, zb, e, bK. -/
  client : ClAgrees S c
  /-- The key proof, its groups and the cosine table. -/
  key : PkAgrees S suites.COS_T k
  rest : S.qb.val = C.qb ∧ c.bits = C.qb ∧ k.bits = C.qb ∧ (S.mode = params.MODE_PLAIN ↔ P.nChk = 0) ∧
    c.J₀ = C.J0 ∧ c.J₁ = C.J1 ∧ k.J = C.Jg

end Sylvanite.Impl.Numbers
