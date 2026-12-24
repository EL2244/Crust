import Sylvanite.Spec.Code.FaultDefs
import Sylvanite.Gen.Sum
/-!
The check value of sum.rs, which latch.rs compares before and after each answer of a loaded key.
A word here is one stored number of at most 64 bits, such as a byte or a 32-bit limb, and not a word of memory.
Covered: a lasting change, at any time after loading, of the key's data that alters the sum of its words, such as
a change of one word, or of the stored check value.
Not covered: loading and generation; code and constants; stack and scratch memory; pointers, lengths and enum tags;
the request; the latch's flag and the comparisons; a change that is undone between two comparisons; changes that
cancel in the sum (the weighted half of the value is for these and has no theorem; a pair that passes can give the
key); faults that crash or stall a call; calls that export a key.
-/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Sum
open Api

abbrev W := BitVec 64
abbrev Check := Array U64 8#usize

/-- The numbers that a value holds, one word each (two for 128 bits). `Checked.complete` says that none is missing. -/
class Words (α : Type) where words : α → List W
open Words

instance : Words U8 := ⟨fun x => [x.bv.setWidth 64]⟩
instance : Words U32 := ⟨fun x => [x.bv.setWidth 64]⟩
instance : Words U64 := ⟨fun x => [x.bv]⟩
instance : Words Usize := ⟨fun x => [x.bv.setWidth 64]⟩
instance : Words U128 := ⟨fun x => [x.bv.setWidth 64, (x.bv >>> 64).setWidth 64]⟩
instance : Words I32 := ⟨fun x => [x.bv.setWidth 64]⟩
instance : Words I64 := ⟨fun x => [x.bv]⟩
instance : Words Bool := ⟨fun x => [.ofNat 64 x.toNat]⟩
instance {α β} [Words α] [Words β] : Words (α × β) := ⟨fun x => words x.1 ++ words x.2⟩
instance {α} [Words α] : Words (List α) := ⟨fun x => .ofNat 64 x.length :: x.flatMap words⟩
instance {α} [Words α] : Words (alloc.vec.Vec α) := ⟨fun x => words x.val⟩
instance {α n} [Words α] : Words (Array α n) := ⟨fun x => words x.val⟩

instance : Words params.Ladder := ⟨fun x => words (x.len, x.steps)⟩
instance : Words params.ClientNizk := ⟨fun x => words (x.log_d, x.k, x.rows, x.mu, x.ell, x.eta, x.grind)⟩
instance : Words params.Group := ⟨fun x => words (x.first, x.count, x.f2, x.fb, x.spectral, x.nb, x.bd)⟩
instance : Words params.PkNizk := ⟨fun x => words (x.log_d, x.k, x.rows, x.ell, x.eta, x.rho, x.grind, x.jg, x.tg2,
  x.zbg, x.lad_g) ++ x.groups.val.flatMap words⟩
instance : Words params.Suite := ⟨fun x => words (x.id, x.mode, x.deg, x.n, x.d, x.s, x.m, x.tau, x.cts, x.slots,
  x.n_main, x.reps, x.fold, x.q, x.qb, x.prim, x.e, x.beta, x.pd, x.t, x.du, x.dv, x.weight, x.j1, x.j2, x.t1_sq,
  x.t2_sq, x.zb1, x.zb2, x.b_sq, x.w_sq, x.lc_sq, x.fh_sq, x.lad_r, x.lad_w, x.lad_y1, x.lad_y2, x.lad_beta,
  x.kappa_beta, x.client, x.pk)⟩
instance : Words zq.Tw := ⟨fun x => words (x.a, x.b)⟩
instance : Words zq.Zq := ⟨fun x => words (x.q, x.bits, x.small, x.c, x.qi, x.mu, x.t24, x.t32, x.t58, x.t64)⟩
instance : Words ntt.Ntt := ⟨fun x => words (x.logn, x.f, x.i, x.ninv)⟩
instance : Words ring.Ring := ⟨fun x => words (x.zq, x.ntt, x.n)⟩
instance {L} : Words (fp.Fp L) := ⟨fun x => words x.v⟩
instance {L} : Words (fp.FpCtx L) := ⟨fun x => words (x.p, x.ninv, x.one, x.c64, x.r, x.pm2, x.nwords, x.nbytes)⟩
instance {L} : Words (slot.Slots L) := ⟨fun x => words (x.t, x.lo, x.hi, x.off, x.tq, x.ninv)⟩
instance : Words nizk_decs.Decs := ⟨fun x =>
  words (x.suite, x.sys, x.psi, x.logn, x.lc, x.d1, x.nopen, x.nr, x.eta, x.ell, x.grind)⟩
instance : Words ext.Ext := ⟨fun x => words (x.e, x.tb)⟩
instance : Words nizk_proj.Seg := ⟨fun x => words (x.off, x.len, x.weight)⟩
instance : Words nizk_proj.Proj := ⟨fun x => words (x.rows, x.cols, x.zb, x.zsq, x.segs)⟩
instance : Words nizk_stmt.Shape := ⟨fun x => words (x.deg, x.copies, x.n, x.m, x.nb, x.nx)⟩
instance : Words nizk_a.ParamsA := ⟨fun x =>
  words (x.decs, x.k, x.m, x.mu, x.e, x.beta, x.ext, x.nw, x.ne, x.p1, x.p2, x.shape)⟩
instance : Words params_ctx.Ctx := ⟨fun x => words (x.s, x.rg, x.fc, x.sl, x.th, x.tinv, x.pa, x.g)⟩
instance : Words server.EvalKey := ⟨fun x => words (x.kid, x.k)⟩
/-- Without A and the body of the public key. -/
instance : Words api.Server := ⟨fun x =>
  words (x.cx, x.key.key.kid, x.key.key.mx, x.key.st, x.key.ek, x.second, x.sk, x.check)⟩
instance : Words api.Evaluator := ⟨fun x => words (x.cx, x.ek)⟩

/-- `b` is `a` with one word changed. -/
def OneWord {K} [Words K] (a b : K) : Prop := ∃ p x y q, words a = p ++ x :: q ∧ words b = p ++ y :: q ∧ x ≠ y

open Classical in
/-- The comparison of latch.rs: the check value of `k` against the stored one. -/
noncomputable def intact {K} (value : K → Result Check) (stored : Check) (k : K) : Bool :=
  decide (Std.bind (value k) (sum.same · stored) = .ok true)

/-- What a fault does to one call: the two comparisons read the key as `before` and `after` and the stored check
value as `stored₁` and `stored₂`, and the call between them returns `result`. -/
structure Hit (K R : Type) where
  (before after : K)
  (stored₁ stored₂ : Check)
  result : R

/-- The reply of latch.rs while the latch is open. -/
noncomputable def Hit.reply {K R} (x : Hit K R) (value : K → Result Check) (fault : R) : R :=
  Fault.between fault (intact value x.stored₁ x.before) (intact value x.stored₂ x.after) x.result

/-- A comparison that reads `seen` and `stored` meets a change of the key `k` or of its check value `c`. -/
def Meets {K} [Words K] (value : K → Result Check) (k : K) (c : Check) (seen : K) (stored : Check) : Prop :=
  ((words k).sum ≠ (words seen).sum ∧ stored = c) ∨ (value seen = .ok c ∧ stored ≠ c)

def Hit.Changed {K R} [Words K] (x : Hit K R) (value : K → Result Check) (k : K) (c : Check) : Prop :=
  Meets value k c x.before x.stored₁ ∨ Meets value k c x.after x.stored₂

/-- `value` is the check value for keys of type `K`, and `Alike a b` says that every answer from `a` is that from `b`. -/
structure Checked {K} [Words K] (value : K → Result Check) (Alike : K → K → Prop) : Prop where
  total : ∀ k, ∃ c, value k = .ok c
  /-- Of the key, the answers read nothing but the words; code and constants of the program are outside. -/
  complete : ∀ a b, words a = words b → Alike a b
  /-- A change of one word alters the sum modulo 2^64. -/
  one : ∀ a b : K, OneWord a b → (words a).sum ≠ (words b).sum
  /-- Without a fault the reply is the call's result. -/
  quiet : ∀ {R} k c (fault r : R), value k = .ok c → Hit.reply ⟨k, k, c, c, r⟩ value fault = r
  /-- A lasting change that lands before the second comparison: Fault, whatever was computed from the changed data. -/
  lasting : ∀ {R} k c (fault : R) (x : Hit K R), value k = .ok c → x.Changed value k c → x.reply value fault = fault
  /-- Behind the latch. In each call a lasting change has landed, or the call returns `right` or Fault (no fault
  yet, or a change of data that is not read): a client sees the faultless server, switched off at some move.
  For `verify`, latch.rs works on `R = Out Bool`. -/
  stops : ∀ {Q R} k c (fault : R) (right : ℕ → Q → R) (x : ℕ → Q → Hit K R), value k = .ok c →
    (∀ i q, (x i q).Changed value k c ∨ (x i q).result = right i q ∨ (x i q).result = fault) → ∀ A m, ∃ j ≤ m,
      Fault.view fault (fun i q => (x i q).reply value fault) A m =
        Fault.view fault (Fault.cut fault right j) A m

def ServerAlike (a b : api.Server) : Prop :=
  a.blind_evaluate = b.blind_evaluate ∧ a.evaluate = b.evaluate ∧ a.public_key = b.public_key

/-- The verdict for the two kinds of key that code/sylvanite holds. Evaluators are determined by their words. -/
def Sums : Prop := Checked sum.server ServerAlike ∧ Checked sum.evaluator Eq

/-- Both checks together, for BlindEvaluate of api.rs, the one call that is also computed twice. In each call a
lasting change has landed, or the call runs on a key with the loaded words, or it meets a fault of
`Api.Hit.Single`. -/
def Joined (s : params.Suite) : Prop := ∃ cx, params_ctx.Ctx.new s = .ok cx ∧
  ∀ srv c (x : ℕ → Api.Str × Api.Str → Hit api.Server (Out Buf)), IsServer cx srv → srv.check = true → sum.server srv = .ok c →
    (∀ i q, (x i q).Changed sum.server srv c ∨
      (∃ k : api.Server, words k = words srv ∧ (x i q).result = k.blind_evaluate q.1 q.2) ∨
      ∃ y : Api.Hit, y.Single ∧ (x i q).result = faulty srv y q.1 q.2) → ∀ A m, ∃ j ≤ m,
      Fault.view (bad .Fault) (fun i q => (x i q).reply sum.server (bad .Fault)) A m =
        Fault.view (bad .Fault) (Fault.cut (bad .Fault) (fun _ q => srv.blind_evaluate q.1 q.2) j) A m

/-- Two changes that give the key without this check are changes of one word: an entry of the matrix of the
proof check, a limb of a slot table. -/
def Examples : Prop := ∀ s : api.Server,
  (∀ i j k (x : U64) (r : alloc.vec.Vec (alloc.vec.Vec U64)) (e : alloc.vec.Vec U64) (y : U64),
    s.key.key.mx.val[i]? = some r → r.val[j]? = some e → e.val[k]? = some y → x ≠ y →
    ∃ mx, OneWord s { s with key := { s.key with key := { s.key.key with mx } } } ∧
      mx.val.map (·.val.map (·.val)) =
        (s.key.key.mx.val.map (·.val.map (·.val))).modify i (·.modify j (·.set k x))) ∧
  ∀ i k (x : U32) (e : fp.Fp _) (y : U32), s.cx.sl.lo.val[i]? = some e → e.v.val[k]? = some y → x ≠ y →
    ∃ lo, OneWord s { s with cx := { s.cx with sl := { s.cx.sl with lo } } } ∧
      lo.val.map (·.v.val) = (s.cx.sl.lo.val.map (·.v.val)).modify i (·.set k x)

end Sylvanite.Impl.Sum
