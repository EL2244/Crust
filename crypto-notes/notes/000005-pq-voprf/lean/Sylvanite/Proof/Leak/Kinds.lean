import Sylvanite.Proof.Leak.KindGives
import Sylvanite.Proof.Leak.Verifiers
/-! The kinds of the strings that the verifiers hash. -/
open Aeneas Aeneas.Std Result sylvanite_core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
namespace Sylvanite.Leak
open Cost Impl Hash Final

def Draws (A : ℕ → Prop) (d : (xof.Stream → Trace) × (xof.Stream → Slice U64 → Trace) × Unit) : Prop :=
  ∀ x, A (kd x.tag) → Only A (d.1 x)

/-- The kinds of a proof system, without its query streams. -/
def High (s : ℕ) (A : ℕ → Prop) : Prop := A s ∧ A (s + 1) ∧ A (s + 2) ∧ A (s + 3) ∧ A (s + 4) ∧ A (s + 5)

theorem deref_val {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

namespace Kinds
variable {A : ℕ → Prop} (O : Bytes → Block)

theorem xof.hash2 (t a b) (h : A (kd t)) :
    Only A (@Of.sylvanite_core.xof.hash2.tr (Hasher.oracle O) oracleTr t a b) := by
  unfold Of.sylvanite_core.xof.hash2.tr
  kwalk; exact h

theorem xof.Stream.refill (x) (h : A (kd x.tag)) :
    Only A (@Of.sylvanite_core.xof.Stream.refill.tr (Hasher.oracle O) oracleTr x) := by
  unfold Of.sylvanite_core.xof.Stream.refill.tr
  kwalk; exact h

theorem xof.Stream.Insts.Sylvanite_coreXofXof.word (x) (h : A (kd x.tag)) :
    Only A (@Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr (Hasher.oracle O) oracleTr x) := by
  unfold Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr
  kwalk; exact h

theorem xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop (x o i) (h : A (kd x.tag)) :
    Only A (@Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop.tr (Hasher.oracle O) oracleTr x o i) := by
  unfold Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop.tr
  refine .loop (fun y => y.1.tag = x.tag) rfl ?_ ?_ <;> kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem transcript.uniform_loop (d x q m r t) (hd : Draws A d) (h : A (kd x.tag)) :
    Only A (Of.sylvanite_core.transcript.uniform_loop.tr (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) d x q m r t) := by
  unfold Of.sylvanite_core.transcript.uniform_loop.tr
  refine .loop (fun y => y.1.tag = x.tag) rfl ?_ ?_ <;> kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem transcript.uniform_fill_loop (d x q b o k i) (hd : Draws A d) (h : A (kd x.tag)) :
    Only A (Of.sylvanite_core.transcript.uniform_fill_loop.tr (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) d x q b o k i) := by
  unfold Of.sylvanite_core.transcript.uniform_fill_loop.tr
  refine .loop (fun y => y.1.tag = x.tag) rfl ?_ ?_ <;> kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem transcript.fresh_loop (d x v m r t) (hd : Draws A d) (h : A (kd x.tag)) :
    Only A (Of.sylvanite_core.transcript.fresh_loop.tr (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) d x v m r t) := by
  unfold Of.sylvanite_core.transcript.fresh_loop.tr
  refine .loop (fun y => y.1.tag = x.tag) rfl ?_ ?_ <;> kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem transcript.positions_loop (d x l n v b i) (hd : Draws A d) (h : A (kd x.tag)) :
    Only A (Of.sylvanite_core.transcript.positions_loop.tr (@xof.Stream.Insts.Sylvanite_coreXofXof (Hasher.oracle O)) d x l n v b i) := by
  unfold Of.sylvanite_core.transcript.positions_loop.tr
  refine .loop (fun y => y.1.tag = x.tag) rfl ?_ ?_ <;> kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem transcript.queries (t s n g l m) (h : A (kd t)) :
    Only A (@Of.sylvanite_core.transcript.queries.tr (Hasher.oracle O) oracleTr t s n g l m) := by
  unfold Of.sylvanite_core.transcript.queries.tr
  kwalk <;> first | (unfold Draws; kwalk; assumption) | grind

theorem nizk_decs.uniform_vec (z t s n) (h : A (kd t)) :
    Only A (@Of.sylvanite_core.nizk_decs.uniform_vec.tr (Hasher.oracle O) oracleTr z t s n) := by
  unfold Of.sylvanite_core.nizk_decs.uniform_vec.tr
  kwalk <;> first | (unfold Draws; kwalk; assumption) | grind

theorem keygen.a_entry (cx s i) (h : A 16) :
    Only A (@Of.sylvanite_core.keygen.a_entry.tr (Hasher.oracle O) oracleTr cx s i) := by
  unfold Of.sylvanite_core.keygen.a_entry.tr
  kwalk <;> first | (unfold Draws; kwalk; assumption) | grind [tags.X_A]

theorem merkle.node (t i a b) (h : A (kd t)) (h₀ : t.val % 2 ^ 32 = 0) (hi : i.val ≤ 2 ^ 31) :
    Only A (@Of.sylvanite_core.merkle.node.tr (Hasher.oracle O) oracleTr t i a b) := by
  unfold Of.sylvanite_core.merkle.node.tr
  kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem merkle.root_level (t cur s p) (h : A (kd t)) (h₀ : t.val % 2 ^ 32 = 0) (hi : Small Prod.fst (2 ^ 31) cur.val) :
    Only A (@Of.sylvanite_core.merkle.root_level.tr (Hasher.oracle O) oracleTr t cur s p) := by
  unfold Of.sylvanite_core.merkle.root_level.tr
  kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem merkle.root_loop (t l s cur p o j) (h : A (kd t)) (h₀ : t.val % 2 ^ 32 = 0) (hi : Small Prod.fst (2 ^ 31) cur.val) :
    Only A (@Of.sylvanite_core.merkle.root_loop.tr (Hasher.oracle O) oracleTr t l s cur p o j) := by
  unfold Of.sylvanite_core.merkle.root_loop.tr
  refine .loop (fun y => Small Prod.fst (2 ^ 31) y.1.val) hi ?_ ?_ <;> kwalk <;> grind [After]

theorem nizk_decs.root_ok (p pos ls pf o) (h : High p.sys.val A) (hp : Sys p) (hi : Small id (2 ^ p.logn.val) pos.val) :
    Only A (@Of.sylvanite_core.nizk_decs.root_ok.tr (Hasher.oracle O) oracleTr p pos ls pf o) := by
  unfold Of.sylvanite_core.nizk_decs.root_ok.tr
  have : 2 ^ (p.logn.val + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right two_pos (by have := hp.2; omega)
  kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem nizk_decs.read_opened (z p pf o s s') (h : High p.sys.val A) (h₆ : A (p.sys.val + 6)) (hp : Sys p) :
    Only A (@Of.sylvanite_core.nizk_decs.read_opened.tr (Hasher.oracle O) oracleTr z p pf o s s') := by
  unfold Of.sylvanite_core.nizk_decs.read_opened.tr
  kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem nizk_decs.absorb (p r s m) (h : High p.sys.val A) (hp : Sys p) :
    Only A (@Of.sylvanite_core.nizk_decs.absorb.tr (Hasher.oracle O) oracleTr p r s m) := by
  unfold Of.sylvanite_core.nizk_decs.absorb.tr
  kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem nizk_decs.expand_r (p s i r) (h : High p.sys.val A) (hp : Sys p) :
    Only A (@Of.sylvanite_core.nizk_decs.expand_r.tr (Hasher.oracle O) oracleTr p s i r) := by
  unfold Of.sylvanite_core.nizk_decs.expand_r.tr
  kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem nizk_decs.derive_leaf (z p o x w c) (h : High p.sys.val A) (hp : Sys p) :
    Only A (@Of.sylvanite_core.nizk_decs.derive_leaf.tr (Hasher.oracle O) oracleTr z p o x w c) := by
  unfold Of.sylvanite_core.nizk_decs.derive_leaf.tr
  kwalk <;> grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem nizk_pk.verify_pk (z t p st s pf) (h : High p.b.decs.sys.val A) (h₆ : A (p.b.decs.sys.val + 6))
    (hp : Sys p.b.decs) :
    Only A (@Of.sylvanite_core.nizk_pk.verify_pk.tr (Hasher.oracle O) oracleTr z t p st s pf) := by
  unfold Of.sylvanite_core.nizk_pk.verify_pk.tr
  kwalk <;> first | (simp only [deref_val]; grind) | grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem nizk_a.verify_a (z t p k st s pf) (h : High p.decs.sys.val A) (h₆ : A (p.decs.sys.val + 6))
    (hp : Sys p.decs) :
    Only A (@Of.sylvanite_core.nizk_a.verify_a.tr (Hasher.oracle O) oracleTr z t p k st s pf) := by
  unfold Of.sylvanite_core.nizk_a.verify_a.tr
  kwalk <;> first | (simp only [deref_val]; grind) | grind [Draws, Sys, Tame, High, After, Small, Starts,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL, tags.N_QUERY]

theorem nizk.client_verify (z t p a b c d s u v pf) (h : High p.decs.sys.val A) (h₆ : A (p.decs.sys.val + 6))
    (hp : Sys p.decs) :
    Only A (@Of.sylvanite_core.nizk.client_verify.tr (Hasher.oracle O) oracleTr z t p a b c d s u v pf) := by
  unfold Of.sylvanite_core.nizk.client_verify.tr
  kwalk <;> assumption

theorem phash.statement (cx kid info tw ct) (h : A 64) :
    Only A (@Of.sylvanite_core.phash.statement.tr (Hasher.oracle O) oracleTr cx kid info tw ct) := by
  unfold Of.sylvanite_core.phash.statement.tr
  kwalk <;> grind [High, Starts, tags.SYS_CLIENT, tags.N_INIT]

theorem phash.tweak (cx kid info) (h : A 3) :
    Only A (@Of.sylvanite_core.phash.tweak.tr (Hasher.oracle O) oracleTr cx kid info) := by
  unfold Of.sylvanite_core.phash.tweak.tr
  kwalk <;> grind [Starts, tags.TAG_HASH]

theorem keygen.parse (cx b) (h : A 16) :
    Only A (@Of.sylvanite_core.keygen.parse.tr (Hasher.oracle O) oracleTr cx b) := by
  unfold Of.sylvanite_core.keygen.parse.tr
  kwalk; exact h

theorem phash.proof_digest (cx b) (h : A 0) :
    Only A (@Of.sylvanite_core.phash.proof_digest.tr (Hasher.oracle O) oracleTr cx b) := by
  unfold Of.sylvanite_core.phash.proof_digest.tr
  kwalk <;> grind [tags.KID]

theorem phash.key_id (cx b s) (h : A 0) :
    Only A (@Of.sylvanite_core.phash.key_id.tr (Hasher.oracle O) oracleTr cx b s) := by
  unfold Of.sylvanite_core.phash.key_id.tr
  kwalk <;> grind [tags.KID]

section
variable (h : High 128 A ∧ A 134) (h₀ : A 0) (h₁ : A 16)
include h h₀ h₁
theorem keygen.validate (cx b) (hc : Tame cx) :
    Only A (@Of.sylvanite_core.keygen.validate.tr (Hasher.oracle O) oracleTr cx b) := by
  unfold Of.sylvanite_core.keygen.validate.tr
  kwalk <;> grind [Tame, High, tags.SYS_PK, tags.N_INIT]

theorem api.PublicKey.validate_any (id b) :
    Only A (@Of.sylvanite_core.api.PublicKey.validate_any.tr (Hasher.oracle O) oracleTr id b) := by
  unfold Of.sylvanite_core.api.PublicKey.validate_any.tr
  kwalk <;> grind

theorem api.PublicKey.validate (id b r) :
    Only A (@Of.sylvanite_core.api.PublicKey.validate.tr (Hasher.oracle O) oracleTr id b r) := by
  unfold Of.sylvanite_core.api.PublicKey.validate.tr
  kwalk <;> grind

omit h in
theorem keygen.load_short (cx b) :
    Only A (@Of.sylvanite_core.keygen.load_short.tr (Hasher.oracle O) oracleTr cx b) := by
  unfold Of.sylvanite_core.keygen.load_short.tr
  kwalk <;> assumption

omit h in
theorem keygen.shorten (cx b) :
    Only A (@Of.sylvanite_core.keygen.shorten.tr (Hasher.oracle O) oracleTr cx b) := by
  unfold Of.sylvanite_core.keygen.shorten.tr
  kwalk <;> assumption

omit h in
theorem api.PublicKey.from_short (id b r) :
    Only A (@Of.sylvanite_core.api.PublicKey.from_short.tr (Hasher.oracle O) oracleTr id b r) := by
  unfold Of.sylvanite_core.api.PublicKey.from_short.tr
  kwalk <;> assumption

end

variable (h : High 64 A ∧ A 70) (h₀ : A 0) (h₁ : A 16)
include h h₀ h₁

omit h₀ h₁ in
theorem server.verify_request (cx k info req) (h₃ : A 3) (hc : Tame cx) :
    Only A (@Of.sylvanite_core.server.verify_request.tr (Hasher.oracle O) oracleTr cx k info req) := by
  unfold Of.sylvanite_core.server.verify_request.tr
  kwalk <;> first | assumption | grind [Tame, High]

theorem request {cx pk info req} (h₃ : A 3) (hc : Tame cx) : Only A (requestTr cx pk info req O) :=
  .seq (keygen.shorten O h₀ h₁ _ _) fun
    | .Err _, _ => .nil
    | .Ok _, _ => .seq (keygen.load_short O h₀ h₁ _ _) fun
      | .Err _, _ => .nil
      | .Ok _, _ => server.verify_request O h _ _ _ _ h₃ hc
end Kinds
end Sylvanite.Leak
