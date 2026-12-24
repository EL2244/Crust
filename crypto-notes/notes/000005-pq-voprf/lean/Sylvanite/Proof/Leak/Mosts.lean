import Sylvanite.Proof.Leak.Kinds
import Sylvanite.Proof.Leak.Bound.Oracle
import Sylvanite.Proof.Leak.Bound.Hints
import Sylvanite.Proof.Impl.Grind
import Meta.BoundWalk
/-! How many strings of some kinds the check of a request hashes. -/
open Aeneas Aeneas.Std Result sylvanite_core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace Sylvanite.Leak
open Cost Impl Hash Final Bound

bound_theorem queries_within : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) t s n g l (m : Usize), m.val ≤ 28 →
  B (transcript.queries t s n g l m) (Of.sylvanite_core.transcript.queries.tr d t s n g l m) _ _

namespace Mosts
variable {A : ℕ → Prop} {a b : ℕ} (O : Bytes → Block)

theorem transcript.queries (t s n g l m) (h : A (kd t) ∨ 2 ^ 9 ≤ a) (hg : g.val < 64) (hl : l.val ≤ 32) (hm : m.val ≤ 28) :
    Most A a (@Of.sylvanite_core.transcript.queries.tr (Hasher.oracle O) oracleTr t s n g l m) := h.elim (fun h => .of (Kinds.transcript.queries O _ _ _ _ _ _ h)) fun h => by
  let := Hashing.oracle O
  obtain ⟨_, e, -⟩ := WP.spec_imp_exists (Challenge.queries_spec t s n g l m hg hl)
  exact .length (((@queries_within Wt.steps (Hasher.oracle O) _ (HB.oracle O) t s n g l m hm).within e).2.calls.trans
    (by dsimp only; omega))

/-- What the count needs of a proof system. -/
def Asks (A : ℕ → Prop) (a : ℕ) (p : nizk_decs.Decs) : Prop :=
  High p.sys.val A ∧ Sys p ∧ (A (p.sys.val + 6) ∨ 2 ^ 9 ≤ a) ∧ p.grind.val < 64 ∧ p.ell.val ≤ 28

theorem nizk_decs.read_opened (z p pf o s s') (h : Asks A a p) :
    Most A a (@Of.sylvanite_core.nizk_decs.read_opened.tr (Hasher.oracle O) oracleTr z p pf o s s') := by
  unfold Of.sylvanite_core.nizk_decs.read_opened.tr
  obtain ⟨h, hp, h₆, hg, hm⟩ := h
  kwalk <;> grind [Draws, Sys, High, tags.N_CHAL, tags.N_QUERY]

theorem nizk_a.verify_a (z t p k st s pf) (h : Asks A a p.decs) :
    Most A a (@Of.sylvanite_core.nizk_a.verify_a.tr (Hasher.oracle O) oracleTr z t p k st s pf) := by
  unfold Of.sylvanite_core.nizk_a.verify_a.tr
  have ⟨h₁, hp, _⟩ := h
  kwalk <;> first | assumption | (simp only [deref_val]; grind) | grind [Draws, Sys, High, After, Small,
    tags.N_ROOT, tags.N_LEAF, tags.N_NODE, tags.N_ABSORB, tags.N_CHAL]

theorem nizk.client_verify (z t p k c d e s u v pf) (h : Asks A a p.decs) :
    Most A a (@Of.sylvanite_core.nizk.client_verify.tr (Hasher.oracle O) oracleTr z t p k c d e s u v pf) := by
  unfold Of.sylvanite_core.nizk.client_verify.tr
  kwalk; assumption

def Tries (A : ℕ → Prop) (a : ℕ) (cx : params_ctx.Ctx) : Prop :=
  ∀ kid info, Most A a (@Of.sylvanite_core.phash.tweak.tr (Hasher.oracle O) oracleTr cx kid info)

theorem phash.tweak (cx kid info) (h : Tries O A a cx) : Most A a (@Of.sylvanite_core.phash.tweak.tr (Hasher.oracle O) oracleTr cx kid info) := h kid info

theorem server.verify_request (cx k info req) (h : Tries O A a cx) (h' : Asks A b cx.pa.decs) (h₀ : A 64) :
    Most A (a + b) (@Of.sylvanite_core.server.verify_request.tr (Hasher.oracle O) oracleTr cx k info req) := by
  unfold Of.sylvanite_core.server.verify_request.tr
  kwalk <;> assumption
end Mosts
end Sylvanite.Leak
