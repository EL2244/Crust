import Nunatak.Proof.Protocol.Keys.Equi
import Nunatak.Proof.Runs
/-! # The redraw at every step that adds no batch and no attempt -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : EtaMac}

/-- The states on which the redraw is well defined: each attempt's nonce exists and has the roles of its batch, and the
bookkeeping names a batch for each attempt. -/
def Wf (u : State M × Extra M) : Prop :=
  (∀ (j : ℕ) (t : AttemptRec M), u.1.attempts[j]? = some t →
    ∃ n : NonceRec, u.1.nonces[t.nonce]? = some n ∧ n.roles = t.batch.roles) ∧
  u.2.batchOf.length = u.1.attempts.length ∧ ∀ (j b : ℕ), u.2.batchOf[j]? = some b → b < u.1.batches.length

theorem Wf.roles {u : State M × Extra M} (h : Wf u) : RolesOK u.1 := by
  intro j t n hf
  simp only [State.find] at hf
  cases ht : u.1.attempts[j]? with
  | none => simp [ht] at hf
  | some t' =>
    cases hn : u.1.nonces[t'.nonce]? with
    | none => simp [ht, hn] at hf
    | some n' =>
      simp [ht, hn] at hf; obtain ⟨rfl, rfl⟩ := hf
      obtain ⟨n'', h1, h2⟩ := h.1 j _ ht
      rw [hn] at h1; cases h1; exact h2

theorem Wf.nonce_lt {u : State M × Extra M} (h : Wf u) (j : ℕ) (t : AttemptRec M) (ht : u.1.attempts[j]? = some t) :
    t.nonce < u.1.nonces.length := by
  obtain ⟨n, h1, -⟩ := h.1 j t ht
  exact (List.getElem?_eq_some_iff.1 h1).1

theorem leaves_of_map {Q α β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {f : α → β}
    (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)

theorem mem_law_of_leaves {α : Type} {P : α → Prop} {p : Prog Empty (fun _ => Unit) α} (h : Leaves P p) :
    ∀ r ∈ (law p).support, P r := by
  intro r hr
  rw [LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact lawWith_leaves h () y hy

section Keeps
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem hostIX_keeps_len (x : Ask M) (hx : x.Keeps) (u : State M × Extra M) :
    ∀ r ∈ (hostIX H E c a s piece (.inr x) u).support,
      r.2.1.batches = u.1.batches ∧ r.2.1.attempts.length = u.1.attempts.length := by
  refine mem_law_of_leaves (leaves_of_map ?_)
  exact partiesI_keeps (PW H E) a s x hx u.1

theorem hostIX_shift_keeps (x : Ask M) (hx : x.Keeps) (u : State M × Extra M) (hw : Wf u) (ds : List Chi)
    (es : List M.F) : hostIX H E c a s piece (.inr x) (shiftState c a.2 piece ds es u) =
      (hostIX H E c a s piece (.inr x) u).map fun r => (r.1, shiftState c a.2 piece ds es r.2) := by
  obtain ⟨st, e⟩ := u
  have hr : RolesOK st := hw.roles
  have hn : ∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t → t.nonce < st.nonces.length :=
    fun j t ht => hw.nonce_lt j t ht
  have hI : partiesI (PW H E) c a s piece (.inr x) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> partiesI (PW H E) c a s piece (.inr x) st := by
    cases x <;> try exact absurd hx id
    · exact partiesI_nonce_shift (PW H E) a s st e _ _ hn
    · exact partiesI_step1_shift (PW H E) a s st e _ _
    · exact partiesI_step2_shift (PW H E) a s st e hr _ _ _
    · exact partiesI_step3_shift (PW H E) a s st e hr _ _
    · exact partiesI_step4_shift (PW H E) a s st e hr _ _
    · exact partiesI_step5_shift (PW H E) a s st e hr _ _
    · exact partiesI_close_shift (PW H E) a s st e _
    · exact partiesI_skip_shift (PW H E) a s st e _ _
    · exact partiesI_abandon_shift (PW H E) a s st e _
  exact (congrArg LowerBounds.Exact.law (partiesIX_shift_of (PW H E) a s x hx st e hI)).trans (LowerBounds.Exact.law_map _ _)
end Keeps
section Commute
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- A step that adds no batch and no attempt commutes with the redraw. -/
theorem redraw_keeps (x : Ask M) (hx : x.Keeps) (u : State M × Extra M) (hw : Wf u) :
    (redraw c a.2 piece u).bind (hostIX H E c a s piece (.inr x)) =
      (hostIX H E c a s piece (.inr x) u).bind fun r => (redraw c a.2 piece r.2).map fun t => (r.1, t) := by
  refine ext_mean fun g => ?_
  simp only [redraw, mean_bind, mean_map, hostIX_shift_keeps H E c a s piece x hx u hw]
  refine (congrArg (mean _) (funext fun ds => mean_comm _ _ _)).trans ((mean_comm _ _ _).trans ?_)
  refine mean_congr _ fun r hr => ?_
  obtain ⟨h1, h2⟩ := hostIX_keeps_len H E c a s piece x hx u r hr
  rw [h1, h2]
end Commute
end Nunatak.Protocol
