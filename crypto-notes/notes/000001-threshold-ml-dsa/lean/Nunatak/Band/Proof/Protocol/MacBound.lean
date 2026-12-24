import Nunatak.Band.Proof.Protocol.Count
/-! # The chance that a false opening passes, over a run

Each honest signer checks at most one false opening in an attempt and only after it has taken a message, so a run with
at most `N` signing requests records at most `N` false openings. Under the redraw of `P*`'s key each passes with chance
at most the count of blocks over the size of the field, and the run has the law of itself followed by that redraw. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

theorem mem_law_pure' {α : Type} {a b : α} (h : b ∈ (law (pure a : LowerBounds.Exact.Plain α)).support) : b = a := by
  rw [LowerBounds.Exact.law_pure, PMF.support_pure] at h; exact h

section Inv
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem recOK_keep {st st' : State M} (h : StRel Keeps NoMsg st st') {r : Rec M} (hr : RecOK c st r) : RecOK c st' r := by
  obtain ⟨t, ht, hb, hv⟩ := hr
  obtain ⟨t', ht', h1, h2, -, -⟩ := h.1 r.j t ht
  exact ⟨t', ht', by rw [h1]; exact hb, by rw [h2]; exact hv⟩

theorem rec_keep {st st' : State M} (h : StRel Keeps NoMsg st st') {r : Rec M}
    (hr : ∃ t, st.attempts[r.j]? = some t ∧ t.stopped r.k.rev = true ∧ t.message r.k.rev ≠ none) :
    ∃ t, st'.attempts[r.j]? = some t ∧ t.stopped r.k.rev = true ∧ t.message r.k.rev ≠ none := by
  obtain ⟨t, ht, hs, hm⟩ := hr
  obtain ⟨t', ht', -, -, h3, h4⟩ := h.1 r.j t ht
  exact ⟨t', ht', h4 _ hs, by rw [h3 _ hm]; exact hm⟩

/-- **The records keep their invariant along every ideal step.** -/
theorem recInv_step (x : Ask M) (u : State M × Extra M) (hu : RecInv c u) :
    ∀ r ∈ (hostIX H E c a s piece (.inr x) u).support, RecInv c r.2 := by
  intro r hr
  obtain ⟨e1, -, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
  have hk : StRel Keeps NoMsg u.1 r.2.1 := by
    rw [← e2]; exact leaves_law (partiesI_keeps (PW H E) c a s piece x u.1) r' hr'
  rw [show r.2 = (r.2.1, r.2.2) from rfl, e1]
  rcases hf : falseRec c x u.1 with _ | rec
  · simp only [book, hf, Option.toList_none, List.nil_append]
    exact ⟨fun q hq => ⟨recOK_keep c hk (hu.1 q hq).1, rec_keep hk (hu.1 q hq).2⟩, hu.2⟩
  · obtain ⟨j, i, m, t, msg, rfl, hj, hm, h1, h2, h3, h4, h5, rfl⟩ := falseRec_spec c hf
    have hp := partiesI_false c (PW H E) a s piece hj hm h1 h2 h3 h4 h5
    have hst : r.2.1 = u.1.put j (t.stop i) := by
      rw [← e2]
      have := hr'
      rw [show partiesI (PW H E) c a s piece (.inr (.step2 j i m)) u.1 = _ from hp] at this
      rw [mem_law_pure' this]
    have hlt : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 hj).1
    have hj' : r.2.1.attempts[j]? = some (t.stop i) := by
      rw [hst]; exact List.getElem?_set_self hlt
    simp only [book, hf, Option.toList_some, List.singleton_append]
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · refine ⟨⟨t.stop i, hj', ?_, h5⟩, t.stop i, hj', ?_, ?_⟩
        · have : c.role t.roles = roleOf i.rev := h4.2
          show starSigner c t.roles = some i.rev
          unfold starSigner; rw [this]; fin_cases i <;> decide
        · simp [AttemptRec.stop]
        · simp [AttemptRec.stop, hm]
      · exact ⟨recOK_keep c hk (hu.1 q hq).1, rec_keep hk (hu.1 q hq).2⟩
    · refine List.nodup_cons.2 ⟨fun hin => ?_, hu.2⟩
      simp only [List.mem_map] at hin
      obtain ⟨q, hq, hqj⟩ := hin
      obtain ⟨⟨t0, ht0, hb0, -⟩, t1, ht1, hs1, -⟩ := hu.1 q hq
      rw [hqj, hj] at ht0 ht1
      cases ht0; cases ht1
      have hk' : q.k = i.rev := by
        have := starSigner_spec hb0
        exact Fin.succ_injective _ (this.trans h4.2)
      rw [hk', rev_rev] at hs1
      rw [h3] at hs1; exact absurd hs1 (by simp)

/-- The invariant of the count. -/
def CountInv (N : ℕ) (m : ℕ) (u : State M × Extra M) : Prop := RecInv c u ∧ msgCount u.1 + m ≤ N

theorem countInv_step (N : ℕ) (x : Empty ⊕ Ask M) (u : State M × Extra M) (m : ℕ)
    (hm : ((Sum.elim (fun _ => false) Ask.isRequest : Empty ⊕ Ask M → Bool) x).toNat ≤ m)
    (hu : CountInv c N m u) :
    ∀ r ∈ (hostIX H E c a s piece x u).support,
      CountInv c N (m - ((Sum.elim (fun _ => false) Ask.isRequest : Empty ⊕ Ask M → Bool) x).toNat) r.2 := by
  rcases x with y | x
  · exact y.elim
  intro r hr
  refine ⟨recInv_step H E c a s piece x u hu.1 r hr, ?_⟩
  obtain ⟨-, -, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
  cases hx : x.isStep1
  · have hs := leaves_law (partiesI_sameMsg (PW H E) c a s piece x hx u.1) r' hr'
    rw [e2] at hs
    have : (Ask.isRequest x).toNat = 0 := by
      cases x <;> simp_all [Ask.isRequest, Ask.isStep1]
    simp only [Sum.elim_inr, this, Nat.sub_zero]
    exact (Nat.add_le_add_right (msgCount_le_of_same hs) _).trans hu.2
  · cases x with
    | step1 j i msg =>
      have hs := leaves_law (partiesI_step1_msg (PW H E) c a s piece j i msg u.1) r' hr'
      rw [e2] at hs
      have h1 := msgCount_step1 hs.1 hs.2
      simp only [Sum.elim_inr, Ask.isRequest, Bool.toNat_true] at hm ⊢
      have := hu.2
      omega
    | _ => simp [Ask.isStep1] at hx
end Inv

/-! ## The bound -/

section Bound
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- **A false opening passes with small chance over a run.** -/
theorem mac_le {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) (N : ℕ)
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isRequest) N) :
    mean (lawWith (hostIX H E c a s piece) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩))
      (fun r => ind (∃ q ∈ r.2.2.records, q.Passes r.2.1)) ≤ N * (M.blocks / Fintype.card M.F) := by
  rw [key_defer H E c a s piece p _ rfl, mean_bind]
  have hinv := lawWith_inv_calls (h := hostIX H E c a s piece) (o := Sum.elim (fun _ => false) Ask.isRequest)
    (Inv := CountInv c N) (fun x u m hm hu => countInv_step H E c a s piece N x u m hm hu) (Prog.Calls.law hp)
    (s := (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) ⟨⟨fun _ h => by simp at h, by simp⟩, by simp [msgCount]⟩
  calc mean (lawWith (hostIX H E c a s piece) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) (fun r =>
        mean ((redraw (keyKernel c) r.2).map fun v => (r.1, v)) fun r => ind (∃ q ∈ r.2.2.records, q.Passes r.2.1))
      ≤ mean (lawWith (hostIX H E c a s piece) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩))
          (fun _ => N * (M.blocks / Fintype.card M.F)) := by
        refine mean_mono _ fun r hr => ?_
        obtain ⟨m, hc, hN⟩ := hinv r hr
        rw [mean_map]
        refine (mean_redraw_records c r.2 fun q hq => (hc.1 q hq).1).trans ?_
        gcongr
        exact_mod_cast (records_le c hc).trans (by omega)
    _ = _ := mean_const _ _
end Bound
end Nunatak.Band.Protocol
