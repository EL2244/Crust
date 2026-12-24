import Refine.FrazilRobust.Proof.Rules.Moves
/-! # Rules on one part or one letter -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

theorem maskedStays : MaskedStays := fun M i keep x h hx e => by
  cases q : M.lists[i]? with
  | none => rw [close_none q, e]; nofun
  | some o => rcases ((close_facts (fit_iff.1 h).1 q keep).2.2 x hx).1.2.1 e with c | c <;> rw [c] <;> nofun

variable [X : Ext]
/-- A letter that is not read changes nothing. -/
theorem answers_old {aes n b} {N : Memory} (h : ¬ N.last.1 < n) : (answers aes n b).run N =
    .ok (if n = N.last.1 ∧ digest "frazil-robust/letter" b = N.last.2.1 then N.last.2.2.1 else .error .Order, N) := by
  unfold answers
  simp only [acts_bind, acts_get, bind_tc_ok, if_neg h, inside_run, run_test, thenMap, need, run_plainly]
  split <;> simp [Functor.map, acts_bind, inside_run, thenMap]
theorem answers_new {aes n b} {M : Memory} (h : M.last.1 < n) {Q} (q : Ends (reads aes b) M Q) : Ends (answers aes n b) M fun r N =>
    ∃ t, Q r t ∧ N = { t with last := (n, digest "frazil-robust/letter" b, r, M.oldestTo t b) } := by
  unfold answers
  refine .get ?_
  dsimp only
  rw [if_pos h]
  refine .caught _ q fun x t p => .modify (.get ?_)
  rw [test_pos ⟨rfl, rfl⟩]
  exact .bind (fun r u => r = .ok () ∧ u = _) (.last fun _ u => ⟨(ok_inj u).symm, rfl⟩) (fun _ _ z => nomatch z.1) fun _ _ z =>
    .last fun r u => by cases ok_inj u; exact ⟨t, p, z.2⟩
theorem repeats : Repeats := fun aes M N n b x h e => by
  obtain ⟨t, -, rfl⟩ := answers_new h (Q := fun _ _ => True) (fun _ _ _ => trivial) _ _ e
  refine ⟨by rw [answers_old (by simp), if_pos ⟨rfl, rfl⟩], fun k c le ne => ?_⟩
  rw [answers_old (by simpa using le), if_neg fun z => ne z.1 z.2]

omit X in
theorem min_le {L : List ℕ} {a} (h : a ∈ L) : ∃ m ∈ L.min?, m ≤ a := by
  cases c : L.min? with
  | none => rw [List.min?_eq_none_iff.1 c] at h; cases h
  | some m => exact ⟨m, rfl, (List.min?_eq_some_iff.1 c).2 _ h⟩
theorem withdrawn : Withdrawn := fun aes M N n b x k h e on K hK => by
  obtain ⟨t, -, rfl⟩ := answers_new h (Q := fun _ _ => True) (fun _ _ _ => trivial) _ _ e
  obtain ⟨m, em, lm⟩ : ∃ m ∈ M.oldestTo t b, m ≤ k := by
    rcases on with ⟨up, le⟩ | ⟨l, hl, y, hy, y9, y10, i, hi, o, ho, le⟩
    · exact (min_le (List.mem_append_right _ (by rw [if_pos up]; exact List.mem_singleton_self _))).imp fun _ q => ⟨q.1, q.2.trans le⟩
    · obtain ⟨m, em, lm⟩ : ∃ m ∈ M.oldest b, m ≤ o.born := min_le (by
        rw [Option.mem_def.1 hl]
        exact List.mem_filterMap.2 ⟨y, hy, by simp [y9, y10, Option.mem_def.1 hi, Option.mem_def.1 ho]⟩)
      exact (min_le (List.mem_append_left _ (Option.mem_toList.2 em))).imp fun _ q => ⟨q.1, q.2.trans (lm.trans le)⟩
  let I (N : Memory) : Prop := N.last.1 = n ∧ N.last.2.1 = digest "frazil-robust/letter" b ∧ N.last.2.2.1 = .error .Used
  have w : I (Memory.withdraw { t with last := (n, digest "frazil-robust/letter" b, x, M.oldestTo t b) } k) := by
    unfold Memory.withdraw
    rw [if_pos ⟨m, em, lm⟩]
    refine (closes (fun o => o.born ≤ k ∧ ¬ o.held) Memory.unsaid (fun _ => rfl) I (fun N j q => ?_) ⟨rfl, rfl, rfl⟩).1
    unfold Memory.close
    cases N.unsaid.lists[j]? <;> exact ⟨q.1, q.2.1, rfl⟩
  have z : I K := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl <;> exact w
  rw [answers_old (by rw [z.1]; exact lt_irrefl _), if_pos ⟨z.1.symm, z.2.1.symm⟩, z.2.2]

theorem begins' : Begins := fun aes M N b x h e => by
  have := listing_ends b M _ _ e
  cases x with
  | error => exact (Calm.counts this).2
  | ok =>
    obtain ⟨A, i, o, w, k, -, s, c, f, a, fc, -, -, free, fit, rfl⟩ := this
    obtain ⟨-, -, -, a4, a5⟩ := listedOn_facts (fit_iff.1 h).1.nodup a c f free
    simp only [Prod.mk.injEq] at s
    exact ⟨rfl, o, rfl, ⟨A, w, k, s.2.2.1⟩, fc, a4, fun y hy => ⟨(free y hy).1, (free y hy).2, a5 y hy⟩,
      fun z hz => ((fit h.holder.1 h.holder.2).tale.1.signers.2.2 z hz).2⟩

theorem Did.counts {aes M kind b N} (h : Did aes M kind b N) : N.begun = M.begun ∧ N.word = M.word ∨ N.begun = M.begun + 1 ∧ M.word.isSome ∧ N.word = none := by
  cases h with
  | calm _ c => exact .inl c.counts
  | began _ c => obtain ⟨A, i, o, w, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := c; exact .inr ⟨rfl, by simp [w], rfl⟩
  | shown i _ _ _ _ _ _ c => exact .inl ⟨c.counts.1.trans (close_counts ..).1, c.counts.2.trans (close_counts ..).2⟩
  | _ => exact .inl ⟨rfl, rfl⟩
theorem approves : Approves := fun aes M N n b x e => by
  by_cases h : M.last.1 < n
  swap
  · rw [answers_old h] at e; cases ok_inj e; exact .inl ⟨rfl, rfl⟩
  let I (N : Memory) : Prop := N.begun = M.begun ∧ N.word = M.word ∨ N.begun = M.begun + 1 ∧ M.word.isSome ∧ N.word = none
  have a (_ : Abort) : I M := .inl ⟨rfl, rfl⟩
  have : Ends (reads aes b) M fun _ => I := by
    unfold reads
    refine .inside a fun _ _ => .keep (.fold (fun c y t q => (takesPart_did c y t).mono fun _ u d => ?_) _ (a .Order)) (fun _ _ => id) fun y _ q =>
      .inside (fun _ => q) fun _ _ => ?_
    · have d : u.begun = t.begun ∧ u.word = t.word ∨ u.begun = t.begun + 1 ∧ t.word.isSome ∧ u.word = none := d.counts
      rcases q with q | q <;> rcases d with d | d
      · exact .inl ⟨d.1.trans q.1, d.2.trans q.2⟩
      · exact .inr ⟨q.1 ▸ d.1, q.2 ▸ d.2.1, d.2.2⟩
      · exact .inr ⟨d.1.trans q.1, q.2.1, d.2.trans q.2.2⟩
      · simp [q.2.2] at d
    · split
      exacts [.ite (fun _ => .throw q) fun _ => .pure q, .pure q]
  obtain ⟨t, q, rfl⟩ := answers_new h this _ _ e
  exact q

theorem staysHeld : StaysHeld := fun aes M N i o kind b x _ e ho u => by
  have at' {L : List Opened} {z z'} (q : (L.set i z)[i]? = some z') : z' = z := by
    rw [List.getElem?_set_self'] at q
    obtain ⟨_, -, q⟩ := Option.map_eq_some_iff.1 q
    exact q.symm
  have cl {keep} (c : Closed M i o keep N) : N.shelf = M.shelf.sweep ∧ ∀ o' ∈ N.lists[i]?, o'.bodies.map (·.terms) = o.bodies.map (·.terms) ∧ o'.sent = o.sent := by
    obtain ⟨o', s, c, t, rfl⟩ := c
    exact ⟨by rw [close_eq e, if_pos ho], fun z q => at' q ▸ ⟨t.2.1, by rw [t.1]; rfl⟩⟩
  rcases onList_ends kind b e _ _ u with ⟨y, a, c, -⟩ | ⟨a, -, d⟩ | ⟨a, c, -⟩ | ⟨a, o', s, c, d, rfl⟩ | ⟨a, rfl⟩
  · exact absurd ho c
  · exact ⟨.inl (cl d).1, fun z => by simp [z] at a, fun z q _ => (cl d).2 z q⟩
  · exact ⟨.inl (cl a).1, (c · ho), fun z q _ => (cl a).2 z q⟩
  · exact ⟨.inr rfl, by omega, fun z q _ => at' q ▸ ⟨d.2.1, by rw [d.1]⟩⟩
  · exact ⟨.inl (by rw [close_eq e, if_pos ho]), by omega, fun _ _ n => absurd a n⟩
theorem shownOnly : Shown' := fun aes M N i o kind b v e hk u => by
  rcases onList_ends kind b e _ _ u with ⟨y, a, -⟩ | ⟨-, c, -⟩ | ⟨-, -, c⟩ | ⟨a, -⟩ | ⟨a, -⟩
  · omega
  · exact c
  · obtain ⟨_, ⟨⟩⟩ := c hk
  · omega
  · omega

end Refine.FrazilRobust.Proof.Fits
