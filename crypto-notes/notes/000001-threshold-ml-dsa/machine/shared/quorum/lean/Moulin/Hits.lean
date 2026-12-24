import Moulin.Game
import Oracle.GenBaseA
namespace Threshold.Moulin
/-- Two sets that bind a request meet in b holders or more, and all holders are such a set. -/
theorem gap_range {c : Com} (h : c.Fit) {w : Nat} (hw : c.least ≤ w) : c.f < c.b ∧ c.b ≤ c.gap w ∧ c.gap w ≤ w := by
  have := h.2.2.2.2.2; unfold Com.gap; omega
/-- A session with no good party needs b or more parties of one committee whose honest ones each have two processes on equal coins. -/
theorem hits {σ : Type} (W : Num → Com) (w : World σ) (hW : ∀ d, (W d).Fit) (hc : ∀ P ∈ w.procs, P.said <+: P.calls)
    (h : w.NoGood W) :
    ∃ d, ∃ L : List Nat, L.Nodup ∧ (W d).b ≤ L.length ∧ ∀ i ∈ L, i < (W d).N ∧ (Honest W (d, i) → ∃ P ∈ w.procs, ∃ P' ∈ w.procs,
      P.who = (d, i) ∧ P'.who = (d, i) ∧ P.task.coins = P'.task.coins ∧ P.calls ≠ P'.calls) := by
  obtain ⟨⟨b, d, d', inp⟩, ns, L, hq, -, hs⟩ := h
  have key : ∀ p ∈ L, Honest W p → ∃ P ∈ w.procs, ∃ P' ∈ w.procs,
      P.who = p ∧ P'.who = p ∧ P.task.coins = P'.task.coins ∧ P.calls ≠ P'.calls := fun p hp hh => by
    obtain ⟨P, hP, P', hP', a, a', c, n1, -⟩ := hs p hp hh
    exact ⟨P, hP, P', hP', a.1, a'.1, c, fun e => n1 (e ▸ hc P hP)⟩
  cases b with
  | true =>
    simp only [Supports, if_true] at hq
    obtain ⟨-, h2, h3, h4, h5, h6⟩ := hq
    have m : ∀ p ∈ L, p.1 = d ∧ p.2 ∈ holders inp := fun p hp => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (h5 hp); exact ⟨rfl, hi⟩
    refine ⟨d, L.map (·.2), List.pairwise_map.2 (h4.imp_of_mem fun ha hb ne e => ne (Prod.ext ((m _ ha).1.trans (m _ hb).1.symm) e)),
      by rw [List.length_map]; exact Nat.le_trans (gap_range (hW d) h3).2.1 h6, fun i hi => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    obtain ⟨rfl, a⟩ := m p hp
    exact ⟨h2 _ a, key p hp⟩
  | false =>
    simp only [Supports, Bool.false_eq_true, if_false] at hq
    refine ⟨d', List.range (W d').N, List.nodup_range, by rw [List.length_range]; exact Nat.le_trans (hW d').2.2.2.2.2.2 (hW d').2.2.1,
      fun i hi => ⟨List.mem_range.1 hi, key _ ?_⟩⟩
    have m : (d', i) ∈ parties W d' := List.mem_map.2 ⟨i, hi, rfl⟩
    simp only [hq, places, Bool.false_eq_true, if_false]
    split
    · next e => cases e; exact m
    · exact List.mem_append_right _ m
/-- At most f of distinct parties are corrupt. -/
theorem honest_in {c : Com} {L : List Nat} (hW : c.Fit) (h : L.Nodup) : L.length ≤ c.f + (L.filter (· ∉ c.bad)).length := by
  have a := List.Nodup.length_le_of_subset (h.filter (· ∈ c.bad)) (l₂ := c.bad) fun i m => of_decide_eq_true (List.mem_filter.1 m).2
  have b := List.length_eq_countP_add_countP (fun i => decide (i ∈ c.bad)) (l := L)
  simp only [List.countP_eq_length_filter, decide_eq_true_eq] at b
  have := hW.2.2.2.2.1
  omega
/-- A message counts as signed only after more than f honest parties have taken a request on it, T − f of them among those asked to
approve, and a session has no good party only if an honest party has two processes on equal coins. -/
theorem needs_honest {σ : Type} (W : Num → Com) (w : World σ) (hW : ∀ d, (W d).Fit) :
    (∀ pk M, w.Signed W pk M → ∃ d A, ∃ H : List Nat, H.Nodup ∧ (W d).f < H.length ∧ (W d).T - (W d).f ≤ (H.filter (· ∈ A)).length ∧
      ∀ i ∈ H, Honest W (d, i) ∧ ((d, i), A, pk, M) ∈ w.begun) ∧ ((∀ P ∈ w.procs, P.said <+: P.calls) → w.NoGood W →
      ∃ P ∈ w.procs, ∃ P' ∈ w.procs, Honest W P.who ∧ P'.who = P.who ∧ P.task.coins = P'.task.coins ∧ P.calls ≠ P'.calls) := by
  refine ⟨fun pk M ⟨d, A, L, q, h⟩ => ?_, fun hc h => ?_⟩
  · have a := honest_in (hW d) q.2.2.1
    have b := honest_in (hW d) (q.2.2.1.filter (· ∈ A))
    have e : (L.filter (· ∈ A)).filter (· ∉ (W d).bad) = (L.filter (· ∉ (W d).bad)).filter (· ∈ A) := by
      simp only [List.filter_filter, Bool.and_comm]
    have q1 := q.1; have q2 := q.2.1
    unfold Com.least at q1
    rw [e] at b
    refine ⟨d, A, L.filter (· ∉ (W d).bad), q.2.2.1.filter _, by omega, by omega, fun i m => ?_⟩
    have z := List.mem_filter.1 m
    have y : Honest W (d, i) := ⟨q.2.2.2 i z.1, of_decide_eq_true z.2⟩
    exact ⟨y, h i z.1 y⟩
  · obtain ⟨d, L, n, q, h⟩ := hits W w hW hc h
    have a := honest_in (hW d) n
    have := (hW d).2.2.2.2.2.1
    obtain ⟨i, m⟩ := List.exists_mem_of_length_pos (l := L.filter (· ∉ (W d).bad)) (by omega)
    have z := List.mem_filter.1 m
    have y : Honest W (d, i) := ⟨(h i z.1).1, of_decide_eq_true z.2⟩
    obtain ⟨P, p, P', p', e, e', c⟩ := (h i z.1).2 y
    exact ⟨P, p, P', p', e ▸ y, e'.trans e.symm, c⟩
/-- Each command keeps this premise. -/
theorem said_kept {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (hp : ∀ P ∈ w.procs, P.said <+: P.calls) (c : Cmd Q) :
    LazyTools.Rets (fun r => ∀ P ∈ r.2.procs, P.said <+: P.calls) (step m W w c) := by
  cases c with
  | xof p => exact fun _ => hp
  | make p => simp only [step]; split; exact fun ys _ => LazyTools.rets_map _ fun _ => hp; exact hp
  | claim p ek => simp only [step, LazyTools.Rets]; split <;> exact hp
  | hear p inp => simp only [step]; split; exact LazyTools.rets_map _ fun _ => hp; exact hp
  | copy h kg =>
    exact fun P m => (List.mem_append.1 m).elim (hp P) fun m => hp P (List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1))
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split
      · exact LazyTools.rets_map _ fun _ P m => (List.mem_append.1 m).elim (hp P) fun m => List.mem_singleton.1 m ▸ List.prefix_refl _
      · exact hp
    · exact hp
  | call h e inp msg =>
    simp only [step]
    split
    · next P a =>
      split
      · refine LazyTools.rets_map _ fun _ P' m => (List.mem_or_eq_of_mem_set m).elim (hp P') fun z => ?_
        subst z
        split
        · dsimp only
          split
          · exact List.prefix_refl _
          · exact (hp P (List.mem_of_getElem? a)).trans (List.prefix_append ..)
        · exact hp P (List.mem_of_getElem? a)
      · exact hp
    · exact hp
/-- A phase is logged at a call with these masks and M' on a process of the party, and by begin if the party is asked to approve. -/
theorem begun_by {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (c : Cmd Q) :
    LazyTools.Rets (fun r => ∀ x ∈ r.2.begun, x ∈ w.begun ∨ ∃ h e inp msg P, c = .call h e inp msg ∧ w.procs[h]? = some P ∧ x.1 = P.who ∧
      x.2.1 = asked inp.nat ∧ x.2.2.2 = msg.nat ∧ (x.1.2 ∈ x.2.1 → e = .begin)) (step m W w c) := by
  cases c with
  | xof p => exact fun _ _ => .inl
  | make p => simp only [step]; split; exact fun ys _ => LazyTools.rets_map _ fun _ _ => .inl; exact fun _ => .inl
  | claim p ek => simp only [step, LazyTools.Rets]; split <;> exact fun _ => .inl
  | hear p inp => simp only [step]; split; exact LazyTools.rets_map _ fun _ _ => .inl; exact fun _ => .inl
  | copy h kg => exact fun _ => .inl
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split
      · refine LazyTools.rets_map _ fun _ x z => .inl ?_
        dsimp only at z
        rwa [if_neg fun y => by rw [y.2.1] at y; exact y.1.elim nofun fun y => nomatch y.1] at z
      · exact fun _ => .inl
    · exact fun _ => .inl
  | call h e inp msg =>
    simp only [step]
    split
    · next P a =>
      split
      · refine LazyTools.rets_map _ fun _ x z => ?_
        dsimp only at z
        split at z
        · next y =>
          rcases List.mem_cons.1 z with rfl | z
          · exact .inr ⟨h, e, inp, msg, P, rfl, a, rfl, rfl, rfl, fun u => y.1.resolve_right fun v => v.2 u⟩
          · exact .inl z
        · exact .inl z
      · exact fun _ => .inl
    · exact fun _ => .inl
end Threshold.Moulin
