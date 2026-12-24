import Refine.SeedEngine.Proof.Honest.WholeDefs
import Refine.SeedEngine.Proof.Honest.LinkGap
import Refine.SeedEngine.Proof.Honest.Shares
/-! # The blinded sums vanish -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator}

/-- What a preparer reads for Verdict is there. -/
theorem verdict_needs {k} {x y : Party} {m : Bytes} (h : x.verdict aes k = .ok (.ok m, y)) (c : x.Prepares) :
    x.claims.length = x.plan.folds.val.length ∧ (∀ l ∈ x.link, GapNeeds x.plan l (x.withBlinds aes k).mem) ∧
    x.link.isSome = x.plan.link.isSome ∧ ∀ f ∈ x.plan.folds.val, x.plan.weighed.val + f.blocks.val.length ≤ x.done ∧
      OpenThere x.plan f (x.withBlinds aes k).mem ∧ ∀ w ∈ f.blinds :: f.further.val, ((x.withBlinds aes k).mem.points w.val).There := by
  unfold Party.verdict at h
  simp only [if_pos c] at h
  exact (need_bind.1 h).1 c

theorem reply_cov {j p : ℕ} {x : Mem} (h : T.Covers j x) (t : (replyAt P x p).There) : replyAt P x p = replyAt P T.mem p := by
  unfold replyAt at *
  cases e : (step P p).public with
  | none => rfl
  | some u => rw [e] at t; exact h.publics _ t

theorem gap_congr {l l' : Linked} {a b : Mem} (e : l.weights = l'.weights)
    (h1 : ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, a.points u.nu.val = b.points u.nu.val ∧ replyAt P a u.gaps.val = replyAt P b u.gaps.val)
    (h2 : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, a.points w = b.points w) (s : ℕ) : gapOf P l a s = gapOf P l' b s := by
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  unfold gapAt
  rw [e]
  refine congrArg₂ _ (if_congr .rfl (congrArg _ (List.map_congr_left fun d hd => congrArg _ (List.map_congr_left fun u hu => ?_))) rfl)
    (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun n hn => ?_)
  · have := h1 d hd u (List.mem_filter.1 hu).1
    rw [noteAt, noteAt, this.1, this.2]
  replace hi := (Finset.mem_filter.1 hi).1
  have hn := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
  rw [h2 i (Finset.mem_range.1 hi) _ (by rw [getElem!_pos (sides P i) n hn]; exact List.getElem_mem hn)]

/-- If all sides stand in slot 0, so does the gap. -/
theorem gap_first {l : Linked} {a : Mem} (h : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (node P w).slot.val = 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑ s ∈ Finset.range n, gapOf P l a s = gapOf P l a 0 := by
  refine Finset.sum_eq_single 0 (fun s _ hs => ?_) fun c => absurd (Finset.mem_range.2 hn) c
  refine Finset.sum_eq_zero fun t _ => ?_
  have : gapAt Fq P l a 0 s t = 0 := by
    unfold gapAt
    rw [if_neg hs, Finset.sum_eq_zero, sub_self]
    refine fun i hi => Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    have h1 := Finset.mem_range.1 h1
    rw [h i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) _ (by rw [getElem!_pos (sides P i) n h1]; exact List.getElem_mem h1)] at h2
    exact absurd h2.symm hs
  rw [this, ← toF_eq, map_zero, zero_mul]

theorem tracked_of {f : Folds} {cl : ℕ → Claimed} (h : Tr P T f done cl) : ∃ τ,
    Check.Tracked P T.mem f (level P f done) (fun j => some (cl j)) τ ∧
      ∀ a ∈ f.last, (step P a.2.val).round.val ≤ done → shownAt P T.mem a.2.val = left P T.mem τ := by
  unfold Tr at h
  split at h
  · obtain ⟨σ, e, τ, t, -, o⟩ := h
    exact ⟨.k τ, ⟨‹_›, σ, fun j hj => by simp only [e j hj], t⟩, o⟩
  · obtain ⟨σ, e, τ, t, -, o⟩ := h
    exact ⟨.f τ, ⟨‹_›, σ, fun j hj => by simp only [e j hj], t⟩, o⟩

theorem open_lt (ok : RunOk P) {f : Folds} (hf : f ∈ P.folds.val) {a} (ha : a ∈ f.last) : a.2.val < P.steps.val.length := by
  have := ok.check.2 f (List.mem_append_left _ hf)
  have e : f.last = some a := ha
  split at this
  · have l := this.last; rw [e] at l; exact l.2.2.1.1
  · exact (this.last a ha).2.1.1
  · have l := this.1.last; rw [e] at l; exact l.2.2.1.1
  · have l := this.last; rw [e] at l; exact l.2.2.1.1
  · have l := this.1.last; rw [e] at l; exact l.2.2.1.1
  · have l := this.last; rw [e] at l; exact l.2.2.1.1

theorem silent (ok : RunOk P) (pl : Placed P) (so : T.Sound P) (h : Inv P T z c (rounds P))
    (cov : ∀ j ∈ allTargets P, T.Covers j ((z j).withBlinds aes (k j)).mem ∧
      ∀ y ∈ (z j).link, ∑ s ∈ Finset.range P.terms.slots.val, gapOf P y T.mem s = 0)
    (S : Outgoing aes P k (rounds P + 1) c.g z x' m) : Silent aes P k z := by
  have needs : ∀ j ∈ members (preparers P), (z j).claims.length = P.folds.val.length ∧
      (∀ l ∈ (z j).link, GapNeeds P l ((z j).withBlinds aes (k j)).mem) ∧ (z j).link.isSome = P.link.isSome ∧
      ∀ f ∈ P.folds.val, P.weighed.val + f.blocks.val.length ≤ rounds P ∧ OpenThere P f ((z j).withBlinds aes (k j)).mem ∧
        ∀ w ∈ f.blinds :: f.further.val, (((z j).withBlinds aes (k j)).mem.points w.val).There := fun j hj => by
    obtain ⟨y, e, -⟩ := S.verdict (target_of hj) rfl
    obtain ⟨s1, s2, s3, -⟩ := h.state j (target_of hj)
    have := verdict_needs e (by rw [Party.Prepares, s1, s2]; exact (Finset.mem_filter.1 hj).2)
    rwa [s1, s3] at this
  obtain ⟨j₀, h₀⟩ := Finset.card_pos.1 (by have := ok.plain.preparers_card; omega : 0 < (members (preparers P)).card)
  obtain e | ⟨hw, cl, hcl, tr⟩ := h.claims
  · have := (needs j₀ h₀).1
    rw [e j₀ h₀] at this
    exact absurd (List.length_eq_zero_iff.1 this.symm) (ok.plain.in_batch ok.batch).2
  have : ∀ i, ∃ τ, ∀ hi : i < P.folds.val.length, Check.Tracked P T.mem P.folds.val[i] (level P P.folds.val[i] (rounds P))
      (fun j => some (cl i j)) τ ∧ ∀ a ∈ P.folds.val[i].last, (step P a.2.val).round.val ≤ rounds P →
        shownAt P T.mem a.2.val = left P T.mem τ := fun i => by
    by_cases hi : i < P.folds.val.length
    · have := tr i hi
      rw [getElem!_pos P.folds.val i hi] at this
      obtain ⟨τ, t⟩ := tracked_of this
      exact ⟨τ, fun _ => t⟩
    · exact ⟨Check.Proof.blank, fun c => absurd c hi⟩
  choose τ hτ using this
  refine endsTrue_holds aes P T.mem (rounds P - P.weighed.val) k z τ ok S.plain (fun c => pl.panels.2.2.resolve_left (by simp [c]))
    (fun j hj => ⟨(h.state j (target_of hj)).1, (h.state j (target_of hj)).2.1, (needs j hj).2.2.1⟩)
    ⟨fun j hj => (needs j hj).1, fun i hi => Check.Proof.tracked_congr (hτ i hi).1 fun j hj => by simp [hcl j hj, hi]⟩ fun i hi => ?_
  have hf := List.getElem_mem hi
  have open' := (hτ i hi).2
  generalize P.folds.val[i] = f at hf open' ⊢
  refine ⟨by have := ((needs j₀ h₀).2.2.2 f hf).1; omega, fun a ha j hj => ?_, ⟨T.values f.blinds.val, fun s hs => ?_⟩, fun r li => ?_⟩
  · rw [← open' a ha (ok.plain.steps _ (open_lt ok hf ha)).2.2.2.2.1]
    exact reply_cov (x := ((z j).withBlinds aes (k j)).mem) (p := a.2.val) (cov j (target_of hj)).1 (((needs j hj).2.2.2 f hf).2.1 a ha)
  · obtain ⟨p1, p2⟩ := (pl.folds f hf).2.1 s hs
    have hs' : s < (f.blinds :: f.further.val).length := by simp; omega
    have ew : (nats (f.blinds :: f.further.val))[s]! = ((f.blinds :: f.further.val)[s]).val := by
      rw [getElem!_pos (nats (f.blinds :: f.further.val)) s (by simpa [nats] using hs')]; simp only [nats, List.getElem_map]
    have mw := List.getElem_mem hs'
    rw [ew] at p1 p2 ⊢
    generalize (f.blinds :: f.further.val)[s] = w at *
    obtain ⟨w1, w2, w3⟩ := (ok.blinds f hf).2.2 w mw
    have := so.shared w.val w1 p2
    rw [Table.Shares, w2, w3, p1] at this
    refine this.congr (fun j hj => ((cov j (target_of hj)).1.points _ (((needs j hj).2.2.2 f hf).2.2 w mw)).symm) ?_
    rcases List.mem_cons.1 mw with rfl | mw
    · rfl
    · exact so.blinds f hf w mw
  · have L : LinkOk P := by have := ok.link; rw [if_pos li] at this; exact this.1
    obtain ⟨l₀, e₀⟩ := Option.isSome_iff_exists.1 ((needs j₀ h₀).2.2.1.trans li)
    obtain ⟨ws, hws⟩ := h.weights
    have rF : f.ring = .F := (S.plain.rings_whole (List.mem_map_of_mem (f := (·.ring)) hf)).resolve_left r
    refine ⟨fun j hj => ?_, fun s _ => gapOf P l₀ T.mem s, fun n hn => ⟨?_, fun s hs => ?_⟩⟩
    · obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 ((needs j hj).2.2.1.trans li)
      simp [e, linkGap, Vec.fs]
    · have z0 := (cov j₀ (target_of h₀)).2 l₀ e₀
      rcases (pl.folds f hf).2.2 rF with e | e
      · rwa [Nat.add_comm, e]
      · rwa [gap_first e (by omega), ← gap_first e ok.plain.slots_bounds.1]
    · obtain rfl : n = 0 := by omega
      refine (Joined.gapShares (P := P) (y := l₀) (v := T.mem) (x := fun j => ⟨T.points j, T.values, T.publics, T.handed, []⟩)
        (fun _ _ => rfl) (fun d hd w hw a => ?_) (fun a ha w hw b => ?_) s).congr (fun j hj => ?_) rfl
      · obtain ⟨u, hu, e⟩ := List.mem_map.1 hw
        have := so.shared w (e ▸ ((L.dealers d hd).sums u hu).1.1) (pl.link.1 d hd w hw).2
        rw [Table.Shares, (pl.link.1 d hd w hw).1] at this
        exact (this.2.2 a).2.2
      · exact ((so.shared w ((L.ties a ha).2 w hw).1 (pl.link.2 a ha w hw)).2.2 b).2.2
      · obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 ((needs j hj).2.2.1.trans li)
        obtain ⟨-, n1, n2⟩ := (needs j hj).2.1 l e
        have C := (cov j (target_of hj)).1
        rw [gap_congr (l' := l) (a := ⟨T.points j, T.values, T.publics, T.handed, []⟩) (b := ((z j).withBlinds aes (k j)).mem) ((hws j₀ h₀ l₀ e₀).trans (hws j hj l e).symm)
          (fun d hd u hu => ⟨(C.points _ (n1 d hd u hu).1).symm, (reply_cov C (n1 d hd u hu).2).symm⟩)
          fun a ha w hw => (C.points _ (n2 a ha w hw)).symm]
        simp [e, linkGap, Vec.fs, List.getD_eq_getElem?_getD, hs]

end Refine.SeedEngine.Batch.Proof.Whole
