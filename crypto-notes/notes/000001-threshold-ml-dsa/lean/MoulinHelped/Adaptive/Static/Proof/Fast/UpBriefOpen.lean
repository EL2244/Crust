-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefOpen`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefFlow
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefSums
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefVeil
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkRetry
open Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (rows back)
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ s' : State G} {ds : List (Due G)} {γ γ' : Gap G} {l l' : List KeyState} {C : Crowd G}
  {key : KeyInfo} {σ x : OutputShares} {τ n : ℕ} {a b : OnlineRun G} {S : Finset (Party G)} {K : Size} {d : Transcript G}

theorem gvOf_mem {live : List ℕ} (v : Vals) (h : τ ∈ live) : gvOf live v τ = some (v (live.idxOf τ)).1 := by
  rw [gvOf, (idxOf?_get h).1]; rfl
theorem shutting_eq (u : C.Under d) (h6 : C.at d = 6) (v : Vals) : shutting d (gvOf (C.live' g d key) v) = C.live' g d key := by
  rw [shutting, past_rep u (by omega), h6]
  refine List.filter_congr fun τ hτ => decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
  · exact (live'_ts (by_contra fun n => h (by rw [gvOf, List.idxOf?_eq_none_iff.2 n]; rfl))).2
  · rw [gvOf_mem v (show τ ∈ C.live' g d key from List.mem_filter.2 ⟨hτ, decide_eq_true h⟩)]; nofun
theorem back_upto (u : C.Under d) {k : ℕ} (hk : k ≤ C.at d) : back d k = d.upto (C.len + (C.at d - k)) := drop_upto u hk
variable (A : At g w s s₂ ds C key a b S K) (Y : Sided g s₂ (w.crowds ds) γ l)
include A
theorem At.done (mk : s.fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1)) (dn : s.Done a.transcript) (hn : n ∈ Icc 3 5)
    (lt : n < C.at a.transcript) : s₂.Done (a.transcript.upto (C.len + n)) := fun j hj => by
  have := done_upto A.well A.crowd dn A.under hn lt j hj
  rw [State.Marked, mk] at this
  refine (List.mem_cons.1 this).resolve_left fun e => ?_
  have := congrArg (C.at ·.2) e
  simp only [Crowd.at_upto lt.le] at this; omega
theorem At.live_len : (C.live' g a.transcript key).Nodup ∧ (C.live' g a.transcript key).length ≤ 32 := by
  obtain ⟨h1, h2⟩ := tries_le A.well A.crowd A.run.1 A.run.2.1 A.run.2.2
  rw [← A.same.2.1] at h1 h2
  have nd : (C.live' g a.transcript key).Nodup := (h2.imp ne_of_lt).filter _
  refine ⟨nd, ?_⟩
  rw [← List.toFinset_card_of_nodup nd]
  exact (card_le_card fun τ h => mem_range.2 (told_lt A.well.tidy A.crowd (h1 τ (live'_ts (List.mem_toFinset.1 h)).1))).trans_eq (card_range 32)
include Y
theorem At.noted (d : Transcript G) (u : C.Under d) : Noted g s₂ C key γ l d := Y.noted C (List.mem_of_getElem? A.crowd) S key K A.task d u
theorem At.notes {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ C.at a.transcript) (h6 : C.at a.transcript ≤ 6) :
    γ.notes.lookup (back a.transcript k) = s₂.fast.notes.lookup (back a.transcript k) := by
  rw [back_upto A.under hk]
  exact (A.noted Y _ (A.under.upto _)).same (by rw [Crowd.at_upto (by omega)]; omega)
theorem At.clear (h6 : C.at a.transcript = 6) (d3 : s₂.Done (a.transcript.upto (C.len + 3))) (d4 : s₂.Done (a.transcript.upto (C.len + 4)))
    (hn : (C.live' g a.transcript key)[n]? = some τ) (cl : Clear s₂ a.transcript (gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum) n) :
    C.c' g a.transcript key τ = C.c g a.transcript key τ ∧ gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ =
      some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot) := by
  have u := A.under
  have lv := List.mem_of_getElem? hn
  have a3 : C.at (a.transcript.upto (C.len + 3)) = 3 := Crowd.at_upto (by omega)
  have a4 : C.at (a.transcript.upto (C.len + 4)) = 4 := Crowd.at_upto (by omega)
  obtain ⟨c1, c2, -⟩ := cl
  obtain ⟨v3, e3⟩ := Option.isSome_iff_exists.1 ((A.noted Y _ (u.upto 3)).done d3).1
  obtain ⟨v4, e4⟩ := Option.isSome_iff_exists.1 ((A.noted Y _ (u.upto 4)).done d4).1
  have t3 := (((A.noted Y _ (u.upto 3)).true v3 e3).1 a3).trans
    (Crowd.w_congr g key (Crowd.rep_pre (a.transcript.pre_upto _) a3.ge (by decide)))
  have t4 := ((A.noted Y _ (u.upto 4)).true v4 e4).2 a4
  rw [live'_pre (a.transcript.pre_upto _) a4.ge, c'_pre (a.transcript.pre_upto _) a4.ge] at t4
  rw [shutting_eq u h6, List.getD_eq_getElem?_getD (l := C.live' g a.transcript key), hn, Option.getD_some, past_rep u (by omega), h6] at c1
  simp only [err, past_rep u (show 2 < C.at a.transcript by omega), past_rep u (show 1 < C.at a.transcript by omega),
    back_upto u (show 2 + 1 ≤ C.at a.transcript by omega), back_upto u (show 1 + 1 ≤ C.at a.transcript by omega), h6, Nat.reduceAdd, Nat.reduceSub,
    e3, e4, Option.getD_some, Pi.sub_apply, Prod.snd_sub, Prod.fst_sub, sub_eq_zero] at c1 c2
  refine ⟨congrArg (Option.map _) ?_, ?_⟩
  · simp only [Crowd.pick', Crowd.pick, Ask.ans, tildes, (idxOf?_get (live'_ts lv).1).1, Option.map_some]
    refine congrArg (fun y => if τ < 32 then (some (enc' 14 y)).bind _ else none) (funext fun k => congrArg (· + _) ?_)
    exact (c1 k k.2).trans (by rw [t3]; rfl)
  · have ix : (C.live' g a.transcript key).idxOf τ = n := by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hn
      exact A.live_len.1.idxOf_getElem _ lt
    rw [← t4 τ lv, gvOf_mem _ lv, gvOf_mem _ lv, ix, c2]
omit Y in
theorem At.opened {k : Pair} {T : Attempt} (h6 : C.at a.transcript = 6) (lv : τ ∈ C.live' g a.transcript key) (H : HidesTry g s C key σ τ k T)
    (h3 : 3 ≤ level T.stage) (hgv : gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ =
      some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot)) : let gv := gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum
    accOn C.t.row gv τ σ = 0 ∧ (accOn C.t.row gv τ C.tot = 1 → signZ (fun _ => some ((C.c' g a.transcript key τ).getD 0)) σ τ = 0) := by
  intro gv
  have e : T.stage = .done := by rcases e : T.stage <;> rw [e] at h3 <;> first | rfl | exact absurd h3 (by simp [level])
  have h : τ ∈ C.ts b.transcript := A.same.2.1 ▸ (live'_ts lv).1
  obtain ⟨c, hc, h1, h2⟩ := (shut_pre A.well A.crowd A.run.1 A.run.2.1 A.run.2.2
    ((H.done e).resolve_left (not_came A.well A.crowd A.run.1 A.run.2.1 A.run.2.2 (by decide) h)) h).2
  rw [← A.same.2.1] at hc h1
  have a5 : C.at (a.transcript.upto (C.len + 5)) = 5 := Crowd.at_upto (by omega)
  rw [c'_pre (a.transcript.pre_upto _) (by omega)] at hc
  rw [live'_pre (a.transcript.pre_upto _) (by omega), Crowd.rep_pre (a.transcript.pre_upto _) a5.ge (by decide)] at h1
  rw [hc, Option.getD_some, H.gvTrue] at hgv
  simp only [accOn, gv, hgv, hc, Option.getD_some]
  refine ⟨h1 hgv, fun o => h2 (by_contra fun n => ?_)⟩
  rw [sum_congr rfl fun j _ => H.hotTrue j, sum_hot, if_neg n] at o
  exact zero_ne_one o
omit A in
theorem sided_step (T : s.Tidy g (w.crowds ds)) (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (u : C.Under a.transcript)
    (r : Rises (G := G) l l') {v v' : Vals} {X : OutputShares} (e1 : s'.fast.extra = s₂.fast.extra ∧ s'.fast.drawn = s₂.fast.drawn)
    (mk : s'.fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1))
    (e2 : s'.fast.notes = (if s₂.Last a then [(a.transcript, v)] else []) ++ s₂.fast.notes)
    (e3 : γ'.notes = (if s₂.Last a then [(a.transcript, v')] else []) ++ γ.notes) (e4 : γ'.extra = update γ.extra C.no X ∧ γ'.drawn = γ.drawn)
    (last : s₂.Last a → (C.at a.transcript < 6 → v' = v) ∧ (C.at a.transcript = 3 → v = C.w g a.transcript key) ∧ (C.at a.transcript = 4 → ∀ τ ∈ C.live' g a.transcript key,
      gvOf (C.live' g a.transcript key) v τ = some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot)) ∧
      (C.at a.transcript = 3 → ∀ τ ∈ C.ts a.transcript, AtLevel C key τ l' 1) ∧ (C.at a.transcript = 4 → ∀ τ ∈ C.live' g a.transcript key, AtLevel C key τ l' 2) ∧
      (C.at a.transcript = 5 → ∀ τ ∈ C.live' g a.transcript key, C.c' g a.transcript key τ = C.c g a.transcript key τ → AtLevel C key τ l' 3)) :
    Sided g s' (w.crowds ds) γ' l' := by
  have look (y : Vals) (N : List (Transcript G × Vals)) (d : Transcript G) : ((if s₂.Last a then [(a.transcript, y)] else []) ++ N).lookup d =
      if s₂.Last a ∧ d = a.transcript then some y else N.lookup d := by
    by_cases h : s₂.Last a
    · by_cases e : d = a.transcript
      · simp [h, e]
      · simp [h, e, List.lookup_cons, beq_false_of_ne e]
    · simp [h]
  refine ⟨⟨e1.1.trans Y.extra.1, fun no h => ?_⟩, fun C' hC' S' key' K' ht' d u' => ?_, fun d hd => ?_, by rw [e4.2, e1.2]; exact Y.drawn,
    by rw [e4.2, e1.2, r.1]; exact fun of v hv => r.2.1 of ▸ Y.base of v hv⟩
  · rw [e4.1, update_of_ne (by have := (List.getElem?_eq_some_iff.1 hC).1; omega), Y.extra.2 no h]
  · have N := Y.noted C' hC' S' key' K' ht' d u'
    by_cases e : d = a.transcript
    · subst e
      obtain ⟨-, rfl⟩ := T.crowd_eq (crowd_at hC') hC u' u
      obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
      by_cases h : s₂.Last a
      · obtain ⟨h1, h2, h3, h4⟩ := last h
        refine ⟨fun n => ?_, fun y hy => ?_, fun _ => ⟨?_, h4⟩⟩
        · rw [e2, e3, look, look, if_pos ⟨h, rfl⟩, if_pos ⟨h, rfl⟩, h1 n]
        · rw [e2, look, if_pos ⟨h, rfl⟩] at hy; cases hy; exact ⟨h2, h3⟩
        · rw [e2, look, if_pos ⟨h, rfl⟩]; rfl
      · refine ⟨?_, ?_, fun dn => absurd (fun j hj => ?_) h⟩
        · rw [e2, e3, if_neg h, if_neg h]; exact N.same
        · rw [e2, if_neg h]; exact N.true
        · have := dn j (mem_of_mem_erase hj)
          rw [State.Marked, mk] at this
          exact (List.mem_cons.1 this).resolve_left fun e => ne_of_mem_erase hj (congrArg Prod.fst e)
    · refine ⟨?_, ?_, fun dn => ?_⟩
      · simp only [e2, e3, look, e, and_false, if_false]; exact N.same
      · simp only [e2, look, e, and_false, if_false]; exact N.true
      · obtain ⟨h0, h1, h2, h3⟩ := N.done fun j hj => by
          have := dn j hj
          rw [State.Marked, mk] at this
          exact (List.mem_cons.1 this).resolve_left fun c => e (congrArg Prod.snd c)
        exact ⟨by simpa only [e2, look, e, and_false, if_false] using h0, fun a τ b => r.2.2 _ _ _ _ (h1 a τ b),
          fun a τ b => r.2.2 _ _ _ _ (h2 a τ b), fun a τ b c => r.2.2 _ _ _ _ (h3 a τ b c)⟩
  · by_cases e : d = a.transcript
    · exact ⟨C, List.mem_of_getElem? hC, e ▸ u⟩
    refine Y.known d ?_
    have m : s'.fast.marks.map (·.1.2) = a.transcript :: s₂.fast.marks.map (·.1.2) := by
      simpa only [List.map_map, List.map_cons, comp_def] using congrArg (List.map Prod.snd) mk
    rw [e2, e3, m] at hd
    split_ifs at hd <;> simpa [e] using hd
end MoulinHelped.Adaptive.UpBrief
