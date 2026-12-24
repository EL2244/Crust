import MoulinHelped.Strong.Proof.TightLong
/-! # The link for four-round phases, when releases wait for the fourth round -/
open Moulin.Proof.Box
noncomputable section
namespace MoulinHelped.Strong.Tight
open MoulinMajority (Vals cut ofQ)
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.UpBrief
open Moulin.Engine (nth)
open MoulinHelped.Brief (rows back Flat)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ s' : State G} {ds : List (Due G)} {γ γ' : Gap G} {l l' l₁ : List KeyState} {C : Crowd G}
  {key : KeyInfo} {σ x V : OutputShares} {π : Party G → Vals} {τ n c : ℕ} {a b : OnlineRun G} {S : Finset (Party G)} {K : Size} {d : Transcript G} {p q : Passed' G}

section
variable (A : UpBrief.At g w s s₂ ds C key a b S K) (Y : Sided g s₂ (w.crowds ds) γ l)
include A Y
theorem _root_.MoulinHelped.UpBrief.At.noted' (d : Transcript G) (u : C.Under d) : Noted g s₂ C key γ l d := Y.noted C (List.mem_of_getElem? A.crowd) S key K A.task d u
theorem _root_.MoulinHelped.UpBrief.At.notes' {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ C.at a.transcript) (h6 : C.at a.transcript ≤ 6) :
    γ.notes.lookup (back a.transcript k) = s₂.fast.notes.lookup (back a.transcript k) := by
  rw [back_upto A.under hk]
  exact (A.noted' Y _ (A.under.upto _)).same (by rw [Crowd.at_upto (by omega)]; omega)
theorem _root_.MoulinHelped.UpBrief.At.clear' (h6 : C.at a.transcript = 6) (d3 : s₂.Done (a.transcript.upto (C.len + 3))) (d4 : s₂.Done (a.transcript.upto (C.len + 4)))
    (hn : (C.live' g a.transcript key)[n]? = some τ) (cl : Clear s₂ a.transcript (gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum) n) :
    C.c' g a.transcript key τ = C.c g a.transcript key τ ∧ gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ =
      some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot) := by
  have u := A.under
  have lv := List.mem_of_getElem? hn
  have a3 : C.at (a.transcript.upto (C.len + 3)) = 3 := Crowd.at_upto (by omega)
  have a4 : C.at (a.transcript.upto (C.len + 4)) = 4 := Crowd.at_upto (by omega)
  obtain ⟨c1, c2, -⟩ := cl
  obtain ⟨v3, e3⟩ := Option.isSome_iff_exists.1 ((A.noted' Y _ (u.upto 3)).done d3).1
  obtain ⟨v4, e4⟩ := Option.isSome_iff_exists.1 ((A.noted' Y _ (u.upto 4)).done d4).1
  have t3 := (((A.noted' Y _ (u.upto 3)).true v3 e3).1 a3).trans
    (Crowd.w_congr g key (Crowd.rep_pre (a.transcript.pre_upto _) a3.ge (by decide)))
  have t4 := ((A.noted' Y _ (u.upto 4)).true v4 e4).2 a4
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
omit A in
theorem sided_step (T : s.Tidy g (w.crowds ds)) (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (u : C.Under a.transcript)
    (r : Rises (G := G) l l') {v v' : Vals} {X : OutputShares} (e1 : s'.fast.extra = s₂.fast.extra ∧ s'.fast.drawn = s₂.fast.drawn)
    (mk : s'.fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1))
    (e2 : s'.fast.notes = (if s₂.Last a then [(a.transcript, v)] else []) ++ s₂.fast.notes)
    (e3 : γ'.notes = (if s₂.Last a then [(a.transcript, v')] else []) ++ γ.notes) (e4 : γ'.extra = update γ.extra C.no X ∧ γ'.drawn = γ.drawn)
    (last : s₂.Last a → (C.at a.transcript < 6 → v' = v) ∧ (C.at a.transcript = 3 → v = C.w g a.transcript key) ∧ (C.at a.transcript = 4 → ∀ τ ∈ C.live' g a.transcript key,
      gvOf (C.live' g a.transcript key) v τ = some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot)) ∧
      (C.at a.transcript = 3 → ∀ τ ∈ C.ts a.transcript, AtLevel C key τ l' 1) ∧ (C.at a.transcript = 4 → ∀ τ ∈ C.live' g a.transcript key, AtLevel C key τ l' 2) ∧ True) :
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
          fun a τ b => r.2.2 _ _ _ _ (h2 a τ b), h3⟩
  · by_cases e : d = a.transcript
    · exact ⟨C, List.mem_of_getElem? hC, e ▸ u⟩
    refine Y.known d ?_
    have m : s'.fast.marks.map (·.1.2) = a.transcript :: s₂.fast.marks.map (·.1.2) := by
      simpa only [List.map_map, List.map_cons, comp_def] using congrArg (List.map Prod.snd) mk
    rw [e2, e3, m] at hd
    split_ifs at hd <;> simpa [e] using hd
end
abbrev Fine (g : Oracles) (C : Crowd G) (key : KeyInfo) (s : State G) (d : Transcript G) : ℕ → Prop := TrueSums s d (gvOf (C.live' g d key) (C.rep d 5).sum)
theorem fine_iff (u : C.Under d) (h6 : C.at d = 6) (lv : τ ∈ C.live' g d key) :
    Fine g C key s d τ ↔ Clear s d (gvOf (C.live' g d key) (C.rep d 5).sum) ((C.live' g d key).idxOf τ) := by
  have e := shutting_eq (g := g) (key := key) u h6 (C.rep d 5).sum
  rw [Clear, e, List.getD_eq_getElem?_getD (l := C.live' g d key), (idxOf?_get lv).2]
  unfold shutting at e
  simp only [Fine, TrueSums, e]; rfl
def Before' (g : Oracles) (C : Crowd G) (d : Transcript G) (key : KeyInfo) (τ n : ℕ) : Prop :=
  Before g C d key τ n ∧ (C.at d = 6 → τ ∈ C.live' g d key → 2 ≤ n)
def After' (P : ℕ → Prop) (g : Oracles) (C : Crowd G) (d : Transcript G) (key : KeyInfo) (τ n : ℕ) : Prop :=
  (C.at d = 3 → τ ∈ C.ts d → n = 1) ∧ (C.at d = 4 → τ ∈ C.live' g d key → n = 2) ∧ (C.at d = 6 → τ ∈ C.live' g d key → P τ → n = 3)
theorem turns_mono {R R' : ℕ → ℕ → Prop} {x} (h : Turns g w s ds p γ l C key σ π R τ V l₁ x) (m : ∀ n, R τ n → R' τ n) :
    Turns g w s ds p γ l C key σ π R' τ V l₁ x :=
  let ⟨v, l₂, a, b, c, d, e⟩ := h; ⟨v, l₂, a, b, c, fun k hk T hT => m _ (d k hk T hT), e⟩
theorem turns_late (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (ha : a ∈ s.runs)
    (na : a.own.1 = C.no) (sh : C.Short a.transcript) (dn : s.Done a.transcript) (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j))
    (M : Mid g w s ds p γ l C key σ π V l₁) (pre : TryMeets C key (Before' g C a.transcript key) τ l₁) (h6 : C.at a.transcript = 6) (P : ℕ → Prop)
    (fine : τ ∈ C.live' g a.transcript key → P τ → C.c' g a.transcript key τ = C.c g a.transcript key τ) (ts msg tot) :
    Turns g w s ds p γ l C key σ π (After' P g C a.transcript key) τ V l₁ (Sim.one C.t.row key C.no ts msg tot
      (.accept fun τ => if P τ then gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ else none) τ) := by
  have need {n} (h : τ ∈ C.live' g a.transcript key → P τ → n = 3) : After' P g C a.transcript key τ n := ⟨by omega, by omega, fun _ => h⟩
  have a5 : C.at (a.transcript.upto (C.len + 5)) = 5 := Crowd.at_upto (by omega)
  unfold Sim.one; dsimp only
  by_cases hP : P τ
  swap; · rw [if_neg hP]; exact turns_none M rfl fun _ _ _ _ => need fun _ h => absurd h hP
  rw [if_pos hP]
  by_cases lv : τ ∈ C.live' g a.transcript key
  swap
  · rw [gvOf, List.idxOf?_eq_none_iff.2 lv]
    exact turns_none M rfl fun _ _ _ _ => need fun h' => absurd h' lv
  have h := (live'_ts lv).1
  obtain ⟨hτ, k, T, hk, row, live, hT, H⟩ := M.try hG W hC ht ha na sh h
  have l2 := (pre k hk T hT).2 h6 lv
  obtain ⟨gv, hgv⟩ : ∃ gv, gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ = some gv := ⟨_, by rw [gvOf, (idxOf?_get lv).1]; rfl⟩
  rw [hgv, Option.elim]
  rcases e : T.stage with _ | _ | ⟨mu, v, q, c, y⟩ | _ <;> rw [e] at l2
  · exact absurd l2 (by decide)
  · exact absurd l2 (by show ¬ 2 ≤ 1; decide)
  swap; · exact turns_none M (by rw [onBox_map, box_next3_none hk live hT e, PMF.pure_map]; rfl) (meets_of hk hT (need fun _ _ => by rw [e]; rfl))
  obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ e
  obtain ⟨hq, hc⟩ := (shut_pre W hC ha na sh (cm.resolve_left (not_came W hC ha na sh (by decide) h)) h).2
  have a4 : C.at (a.transcript.upto (C.len + 4)) = 4 := Crowd.at_upto (by omega)
  rw [Crowd.pick_congr g key (Crowd.rep_pre (a.transcript.pre_upto _) (by omega) (by decide))] at hq
  rw [c'_pre (a.transcript.pre_upto _) a4.ge] at hc
  by_cases same : q.map (·.c) = some c
  · obtain ⟨q₀, rfl, rfl⟩ := Option.map_eq_some_iff.1 same
    have bk : (σ - (γ.extra C.no + V)) .key = keyAndGram k.cls.row k.s := by
      have z : (γ.extra C.no + V) .key = 0 := by_contra fun n => by obtain ⟨_, e | e, -⟩ := M.2.1.calm _ n <;> cases e
      rw [Pi.sub_apply, z, sub_zero, M.2.1.whole, boxKey, hk]; rfl
    refine turns_stage W M hC ht eγ (shut_at W hC ha na sh dn le_rfl (by omega) (by decide) h trivial) hτ hk hT ?_ (by decide)
      (by rw [e]; show 2 ≤ 3; decide) (to_done H e bk (shut_at W hC ha na sh dn (by decide) (by omega) le_rfl h (by
        rw [c'_pre (a.transcript.pre_upto _) (by omega), live'_pre (a.transcript.pre_upto _) (by omega), Crowd.rep_pre (a.transcript.pre_upto _) a5.ge (by decide)]
        exact ⟨hc, hgv⟩)))
      (.inl rfl) ?_ (need fun _ _ => rfl)
    · split_ifs
      exacts [onTry_addZ _ _ _, onTry_zero]
    · rw [onBox_map, box_next3 hk live hT e, PMF.pure_map, row]
      split_ifs <;> rfl
  · refine turns_none M (by rw [onBox_map, next3_other hk live hT e same, PMF.pure_map]; rfl) (meets_of hk hT (need fun _ t => ?_))
    exact absurd (by rw [hq]; exact (fine lv t).symm.trans hc) same
theorem onBox_pad (h : a.transcript.task = .batch S key K) (f x) (s : State G) : onBox G g (pad a f x s) l =
    (onBox G g (if f.holds (s.last a) ∧ s.Last a then Sim.calls a.transcript.task.row key a.own.1 (a.transcript.past.headD {}).request.1
      (a.transcript.past.headD {}).request.2 (s.secrets a) (putOff s a.transcript f.step) else pure 0) l).bind fun r => (fixed g (State.ideal a f x
        { s with fast.extra := update s.fast.extra a.own.1 (s.fast.extra a.own.1 + r.1) })).map (·, r.2) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := h
  simp only [pad]
  split_ifs <;> simp only [onBox_bind, onBox_boxed]
variable (hG : G.Ok) (A : UpBrief.At g w s s₂ ds C key a b S K) (J : Joined g w s₂ ds p γ l) (Y : Sided g s₂ (w.crowds ds) γ l)
  (mk : s.fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1)) (up : s₂.Later s) (tags : s.tags = s₂.tags)
  (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) (H : HidesBatch g s C key σ π (γ.extra C.no) l)
include A J Y mk up in
theorem _root_.MoulinHelped.UpBrief.At.before' (dn : s.Done a.transcript) (τ : ℕ) : TryMeets C key (Before g C a.transcript key) τ l := fun k hk T hT => by
  have W := A.well
  obtain ⟨σ, π, -, H⟩ := J.batch A.crowd A.task
  have most (h : τ ∈ C.ts a.transcript) : level T.stage ≤ C.at a.transcript - 3 := by
    have hb : τ ∈ C.ts b.transcript := A.same.2.1 ▸ h
    obtain ⟨k', hk', T', hT', X⟩ := H.tries τ ((tries_le W A.crowd A.run.1 A.run.2.1 A.run.2.2).1 τ hb)
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hk) hk'); obtain rfl := Option.some.inj (Eq.trans (Eq.symm hT) hT')
    have no {n P Q} (h4 : 4 ≤ n) {m} (c : s₂.Came C τ n P ∨ s₂.Shut C τ m Q) : m < C.at a.transcript := by
      obtain ⟨d, u, dd, rfl, hτ, -⟩ := c.resolve_left fun c => not_came W A.crowd A.run.1 A.run.2.1 A.run.2.2 h4 hb (c.more up.tags)
      have hk := keeper W A.crowd A.run.1 A.run.2.1 A.run.2.2
      have m := dd b.party (u.t ▸ hk)
      have pre := pre_of_marked W A.crowd A.run.1 A.run.2.1 A.run.2.2 (up.marks _ _ m) u hτ hb
      rw [← A.same.2.1] at pre
      refine (Crowd.at_mono pre).lt_of_ne fun e => ?_
      obtain rfl : d = a.transcript := pre.eq (.refl _) (by rw [u.length, A.under.length, e])
      have := W.shorts.once
      rw [mk, List.nodup_cons] at this
      exact this.1 (A.same.1 ▸ m)
    rcases e : T.stage with _ | _ | _ | _
    · exact Nat.zero_le _
    · have := no le_rfl (X.opened _ _ _ e); show 1 ≤ _; omega
    · have := no (by decide) (X.gated _ _ _ _ _ e).2.2; show 2 ≤ _; omega
    · have := no (by decide) (X.done e); show 3 ≤ _; omega
  have least {n} (h : AtLevel C key τ l n) : n ≤ level T.stage := by
    obtain ⟨k', hk', T', hT', h⟩ := h
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hk) hk'); obtain rfl := Option.some.inj (Eq.trans (Eq.symm hT) hT'); exact h
  refine ⟨fun h3 h => by have := most h; omega, fun h4 h => ?_, fun h5 h => ?_⟩
  · have a3 : C.at (a.transcript.upto (C.len + 3)) = 3 := Crowd.at_upto (by omega)
    have := least (((A.noted' Y _ (A.under.upto 3)).done (A.done mk dn (by decide) (by omega))).2.1 a3 τ
      (by rw [Crowd.ts_pre (a.transcript.pre_upto _) a3.ge]; exact (live'_ts h).1))
    have := most (live'_ts h).1; omega
  · have a4 : C.at (a.transcript.upto (C.len + 4)) = 4 := Crowd.at_upto (by omega)
    have := least (((A.noted' Y _ (A.under.upto 4)).done (A.done mk dn (by decide) (by omega))).2.2.1 a4 τ
      (by rwa [live'_pre (a.transcript.pre_upto _) a4.ge]))
    have := most (live'_ts h).1; omega
include A Y mk in
theorem _root_.MoulinHelped.UpBrief.At.tested (dn : s.Done a.transcript) (h6 : C.at a.transcript = 6) (lv : τ ∈ C.live' g a.transcript key) : AtLevel C key τ l 2 := by
  have a4 : C.at (a.transcript.upto (C.len + 4)) = 4 := Crowd.at_upto (by omega)
  exact ((A.noted' Y _ (A.under.upto 4)).done (A.done mk dn (by decide) (by omega))).2.2.1 a4 τ (by rwa [live'_pre (a.transcript.pre_upto _) a4.ge])
include A Y in
theorem _root_.MoulinHelped.UpBrief.At.fine (h6 : C.at a.transcript = 6) (lv : τ ∈ C.live' g a.transcript key) : Fine g C key (s₂.less γ l) a.transcript τ ↔
    Clear s₂ a.transcript (gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum) ((C.live' g a.transcript key).idxOf τ) :=
  (fine_iff A.under h6 lv).trans (clear_congr fun k hk => A.notes' Y (k := k) (by simp at hk; omega) (by simp at hk; omega) h6.le)
include hG A J Y mk up tags eγ H in
theorem _root_.MoulinHelped.UpBrief.At.calls' (h3 : 3 ≤ C.at a.transcript) (h6 : C.at a.transcript ≤ 6) (last : s₂.Last a) : ∃ V l', onBox G g (Sim.calls a.transcript.task.row key C.no (a.transcript.past.headD {}).request.1
    (a.transcript.past.headD {}).request.2 ((s₂.less γ l).secrets (a.less γ)) (putOff (s₂.less γ l) a.transcript (C.briefSent g a.party a.transcript key).step)) l = PMF.pure (V, l') ∧
    Mid g w s ds p γ l C key σ π V l' ∧ ∀ τ < 32, TryMeets C key (After' (Fine g C key (s₂.less γ l) a.transcript) g C a.transcript key) τ l' := by
  have dn := done_of mk last
  have J' := J.grow up fun _ _ j d hj _ => .inl (State.Tagged.more hj (tags ▸ fun _ m => m))
  have M : Mid g w s ds p γ l C key σ π 0 l := ⟨(more_zero _).symm ▸ J', (add_zero (γ.extra C.no)).symm ▸ H, .refl⟩
  obtain ⟨e1, e2, -⟩ := A.same
  rw [calls_eq, A.t]
  refine loop (R₀ := Before' g C a.transcript key) M _ (fun τ _ k hk T hT => ⟨A.before' J Y mk up dn τ k hk T hT, fun h6 lv => ?_⟩) fun τ h32 V l₁ M z pre' => ?_
  · obtain ⟨k', hk', T', hT', h⟩ := A.tested Y mk dn h6 lv
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hk) hk'); obtain rfl := Option.some.inj (Eq.trans (Eq.symm hT) hT'); exact h
  have pre : TryMeets C key (Before g C a.transcript key) τ l₁ := fun k hk T hT => (pre' k hk T hT).1
  have fine (h6 : C.at a.transcript = 6) (lv) (h : Fine g C key (s₂.less γ l) a.transcript τ) := (A.clear' Y h6 (A.done mk dn (by decide) (by omega))
    (A.done mk dn (by decide) (by omega)) (idxOf?_get lv).2 ((A.fine Y h6 lv).1 h)).1
  rw [e2] at dn pre pre' fine h6 ⊢
  unfold Crowd.briefSent
  rcases hn : C.at b.transcript with _ | _ | _ | _ | _ | _ | _ | n
  iterate 3 rw [e2] at h3; omega
  · have o : b.transcript.past.headD {} = C.rep b.transcript 3 := by
      have := past_rep (e2 ▸ A.under) (show 0 < C.at b.transcript by omega)
      rw [hn] at this; rw [← this]; cases b.transcript.past <;> rfl
    rw [o]
    refine turns_mono (turns_w hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre hn h32 z ?_) fun _ h => ⟨h.1, h.2.1, by omega⟩
    rw [A.totals' (y := .nonce τ) hG eγ rfl nofun, A.totals (y := .nonce τ) nofun nofun]
  · exact turns_mono (turns_gv hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre hn ..) fun _ h => ⟨h.1, h.2.1, by omega⟩
  · exact turns_none M rfl fun _ _ _ _ => ⟨by omega, by omega, by omega⟩
  · exact turns_late hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre' hn _ (fine hn) ..
  · omega
include hG A Y mk eγ in
theorem _root_.MoulinHelped.UpBrief.At.shift' (hn : C.at a.transcript = 6) (last : s₂.Last a) (M : Mid g w s ds p γ l C key σ π V l')
    (m : ∀ τ < 32, TryMeets C key (After' (Fine g C key (s₂.less γ l) a.transcript) g C a.transcript key) τ l')
    (bare : (σ - (γ.extra C.no + V)) .macKeys = 0 ∧ (σ - (γ.extra C.no + V)) .part = 0) :
    let gv := gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum
    let f := sentShut C.t a.party (C.c' g a.transcript key) (C.live' g a.transcript key) (C.rep a.transcript 5).sum (C.rep a.transcript 6).sum
    let s₃ := s₂.less (more γ C.no V) l'; let a' := a.less (more γ C.no V)
    ∃ δ : Flat, ∀ u : Flat, UpBrief.all s₃ a' f + s₃.macMask a' (nth (u + δ)) (.release gv) = UpBrief.all s₂ a f + s₂.macMask a (nth u) (.release gv) := by
  intro gv f s₃ a'
  have dn := done_of mk last
  have ex : (more γ C.no V).extra C.no = γ.extra C.no + V := update_self ..
  have eγ' : more γ C.no V C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j) := eγ
  obtain ⟨fits, zero⟩ := A.shut (l := l') (c := C.c' g a.transcript key) (live := C.live' g a.transcript key) (y := (C.rep a.transcript 5).sum)
    (z := (C.rep a.transcript 6).sum) eγ' ex bare
  have se : shutting a.transcript gv = C.live' g a.transcript key := shutting_eq A.under hn _
  have facts {n τ} (h : (C.live' g a.transcript key)[n]? = some τ) (cl : Clear s₂ a.transcript gv n) : accOn C.t.row gv τ (σ - (γ.extra C.no + V)) = 0 ∧
      (accOn C.t.row gv τ C.tot = 1 → signZ (fun _ => some ((C.c' g a.transcript key τ).getD 0)) (σ - (γ.extra C.no + V)) τ = 0) := by
    have lv := List.mem_of_getElem? h
    have c := A.clear' Y hn (A.done mk dn (by decide) (by omega)) (A.done mk dn (by decide) (by omega)) h cl
    obtain ⟨hτ, k, T, hk, -, -, hT, X⟩ := M.try hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 (τ := τ)
      (by rw [← A.same.2.1]; exact (live'_ts lv).1)
    have ix : (C.live' g a.transcript key).idxOf τ = n := by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact A.live_len.1.idxOf_getElem _ lt
    exact A.opened hn lv X ((m τ (told_lt A.well.tidy A.crowd hτ) k hk T hT).2.2 hn lv ((A.fine Y hn lv).2 (ix ▸ cl))).ge c.2
  have acc (τ) : accOn C.t.row gv τ (s₂.secrets a) = accOn C.t.row gv τ C.tot ∧
      accOn C.t.row gv τ (s₃.secrets a') = accOn C.t.row gv τ C.tot - accOn C.t.row gv τ (σ - (γ.extra C.no + V)) := by
    have e1 := A.totals (y := .noise τ) nofun nofun
    have e2 : s₃.secrets a' (.noise τ) = _ := A.totals' (y := .noise τ) (l := l') hG eγ' ex nofun
    rw [accOn, accOn, accOn, accOn, e2, e1, ← sum_sub_distrib]
    exact ⟨rfl, rfl⟩
  have get {n} (h : n < (C.live' g a.transcript key).length) : (C.live' g a.transcript key)[n]? = some ((C.live' g a.transcript key).getD n 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  refine ⟨_, shut_shift (s := s₂) (s' := s₃) (a := a) (a' := a') rfl (by rw [se]; exact A.live_len.2) (fun n h => ?_)
    (by rw [se]; exact fits) fun k h o => ?_⟩
  · rw [se] at h
    have cc : Clear s₃ a.transcript gv n ↔ Clear s₂ a.transcript gv n := clear_congr fun k hk =>
      A.notes' Y (k := k) (by simp at hk; omega) (by simp at hk; omega) hn.le
    refine (and_congr cc Iff.rfl).trans (and_congr_right fun cl => ?_)
    rw [show a'.transcript = a.transcript from rfl, se, A.t, (acc _).1, (acc _).2, (facts (get h) cl).1, sub_zero]
  · rw [se] at h
    have lt : k / 1280 < (C.live' g a.transcript key).length := by omega
    have o2 := o.2
    rw [se, A.t, (acc _).1] at o2
    have := zero _ _ (get lt) ((facts (get lt) o.1).2 o2) (k % 1280) (Nat.mod_lt _ (by decide))
    rwa [Nat.div_add_mod] at this
include hG A Y mk eγ in
theorem _root_.MoulinHelped.UpBrief.At.agree' (h3 : 3 ≤ C.at a.transcript) (h6 : C.at a.transcript ≤ 6) (last : s₂.Last a) (M : Mid g w s ds p γ l C key σ π V l')
    (m : ∀ τ < 32, TryMeets C key (After' (Fine g C key (s₂.less γ l) a.transcript) g C a.transcript key) τ l') : let f := C.briefSent g a.party a.transcript key
    let s₃ := s₂.less (more γ C.no V) l'; let a' := a.less (more γ C.no V)
    ∃ δ : Flat, ∀ u : Flat, let v := s₂.macMask a (nth u) f.step; let v' := s₃.macMask a' (nth (u + δ)) f.step
      UpBrief.all s₃ a' f + v' = UpBrief.all s₂ a f + v ∧ (C.at a.transcript < 6 → plainNote s₃ a' f + v' = plainNote s₂ a f + v) ∧
      (C.at a.transcript = 3 → plainNote s₂ a f + v = C.w g a.transcript key) ∧ (C.at a.transcript = 4 → ∀ τ ∈ C.live' g a.transcript key,
        gvOf (C.live' g a.transcript key) (plainNote s₂ a f + v) τ = some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot)) := by
  intro f s₃ a'
  have dn := done_of mk last
  set x := γ.extra C.no + V with hx
  have ex : (more γ C.no V).extra C.no = x := update_self ..
  have eγ' : more γ C.no V C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j) := eγ
  have off {y : Output} (h : ∀ τ, y ≠ .nonce τ ∧ y ≠ .noise τ) : x y = 0 := by_contra fun n => by
    obtain ⟨τ, e | e, -⟩ := M.2.1.calm _ n
    exacts [(h τ).1 e, (h τ).2 e]
  have bare : (σ - x) .macKeys = 0 ∧ (σ - x) .part = 0 := by
    simp only [Pi.sub_apply, M.2.1.bare.1, M.2.1.bare.2, off (y := .macKeys) fun _ => ⟨nofun, nofun⟩,
      off (y := .part) fun _ => ⟨nofun, nofun⟩, sub_zero, and_self]
  have got {τ} (h : τ ∈ C.ts a.transcript) : ∃ k T, HidesTry g s C key (σ - x) τ k T ∧ After' (Fine g C key (s₂.less γ l) a.transcript) g C a.transcript key τ (level T.stage) := by
    obtain ⟨hτ, k, T, hk, -, -, hT, X⟩ := M.try hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 (A.same.2.1 ▸ h)
    exact ⟨_, T, X, m τ (told_lt A.well.tidy A.crowd hτ) k hk T hT⟩
  have tot : Alike (update (s₂.secrets a) .part 0) (update C.tot .part 0) := fun y _ h => by
    by_cases e : y = .part
    · rw [e, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, A.totals e h]
  have lin {f : Outgoing G OutputShares} (lin al z) := A.linear (f := f) (l := l') hG eγ' ex lin al bare.2 z
  have notes {k} (h1 hk) : s₃.fast.notes.lookup (back a.transcript k) = _ := A.notes' Y (k := k) h1 hk h6
  rcases hn : C.at a.transcript with _ | _ | _ | _ | _ | _ | _ | n <;> simp only [f, Crowd.briefSent, hn]
  iterate 3 omega
  · obtain ⟨e1, e2⟩ := lin (lin_sentW (g (.a key.rho)) (C.ts a.transcript) ((C.pool g key).on (C.ts a.transcript))) (fun _ _ h => sentW_alike h _ _ _) (sentW_zero _ fun τ h => by
      obtain ⟨k, T, X, lv⟩ := got h
      have := lv.1 hn h
      exact (X.image (by omega)).trans (if_neg (by omega)))
    refine ⟨0, fun u => ⟨congrArg (· + _) e1, fun _ => congrArg (· + _) e2, fun _ => (add_zero _).trans ?_, nofun⟩⟩
    rw [plainNote, sentW_alike tot]
    funext k; simp [sentW, briefSent, Crowd.w, signW, cut, fieldW, imaged, ofQ]
  · obtain ⟨e1, e2⟩ := lin (lin_sentGv C.t (C.pool g key).maskedKey (C.c' g a.transcript key) (C.ts a.transcript) (C.live' g a.transcript key) (C.rep a.transcript 4).sum) (fun _ _ h => sentGv_alike h _ _ _ _ _) (sentGv_zero bare fun τ h => by
      obtain ⟨k, T, X, lv⟩ := got (live'_ts h).1
      have := lv.2.1 hn h
      rcases e : T.stage with _ | _ | ⟨mu, v, q, c, y⟩ | _ <;> rw [e] at this <;> try cases this
      obtain ⟨-, z, cm⟩ := X.gated _ _ _ _ _ e
      have hb : τ ∈ C.ts b.transcript := A.same.2.1 ▸ (live'_ts h).1
      have hc := (shut_pre A.well A.crowd A.run.1 A.run.2.1 A.run.2.2
        (cm.resolve_left (not_came A.well A.crowd A.run.1 A.run.2.1 A.run.2.2 (by decide) hb)) hb).2.2
      rw [← A.same.2.1, show a.transcript.upto (C.len + 4) = a.transcript from (show C.at a.transcript = 4 from hn) ▸ Crowd.upto_at A.under] at hc
      rw [hc]; exact z)
    refine ⟨0, fun u => ⟨by rw [e1, add_zero u]; rfl, fun _ => by rw [e2, add_zero u]; rfl, nofun, fun _ τ h => ?_⟩⟩
    have := rows_one (1, 8) (fieldGv C.t (C.pool g key).maskedKey (C.c' g a.transcript key) (C.ts a.transcript) (C.rep a.transcript 4).sum (update C.tot .part 0))
      (idxOf?_get h).2 one_pos
    rw [one_mul, add_zero] at this
    rw [gvOf_mem _ h, plainNote, sentGv_alike tot, Pi.add_apply, Prod.fst_add, show (sentGv _ _ _ _ _ _).step = .testValue _ from rfl,
      veil_gv_fst, add_zero, sentGv, briefSent_sum, this]
    exact congrArg some ((add_zero _).trans (gvPoint_same (by simp) (by simp) (by simp) (by simp)))
  · obtain ⟨e1, e2⟩ := lin (lin_sentAcc C.t a.party (C.c' g a.transcript key) (C.live' g a.transcript key) (C.rep a.transcript 5).sum) (fun _ _ h => sentAcc_alike h _ _ _) (sentAcc_zero bare)
    have v (u) := veil_acc (s := s₂) (s' := s₃) (a := a) (a' := a') (u := u) rfl (gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum)
      (notes le_rfl (by omega)) (notes (by decide) (by omega))
    exact ⟨0, fun u => ⟨by rw [e1, add_zero u]; exact congrArg _ (v _), fun _ => by rw [e2, add_zero u]; exact congrArg _ (v _), nofun, nofun⟩⟩
  · obtain ⟨δ, h⟩ := A.shift' hG Y mk eγ hn last M m bare
    exact ⟨δ, fun u => ⟨h u, by omega, nofun, nofun⟩⟩
  · omega
omit hG A J Y mk up tags eγ H
theorem sided_waits {cs} (Y : Sided g s cs γ l) {s' : State G} (e : s'.fast = { s.fast with waits := s'.fast.waits }) : Sided g s' cs γ l := by
  have Y' : Sided g { s with fast.waits := s'.fast.waits } cs γ l :=
    ⟨Y.extra, fun C hC S key K ht d u => let N := Y.noted C hC S key K ht d u; ⟨N.same, N.true, N.done⟩, Y.known, Y.drawn, Y.base⟩
  exact Y'.rise e .refl ⟨rfl, rfl, rfl⟩
theorem onBox_brief (g : Oracles) (l : List KeyState) (x : Vals) (p : PostCommit G Unit) : ∀ s : State G, s.runs[c]? = some a →
    onBox G g (State.fastSettle hooks c x p s) l = match p.head g with
      | .send f k => (onBox G g (pad a f x (s.called g a p)) l).map fun r => (r.1.2.flew c a f k r.1.1, r.2)
      | _ => PMF.pure ((.quiet, s.called g a p), l) := by
  induction p with
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k _ => intro s h; simp only [State.fastSettle, h, Option.elim, onBox_map]; rfl
  | ask z k ih =>
    intro s h
    simp only [State.fastSettle, h, Option.elim]
    show onBox G g (viaIdeal (s.serve a z) >>= _) l = _
    rw [onBox_bind, onBox_boxed, fixed_serve, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
theorem pad_link (hG : G.Ok) (J : Joined g w s₂ ds p γ l) (Y : Sided g s₂ (w.crowds ds) γ l) (hC : (w.crowds ds)[C.no]? = some C)
    (ht : C.t = .batch S key K) (ha : s₂.runs[c]? = some a) (na : a.own.1 = C.no) (u : C.Under a.transcript) (sh : C.Short a.transcript)
    (h6 : C.at a.transcript ≤ 6) (x : Vals) (k) : let f := C.briefSent g a.party a.transcript key
    (∀ r ∈ (fixed g (State.ideal a f x s₂)).support, Well w g (r.2.flew c a f k r.1).2 ds) →
    Covers g w ds p ((fixed g (State.ideal a f x s₂)).map fun r => r.2.flew c a f k r.1)
      ((onBox G g (pad (a.less γ) f x (s₂.less γ l)) l).map fun r => (r.1.2.flew c (a.less γ) f k r.1.1, r.2)) := by
  intro f W
  rw [onBox_pad (a := a.less γ) (u.t.trans ht), fixed_ideal]
  rw [fixed_ideal] at W
  by_cases hf : f.holds (s₂.last a)
  swap
  · have later := flew_later ha (s' := s₂) ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => id) f k 0
    rw [if_neg hf, if_neg fun h => hf h.1, onBox_pure, PMF.pure_bind, fixed_ideal, if_neg (by exact hf), PMF.pure_map, PMF.pure_map, PMF.pure_map]
    simp only [add_zero, update_eq_self]
    show Covers g w ds p _ (PMF.pure ((s₂.less γ l).flew c (a.less γ) f k 0, l))
    rw [flew_less rfl]
    exact covers_pure (joined_same J later rfl) (sided_waits Y rfl)
  rw [if_pos hf] at W ⊢
  let post (u : Flat) := told s₂ a f x (message s₂ a f (nth u)) (noted s₂ a f (nth u))
  let fin (u : Flat) := ((post u).2.flew c a f k (post u).1).2
  have well (u) : Well w g (fin u) ds := W _ ((PMF.mem_support_map_iff ..).2 ⟨u, PMF.mem_support_uniformOfFintype u, rfl⟩)
  have mk (u) : (fin u).fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1) := rfl
  have later (u) : s₂.Later (fin u) := flew_later ha (s' := (post u).2) ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ m => List.mem_cons_of_mem _ m) ..
  have A (u) : At g w (fin u) s₂ ds C key a { a with log := (f, { sum := (post u).1 }) :: a.log } S K :=
    ⟨well u, hC, ht, ⟨List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1), na, sh⟩, ⟨rfl, rfl, rfl⟩,
      (map_set_same (a' := { a with log := (f, { sum := (post u).1 }) :: a.log }) _ ha rfl).symm, Y.extra.1⟩
  obtain ⟨σ, π, eγ, H⟩ := (joined_same J (later 0) rfl).batch hC ht
  obtain ⟨V, l', e, M, m, z⟩ : ∃ V l', onBox G g (if f.holds (s₂.last a) ∧ s₂.Last a then Sim.calls a.transcript.task.row key a.own.1
      (a.transcript.past.headD {}).request.1 (a.transcript.past.headD {}).request.2 ((s₂.less γ l).secrets (a.less γ)) (putOff (s₂.less γ l) a.transcript f.step) else pure 0) l = PMF.pure (V, l') ∧
      Mid g w (fin 0) ds p γ l C key σ π V l' ∧ (s₂.Last a → ∀ τ < 32, TryMeets C key (After' (Fine g C key (s₂.less γ l) a.transcript) g C a.transcript key) τ l') ∧ True := by
    by_cases last : s₂.Last a
    · obtain ⟨V, l', e, M, m⟩ := (A 0).calls' hG J Y (mk 0) (later 0) rfl eγ H sh.1.2 h6 last
      exact ⟨V, l', by rw [if_pos ⟨hf, last⟩, na]; exact e, M, fun _ => m, trivial⟩
    · exact ⟨0, l, by rw [if_neg fun h => last h.2]; rfl, ⟨(more_zero _).symm ▸ joined_same J (later 0) rfl, (add_zero (γ.extra C.no)).symm ▸ H, .refl⟩,
        fun h => absurd h last, trivial⟩
  set γ₁ := more γ C.no V
  have e3 : ({ s₂.less γ l with fast.extra := update (s₂.less γ l).fast.extra a.own.1 ((s₂.less γ l).fast.extra a.own.1 + V) } : State G) =
      s₂.less γ₁ l' := by rw [na, less_rise M.2.2]; rfl
  erw [e]
  rw [PMF.pure_bind]
  dsimp only
  rw [show (a.less γ).own.1 = a.own.1 from rfl, e3, fixed_ideal, if_pos (by exact hf)]
  obtain ⟨δ, hδ⟩ : ∃ δ : Flat, ∀ u : Flat, let v := s₂.macMask a (nth u) f.step
      let v' := (s₂.less γ₁ l').macMask (a.less γ₁) (nth (u + δ)) f.step
      message (s₂.less γ₁ l') (a.less γ) f (nth (u + δ)) = message s₂ a f (nth u) ∧ (s₂.Last a →
      (C.at a.transcript < 6 → plainNote (s₂.less γ₁ l') (a.less γ₁) f + v' = plainNote s₂ a f + v) ∧
      (C.at a.transcript = 3 → plainNote s₂ a f + v = C.w g a.transcript key) ∧ (C.at a.transcript = 4 → ∀ τ ∈ C.live' g a.transcript key,
        gvOf (C.live' g a.transcript key) (plainNote s₂ a f + v) τ = some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot))) := by
    by_cases last : s₂.Last a
    · obtain ⟨δ, h⟩ := (A 0).agree' hG Y (mk 0) eγ sh.1.2 h6 last M (m last)
      refine ⟨δ, fun u => ⟨?_, fun _ => (h u).2⟩⟩
      rw [message, message, if_pos last, if_pos (by exact last)]
      exact congrArg (· - _) (h u).1
    · exact ⟨0, fun u => ⟨by rw [message, message, if_neg last, if_neg (by exact last), add_zero], fun h => absurd h last⟩⟩
  intro F F' h
  simp only [Up.mean_map]
  refine mean_shift δ fun u => ?_
  let γ₂ : Gap G := { γ₁ with notes := noted (s₂.less γ₁ l') (a.less γ) f (nth (u + δ)) }
  have J₂ : Joined g w (fin u) ds p γ₂ l' :=
    let J := joined_same M.1 (s' := fin u) ⟨fun b hb => by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
      exact keeps_set (s := fin 0) (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (a' := { a with log := (f, { sum := (post u).1 }) :: a.log })
        rfl rfl id b hb |>.imp fun b' h => ⟨by have := h.1; rwa [show (fin 0).runs = s₂.runs.set c _ from rfl, List.set_set] at this, h.2⟩,
      fun _ => id, fun _ => id, fun _ _ => id, rfl⟩ rfl
    ⟨J.rids, J.due, J.hides, J.keys, J.counted⟩
  have Y₂ : Sided g (fin u) (w.crowds ds) γ₂ l' := sided_step Y (well u).tidy hC ht (A 0).under M.2.2 ⟨rfl, rfl⟩ (mk u) rfl rfl ⟨rfl, rfl⟩ fun last => by
    obtain ⟨h1, h2, h3⟩ := (hδ u).2 last
    have lv {τ n} (hτ : τ ∈ C.ts a.transcript) (h : ∀ y, After' (Fine g C key (s₂.less γ l) a.transcript) g C a.transcript key τ y → y = n) : AtLevel C key τ l' n := by
      obtain ⟨hτ, k, T, hk, -, -, hT, -⟩ := M.try hG (well 0) hC ht (A 0).run.1 na sh hτ
      exact ⟨k, hk, T, hT, (h _ (m last τ (told_lt (well 0).tidy hC hτ) k hk T hT)).ge⟩
    exact ⟨h1, h2, h3, fun e τ hτ => lv hτ fun _ y => y.1 e hτ, fun e τ hτ => lv (live'_ts hτ).1 fun _ y => y.2.1 e hτ,
      trivial⟩
  refine (h _ _ γ₂ l' ((PMF.mem_support_map_iff ..).2 ⟨post u, (PMF.mem_support_map_iff ..).2
    ⟨u, PMF.mem_support_uniformOfFintype u, rfl⟩, rfl⟩) J₂ Y₂).trans_eq (congrArg F' (Prod.ext ?_ rfl))
  rw [(hδ u).1]
  exact (flew_less (s := (post u).2) (γ' := γ₂) rfl).symm
theorem brief_link (hG : G.Ok) {s₁ : State G} (J : Joined g w s₁ ds p γ l) (Y : Sided g s₁ (w.crowds ds) γ l)
    (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (ha : s₁.runs[c]? = some a) (na : a.own.1 = C.no)
    (u : C.Under a.transcript) (sh : C.Short a.transcript) (x : Vals)
    (W : ∀ r ∈ (fixed g (State.fastSettle midHooks c x (C.brief g a.party a.transcript key) s₁)).support, Well w g r.2 ds) :
    Covers g w ds p (fixed g (State.fastSettle midHooks c x (C.brief g a.party a.transcript key) s₁))
      (onBox G g (State.fastSettle hooks c x (C.brief g a.party a.transcript key) (s₁.less γ l)) l) := by
  obtain ⟨st, hd⟩ := brief_cases (g := g) (C := C) (i := a.party) (d := a.transcript) (key := key)
  set P := C.brief g a.party a.transcript key
  have called : (s₁.less γ l).called g (a.less γ) P = (s₁.called g a P).less γ l := less_foldl _ _ fun k share m => absurd m (st k share)
  have J' : Joined g w (s₁.called g a P) ds p γ l := joined_same J (grows_called P) (foldl_did_tags _ _).1
  have Y' : Sided g (s₁.called g a P) (w.crowds ds) γ l := Y.rise (foldl_did_side _ _) .refl ⟨rfl, rfl, rfl⟩
  rw [fixed_brief g (fun _ => rfl) x P s₁ ha] at W ⊢
  rw [onBox_brief g l x P _ (less_get ha), called]
  rcases hd with hd | ⟨-, h6, k, hd⟩ <;> rw [hd] at W ⊢
  · exact covers_pure J' Y'
  · exact pad_link hG J' Y' hC ht ((called_runs ..).symm ▸ ha) na u sh h6 x k fun r hr => W _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
theorem short_link (kept : Kept') (hG : G.Ok) (P : Paired g w s ds q p γ l) (x : OnlineMove G) (hx : x matches .fastSign .. ∨ x matches .fastNext ..) :
    Covers g w ds p (fixed g (State.answer midHooks x s)) (onBox G g (State.answer hooks x (s.less γ l)) l) := by
  obtain ⟨W, J, Y, _⟩ := P
  have keep := ((kept G g hG).2 w s ds W).2.2.2 x midWide State.ideal (fits_ideal g)
  cases x with
  | fastSign c ts msg x =>
    rw [answer_brief] at keep
    rw [answer_brief, answer_brief]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J Y
    | some a =>
      rw [less_get ha]
      rw [ha] at keep
      show Covers _ _ _ _ (fixed g (match a.result with | some (some pool) => _ | _ => _))
        (onBox G g (match a.result with | some (some pool) => _ | _ => _) l)
      dsimp only at keep
      rcases hk : a.result with _ | _ | pool
      · exact covers_pure J Y
      · exact covers_pure J Y
      rw [hk] at keep
      show Covers _ _ _ _ (fixed g (if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then _ else _))
        (onBox G g (if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then _ else _) l)
      dsimp only at keep
      split_ifs at keep ⊢ with ho
      swap
      · exact covers_pure J Y
      have hm := List.mem_of_getElem? ha
      obtain ⟨C, hC, F⟩ := W.tidy.runs a hm
      obtain ⟨-, h2, -, S, key, K, ht, k1, k2, k3, k4, -⟩ := F.kept pool hk
      obtain ⟨e, a3, sh⟩ := brief_open (i := a.party) (msg := msg) F.under.1 h2 k1 k2 k3 k4 ho.1.2.2.1
      have wv : (s.less γ l).briefed c (a.less γ) pool ts msg = (s.briefed c a pool ts msg).less γ l := by
        simp only [State.briefed, State.less, List.map_append, List.map_set]; rfl
      show Covers _ _ _ _ (fixed g (State.fastSettle _ _ _ (fastSigning a.transcript.task a.party pool ts msg) _))
        (onBox G g (State.fastSettle _ _ _ (fastSigning a.transcript.task a.party pool ts msg) _) l)
      rw [← brief_hooks, e] at keep
      rw [e, wv, less_runs, List.length_map]
      exact brief_link (a := a.short ts msg) (s₁ := s.briefed c a pool ts msg) (c := s.runs.length) hG (joined_same J ⟨fun b hb => let ⟨b', h1, h2⟩ := keeps_set ha (a' := a.left pool ts) rfl rfl (fun _ => ⟨_, rfl⟩) b hb
        ⟨b', List.mem_append_left _ h1, h2⟩, fun _ => id, fun _ => id, fun _ _ => id, rfl⟩ rfl) (Y.rise rfl .refl ⟨rfl, rfl, rfl⟩)
        (W.tidy.at_no hC) ht (briefed_get ..) (W.tidy.no_eq hC).symm (F.under.1.cons _) ⟨⟨by rw [ht], a3.ge⟩, sh⟩ x keep
  | fastNext c r x =>
    rw [answer_onward] at keep
    rw [answer_onward, answer_onward, show (s.less γ l).fast.waits = s.fast.waits from rfl]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J Y
    | some a =>
      rw [less_get ha]
      cases hw : s.fast.waits.lookup c with
      | none => exact covers_pure J Y
      | some k =>
        rw [ha, hw] at keep
        obtain ⟨a', ha', C, hC, ⟨sh, S, key, K, ht, hd⟩, -⟩ := W.shorts.waits c k (by
          obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hw; simp [e])
        obtain rfl := Option.some.inj (ha.symm.trans ha')
        have u := (W.tidy.fine (W.tidy.at_no hC) (List.mem_of_getElem? ha) (W.tidy.no_eq hC).symm).under.1
        have hon : (s.less γ l).onward c (a.less γ) r = (s.onward c a r).less γ l := by
          simp only [State.onward, State.less, List.map_set]; rfl
        dsimp only at keep ⊢
        rw [← brief_hooks, brief_next u hd] at keep
        rw [brief_next u hd, hon]
        exact brief_link (a := a.on r) (s₁ := s.onward c a r) (c := c) hG (joined_same J ⟨keeps_set ha rfl rfl id, fun _ => id, fun _ => id, fun _ _ => id, rfl⟩ rfl) (sided_waits Y rfl)
          (W.tidy.at_no hC) ht (onward_get ha r) (W.tidy.no_eq hC).symm (u.cons r)
          ⟨sh.1.of_pre (a.transcript.pre_cons r), (congrArg (·.fast) (Crowd.rep_pre (a.transcript.pre_cons r) sh.1.2 (by decide))).symm.trans sh.2⟩ x keep
  | _ => exact hx.elim nofun nofun
theorem late (hG : G.Ok) (P : Paired g w s ds q p γ l) (y : OnlineMove G) (F F')
    (h : ∀ r s' γ l p₀, Paired g { w with committed := p₀ } s' ds q p γ l → F (r, s') ≤ F' ((r, s'.less γ l), l)) :
    avg (fixed g (State.answer midHooks y s)) F ≤ avg (onBox G g (State.answer hooks y (s.less γ l)) l) F' := by
  by_cases c : Brief' y
  · have e := mid_still (g := g) (s := s) y fun _ _ _ _ _ e => by subst e; simp [Brief'] at c
    exact short_link kept_holds hG P y c F F' fun r s' γ l m J Y => h r s' γ l w.committed
      ⟨((kept_holds G g hG).2 w s ds P.well).2.2.2 y _ _ (fits_ideal g) _ (e ▸ m), J, Y, P.mirrors.later fun b hb =>
        let ⟨b', h1, h2, h3, _⟩ := (holds_answer m).2 b hb; ⟨b', h1, h2, h3⟩⟩
  · exact (answer_hooks y _ c).symm ▸ late_link truth kept_holds (says_of saysTags_holds) stores_holds befores
      (bumps enters_holds UpTag.wellBump) hG P y c F F' h
end MoulinHelped.Strong.Tight
