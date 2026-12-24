import Moulin.Proof.Majority.Link.FirmScribeIdeal
import Moulin.Proof.Majority.Link.FirmScribeSideJudge
import Moulin.Proof.Majority.Sure.Lone
import MoulinUnaided.Proof.Join.Boxed
open Moulin.Engine Moulin.Proof MoulinUnaided.Box MoulinUnaided.Join
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry pointsAt fixed_given)
open Moulin.Proof.Real.Firm.Scribe (Sure Shown shown_step shown_init pure_mono only_true)
open MoulinUnaided.Box.KeepWave (led_iff)
variable {G : Box.Setup} {s s' : State G} {x : Call G} {a b : Request G} {c r : ℕ} {j : Box.Party G} {D : Owed} {κ K : Tally G} {l : Book}
  {e : Entry} {u : Box.Run G}

structure Stays (H : ℕ → Prop) (s s' : State G) : Prop where
  runs : ∀ (r : ℕ) u, s.runs[r]? = some u → s'.runs[r]? = some u
  tags : s.tags ⊆ s'.tags
  old : ∀ (c : ℕ) a, s.requests[c]? = some a → H c ∨ Four a.seen → ∃ b, s'.requests[c]? = some b ∧ core b = core a
theorem core_eq (h : core b = core a) : b.party = a.party ∧ b.run = a.run ∧ b.start = a.start ∧ b.seen = a.seen ∧
    b.attempts = a.attempts ∧ b.picks = a.picks ∧ b.ks = a.ks :=
  ⟨congrArg (·.party) h, congrArg (·.run) h, congrArg (·.start) h, congrArg (·.seen) h, congrArg (·.attempts) h, congrArg (·.picks) h,
    congrArg (·.ks) h⟩
theorem Stays.led {H} (k : Stays H s s') (h : s.led c = some (u, a)) (hc : H c ∨ Four a.seen) :
    ∃ b, s'.led c = some (u, b) ∧ core b = core a := by
  obtain ⟨h1, h2, h3⟩ := led_iff.1 h
  obtain ⟨b, hb, e⟩ := k.old c a h1 hc
  exact ⟨b, led_iff.2 ⟨hb, (core_eq e).2.1 ▸ k.runs _ _ h2, (core_eq e).1 ▸ h3⟩, e⟩
theorem Stays.complete {H} (k : Stays H s s') (h : Complete s e) : Complete s' e := by
  obtain ⟨u, a, y, L, h1, h2, h3, t1, t2, t3, h4⟩ := h
  obtain ⟨b, hb, eb⟩ := k.led h1 (.inr (by rw [h3]; trivial))
  obtain ⟨-, e2, e3, e4, -, e6, -⟩ := core_eq eb
  exact ⟨u, b, y, L, hb, e6 ▸ h2, e4 ▸ h3, e2 ▸ e3 ▸ fun i hi => k.tags (t1 i hi), e2 ▸ fun i hi => k.tags (t2 i hi),
    e2 ▸ fun i hi => k.tags (t3 i hi), fun j hj => by
    obtain ⟨w, hw, rfl, e, y', e'⟩ := h4 j hj
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hw
    obtain ⟨w', hw', ew⟩ := k.old n w hn (.inr (by rw [e']; trivial))
    exact ⟨w', List.mem_of_getElem? hw', (core_eq ew).1, (core_eq ew).2.1.trans (e.trans e2.symm), y', (core_eq ew).2.2.2.1.trans e'⟩⟩
theorem Went.keeps (h : Went x s s') (I : Lone s) : Stays (fun c => ∀ y, x ≠ .turn c y) s s' :=
  ⟨fun _ _ e => h.1 ▸ e, h.2.1, fun _ _ ha hc => h.old ha (hc.imp_right (I.done ha))⟩
theorem Stays.mono {H H' : ℕ → Prop} (k : Stays H s s') (h : ∀ c, H' c → H c) : Stays H' s s' :=
  ⟨k.runs, k.tags, fun c a ha hc => k.old c a ha (hc.imp_left (h c))⟩
theorem Books.move (B : Books D κ K s l) (k : Stays (D · ≠ none) s s') (I : Lone s') (sh : Shown s')
    (hs : ∀ d, Four d.2.2 → senders s' d = senders s d) {l'} (hl : ∀ e ∈ l', e.counted → e ∈ l) : Books D κ K s' l' := by
  refine ⟨I, sh, fun d f => (B.sent d f).trans (hs d f).symm, fun c y p h => ?_, fun d f h => B.free d f fun c y p u a hc hl => ?_,
    fun e he n => k.complete (B.counted e (hl e he n) n)⟩
  · obtain ⟨u, a, ts, h1, h2, h3⟩ := B.owed c y p h
    obtain ⟨b, hb, e⟩ := k.led h1 (.inl (by rw [h]; nofun))
    obtain ⟨e1, e2, -, e4, e5, e6, e7⟩ := core_eq e
    exact ⟨u, b, ts, hb, e5.trans h2, by simpa only [fifth, e1, e2, e4, e6, e7] using h3⟩
  · obtain ⟨b, hb, e⟩ := k.led hl (.inl (by rw [hc]; nofun))
    obtain ⟨-, e2, -, e4, -⟩ := core_eq e
    exact e2 ▸ e4 ▸ h c y p u b hc hb
theorem Went.senders (h : Went x s s') (I : Lone s) (hx : ∀ c y, x ≠ .turn c (.four y)) (d : PadLayer.Key G) (f : Four d.2.2) :
    StrongWin.senders s' d = StrongWin.senders s d := by
  refine filter_congr fun j _ => ?_
  rw [h.1]
  refine and_congr_right fun _ => ⟨fun ⟨b, hb, e1, e2, e3⟩ => ?_, fun ⟨a, ha, e1, e2, e3⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨a, ha, e⟩ := h.new hn (e3 ▸ f) (hx n)
    exact ⟨a, List.mem_of_getElem? ha, (core_eq e).1 ▸ e1, (core_eq e).2.1 ▸ e2, (core_eq e).2.2.2.1 ▸ e3⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨b, hb, e⟩ := h.old hn (.inr (I.done hn (e3 ▸ f)))
    exact ⟨b, List.mem_of_getElem? hb, (core_eq e).1.trans e1, (core_eq e).2.1.trans e2, (core_eq e).2.2.2.1.trans e3⟩
theorem Easy.still (h : Easy D x) : Still x := by cases x <;> trivial
theorem Easy.four (h : Easy D x) (c y) : x ≠ .turn c (.four y) := fun e => by subst e; exact h
theorem Easy.turn (h : Easy D x) (hc : D c ≠ none) (y) : x ≠ .turn c y := fun e => by
  subst e; cases y <;> first | exact hc h | exact h
theorem adds_easy (h : Easy D x) (v s s') : ∀ e ∈ FirmUp.adds x v s s' l, e.counted → e ∈ l := by
  unfold FirmUp.adds
  split
  · split
    · split
      · intro e he n
        refine (List.mem_append.1 he).elim id fun m => ?_
        obtain ⟨i, -, m⟩ := List.mem_filterMap.1 m
        obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 m
        cases n
      · exact fun _ h _ => h
    · exact fun _ h _ => h
  · exact h.elim
  · exact fun _ h _ => h
theorem Books.step (B : Books D κ K s l) (hx : Easy D x) :
    Sure (fun r => Books D κ K r.2 (FirmUp.adds x r.1 s r.2 l) ∧ Went x s r.2) (Box.answer x s) :=
  ((Sure.of (went hx.still s)).and (.of (shown_step x s B.shown))).mono fun _ h =>
    ⟨B.move ((h.1.keeps B.lone).mono fun _ => hx.turn) (h.1.lone B.lone) h.2 (h.1.senders B.lone hx.four) (adds_easy hx _ _ _), h.1⟩
theorem Books.congr {K'} (B : Books D κ K s l) (h : ∀ d, Four d.2.2 → K' d = K d) : Books D κ K' s l :=
  ⟨B.lone, B.shown, fun d f => h d f ▸ B.sent d f, fun c y p e => by
    obtain ⟨u, a, ts, h1, h2, h3⟩ := B.owed c y p e
    exact ⟨u, a, ts, h1, h2, by rw [h (_, _, .four y :: _) trivial]; exact h3⟩, fun d f n => h d f ▸ B.free d f n, B.counted⟩
theorem books_init : Books (G := G) (fun _ => none) (fun _ => (∅, 0)) (fun _ => (∅, 0)) .init [] :=
  ⟨lone_init, shown_init, fun _ _ => (filter_eq_empty_iff.2 fun _ _ h => nomatch h.2.choose_spec.1).symm, nofun, fun _ _ _ => rfl, nofun⟩

def Gated (P : Finset (Box.Party G)) (s : State G) (r : Firsts G × State G) : Prop := r.1 = none ∧ r.2 = s ∨
  r.1.isSome ∧ ∃ u m, r.2.runs = s.runs ++ [u] ∧ u.parties = P ∧ r.2.requests = s.requests ∧ r.2.tags = s.tags ∧
    r.2.place = update s.place s.runs.length m
theorem gated (rid a u out) (s : State G) : Yields (Gated a.t.old s) ((Join.translate (.gate rid a u out)).serve Box.answer s) := by
  unfold Join.translate
  dsimp only
  split <;> rename_i hk
  · rw [Join.serve_call, Box.answer]
    rcases s.canKeygen _ with _ | ⟨h, o⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact fun _ _ => .inr ⟨rfl, _, _, rfl, by rw [Task.old, hk]; rfl, rfl, rfl, rfl⟩
  · split_ifs
    swap; · exact .inl ⟨rfl, rfl⟩
    rw [Join.serve_call, Box.answer]
    rcases s.canBatch _ _ _ _ with _ | ⟨h, o⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact fun _ _ _ _ => .inr ⟨rfl, _, _, rfl, by rw [Task.old, hk]; rfl, rfl, rfl, rfl⟩
  · split_ifs
    swap; · exact .inl ⟨rfl, rfl⟩
    rw [Join.serve_call, Box.answer]
    rcases s.canReshare _ _ _ with _ | ⟨h, o⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact fun _ _ _ => .inr ⟨rfl, _, _, rfl, by rw [Task.old, hk]; rfl, rfl, rfl, rfl⟩
theorem Books.gate (B : Books D κ K s l) (rid a u out) : Sure (fun r => Books D κ K r.2 l ∧
    r.2.runs.map Run.parties = if r.1.isSome then s.runs.map Run.parties ++ [a.t.old] else s.runs.map Run.parties)
    ((Join.translate (.gate rid a u out)).serve Box.answer s) := by
  have sh := (only_true (Join.translate (.gate rid a u out))).keeps (fun x s _ h => .of (shown_step x s h))
    (.all fun _ => trivial) s B.shown
  refine ((Sure.of (gated rid a u out s)).and sh).mono fun ⟨f, s'⟩ ⟨h, _, sh⟩ => ?_
  rcases h with ⟨rfl, rfl⟩ | ⟨h0, w, m, h1, h2, h3, h4, h5⟩
  · exact ⟨B, rfl⟩
  dsimp only at *
  have I := B.lone
  refine ⟨B.move ⟨fun r v e => ?_, h4 ▸ List.Subset.refl _, fun c a ha _ => ⟨a, h3 ▸ ha, rfl⟩⟩
    ⟨fun a ha => ?_, fun a ha => ?_, h3 ▸ I.form, h3 ▸ I.apart⟩ sh (fun d _ => filter_congr fun j _ => ?_) fun _ h _ => h, ?_⟩
  · rw [h1, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  · rw [h1, List.length_append]; exact Nat.lt_add_right _ (I.run a (h3 ▸ ha))
  · rw [h5, update_of_ne (I.run a (h3 ▸ ha)).ne]; exact I.start a (h3 ▸ ha)
  · rw [h3]
    exact and_congr_left fun ⟨a, ha, _, e, _⟩ => by rw [h1, List.getElem?_append_left (e ▸ I.run a ha)]
  · rw [if_pos h0, h1, List.map_append, List.map_singleton, h2]

theorem patch_at : (patch D s).requests[c]? = s.requests[c]?.map fun a => (D c).elim a fun w => closed w.1 a := List.getElem?_mapIdx
theorem Books.free_of_four (B : Books D κ K s l) (ha : s.requests[c]? = some a) (f : Four a.seen) : D c = none := by
  rcases e : D c with _ | ⟨y, p⟩
  · rfl
  obtain ⟨u, b, ts, h1, h2, -⟩ := B.owed c y p e
  cases ha.symm.trans (led_iff.1 h1).1
  cases h2.symm.trans (B.lone.done ha f)
theorem Books.keeps (B : Books D κ K s l) : Stays (fun _ => False) s (patch D s) :=
  ⟨fun _ _ e => e, List.Subset.refl _, fun c a ha h => ⟨a, by rw [patch_at, ha, B.free_of_four ha (h.resolve_left id)]; rfl, rfl⟩⟩
theorem verdict_le (O : Table) (b o) {s s' : State G} {l l' : Book} (hr : s.stored = s'.stored) (h : ∀ e ∈ l', e.counted → e ∈ l) :
    fixed O (FirmUp.verdict b o s l) true ≤ fixed O (FirmUp.verdict b o s' l') true := by
  cases o with
  | found no k => simp only [FirmUp.verdict, hr]; exact le_rfl
  | pair no f =>
    simp only [FirmUp.verdict, hr]
    cases s'.stored[no]? with
    | none => exact le_rfl
    | some x =>
      simp only [Option.elim, fixed_bind, fixed_call, PMF.pure_bind, fixed_given, fixed_pure,
        Hop.bind_true]
      refine mean_mono _ fun y _ => pure_mono fun ⟨z, hz, w⟩ => ⟨z, hz, w.imp_left fun n m => n ?_⟩
      obtain ⟨e, he, pe⟩ := List.mem_filterMap.1 m
      refine List.mem_filterMap.2 ⟨e, ?_, pe⟩
      rw [List.mem_filter] at he ⊢
      exact ⟨h e he.1 (of_decide_eq_true he.2).1, he.2⟩
theorem marked_wipe (s : State G) (l : Book) : marked s (wipe l) = marked s l := List.map_map
theorem Low.last {z z'} (h : Low D κ K z z') (O : Table) (b o) :
    fixed O (verdict b o z.1 z.2) true ≤ fixed O (FirmUp.verdict b o z'.1 z'.2) true := by
  obtain ⟨h1, h2, B⟩ := h
  refine verdict_le O b o (by rw [h1]; rfl) fun e he n => ?_
  rw [← marked_wipe, h2, marked_wipe, h1]
  refine List.mem_map.2 ⟨e, he, ?_⟩
  rw [decide_eq_true (B.keeps.complete (B.counted e he n)), ← n]
end MoulinUnaided.Whole.StrongWin
