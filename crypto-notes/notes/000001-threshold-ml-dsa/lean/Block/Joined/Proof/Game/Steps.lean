import Block.Joined.Proof.Game.Party
/-! # All moves keep the relation between the two games -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
variable [p : Params] {Q : Caps} {X : Frame} {i n : ℕ} {m m' : Machine}

section
variable {Y : Left} [Laws Y] (hi : i ∉ X.C) (h : MRel X i m m')
include hi h
theorem step_start (c : Command τ) (ho : ∀ hd S msg sid a, c = .sign ⟨hd, S, msg, .attempt sid a⟩ → X.live sid a) :
    Step Y X i (m.start i n c) (m'.start i n c) := by
  have keyed (sid t) {k k' : Option Machine → Machine.Result} (e : k none = m.quiet ∧ ∀ y, k (some y) = y.keying i n sid t [])
      (e' : k' none = m'.quiet ∧ ∀ y, k' (some y) = y.keying i n sid t []) :
      Step Y X i (m.fetch sid t false >>= k) (m'.fetch sid t false >>= k') := (Both.fetch hi h sid t false).bind (by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨m₁, m₁', rfl, rfl, h₁, e₁, r, -⟩)
    · rw [e.1, e'.1]; exact h.quiet
    · rw [e.2, e'.2]; exact step_keying hi h₁ e₁ r _)
  unfold Machine.start
  rw [show m'.stored = m.stored by rw [h.eq], show m'.loaded = m.loaded by rw [h.eq], show m'.spent = m.spent by rw [h.eq]]
  split
  · exact keyed _ _ ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩
  · exact (h.set n (by rintro _ ⟨⟩; exact fun c => by cases c)).quiet
  · exact Step.ite (keyed _ _ ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩) h.quiet
  · exact Step.ite ((Both.enter hi _).same fun _ => .pure ⟨rfl, h⟩) h.quiet
  · cases m.stored _ with
    | none => exact h.quiet
    | some x =>
      refine (Both.fetch hi h _ _ false).bind ?_
      rintro _ _ (⟨rfl, rfl⟩ | ⟨m₁, m₁', rfl, rfl, h₁, e₁, -⟩)
      exacts [h.quiet, step_batch hi h₁ (by rw [e₁]; nofun) _]
  · refine Step.ite ?_ h.quiet
    have s (y) := h.spend y
    simp only [show m'.stored = m.stored by rw [h.eq], show m'.loaded = m.loaded by rw [h.eq], show m'.spent = m.spent by rw [h.eq]] at s
    exact step_online hi (s _) (ho _ _ _ _ _ rfl) _ _ _
  · exact (h.set n (by rintro _ ⟨⟩; trivial)).quiet
  · exact h.quiet
theorem step_step (x : Command τ ⊕ In) (ho : ∀ hd S msg sid a, x = .inl (.sign ⟨hd, S, msg, .attempt sid a⟩) → X.live sid a) :
    Step Y X i (m.step i n x) (m'.step i n x) := by
  cases x with
  | inl c => exact step_start hi h c fun _ _ _ _ _ e => ho _ _ _ _ _ (congrArg _ e)
  | inr x =>
    unfold Machine.step
    dsimp only
    rw [show m'.runs = m.runs by rw [h.eq]]
    split <;> rename_i e
    · exact step_keying hi h (h.runs _ _ e).1 (h.runs _ _ e).2 _
    · exact step_join hi h (fun c => h.runs _ _ e c) _
    · exact step_batch hi h (h.runs _ _ e) _
    · exact step_online hi h (h.runs _ _ e) _ _ _
    · exact step_gather h _ _ _ _ _
    · exact h.quiet
end

/-- The relation between states of the two games. -/
structure Rel (C : Finset ℕ) (live : Lives) (g g' : Cfg Q) : Prop where
  log : g'.log = g.log
  corrupt : ∀ i, g.log.Corrupt i ↔ i ∈ C
  shared : SRel g'.prep.coins ⟨C, live, g'.prep.named, g'.prep.count⟩ g.shared g'.shared
  machines : ∀ i ∉ C, MRel ⟨C, live, g'.prep.named, g'.prep.count⟩ i (g.state i) (g'.state i)
  dead : ∀ sid, g'.prep.named sid = none → ∀ a, ¬ live sid a
variable {C : Finset ℕ} {live : Lives} {g g' : Cfg Q}
theorem Rel.bad (r : Rel C live g g') : g.log.Corrupt = (· ∈ C) := funext fun i => propext (r.corrupt i)
/-- The relation after a move that changes the shared state alone. -/
theorem Rel.withShared (r : Rel C live g g') {ks z z'} (s : SRel ks ⟨C, live, g'.prep.named, g'.prep.count⟩ z z') :
    Rel C live { g with shared := z } { g' with shared := z' } ∧ z'.1.1.named = g'.prep.named ∧ z'.1.1.count = g'.prep.count ∧
      z'.1.1.coins = ks := by
  have e1 : (Cfg.prep { g' with shared := z' }).named = g'.prep.named := s.named'
  have e2 : (Cfg.prep { g' with shared := z' }).count = g'.prep.count := s.count'
  have e3 : (Cfg.prep { g' with shared := z' }).coins = ks := s.side.2.1
  exact ⟨⟨r.log, r.corrupt, by rw [e1, e2, e3]; exact s, by rw [e1, e2]; exact r.machines, by rw [e1]; exact r.dead⟩, e1, e2, e3⟩
theorem clear_add (l : Slot → Prop) (v w : Val) : clear l (v + w) = clear l v + clear l w := by
  funext f
  by_cases hf : f = .dw
  · subst hf
    simp only [clear, update_self, Pi.add_apply]
    funext a
    simp only [Pi.add_apply]
    split_ifs <;> simp
  · simp only [clear, update_of_ne hf, Pi.add_apply]
/-- Clearing is additive. -/
def clearing (l : Slot → Prop) : Val →+ Val := ⟨⟨clear l, clear_eq rfl⟩, clear_add l⟩
theorem total_clear (bad : ℕ → Prop) (S : Finset ℕ) (l : Slot → Prop) (x : ℕ → Option Val) :
    Channels.total bad S (fun j => ((x j).map (clear l)).isSome) (fun j => (x j).map (clear l)) =
      (Channels.total bad S (fun j => (x j).isSome) x).map (clear l) := by
  simp only [Channels.total, Option.isSome_map]
  split_ifs
  · refine congrArg some (Eq.symm ((map_sum (clearing l) ..).trans (sum_congr rfl fun j _ => ?_)))
    cases x j
    exacts [clear_eq rfl, rfl]
  · rfl

theorem Rel.step (r : Rel C live g g') (x : Move (scheme Q)) (ho : Open Q live x) : Lock (fun a b => b.1 = patch Q live x a.1 ∧
    Rel C live a.2 b.2 ∧ (Cfg.prep b.2).named = g'.prep.named ∧ (Cfg.prep b.2).count = g'.prep.count ∧
      (Cfg.prep b.2).coins = (heard Q g'.prep x a.1).coins)
    ((model Q).answer x g) ((model Q).answer x g') := by
  cases x with
  | oracle z => exact .ask z fun _ => .ret ⟨rfl, r, rfl, rfl, rfl⟩
  | corrupt j =>
    rw [Model.answer, Model.answer, if_neg fun c => c.1, if_neg fun c => c.1]
    exact .ret ⟨rfl, r, rfl, rfl, rfl⟩
  | step j n x =>
    rw [Model.answer, Model.answer, r.log]
    split_ifs with c
    · have hj : j ∉ C := fun e => c.1 ((r.corrupt j).2 e)
      refine .draw _ fun _ => ?_
      show Lock _ (Prog.serve _ _ _ >>= _) (Prog.serve _ _ _ >>= _)
      have e (g : Cfg Q) (bad) : (((scheme Q).step j n x () (g.state j)).serve ((scheme Q).link bad j) g.shared) =
          run Q bad j ((g.state j).step j n x) g.shared := serve_via ..
      refine MoulinUnaided.Joined.Lock.bind (r := fun a b => (b.1.1 = a.1.1 ∧ MRel ⟨C, live, g'.prep.named, g'.prep.count⟩ j a.1.2 b.1.2) ∧
        SRel g'.prep.coins ⟨C, live, g'.prep.named, g'.prep.count⟩ a.2 b.2) ?_ fun a b s => ?_
      · rw [e, e, r.bad]
        exact step_step (Y := own Q _) (X := ⟨C, live, _, _⟩) hj (r.machines j hj) x (by rintro _ _ _ _ _ rfl; exact ho) _ _ r.shared
      · obtain ⟨⟨y, s₁⟩, z⟩ := a
        obtain ⟨⟨y', s₁'⟩, z'⟩ := b
        obtain ⟨⟨rfl, hm⟩, hs⟩ := s
        have e1 : z'.1.1.named = g'.prep.named := hs.named'
        have e2 : z'.1.1.count = g'.prep.count := hs.count'
        have e3 : z'.1.1.coins = g'.prep.coins := hs.side.2.1
        refine .ret ⟨rfl, ⟨rfl, fun k => ?_, by simpa only [Cfg.prep, e1, e2, e3] using hs, fun k hk => ?_,
          by simpa only [Cfg.prep, e1] using r.dead⟩, e1, e2, e3⟩
        · rw [← r.corrupt]; simp [Log.Corrupt, Log.add]
        · simp only [Cfg.prep, e1, e2]
          have u (I) (f : τ.Id → Machine) (v) : @update _ _ I f j v k = if k = j then v else f k := by
            unfold update; split_ifs with c
            · subst c; rfl
            · rfl
          rw [u, u]
          split_ifs with ek
          exacts [ek ▸ hm, r.machines k hk]
    · exact .ret ⟨rfl, r, rfl, rfl, rfl⟩
  | ideal c x =>
    rw [Model.answer, Model.answer, r.log]
    split_ifs with hc
    swap
    · refine .ret ⟨?_, r, rfl, rfl, ?_⟩
      · rcases x with _ | _ | _ | _ | _ | _ <;> rfl
      · rcases x with (_ | _ | _ | _) | _ <;> rfl
    have idle : Rel C live { g with shared := g.shared } { g' with log := g.log, shared := g'.shared } := by rw [← r.log]; exact r
    rcases x with (_ | ⟨sid, t, new⟩ | sid | sid) | y | y
    · exact ho.elim
    · cases c with
      | none => exact .ret ⟨rfl, idle, rfl, rfl, rfl⟩
      | some j =>
        have no (b : Prep) : b.may g.log.Corrupt j sid t new = none := by
          rw [Prep.may]
          cases b.named sid with
          | none => rfl
          | some x => exact if_neg fun e => e.2.1 (hc j rfl)
        have e (z : Shared) : (scheme Q).ideal g.log.Corrupt (some j) (.inl (.fetch sid t new)) z = pure (none, z) := by
          obtain ⟨⟨b, k⟩, d⟩ := z
          show _ <$> (protocol Q).ideal _ _ (.fetch sid t new) (b, k) = _
          simp only [Prep.answer, no, Option.elim_none]; rfl
        rw [e, e]
        exact .ret ⟨rfl, idle, rfl, rfl, rfl⟩
    · show Lock _ (_ <$> (fun r => (r.1, r.2, g.shared.2)) <$> (protocol Q).ideal g.log.Corrupt c (.join sid) g.shared.1)
        (_ <$> (fun r => (r.1, r.2, g'.shared.2)) <$> (protocol Q).ideal g.log.Corrupt c (.join sid) g'.shared.1)
      rw [join_corrupt Q sid _ hc, join_corrupt Q sid _ hc]
      exact .ret ⟨rfl, idle, rfl, rfl, rfl⟩
    · have s := r.shared
      have ec : g.shared.1.1.coins = g'.prep.coins := s.side.2.2
      have et : g'.shared.1.1.Tosses Q sid ↔ g.shared.1.1.Tosses Q sid := by simp only [Prep.Tosses, s.side.1, ec]; rfl
      show Lock _ (_ <$> (fun r => (r.1, r.2, g.shared.2)) <$> (protocol Q).ideal g.log.Corrupt c (.coin sid) g.shared.1)
        (_ <$> (fun r => (r.1, r.2, g'.shared.2)) <$> (protocol Q).ideal g.log.Corrupt c (.coin sid) g'.shared.1)
      rw [ideal_coin, ideal_coin]
      by_cases ht : g.shared.1.1.Tosses Q sid
      · rw [if_pos ht, if_pos (et.2 ht)]
        refine .draw _ fun k => ?_
        have keep := r.withShared (ks := (g'.prep.toss sid k).coins) (z := ((g.prep.toss sid k, g.key), g.shared.2))
          (z' := ((g'.prep.toss sid k, g'.key), g'.shared.2))
          ⟨s.named', s.count', s.named, s.count, s.fetched, ⟨s.side.1, rfl, by simp only [Prep.toss, Cfg.prep, ec]⟩, s.drawn, s.board, s.quiet⟩
        rw [r.log] at keep
        exact .ret ⟨rfl, keep.1, rfl, rfl, congrArg Prep.coins (if_pos (et.2 ht).2.1).symm⟩
      · rw [if_neg ht, if_neg (mt et.1 ht), ec]
        refine .ret ⟨rfl, idle, rfl, rfl, ?_⟩
        show g'.prep.coins = (heard Q g'.prep (.ideal c (.inl (.coin sid))) (some (g'.prep.coins.lookup sid))).coins
        cases e : g'.prep.coins.lookup sid with
        | none => rfl
        | some k => exact congrArg Prep.coins (if_neg (by rw [e]; nofun)).symm
    · cases c with
      | none => exact .ret ⟨rfl, idle, rfl, rfl, rfl⟩
      | some j =>
        show Lock _ (_ <$> pure (if _ then _ else _)) (_ <$> pure (if _ then _ else _))
        rw [if_pos (hc j rfl), if_pos (hc j rfl)]
        exact .ret ⟨rfl, idle, rfl, rfl, rfl⟩
    · have s := r.shared
      have keep {d d' : Board rounds} (e : d.sent = g.shared.2.sent)
          (e' : d' = { d with sent := fun a j => (g.shared.2.sent a j).map (clear (live a.1.sid)) }) :=
        r.withShared (z := (g.shared.1, d)) (z' := (g'.shared.1, d'))
          ⟨s.named', s.count', s.named, s.count, s.fetched, s.side, s.drawn, by rw [e', e], e ▸ s.quiet⟩
      rw [r.log] at keep
      refine .ret ⟨?_, ?_⟩
      · rw [s.board]
        cases y with
        | sum a => exact congrArg some (total_clear ..)
        | _ => rfl
      · refine keep ?_ ?_
        · cases y <;> rfl
        · rw [s.board]; cases y <;> rfl

theorem name_eq {b : Prep} {sid t} (N N₀ : Named) {b' : Prep} (c : b'.count = b.count) (c' : b'.coins = b.coins) (hb : b.named sid = none)
    (h : Enters Q C b' sid t) :
    (b.name Q (· ∈ C) sid t N).named = update b.named sid (t, N) ∧ ((b.name Q (· ∈ C) sid t N).fetched = b.fetched ∧
      (b.name Q (· ∈ C) sid t N).joined = b.joined ∧ (b.name Q (· ∈ C) sid t N).coins = b.coins) ∧
      (b.name Q (· ∈ C) sid t N).count = (b'.name Q (· ∈ C) sid t N₀).count := by
  obtain ⟨h1, h2⟩ := h
  unfold Prep.name at h2 ⊢
  dsimp only at h2 ⊢
  split_ifs at h2 with ok
  · have back : b'.Tossed sid t → b.Tossed sid t := by cases t <;> simp only [Prep.Tossed, c', imp_self]
    rw [if_pos ok, if_pos ⟨hb, ok.2.1, c ▸ ok.2.2.1, back ok.2.2.2⟩, c]; exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  · rw [h1] at h2; cases h2
theorem Rel.enter (r : Rel C live g g') (sid t N L f) (h : Enters Q C g'.prep sid t) :
    Rel C (update live sid L) (g.enter C sid t N f) (g'.enter C sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ (kept C t L f)) := by
  have s := r.shared
  have n0 : Frame.task ⟨C, live, g'.prep.named, g'.prep.count⟩ sid = none := congrArg (Option.map _) h.1
  have hb : g.prep.named sid = none := Option.map_eq_none_iff.1 ((s.named sid).trans n0)
  obtain ⟨a1, a2, a3⟩ := name_eq N ⟨0, 0, 0, 0, 0, 0, 0⟩ (b := g.prep) s.count.symm s.side.2.2.symm hb h
  obtain ⟨b1, b2, -⟩ := name_eq ⟨0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0⟩ (b := g'.prep) rfl rfl h.1 h
  let X : Frame := ⟨C, live, g'.prep.named, g'.prep.count⟩
  let Y : Frame := ⟨C, update live sid L, (g'.enter C sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ (kept C t L f)).prep.named,
    (g'.enter C sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ (kept C t L f)).prep.count⟩
  have new : Y.task sid = some t := by show (Prep.named (Prep.name ..) sid).map _ = _; rw [b1, update_self]; rfl
  have old {o} (e : o ≠ sid) : Y.task o = X.task o ∧ Y.live o = X.live o :=
    ⟨by show (Prep.named (Prep.name ..) o).map _ = _; rw [b1, update_of_ne e]; rfl, update_of_ne e ..⟩
  have ne {o} (e : X.task o ≠ none) : o ≠ sid := fun c => e (c ▸ n0)
  have keep {o t'} (e : X.task o = some t') : Y.task o = some t' := (old (ne (by rw [e]; nofun))).1.trans e
  have back {o} (e : Y.task o = none) : X.task o = none := (old fun c => by rw [c, new] at e; cases e).1.symm.trans e
  refine ⟨r.log, r.corrupt, ⟨rfl, rfl, fun o => ?_, a3, b2.1.trans (s.fetched.trans a2.1.symm),
    ⟨b2.2.1.trans (s.side.1.trans a2.2.1.symm), rfl, a2.2.2.trans (s.side.2.2.trans b2.2.2.symm)⟩, fun o t' e => ?_, ?_,
    fun a j v e c => s.quiet a j v e (back c)⟩, fun i hi => ?_, fun o e a => ?_⟩
  · show (Prep.named (Prep.name ..) o).map _ = Y.task o
    by_cases e : o = sid
    · rw [e, new, a1, update_self]; rfl
    · rw [(old e).1, a1, update_of_ne e]; exact s.named o
  · by_cases c : o = sid
    · subst c
      obtain rfl := Option.some.inj (new.symm.trans e)
      exact ⟨f, update_self .., (update_self ..).trans (congrArg (fun l => some (kept C t l f)) (update_self o L live).symm)⟩
    · obtain ⟨f', d1, d2⟩ := s.drawn o t' ((old c).1.symm.trans e)
      exact ⟨f', (update_of_ne c ..).trans d1, ((update_of_ne c ..).trans d2).trans
        (congrArg (fun l => some (kept C t' l f')) (old c).2.symm)⟩
  · refine s.board.trans (congrArg (fun x => { g.shared.2 with sent := x }) (funext₂ fun a j => ?_))
    by_cases c : a.1.sid = sid
    · cases e : g.shared.2.sent a j with
      | none => show _ = (g.shared.2.sent a j).map _; rw [e]; rfl
      | some v =>
        have q := s.quiet a j v e (c ▸ n0)
        show _ = (g.shared.2.sent a j).map _
        rw [e, Option.map_some, Option.map_some, clear_eq q, clear_eq q]
    · exact congrArg (fun l => (g.shared.2.sent a j).map (clear l)) (old c).2.symm
  · have hm := r.machines i hi
    refine ⟨hm.eq.trans (congrArg (fun x => { g.state i with got := x }) (funext₂ fun o n => ?_)), fun o n e => hm.fresh o n (back e),
      fun o x e => (hm.stored o x e).imp fun _ c => ⟨keep c.1, c.2⟩, fun n y e => ?_⟩
    · show X.cut i o _ = Y.cut i o ((g.state i).got o n)
      by_cases c : o = sid
      · rw [c, hm.fresh sid n n0, Frame.cut, Frame.cut, n0, new]; exact trim_default.symm
      · rw [Frame.cut, Frame.cut, (old c).1, (old c).2]
    · have fine := hm.runs n y e
      cases y with
      | keying => exact ⟨keep fine.1, fine.2⟩
      | joining => exact fun c => ⟨keep (fine c).1, (fine c).2⟩
      | batch => exact fun c => fine ((old (ne fine)).1.symm.trans c)
      | online o a => exact (congrFun (old (o := o) fun c => r.dead o (c.symm ▸ h.1) a fine).2 a).mpr fine
      | gathering => trivial
  · have c : o ≠ sid := fun c => by
      have : Y.task o = none := congrArg (Option.map _) e
      rw [c, new] at this; cases this
    rw [update_of_ne c]
    exact r.dead o (Option.map_eq_none_iff.1 (back (congrArg (Option.map _) e))) a

omit p in
theorem steps : Steps := fun Q C => ⟨Rel C, {
  start s s' := ⟨rfl, fun i => by simp [Cfg.start, Log.Corrupt], ⟨rfl, rfl, fun _ => rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, nofun, rfl, nofun⟩,
    fun _ _ => ⟨rfl, fun _ _ _ => rfl, nofun, nofun⟩, fun _ _ _ => id⟩
  key _ _ r := let s := r.shared
    ⟨r.log, r.corrupt, ⟨rfl, rfl, s.named, s.count, s.fetched, s.side, s.drawn, s.board, s.quiet⟩, r.machines, r.dead⟩
  log r := ⟨r.log, r.corrupt⟩
  names r := ⟨r.shared.count.symm, r.shared.side.2.2.symm, fun sid => by
    rw [← Option.map_eq_none_iff (f := Prod.fst), ← Option.map_eq_none_iff (f := Prod.fst) (x := Prep.named _ sid)]
    exact r.shared.named sid ▸ .rfl⟩
  step x r ho := r.step x ho
  enter sid t N L f r h := r.enter sid t N L f h }⟩

/-! ## A party names no session and asks for no coin -/
abbrev naming : (IdealSigner.Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool := 
  fun | .inl (.inr (.name ..)) | .inl (.inr (.coin _)) => true | _ => false
theorem nameless_bind {α β : Type} {p : Party α} {k : α → Party β} (hp : p.Calls naming 0) (hk : ∀ a, (k a).Calls naming 0) :
    (p >>= k).Calls naming 0 := Prog.Calls.bind (a := 0) (b := 0) hp hk
theorem nameless_act (x) : (act x).Calls naming 0 := ⟨le_rfl, fun _ => trivial⟩
theorem nameless_ora (x) : (ora x).Calls naming 0 := calls_ora (fun _ => rfl) x
theorem nameless_fetch (sid t new) : (m.fetch sid t new).Calls naming 0 := ⟨le_rfl, fun _ => trivial⟩
theorem nameless_given {x : Party Prop} {k} (hx : x.Calls naming 0) (hk : k.Calls naming 0) : (m.given x k).Calls naming 0 :=
  nameless_bind hx fun _ => .ite hk trivial
theorem nameless_keying (sid t L) : (m.keying i n sid t L).Calls naming 0 := by
  unfold Machine.keying
  dsimp only
  generalize (delta% Task.gen t) = gen
  split
  iterate 3 exact nameless_bind (nameless_act _) fun _ => trivial
  · exact nameless_given (nameless_act _) trivial
  · exact nameless_given (nameless_act _) (nameless_bind (nameless_ora _) fun _ => nameless_bind (nameless_ora _) fun _ =>
      nameless_bind (nameless_act _) fun _ => trivial)
  · exact nameless_bind (nameless_ora _) fun _ => nameless_bind (nameless_ora _) fun _ => nameless_bind (nameless_act _) fun _ => trivial
  · split
    exacts [nameless_given (nameless_act _) (nameless_bind (nameless_ora _) fun _ => .ite trivial trivial),
      nameless_given (nameless_act _) trivial]
  · trivial
theorem nameless_join (sid t hd listed L) : (m.join n sid t hd listed L).Calls naming 0 := by
  unfold Machine.join
  split
  · refine nameless_given (nameless_act _) (nameless_bind (nameless_fetch ..) fun _ => ?_)
    split
    exacts [nameless_bind (nameless_ora _) fun _ => trivial, trivial]
  · exact nameless_given (nameless_act _) (nameless_bind (nameless_ora _) fun _ => .ite trivial trivial)
  · trivial
theorem nameless_batch (sid t old hd L) : (m.batch i n sid t old hd L).Calls naming 0 := by
  unfold Machine.batch
  split
  · exact nameless_bind (nameless_ora _) fun _ => nameless_bind (nameless_act _) fun _ => trivial
  · exact nameless_bind (nameless_act _) fun _ => trivial
  · exact nameless_given (nameless_act _) trivial
  · exact nameless_given (nameless_act _) trivial
  · trivial
theorem nameless_online (sid a msg c L) : (m.online i n sid a msg c L).Calls naming 0 := by
  unfold Machine.online
  cases m.loaded sid with
  | none => trivial
  | some b =>
    refine nameless_bind (nameless_ora _) fun A => ?_
    dsimp only
    split
    · exact nameless_bind (nameless_act _) fun _ => nameless_bind (nameless_act _) fun _ => trivial
    · refine nameless_bind (calls_digest (fun _ => rfl) ..) fun _ => nameless_bind (calls_openV (fun _ => rfl) ..) fun _ => ?_
      split
      exacts [nameless_bind (nameless_act _) fun _ => trivial, trivial]
    · exact nameless_bind (nameless_act _) fun _ => trivial
    · exact nameless_bind (nameless_act _) fun _ => trivial
    · trivial
theorem nameless_gather (key msg pub W Z) : (m.gather n key msg pub W Z).Calls naming 0 := by
  refine nameless_bind (nameless_ora _) fun _ => nameless_bind (calls_digest (fun _ => rfl) ..) fun _ =>
    nameless_bind (calls_pick (fun _ => rfl) ..) fun _ => ?_
  split
  exacts [nameless_bind (calls_assemble (fun _ => rfl) ..) fun _ => trivial, trivial]
omit p in
theorem noName : NoName := fun i n x m => by
  show Prog.Calls naming _ 0
  cases x with
  | inl c =>
    show (m.start i n c).Calls naming 0
    unfold Machine.start
    split
    · exact nameless_bind (nameless_fetch ..) fun _ => by split; exacts [nameless_keying .., trivial]
    · trivial
    · exact .ite (nameless_bind (nameless_fetch ..) fun _ => by split; exacts [nameless_keying .., trivial]) trivial
    · exact .ite ⟨le_rfl, fun _ => trivial⟩ trivial
    · cases m.stored _ with
      | none => trivial
      | some x => exact nameless_bind (nameless_fetch ..) fun _ => by split; exacts [nameless_batch .., trivial]
    · exact .ite (nameless_online ..) trivial
    · trivial
    · trivial
  | inr x =>
    unfold Machine.step
    dsimp only
    split
    exacts [nameless_keying .., nameless_join .., nameless_batch .., nameless_online .., nameless_gather .., trivial]
end Block.Joined
