import Block.Requests.Joined.Proof.Rel
/-! # All moves keep the relation between the two games -/
noncomputable section
namespace Block.Listed
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol')
variable [p : Params] {Q : Caps}

/-- The relation between states of the two games. -/
structure Rel (C : Finset ℕ) (live : Lives) (g g' : Cfg Q) : Prop where
  log : g'.log = g.log
  corrupt : ∀ i, g.log.Corrupt i ↔ i ∈ C
  shared : SRel g'.prep.coins ⟨C, live, g'.prep.named, g'.prep.count⟩ g.shared g'.shared
  machines : ∀ i ∉ C, MRel ⟨C, live, g'.prep.named, g'.prep.count⟩ i (g.state i).1 (g'.state i).1 ∧ (g'.state i).2 = (g.state i).2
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
theorem total_cleared (bad : ℕ → Prop) (S : Finset ℕ) (a) (x : ℕ → Option rounds'.V) :
    Channels.total bad S (fun j => ((x j).map (cleared live a)).isSome) (fun j => (x j).map (cleared live a)) =
      (Channels.total bad S (fun j => (x j).isSome) x).map (cleared live a) := by
  cases a with
  | inr => simp [show cleared live (.inr _) = id from rfl]
  | inl y =>
    simp only [Channels.total, Option.isSome_map]
    split_ifs
    · refine congrArg some (Eq.symm ((map_sum ((clearing (live y.sid)).prodMap (AddMonoidHom.id (MoulinTracked.Signer.Slot → Val))) ..).trans (sum_congr rfl fun j _ => ?_)))
      cases x j
      exacts [Prod.ext (clear_eq rfl) rfl, rfl]
    · rfl
theorem Rel.step (r : Rel C live g g') (x : Move (lists Q)) (ho : Open Q live x) : Lock (fun a b => b.1 = patch Q live x a.1 ∧
    Rel C live a.2 b.2 ∧ (Cfg.prep b.2).named = g'.prep.named ∧ (Cfg.prep b.2).count = g'.prep.count ∧
      (Cfg.prep b.2).coins = (heard Q g'.prep x a.1).coins)
    ((model' Q).answer x g) ((model' Q).answer x g') := by
  cases x with
  | oracle z => exact .ask z fun _ => .ret ⟨rfl, r, rfl, rfl, rfl⟩
  | corrupt j =>
    rw [Model.answer, Model.answer, if_neg fun c => c.1, if_neg fun c => c.1]
    exact .ret ⟨rfl, r, rfl, rfl, rfl⟩
  | step j n x =>
    rw [step_eq, step_eq, r.log]
    split_ifs with c
    · have hj : j ∉ C := fun e => c.1 ((r.corrupt j).2 e)
      refine .draw _ fun _ => ?_
      show Lock _ (Prog.serve _ _ _ >>= _) (Prog.serve _ _ _ >>= _)
      rw [r.bad]
      refine MoulinUnaided.Joined.Lock.bind (lock_step (X := ⟨C, live, _, _⟩) hj (r.machines j hj).1 (r.machines j hj).2 x
        (by rintro _ _ _ _ _ rfl; exact ho) r.shared) fun a b s => ?_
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
          have u (I) (f : τ'.Id → State) (v) : @update _ _ I f j v k = if k = j then v else f k := by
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
        have e (z : Sh) : (lists Q).ideal g.log.Corrupt (some j) (.inl (.fetch sid t new)) z = pure (none, z) := by
          obtain ⟨⟨b, k⟩, d⟩ := z
          show (fun r => (r.1, r.2, d)) <$> (protocol Q).ideal g.log.Corrupt (some j) (.fetch sid t new) (b, k) = _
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
      have keep {d d' : Board rounds'} (e : d.sent = g.shared.2.sent)
          (e' : d' = { d with sent := fun a j => (g.shared.2.sent a j).map (cleared live a.1) }) :=
        r.withShared (z := (g.shared.1, d)) (z' := (g'.shared.1, d'))
          ⟨s.named', s.count', s.named, s.count, s.fetched, s.side, s.drawn, by rw [e', e], e ▸ s.quiet⟩
      rw [r.log] at keep
      refine .ret ⟨?_, ?_⟩
      · rw [s.board]
        cases y with
        | sum a => exact congrArg some (total_cleared ..)
        | _ => rfl
      · refine keep ?_ ?_
        · cases y <;> rfl
        · rw [s.board]; cases y <;> rfl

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
    fun a j v e y d c => s.quiet a j v e y d (back c)⟩, fun i hi => ?_, fun o e a => ?_⟩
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
    obtain ⟨y | y, S⟩ := a
    swap; · rfl
    by_cases c : y.sid = sid
    · cases e : g.shared.2.sent (.inl y, S) j with
      | none => show _ = (g.shared.2.sent (.inl y, S) j).map _; rw [e]; rfl
      | some v =>
        have q := s.quiet _ j v e y rfl (c ▸ n0)
        show _ = (g.shared.2.sent (.inl y, S) j).map _
        rw [e, Option.map_some, Option.map_some]; simp only [cleared, Sum.elim_inl, clear_eq q]
    · exact congrArg (fun l => (g.shared.2.sent (.inl y, S) j).map fun v => (clear l v.1, v.2)) (old c).2.symm
  · have hm := (r.machines i hi).1
    refine ⟨⟨hm.eq.trans (congrArg (fun x => { (g.state i).1 with got := x }) (funext₂ fun o n => ?_)), fun o n e => hm.fresh o n (back e),
      fun o x e => (hm.stored o x e).imp fun _ c => ⟨keep c.1, c.2⟩, fun n y e => ?_⟩, (r.machines i hi).2⟩
    · show X.cut i o _ = Y.cut i o ((g.state i).1.got o n)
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
    fun _ _ => ⟨⟨rfl, fun _ _ _ => rfl, nofun, nofun⟩, rfl⟩, fun _ _ _ => id⟩
  key _ _ r := let s := r.shared
    ⟨r.log, r.corrupt, ⟨rfl, rfl, s.named, s.count, s.fetched, s.side, s.drawn, s.board, s.quiet⟩, r.machines, r.dead⟩
  log r := ⟨r.log, r.corrupt⟩
  names r := ⟨r.shared.count.symm, r.shared.side.2.2.symm, fun sid => by
    rw [← Option.map_eq_none_iff (f := Prod.fst), ← Option.map_eq_none_iff (f := Prod.fst) (x := Prep.named _ sid)]
    exact r.shared.named sid ▸ .rfl⟩
  step x r ho := r.step x ho
  enter sid t N L f r h := r.enter sid t N L f h }⟩

end Block.Listed
