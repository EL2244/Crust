import Coordinator.DLink
/-! A wave keeps the link, and the walk over all moves. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {t t' : Pit} {m : Move} {Q : SP} {x : Option SP} {q : List Bytes} {c : Bytes}
variable {N : PhaseCoord} {lk : Place → Nat}

theorem wk_some (c : 1 ≤ k ∧ k ≤ 8) : [callOf s D i k].filter (· ≠ []) = [callOf s D i k] :=
  List.filter_eq_self.2 fun _ v => decide_eq_true fun e => by have := text_nil.1 (List.mem_singleton.1 v ▸ e); omega
/-- The stage with the coordinator's record before act. -/
theorem link_mid (F : Face o U s hon P V) (f : Form o s t) (l : Bond o U s hon P V X t) (e : Waved o s X t t' late N lk) (ov : t.D.over = false)
    (cm : CalmV o s V (think o s t.D)) : Bond o U s hon P V X { t with D := mark s (think o s t.D) late, kept := t'.kept } := by
  obtain ⟨wE, -, gE, -, -, -, -, aE⟩ := mid_facts (late := late) f.wf f.quiet
  refine ⟨mark_true (think_true F f.wf l.1 cm), fun i hi hh => (l.2 i hi hh).keep hi f.wf wE gE (aE i).1 ⟨rfl, rfl⟩ fun k =>
    ⟨(e.count.2.2 k).1, fun x => (aE i).2.2.1 ?_⟩⟩
  cases late
  · exact .inl rfl
  · exact .inr (Classical.byContradiction fun c => by
      have := ((l.2 i hi hh).line ov).1 c
      rw [(e.count.2.2 k).2 rfl i x] at this; cases this)
theorem link_act (F : Face o U s hon P V) (w : Wf o s t.D) (qu : Quiet t.D) (l : Bond o U s hon P V X t)
    (how : N = t.D ∨ t.D.over = false ∧ Acted s t.D N late) (w' : Wf o s t'.D) (g : Grow t.D t'.D)
    (out : ∀ i, (N.partySlot i).out = 4 → (N.partySlot i).ent 2 = none) (e : t'.D = dialed s N lk ∧ t'.P = t.P ∧ (t'.kept = true → t.kept = true))
    (eq : ∀ i ∈ s.S, t'.queue i = t.queue i ++ [callOf s t'.D i (N.partySlot i).out].filter (· ≠ [])) : Bond o U s hon P V X t' := by
  refine ⟨e.1 ▸ dialed_true (how.elim (fun v => by rw [v]; exact l.1) fun v => v.2.true l.1 F) out lk, fun i hi hh => ?_⟩
  have L := l.2 i hi hh
  have q := w.partySlot i hi
  have nm := pg_named l.1 hi hh
  obtain ⟨y0, y, si, sy, -⟩ := act_dialed (s := s) (D := N) lk i
  rw [← e.1] at si
  have hq := eq i hi
  have hp : t'.P i = t.P i := by rw [e.2.1]
  have stay : N.partySlot i = t.D.partySlot i → LinkAt o U s P V X t' i := fun v => by
    rw [v] at si sy hq
    rw [qu i] at sy hq
    exact L.keep hi w w' g (by rw [si]; exact ⟨rfl, rfl, rfl, rfl, sy nofun, rfl, rfl, rfl⟩) ⟨hp, hq.trans (List.append_nil _)⟩
      fun k => ⟨e.2.2 k, fun _ => by rw [si]⟩
  rcases how with v | ⟨ov, ac⟩
  · exact stay (by rw [v])
  obtain ⟨l1, l2, l3, -⟩ := L.line ov
  have gl : t'.D.chalIx = t.D.chalIx ∧ t'.D.over = N.over := by rw [e.1]; exact ⟨ac.done.2.1, rfl⟩
  have crew : t'.kept = true → i ∈ X → (t'.D.partySlot i).late = false ∧ Few s V t'.D i ∧ (V.act i ∨ (t'.queue i).head? = some (reqB s) ∧ t'.P i = P i) :=
    fun a b => by
      obtain ⟨x1, x2, x3⟩ := L.crew (e.2.2 a) b
      have sm := ac.partySlot i
      refine ⟨by rw [si]; exact sm.2.1.trans x1, x2.mono q g (by rw [si]; exact sm.1.2.2.2.2.2.2.2.2.1), x3.imp_right fun v => ⟨?_, hp.trans v.2⟩⟩
      rw [hq, List.head?_append, v.1]; rfl
  have fr : keyed t.D (t.D.partySlot i) → (t.D.partySlot i).ended = false → ∀ b : Bool, V.act i ∧ t.P i = some (V.st i (rank (t.D.partySlot i))) ∧
      ∀ q', q' = t.queue i ++ [11 :: phNo s.I :: t.D.chalIx :: b.toNat :: encP (t.D.partySlot i).key] →
      (∀ Q, P i = some Q → Unhurt o U s Q i (t.queue i) (t.P i) → Unhurt o U s Q i q' (t.P i)) ∧
      Back s (V.st i 0) V.chalIx (drain o U s i (t.P i) q') := fun kd en b => by
    have ai := l.1.act w hi hh (.inr (.inr kd))
    have e2 : (t.D.partySlot i).ent 2 ≠ none := (q.keys 0 (by rw [kd.2]; omega)).1
    obtain ⟨k1, k2, k3⟩ := l.1.key F ai kd
    obtain ⟨x, x1, x2, x3⟩ := F.b.free i ai k2 b
    have p3 := l3 ai (.inr en)
    refine ⟨ai, p3, ?_⟩
    rw [tk_rank3 q e2] at p3
    rw [k1, k3, p3]
    have x1 := congrArg Prod.snd x1
    generalize 11 :: phNo s.I :: V.chalIx :: b.toNat :: encP (V.key i (V.chalIx / 2)) = c at x1
    have one : ∀ Q, P i = some Q → Alive U s Q (some (V.st i 3)) → Unhurt o U s Q i [c] (some (V.st i 3)) := fun Q a v => by
      obtain rfl := Option.some.inj ((F.a.act i ai).2.2.1.symm.trans a)
      exact ⟨v, by rw [x1]; exact x2⟩
    rintro _ rfl
    by_cases op : (t.D.partySlot i).opn = 0
    · rw [l2 op en]
      exact ⟨fun Q a v => one Q a v, by show Back _ _ _ (serveS ..).2; rw [x1]; exact x3⟩
    have e1 := (q.chain.2.2.2.2 e2).1
    obtain ⟨o1, o2, -, -, o3, o4, o6⟩ := q.opn
    have o5 : (t.D.partySlot i).opn = 5 := Classical.byContradiction fun v => by
      obtain c | c | c | c : (t.D.partySlot i).opn = 1 ∨ ((t.D.partySlot i).opn = 2 ∨ (t.D.partySlot i).opn = 3) ∨ (t.D.partySlot i).opn = 4 ∨ (t.D.partySlot i).opn = 6 := by omega
      · exact q.first (.inl e2) (o2 c).1
      · exact e1 (o3 c)
      · exact e2 (o4 c)
      · rw [(o6 c).2.1] at en; cases en
    have ck := check_same F w ai o5
    rw [l1 op, o5]
    exact ⟨fun Q a v => ⟨one Q a v.1, by rw [ck]; exact one Q a v.1⟩, by show Back _ _ _ (serveS _ _ _ (serveS ..).2 _ _).2; rw [ck, x1]; exact x3⟩
  have tn := ac.turn i hi
  generalize N.partySlot i = h' at tn si hq stay
  cases tn with
  | stay => exact stay rfl
  | ring _ d =>
    have st := act_two (t.D.partySlot i)
    have en : (t.D.partySlot i).ended = false := Bool.eq_false_iff.2 d.2.2.2.1
    dsimp only at hq
    rw [wk_some (by omega)] at hq
    refine ⟨fun _ => ?_, fun Q a b => ?_, crew, fun _ v => ?_⟩
    · rw [hq, l2 d.1 en, hp, si]
      exact ⟨fun _ => rfl, fun v => by dsimp only at v; omega, fun a _ => l3 a (.inr en), fun _ v => by dsimp only at v; omega⟩
    · rw [hq, hp]
      refine (L.fine Q a b).snoc fun x v => F.b.soft Q x i _ v (.inl ?_)
      rcases act_stage (t.D.partySlot i) with c | c | c | c <;> rw [c.1] <;> rfl
    · rw [si] at v
      rw [(q.ended.1 v).2] at en; cases en
  | ask _ kd _ _ en op =>
    obtain ⟨ai, p3, z⟩ := fr kd en true
    dsimp only at hq
    rw [wk_some (by omega)] at hq
    obtain ⟨z1, z2⟩ := z (t'.queue i) (by rw [hq, ← gl.1]; unfold callOf; rw [si]; rfl)
    refine ⟨fun _ => ?_, fun Q a b => hp ▸ z1 Q a (L.fine Q a b), crew, fun _ _ => hp ▸ z2⟩
    rw [hq, l2 op en, hp, si]
    exact ⟨fun _ => rfl, nofun, fun _ _ => p3, fun _ => nofun⟩
  | give kd _ en c =>
    obtain ⟨ai, -, z⟩ := fr kd en false
    dsimp only at hq
    rw [wk_some (by omega)] at hq
    obtain ⟨z1, z2⟩ := z (t'.queue i) (by rw [hq, ← gl.1]; unfold callOf; rw [si]; rfl)
    refine ⟨fun v => ?_, fun Q a b => hp ▸ z1 Q a (L.fine Q a b), crew, fun _ _ => hp ▸ z2⟩
    have op := (c.resolve_left (by rw [← gl.2, v]; nofun)).1
    rw [si]
    exact ⟨fun v => absurd op v, nofun, fun _ v => (v.elim (· op) nofun).elim, fun v => absurd ai v⟩
  | shut v =>
    dsimp only at hq
    rw [wk_some (by omega)] at hq
    refine ⟨fun y => (by rw [gl.2, v] at y; cases y), fun Q a b => ?_, crew, fun _ y => (by rw [si] at y; cases y)⟩
    rw [hq, hp]
    exact (L.fine Q a b).snoc fun x v => F.b.soft Q x i _ v (.inr (.inr rfl))
theorem link_move (F : Face o U s hon P V) (f : Form o s t) (l : Bond o U s hon P V X t) (mv : Moved o U s hon X t t') (cm : CalmV o s V t'.D) :
    Bond o U s hon P V X t' := by
  rcases mv with rfl | ⟨i, a, e, hw⟩ | ⟨late, N, lk, e⟩
  · exact l
  · exact link_took F f l e hw cm
  obtain ⟨-, g, w', g', -⟩ := e.mid F.sheet f
  have eq := fun i hi => (e.queue i).trans (if_pos hi)
  rcases e.how with v | ⟨ov, ac⟩
  · exact link_act (late := late) F f.wf f.quiet l (.inl v.2) w' (g.trans g') (fun i => (e.out i).1) ⟨e.D.1, e.D.2.1, fun k => (e.count.2.2 k).1⟩ eq
  obtain ⟨wE, gT, -, qE, oE, -⟩ := mid_facts (late := late) f.wf f.quiet
  have gE := (ac.wf F.sheet wE (oE.trans ov)).2.trans g'
  exact link_act F wE qE (link_mid F f l e ov (cm.mono (gT.trans gE))) (.inr ⟨oE.trans ov, ac⟩) w' gE (fun i => (e.out i).1) ⟨e.D.1, e.D.2.1, id⟩ eq
/-- A property J rides along the walk, under a premise Pre on the end that holds backward. -/
theorem ride (F : Face o U s hon P V) (J Pre : Pit → Prop) (back : ∀ t t', Grow t.D t'.D → (t'.kept = true → t.kept = true) → Pre t' → Pre t)
    (step : ∀ t t', Form o s t → Bond o U s hon P V X t → Moved o U s hon X t t' → CalmV o s V t'.D → Pre t' → J t → J t') :
    ∀ (l : List Move) {t : Pit}, Form o s t → Bond o U s hon P V X t → J t → let t' := l.foldl (Pit.move o U s hon X) t
      CalmV o s V t'.D → Pre t' → Bond o U s hon P V X t' ∧ J t'
  | [], _, _, a, b, _, _ => ⟨a, b⟩
  | m :: l, t, f, a, b, c, d =>
    have mv := move_cases (U := U) (hon := hon) (X := X) F.sheet f m
    have f' := (form_move F.sheet f mv).1
    have r := form_run (U := U) (hon := hon) (X := X) F.sheet l f'
    ride F J Pre back step l f' (link_move F f a mv (c.mono r.2.1)) (step _ _ f a mv (c.mono r.2.1) (back _ _ r.2.1 r.2.2 d) b) c d
end Threshold.Moulin.Out
