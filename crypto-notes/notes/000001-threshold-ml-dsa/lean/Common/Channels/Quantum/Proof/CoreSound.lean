import Common.Channels.Quantum.Proof.CoreSoundHear
/-! # Openings that pass the tests meet the board's verdict, but for guessed tags -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (g : Whole Γ) (bad : τ.Id → Prop)

def Kept (s : IdealSt Γ) : Prop :=
  (∃ w, Shape s.sim.loc s.cur s.board s.sim.shown s.sim.opened w) ∧
    Sure g bad s.sim.loc s.cur s.board s.sim.net.G s.sim.tags s.sim.opened s.sim.side ∧ Told bad s.sim.loc s.cur s.board s.sim.tags
variable {g bad} {i : τ.Id} {s : IdealSt Γ}
section
variable (hi : ¬ bad i) (h : Kept g bad s)
include h in
/-- An act that changes histories and heads alone. -/
theorem Kept.quiet {l : Γ.Local} {x} {b : Board ρ} (eb : b = (s.board.act bad i x).2) {T : Table Γ} (hl : l.sent = (s.sim.loc i).sent ∧ l.used = (s.sim.loc i).used ∧
      l.own = (s.sim.loc i).own ∧ l.got = (s.sim.loc i).got ∧ l.dead = (s.sim.loc i).dead)
    (hb : b.sent = s.board.sent ∧ b.vowed = s.board.vowed ∧ b.counted = s.board.counted ∧ b.used = s.board.used ∧
      b.offer = s.board.offer) (hT : ∀ k, (T k).isSome → (s.sim.tags k).isSome ∨
      k.2.1 = .passed ∧ s.board.Passes bad k.2.2.2.2.1) :
    Kept g bad ⟨{ s.sim with loc := update s.sim.loc i l, tags := T }, s.cur, b⟩ :=
  ⟨h.1.imp fun _ sh => sh.same ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩ ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩ (hb.2.2.2.2 ▸ sh.offer),
    h.2.1.same ⟨hl.2.2.1, hl.2.2.2.1, fun _ m => hl.2.2.2.2 ▸ m⟩ ⟨hb.2.1, hb.2.2.1⟩
      (fun k m => (hT k m).imp id fun p => .inl (by rw [p.1]; trivial)) fun j _ _ _ _ => .inl ⟨rfl, congrFun hb.2.2.2.2 j⟩,
    eb ▸ h.2.2.act h.1.choose_spec.sound x hl.2.2.2.2 fun k m => (hT k m).imp id fun p => .inr p.2⟩
include hi h in
theorem emit_likely (n : ℕ) (x : Act ρ ρ.V ρ.D) (ok : Allowed (s.cur i) (s.sim.loc i) x) :
    Likely (lawWith (lookH bad) (s.sim.emit bad i n ((s.cur i).getD .none) x.head) (s.board.act bad i x).2)
      (fun r => Kept g bad ⟨r.1.2, s.cur, r.2⟩) 0 := by
  obtain ⟨⟨w, sh⟩, su, tl⟩ := id h
  have still {y} {b : Board ρ} (eb : b = (s.board.act bad i y).2) (hb : b.sent = s.board.sent ∧ b.vowed = s.board.vowed ∧ b.counted = s.board.counted ∧
      b.used = s.board.used ∧ b.offer = s.board.offer) : Kept g bad ⟨s.sim, s.cur, b⟩ := by
    have := h.quiet (i := i) eb ⟨rfl, rfl, rfl, rfl, rfl⟩ hb fun _ => .inl
    rwa [update_eq_self] at this
  cases x with
  | send a x =>
    simp only [Sim.emit, Act.head]
    split_ifs with c
    swap
    · exact .pure (still rfl ⟨if_neg fun k => c ⟨k.1, by simp [sh.sent, k.2]⟩, rfl, rfl, rfl, rfl⟩)
    rw [lawWith_seq]
    refine run_streams hi _ _ _ _ _ _ fun z T hT => ?_
    erw [lawWith_seq]
    refine (part_likely _ _ (lawWith_call ..)).bind0 fun ⟨m, b'⟩ hr => ?_
    obtain rfl : b' = (s.board.act bad i (.send a x)).2 := hr.1
    refine .pure ⟨⟨_, sh.send (bad := bad) c.1 c.2 x m _⟩, ?_, tl.act sh.sound _ rfl fun k m => .inl (no_honest hT k m)⟩
    exact su.same (i := i) (l := (s.sim.loc i).after i n ((s.cur i).getD .none) (.send a () : Act ρ Unit Unit))
      (b' := (s.board.act bad i (.send a x)).2) ⟨rfl, rfl, fun _ => id⟩ ⟨rfl, rfl⟩ (fun k m => .inl (no_honest hT k m))
      fun j _ _ _ _ => .inl ⟨rfl, rfl⟩
  | commit a δ =>
    simp only [Sim.emit, Act.head]
    split_ifs with c
    swap
    · have k : ¬ (ρ.Member i a ∧ ¬ s.board.used i (ρ.ctx a.1)) := by rwa [← sh.used]
      exact .pure (still rfl ⟨rfl, if_neg k, rfl, by simp only [Board.act, k, false_and, or_false], rfl⟩)
    rw [lawWith_seq]
    refine run_streams hi _ _ _ _ _ _ fun z T hT => ?_
    erw [lawWith_sample_seq]
    refine (Likely.sure (P := fun _ => True) fun _ => trivial).bind0 fun cm _ => ?_
    erw [lawWith_seq, ← id_map (tagsTo ..)]
    refine run_streams hi id _ _ _ _ _ fun ts T' hT' => .pure ⟨⟨_, sh.commit (bad := bad) c.1 c.2 δ n cm⟩, ?_,
      tl.act sh.sound _ rfl fun k m => (hT' k m).imp (no_honest hT k) fun ⟨_, _, _, e⟩ => .inl (by rw [e]; nofun)⟩
    exact su.commit sh hi c.1 c.2 δ z n cm fun k m => (hT' k m).elim (fun m => .inl (no_honest hT k m))
      fun ⟨_, _, _, e⟩ => .inr (.inr (by rw [e]; exact ⟨rfl, rfl, rfl⟩))
  | release a =>
    obtain ⟨⟨e, he, hr⟩, gt⟩ := ok
    obtain ⟨⟨σ, ho⟩, o⟩ := sh.offer i e a he hr
    obtain ⟨⟨hist, c, r₀⟩, o⟩ := Option.isSome_iff_exists.1 o
    obtain ⟨L, tags, rfl⟩ : ∃ L tags, e = .commitments a L tags := by
      cases e <;> simp only [Proof.releases, reduceCtorEq, Option.some.injEq] at hr
      exact ⟨_, _, by rw [hr]⟩
    have he : s.cur i = some (.commitments a L tags) := he
    simp only [Sim.emit, Act.head, o, he, Option.getD_some, Local.after]
    rw [lawWith_seq]
    refine (part_likely _ _ (lawWith_call ..)).bind0 fun m hm => ?_
    erw [lawWith_sample_seq]
    refine (Likely.sure (P := fun _ => True) fun _ => trivial).bind0 fun r _ => ?_
    erw [lawWith_seq, ← id_map (tagsTo ..), hm.1]
    refine run_streams hi id _ _ _ _ _ fun ts T hT => .pure ?_
    have rel := sh.release (bad := bad) (l := { s.sim.loc i with
      own := update (s.sim.loc i).own a (some (hist, c, r)), got := update (s.sim.loc i).got a (some L)
      hist := update (s.sim.loc i).hist n (hist ++ [.inl (listOf a.2 L)]) }) o gt ho m.1 ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨⟨_, rel.2⟩, su.release sh o gt he ho (by rw [rel.1]; exact ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ hm.2 fun k m' => ?_,
      tl.act sh.sound _ rfl fun k m => (hT k m).imp id fun ⟨_, _, _, e⟩ => .inl (by rw [e]; nofun)⟩
    exact (hT k m').imp id fun ⟨_, _, _, e⟩ => by rw [e]; exact ⟨rfl, rfl, by simp only [update_self]⟩
  | passes a =>
    obtain ⟨e, he, hp⟩ := ok
    have q {T} := h.quiet (i := i) (x := .passes a) rfl (T := T)
      (l := (s.sim.loc i).after i n ((s.cur i).getD .none) (.passes a : Act ρ Unit Unit))
      (by simp only [Local.after]; (repeat' split) <;> simp) (by simp only [Board.act]; split_ifs <;> simp)
    simp only [Sim.emit, Act.head]
    split_ifs
    · erw [map_eq_pure_bind, lawWith_seq, ← id_map (tagsTo ..)]
      exact run_streams hi id _ _ _ _ _ fun ts T hT => .pure (q fun k m => (hT k m).imp id fun ⟨_, _, _, e'⟩ => by
        rw [e']; exact ⟨rfl, tl.2 i e a he hp⟩)
    · exact .pure (q fun _ => .inl)
  | follow m => exact .pure (h.quiet (x := .follow m) rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ fun _ => .inl)
end
theorem law_hearX (e : Γ.Proof) (b : Board ρ) : lawWith (lookH bad) (hearX g bad i e s.sim) b =
    (lawWith (onTables bad (some i)) (hear i (s.sim.loc i) e) (s.sim.net, s.sim.tags)).map fun r =>
      let s' : Sim Γ := { s.sim with net := r.2.1, tags := r.2.2 }
      ((r.1.1, { s' with loc := update s.sim.loc i r.1.2 }), { b with
        offer := update b.offer i (if r.1.1 then offerX g bad s' e else none), leave := update b.leave i (if r.1.1 then e.passes else none) }) := by
  rw [hearX, lawWith_seq, law_run, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨ok, l⟩, z⟩ := r
  simp only [comp_apply]
  refine (PMF.pure_bind ..).trans (congrArg PMF.pure ?_)
  simp only [Board.look]
  congr <;> exact Subsingleton.elim _ _
theorem Kept.heard (h : Kept g bad s) (hi : ¬ bad i) {e : Γ.Proof} {r : (Prop × Γ.Local) × Γ.Net × Table Γ}
    (hr : Heard bad s.sim.loc (s.sim.net, s.sim.tags) i e r) :
    let s' : Sim Γ := { s.sim with net := r.2.1, tags := r.2.2 }
    let b : Board ρ := { s.board with
      offer := update s.board.offer i (if r.1.1 then offerX g bad s' e else none)
      leave := update s.board.leave i (if r.1.1 then e.passes else none) }
    (r.1.1 → ∀ a ∈ e.passes, b.Passes bad a) ∧
      Kept g bad ⟨{ s' with loc := update s.sim.loc i r.1.2 }, update s.cur i (if r.1.1 then some e else none), b⟩ := by
  intro s' b
  obtain ⟨⟨w, sh⟩, su, tl⟩ := h
  have nt : r.2.1 = s.sim.net := hr.net
  have lt := later_update (loc := s.sim.loc) (i := i) (l := r.1.2) fun a =>
    ⟨fun _ _ r e => ⟨r, hr.same.2.2.1 ▸ e, fun _ => rfl⟩, fun _ e => hr.same.2.2.2 ▸ e, hr.dead a⟩
  have mine {e'} (m : update s.cur i (if r.1.1 then some e else none) i = some e') : r.1.1 ∧ e = e' := by
    rw [update_self] at m
    split_ifs at m with ok
    exact ⟨ok, Option.some.inj m⟩
  have off (j) (ne : j ≠ i) : b.offer j = s.board.offer j := by simp only [b]; exact update_of_ne ne ..
  have sh' := sh.same (l := r.1.2) (b' := b) (cur' := update s.cur i (if r.1.1 then some e else none)) hr.same ⟨rfl, rfl, rfl, rfl⟩
    fun j e' a m m' => by
      by_cases c : j = i
      · subst c
        obtain ⟨ok, rfl⟩ := mine m
        cases e <;> simp only [Proof.releases, reduceCtorEq, Option.some.injEq] at m'
        subst m'
        exact ⟨⟨_, by simp only [b, update_self, if_pos ok]; rfl⟩, (hr.listed _ _ _ rfl ok).1⟩
      · rw [update_of_ne c] at m
        rw [off j c]; exact sh.offer j e' a m m'
  have su' := su.same (l := r.1.2) (b' := b) (cur' := update s.cur i (if r.1.1 then some e else none)) (T' := r.2.2)
    ⟨hr.same.2.2.1, hr.same.2.2.2, hr.dead⟩ ⟨rfl, rfl⟩
    (fun x hx => (hr.tags x hx).imp id (.imp (·.later (lt _)) fun m => by rw [m.1, update_self]; exact m.2))
    fun j a L tags m => by
      by_cases c : j = i
      · subst c
        obtain ⟨ok, rfl⟩ := mine m
        obtain ⟨-, -, h₀, h1⟩ := hr.listed _ _ _ rfl ok
        refine .inr ⟨_, by simp only [b, update_self, if_pos ok]; rfl, ⟨h₀, fun j hj => ?_⟩, rfl⟩
        obtain ⟨r₀, o⟩ := h1 j hj
        obtain ⟨r', o', -⟩ := (lt j a).1 _ _ _ o
        exact ⟨r', o'⟩
      · exact .inl ⟨(update_of_ne c ..).symm, off j c⟩
  rw [← nt] at su'
  have pass (ok : r.1.1) (a) (ha : a ∈ e.passes) : b.Passes bad a := by
    obtain ⟨d, past, k⟩ | ⟨hist, L, o, made, all, zero⟩ := hr.opened a ha ok
    · rcases (honest bad a.2).eq_empty_or_nonempty with z | ⟨j, hj⟩
      · exact ⟨0, by simp [Board.check, total, z], by simp [z]⟩
      · exact (tl.1 _ (k j hj) rfl).resolve_right d
    · exact su'.passes (fun j hj => (made j hj).later (lt j)) all zero
  refine ⟨pass, ⟨w, sh'⟩, su', fun x hx p => ?_, fun j e' a m m' => ?_⟩
  · exact (hr.fresh x hx).elim (fun m => (tl.1 x m p).imp id (lt _ _).2.2) fun m => .inr (by rw [m.1]; simp only [update_self]; exact m.2)
  · by_cases c : j = i
    · subst c
      obtain ⟨ok, rfl⟩ := mine m
      exact pass ok a m'
    · exact tl.2 j e' a ((update_of_ne c ..).symm.trans m) m'
variable (g bad) in
theorem sound_full (Z : Prog (Core Γ) Core.Ans Prop) (n : ℕ) (hn : Z.Calls hears n) : win (lawOf (trustX g bad)) Z (initX g bad) ≤
    win (lawOf (idealX g bad)) Z (initX g bad) + n * ρ.N / Fintype.card Γ.Tag := by
  refine (win_le_of_likely (Inv := fun _ s => Kept g bad s) (c := fun _ => 0) (δ := 0)
    (δ' := ρ.N * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹) (fun x s m _ h => ?_) Z (spent_zero Z) hn
    ⟨⟨_, Shape.init⟩, Sure.init, by simp [Told, initX, toSim, Quantum.QSim.init]⟩).trans (add_le_add_right ?_ _)
  swap
  · rw [mul_zero, zero_add, ← mul_assoc, ← div_eq_mul_inv]
  have stay {β : Type} (y : β) {ε} : Likely (.pure (y, s)) (fun r => r = r ∧ Kept g bad r.2) ε :=
    (Likely.pure ⟨rfl, h⟩).mono (fun _ => id) zero_le
  cases x with
  | hear i e =>
    simp only [lawOf, trustX, idealX]
    split_ifs with hi
    · exact ⟨_, .pure _, id, id, (law_pure _).trans (PMF.map_id _).symm, (law_pure _).trans (PMF.map_id _).symm, stay _⟩
    simp only [law_onBoard, law_hearX, PMF.map_comp]
    refine ⟨_, _, _, _, rfl, rfl, (hear_likely (z := (s.sim.net, s.sim.tags)) hi h.2.1 h.1.choose_spec e).mono
      (fun r hr => ?_) (by simp [hears])⟩
    obtain ⟨pass, k⟩ := h.heard hi hr
    refine ⟨?_, k⟩
    simp only [comp_apply]
    rw [show verdict bad _ e r.1.1 = r.1.1 from propext ⟨fun v => v.1, fun ok => ⟨ok, pass ok⟩⟩]
  | emit i k x =>
    simp only [lawOf, trustX, idealX, idealCore]
    split_ifs with c
    · exact ⟨_, .pure _, id, id, (law_pure _).trans (PMF.map_id _).symm, (law_pure _).trans (PMF.map_id _).symm, stay _⟩
    simp only [law_onBoard]
    exact ⟨_, _, _, _, rfl, rfl, (emit_likely (not_or.1 c).1 h k x (not_not.1 (not_or.1 c).2)).mono
      (fun r hr => ⟨rfl, hr⟩) zero_le⟩
  | prim c y =>
    simp only [lawOf, trustX, idealX, idealCore]
    split_ifs with hc
    swap
    · exact ⟨_, .pure _, id, id, (law_pure _).trans (PMF.map_id _).symm, (law_pure _).trans (PMF.map_id _).symm, stay _⟩
    simp only [law_onBoard, law_run, PMF.map_comp]
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    erw [lawWith_call]
    cases y with
    | stream j x =>
      have : onTables bad c (.stream j x) (s.sim.net, s.sim.tags) = .pure ((0, 0, default), s.sim.net, s.sim.tags) := by
        cases c with
        | none => erw [onTables, lawWith, PMF.pure_map]; rfl
        | some i => simp only [onTables, serve, if_pos (hc i rfl)]; erw [lawWith, PMF.pure_map]; rfl
      rw [this]
      exact (Likely.pure ⟨rfl, h⟩).mono (fun _ => id) zero_le
    | G a j r =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.2.1.pinned.1 (a, j, r))
      rw [hash_full c a j r (z := (s.sim.net, s.sim.tags)) hy]
      exact (Likely.pure ⟨rfl, h⟩).mono (fun _ => id) zero_le
    | key =>
      erw [onTables, lawWith, PMF.pure_map]
      exact (Likely.pure ⟨rfl, h⟩).mono (fun _ => id) zero_le
end Common.Channels.Fixed
