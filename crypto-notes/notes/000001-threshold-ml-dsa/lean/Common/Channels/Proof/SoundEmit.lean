import Common.Channels.Proof.SoundHear
import Common.Channels.Proof.Layer
/-! # Acts keep the invariant -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)

/-- An empty echo follows a passed check, and so does an accepted reply that lets a check pass. -/
def Told (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (b : Board ρ) (T : Table Γ) : Prop :=
  (∀ k, (T k).isSome → k.2.1 = .passed → b.Passes bad k.2.2.2.2.1 ∨ (loc k.2.2.2.1).dead k.2.2.2.2.1) ∧
    ∀ j e a, cur j = some e → e.passes = some a → b.Passes bad a
def Kept (S : Finset Γ.Fp) (s : IdealSt Γ) : Prop :=
  (∃ w, Shape s.sim.loc s.cur s.board s.sim.shown s.sim.opened w) ∧
    Sure bad s.sim.loc s.cur s.board s.sim.net.G s.sim.tags s.sim.opened s.sim.side S ∧ Told bad s.sim.loc s.cur s.board s.sim.tags
variable {bad} {i : τ.Id} (hi : ¬ bad i)
theorem Shape.sound {loc cur} {b : Board ρ} {shown opened} {w : Extra Γ} (h : Shape loc cur b shown opened w) : b.Sound := fun a j => by
  refine ⟨fun c => ?_, fun v => ?_⟩
  · obtain ⟨⟨hist, c, r⟩, o⟩ := Option.isSome_iff_exists.1 (h.got _ _ ((h.counted ..).2 c))
    obtain ⟨δ, x⟩ := Option.isSome_iff_exists.1 (h.own _ _ _ _ _ o).2.2.1
    rw [(h.xD _ _ _ x).1]; rfl
  · obtain ⟨⟨hist, c, r⟩, o⟩ := Option.isSome_iff_exists.1 (h.vowed _ _ v)
    exact (h.used ..).1 (h.own _ _ _ _ _ o).2.1
theorem passes_act {b : Board ρ} (s : b.Sound) {a} (h : b.Passes bad a) (x) : (b.act bad i x).2.Passes bad a := by
  obtain ⟨δ, hδ, h⟩ := h
  have c (j) (hj : j ∈ honest bad a.2) : (b.act bad i x).2.counted a j = b.counted a j := by
    obtain ⟨σ, hσ, -⟩ := h j hj
    cases x <;> simp only [Board.act]
    · split
      · split_ifs with k
        · exact put_of_ne _ _ fun e => by rw [← e.1, ← e.2, show b.counted a j = _ from hσ] at k; simp at k
        · rfl
      · rfl
    · split_ifs <;> rfl
  refine ⟨δ, ?_, fun j hj => by rw [c j hj]; exact h j hj⟩
  have all (j) (hj : j ∈ honest bad a.2) : (b.counted a j).isSome := by
    obtain ⟨σ, hσ, -⟩ := h j hj; rw [show b.counted a j = _ from hσ]; rfl
  rw [Option.mem_def, Board.check, total, if_pos all] at hδ
  rw [Option.mem_def, Board.check, total, if_pos fun j hj => by rw [c j hj]; exact all j hj, ← hδ,
    sum_congr rfl fun j hj => by rw [act_vowed _ s (.inl ((s a j).1 (all j hj)))]]
theorem Told.act {loc cur} {b : Board ρ} {T T' : Table Γ} (h : Told bad loc cur b T) (s : b.Sound) (x) {l : Γ.Local}
    (hl : l.dead = (loc i).dead) (hT : ∀ k, (T' k).isSome → (T k).isSome ∨ k.2.1 ≠ .passed ∨ b.Passes bad k.2.2.2.2.1) :
    Told bad (update loc i l) cur (b.act bad i x).2 T' := by
  refine ⟨fun k m p => ?_, fun j e a m m' => passes_act s (h.2 j e a m m') x⟩
  rcases hT k m with m | m | m
  · refine (h.1 k m p).imp (passes_act s · x) fun d => ?_
    by_cases e : k.2.2.2.1 = i
    · rw [e, update_self, hl, ← e]; exact d
    · rwa [update_of_ne e]
  · exact absurd p m
  · exact .inl (passes_act s m x)
include hi in
theorem run_streams {β γ δ : Type} (g : List β → γ) (f : τ.Id → Γ.Stream → β) (x : τ.Id → Γ.Input) (l : List τ.Id) (s : Sim Γ)
    (b : Board ρ) {k : (γ × Sim Γ) × Board ρ → PMF δ} {P : δ → Prop}
    (hk : ∀ y T, Added bad i l x s.tags T → Likely (k ((y, { s with tags := T }), b)) P 0) :
    Likely ((lawWith (lookH bad) (s.run bad i (g <$> l.mapM fun j => f j <$> stream j (x j))) b).bind k) P 0 := by
  rw [law_run, lawWith_map, PMF.map_comp, PMF.bind_map]
  refine (streams_add hi f x l (s.net, s.tags)).bind0 fun r hr => ?_
  have := hk (g r.1) r.2.2 hr.2
  simpa only [comp_apply, hr.1] using this
theorem part_likely {M : Type} [AddCommGroup M] [Fintype M] (S : Finset τ.Id) (shown : τ.Id → Option M) {y : Looks ρ (Option M)}
    {b : Board ρ} {t} (hy : lawWith (lookH bad) y b = .pure (t, b)) : Likely (lawWith (lookH bad) (part bad i S shown y) b)
      (fun r => r.2 = b ∧ ((∀ j ∈ (honest bad S).erase i, (shown j).isSome) →
        r.1 = t.getD 0 - ∑ j ∈ (honest bad S).erase i, (shown j).getD 0)) 0 := by
  simp only [part]
  split_ifs with c
  · rw [lawWith_map, hy, PMF.pure_map]; exact .pure ⟨rfl, fun _ => rfl⟩
  · rw [lawWith_sample]; exact .map (.sure fun _ => ⟨rfl, fun k => absurd k c⟩)
theorem no_honest {T T' : Table Γ} {S : Finset τ.Id} {x : τ.Id → Γ.Input}
    (h : Added bad i (((S.filter bad).erase i).sort (· ≤ ·)) x T T') (k) (hk : (T' k).isSome) : (T k).isSome :=
  (h k hk).resolve_right fun ⟨_, hj, g, _⟩ => g (mem_filter.1 (mem_of_mem_erase ((mem_sort _).1 hj))).2
variable {S : Finset Γ.Fp} {s : IdealSt Γ} (h : Kept bad S s)
include h in
/-- An act that changes histories and heads alone. -/
theorem Kept.quiet {l : Γ.Local} {x} {b : Board ρ} (eb : b = (s.board.act bad i x).2) {T : Table Γ} (hl : l.sent = (s.sim.loc i).sent ∧ l.used = (s.sim.loc i).used ∧
      l.own = (s.sim.loc i).own ∧ l.got = (s.sim.loc i).got ∧ l.dead = (s.sim.loc i).dead)
    (hb : b.sent = s.board.sent ∧ b.vowed = s.board.vowed ∧ b.counted = s.board.counted ∧ b.used = s.board.used ∧
      b.offer = s.board.offer) (hT : ∀ k, (T k).isSome → (s.sim.tags k).isSome ∨
      k.2.1 = .passed ∧ s.board.Passes bad k.2.2.2.2.1) :
    Kept bad S ⟨{ s.sim with loc := update s.sim.loc i l, tags := T }, s.cur, b⟩ :=
  ⟨h.1.imp fun _ sh => sh.same ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩ ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩ (hb.2.2.2.2 ▸ sh.offer),
    h.2.1.same ⟨hl.2.2.1, hl.2.2.2.1, fun _ m => hl.2.2.2.2 ▸ m⟩ ⟨hb.2.1, hb.2.2.1⟩ (.refl h.2.1.apart) subset_rfl
      (fun k m => (hT k m).imp id fun p => .inl (by rw [p.1]; trivial)) fun j _ _ _ _ => .inl ⟨rfl, congrFun hb.2.2.2.2 j⟩,
    eb ▸ h.2.2.act h.1.choose_spec.sound x hl.2.2.2.2 fun k m => (hT k m).imp id fun p => .inr p.2⟩
include hi h in
theorem emit_likely (n : ℕ) (x : Act ρ ρ.V ρ.D) (ok : Allowed (s.cur i) (s.sim.loc i) x) :
    Likely (lawWith (lookH bad) (s.sim.emit bad i n ((s.cur i).getD .none) x.head) (s.board.act bad i x).2)
      (fun r => Kept bad S ⟨r.1.2, s.cur, r.2⟩) 0 := by
  obtain ⟨⟨w, sh⟩, su, tl⟩ := id h
  have still {y} {b : Board ρ} (eb : b = (s.board.act bad i y).2) (hb : b.sent = s.board.sent ∧ b.vowed = s.board.vowed ∧ b.counted = s.board.counted ∧
      b.used = s.board.used ∧ b.offer = s.board.offer) : Kept bad S ⟨s.sim, s.cur, b⟩ := by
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
      (b' := (s.board.act bad i (.send a x)).2) ⟨rfl, rfl, fun _ => id⟩ ⟨rfl, rfl⟩ (.refl su.apart) subset_rfl (fun k m => .inl (no_honest hT k m))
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
    obtain ⟨⟨e, he, hr⟩, g⟩ := ok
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
      hist := update (s.sim.loc i).hist n (hist ++ [.inl (listOf a.2 L)]) }) o g ho m.1 ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨⟨_, rel.2⟩, su.release sh o g he ho (by rw [rel.1]; exact ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ hm.2 fun k m' => ?_,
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
end Common.Channels
