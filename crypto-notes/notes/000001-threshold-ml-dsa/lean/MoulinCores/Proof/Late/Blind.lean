import MoulinCores.Proof.Late.BlindRel

/-! # The last simulation, call by call -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {key : Key} {s : Pub p} {T : Cells p} {arcs : Name → High}

variable (key) in
def BlindRel (t : Pub p × Cells p) (u : Seen p × (Name → High)) : Prop := u.1 = t.1.seen ∧ Blinded key t.1 t.2 u.2
variable (N key s T arcs) in
abbrev BlindStep (x : Ask p) : Prop := Coupled (fun r r' => r.1 = r'.1 ∧ BlindRel key r.2 r'.2) 1 0
  (onCells N key true atRounding never x (s, T)) (blindWith N key.pub (lateTest key) x (s.seen, arcs))

/-- A call with no ignored read, whose reply the right side draws from `l`. -/
theorem blindStep_of {x : Ask p} (al : s.seen.Allows N x) (pre : atRounding x s = pure ()) {l : PMF x.Reply}
    (right : blindWith N key.pub (lateTest key) x (s.seen, arcs) = l.map fun r => (r, s.seen.note x r, arcs))
    (c : Coupled (fun r r' => r.1 = r' ∧ Blinded key (s.note x r') r.2 arcs) 1 0 (lawWith (ro (Cell.law key)) (s.body key true x) T) l) :
    BlindStep N key s T arcs x := by
  have left : onCells N key true atRounding never x (s, T) =
      (lawWith (ro (Cell.law key)) (s.body key true x) T).map fun r => (r.1, s.note x r.1, r.2) := by
    rw [onCells_allowed N key _ _ _ T al, pre]
    refine (PMF.pure_bind _ _).trans (congrArg _ (funext fun r => ?_))
    exact PMF.pure_map ..
  unfold BlindStep
  rw [left, right]
  refine Coupled.map (c.mono ?_ le_rfl le_rfl)
  rintro r r' ⟨e, b⟩
  exact ⟨e, by rw [e]; rfl, by rw [e]; exact b⟩

/-- The blind vault on an allowed call other than a rounding. -/
theorem blind_plain {x : Ask p} {u : Seen p} (al : u.Allows N x) (hx : ∀ a J υ v, x ≠ .round a J υ v) (k : Public) :
    blind N k x (u, arcs) = (u.reply k arcs (fun a v => (modq ·.1) <$> given ((u.plan a).response (u.moves a))
      (Common.image k.1.2 · = u.coset k.2 a v)) x).map fun r => (r, u.note x r, arcs) := by
  unfold blind
  rw [if_pos al]
  cases x <;> first | exact absurd rfl (hx _ _ _ _) | exact PMF.pure_bind _ _

theorem coupled_sample {x : Ask p} (l : PMF x.Reply) (h : ∀ r, Blinded key (s.note x r) T arcs) :
    Coupled (fun r r' => r.1 = r' ∧ Blinded key (s.note x r') r.2 arcs) 1 0 (lawWith (ro (Cell.law key)) (sample l : OnCells p _) T) l := by
  have := coupled_maps (Rel := fun (r : x.Reply × Cells p) r' => r.1 = r' ∧ Blinded key (s.note x r') r.2 arcs) l (f := (·, T)) (g := id)
    fun r _ => ⟨rfl, h r⟩
  rwa [PMF.map_id] at this
theorem arc_read (h : Blinded key s T arcs) {a : Name} (t : s.seen.turn a ≠ none) :
    lawWith (ro (Cell.law key)) (s.arc a true) T = .pure (arcs a, T) := by
  rw [Pub.arc, lawWith_map, cell_some key (h.arc a t), PMF.pure_map]
theorem dither_read (h : Blinded key s T arcs) {a : Name} (t : T (.arc a) = some { w := arcs a }) (cs) :
    lawWith (ro (Cell.law key)) (s.dither a cs true) T = .pure (arcs a - s.gap a cs, T) := by
  rw [Pub.dither, lawWith_map, cell_some key t, PMF.pure_map]

theorem blind_round (h : Blinded key s T arcs) {a J υ v} (al : s.seen.Allows N (.round a J υ v)) :
    BlindStep N key s T arcs (.round a J υ v) := by
  have left : onCells N key true atRounding never (.round a J υ v) (s, T) =
      (unif High).map fun w => ((), s.note (.round a J υ v) (), update T (.arc a) (some { w })) := by
    rw [onCells_allowed N key _ _ _ T al, atRounding, touch_none key (h.noArc a al.2.2.1), Cell.law, PMF.map_comp, PMF.bind_map]
    refine congrArg _ (funext fun w => (PMF.pure_bind _ _).trans ?_)
    exact PMF.pure_map ..
  have right : blindWith N key.pub (lateTest key) (.round a J υ v) (s.seen, arcs) =
      (unif High).map fun w => ((), s.seen.note (.round a J υ v) (), update arcs a w) := by
    show blind N key.pub _ _ = _
    unfold blind
    rw [if_pos al]
    refine (PMF.bind_map _ _ _).trans (congrArg _ (funext fun w => ?_))
    exact PMF.pure_bind _ _
  unfold BlindStep
  rw [left, right]
  exact coupled_maps _ fun w _ => ⟨rfl, rfl, h.round al w⟩

theorem blind_spoilBlock (h : Blinded key s T arcs) {b} (al : s.seen.Allows N (.spoilBlock b)) :
    BlindStep N key s T arcs (.spoilBlock b) := by
  refine blindStep_of al rfl (blind_plain al (by simp) _) ?_
  have e : s.seen.reply key.pub arcs (fun _ _ => pure 0) (.spoilBlock b) = coreLaw ((s.seen.births b).getD default) := rfl
  have := coupled_maps (Rel := fun (r : (Vec 6 Fq × p.Coins) × Cells p) r' => r.1 = r' ∧ Blinded key (s.note (.spoilBlock b) r') r.2 arcs)
    (coreLaw ((s.seen.births b).getD default)) (f := fun c => (c, update T (s.blockCell b) (some { core := c }))) (g := id)
    fun c _ => ⟨rfl, h.spoilBlock al _ _⟩
  rw [PMF.map_id] at this
  rw [Pub.body, lawWith_map, cell_none key (z := s.blockCell b) (h.unread b al.2 _), Pub.blockCell, Cell.law, PMF.map_comp, PMF.map_comp]
  exact this

theorem blind_spoilDither (h : Blinded key s T arcs) {a} (al : s.seen.Allows N (.spoilDither a)) :
    BlindStep N key s T arcs (.spoilDither a) := by
  refine blindStep_of al rfl (blind_plain al (by simp) _) ?_
  have := coupled_maps (Rel := fun (r : Dither × Cells p) r' => r.1 = r' ∧ Blinded key (s.note (.spoilDither a) r') r.2 arcs)
    (unif Dither) (f := fun w => (w, update T (.dit a) (some { w }))) (g := id) fun c _ => ⟨rfl, h.spoilDither al _ _⟩
  rw [PMF.map_id] at this
  rw [Pub.body, lawWith_map, cell_none key (h.dit a al.2.1), Cell.law, PMF.map_comp, PMF.map_comp]
  exact this

theorem blind_low (h : Blinded key s T arcs) {a slots c} (al : s.seen.Allows N (.low a slots c)) :
    BlindStep N key s T arcs (.low a slots c) := by
  refine blindStep_of al rfl (blind_plain al (by simp) _) ?_
  have c1 := readAll_fresh (Cell.law key) (s.coreCell a) (· ∈ slots) {} T
    (fun i j _ _ e => congrArg Prod.snd (Cell.core.inj e).1) fun b hb => h.unread _ (al.2.2 b hb) _
  have c2 := coupled_blocks key (· ∈ slots) (fun b => ((s.seen.plan a).born b, b))
    (fun b => (s.seen.births ((s.seen.plan a).born b, b)).getD default)
    ((fun i => 16 * p.moved (s.grid a).1 i) - 16 * scale c (modq key.2.2))
  rw [Pub.body, lawWith_map]
  refine Coupled.map (((c1.trans c2).mono ?_ (by simp) (by simp)))
  rintro ⟨cs, T'⟩ ψ ⟨_, ⟨rfl, h1, h2⟩, h3⟩
  have e : onSlots slots (s.low key a cs c) = onSlots slots ψ := funext fun i => by
    unfold onSlots; split_ifs with hi
    · rw [← h3 i hi]; simp only [Pub.low, Pi.sub_apply]; ring
    · rfl
  exact ⟨e, e ▸ h.low al h1 h2⟩

theorem blind_check (ok : p.Ok) (short : size key.2.2 ≤ 4) (h : Blinded key s T arcs) {a v} (al : s.seen.Allows N (.check a v)) :
    BlindStep N key s T arcs (.check a v) := by
  refine blindStep_of al rfl (blind_plain al (by simp) _) ?_
  rw [Pub.body, lawWith_seq, arc_read h (h.turned al), PMF.pure_bind, lawWith_seq, cores_drawn key (h.drawn al), PMF.pure_bind,
    lawWith_seq, dither_read h (h.arc a (h.turned al)), PMF.pure_bind]
  refine Coupled.pure ⟨?_, { h with sound := h.sound.note al _ }⟩
  simp only [h.low_eq al]
  split_ifs with ins
  · rw [h.dither_eq al ok short ins]
  · rfl

theorem blind_truth (h : Blinded key s T arcs) {a v} (al : s.seen.Allows N (.truth a v)) : BlindStep N key s T arcs (.truth a v) := by
  refine blindStep_of al rfl (blind_plain al (by simp) _) ?_
  rw [Pub.body, lawWith_seq, arc_read h (h.turned al.1), PMF.pure_bind, lawWith_seq, cores_drawn key (h.drawn al.1), PMF.pure_bind]
  refine Coupled.pure ⟨?_, h.truth al⟩
  simp only [h.low_eq al.1]

/-- The image of the summed noise, from opened values. -/
theorem coset_eq (ok : p.Ok) (short : size key.2.2 ≤ 4) (h : Blinded key s T arcs) {a v} (al : s.seen.Allows N (.verdict a v)) :
    s.seen.coset key.pub.2 a v = (s.base a - fun i => (Dither.modq (arcs a - s.gap a (s.held T a)) i - Pub.residue (s.held T a) i) * 16⁻¹) +
      key.1.2.app (modq (scale v.chal key.2.1)) := by
  obtain ⟨e1, e2, -⟩ := h.agreed a v al.1
  have all := (h.sound.agreed a v al.1).1
  rw [h.dither_eq all ok short (e2 ▸ al.2.2.1), Seen.coset, e1, e2, (h.sound.rounded a (h.turned all)).2.2, modq_scale, app_scale]
  generalize ditherOf _ _ _ = U
  rw [← h.low_eq all, Key.pub, Common.image, scale_add]
  funext i
  have : (16 : Fq) * 16⁻¹ = 1 := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime 16 q).2 (by norm_num))
  simp only [Pub.low, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply]
  linear_combination (p.moved (s.grid a).1 i - scale v.chal (modq key.2.2) i) * this

theorem blind_verdict (ok : p.Ok) (short : size key.2.2 ≤ 4) (h : Blinded key s T arcs) {a v} (al : s.seen.Allows N (.verdict a v)) :
    BlindStep N key s T arcs (.verdict a v) := by
  refine blindStep_of al rfl (l := lateTest key s.seen a v) (if_pos al) ?_
  have m := (h.agreed a v al.1).2.2
  have all := (h.sound.agreed a v al.1).1
  have fresh := al.2.2.2.1
  rw [Pub.body, lawWith_seq, cell_none key (z := s.xCell a) (h.x _ fresh), Pub.xCell, Cell.law, PMF.map_comp, PMF.bind_map, lateTest,
    trueTest]
  simp only [pmf_bind, PMF.bind_bind]
  refine coupled_binds _ fun x _ => ?_
  have c0 : update T (.x (s.seen.plan a).nonce) (some { x }) (.coin v.kit) = none :=
    (update_of_ne (by simp) _ _).trans (h.coin _ fun b c D e => h.sound.once _ _ _ _ _ _ _ e m ▸ fresh)
  simp only [comp_apply]
  rw [lawWith_seq, cell_none key c0, Cell.law, PMF.map_comp, PMF.bind_map]
  refine coupled_binds _ fun E _ => ?_
  simp only [comp_apply]
  set T' := update (update T (.x (s.seen.plan a).nonce) (some { x })) (.coin v.kit) (some { n := E }) with hT
  have off (y) (h1 : y ≠ s.xCell a) (h2 : y ≠ .coin v.kit) : T' y = T y := (update_of_ne h2 _ _).trans (update_of_ne h1 _ _)
  have core (b) : T' (s.coreCell a b) = T (s.coreCell a b) :=
    off _ (by simp [Pub.coreCell, Pub.blockCell, Pub.xCell]) (by simp [Pub.coreCell, Pub.blockCell])
  rw [lawWith_seq, Pub.hidden, show lawWith (ro (Cell.law key)) (pure _ : OnCells p Fp) T' = .pure (_, T') from rfl, PMF.pure_bind]
  by_cases pass : (Kit.mk (s.known v.kit) (v.mask - s.stat key a x v.chal - ∑ U, s.known v.kit U) E).Passes p.k v.mask
  · have n0 (U cs) : T' (s.noiseCell a x U cs) = none :=
      (off _ (by simp [Pub.noiseCell, Pub.xCell]) (by simp [Pub.noiseCell])).trans (h.noi a (fun _ => fresh) ..)
    have held : s.held T' a = s.held T a := funext fun b => by rw [Pub.held, core]; rfl
    have a0 : T' (.arc a) = some { w := arcs a } := (off _ (by simp [Pub.xCell]) (by simp)).trans (h.arc a (h.turned all))
    rw [if_pos pass, if_pos (by exact pass), lawWith_seq, cores_drawn key (T := T') fun b => (core b).trans_ne (h.drawn all b), PMF.pure_bind, lawWith_seq,
      Pub.dither, lawWith_map, cell_some key a0, PMF.pure_map, PMF.pure_bind, lawWith_seq, cell_none key (n0 _ _), Pub.noiseCell, Cell.law,
      PMF.map_comp, PMF.bind_map, noiseLaw, PMF.bind_bind, PMF.monad_map_eq_map, PMF.bind_map]
    refine coupled_binds _ fun z _ => ?_
    simp only [comp_apply, Seen.finish]
    rw [coset_eq ok short h al, show key.pub.1.2 = key.1.2 from rfl, coset_shift ok (h.wide a (h.sound.plan_of_turn (h.turned all))), PMF.monad_map_eq_map, PMF.map_comp, held]
    refine coupled_maps _ fun y _ => ⟨rfl, h.verdict al _ fun y h1 h2 h3 => ?_⟩
    exact (update_of_ne (h3 _ _ _ _) _ _).trans (off y h1 h2)
  · rw [if_neg pass, if_neg (by exact pass)]
    refine (PMF.pure_bind _ _).symm ▸ Coupled.pure ⟨rfl, h.verdict al _ fun y h1 h2 _ => off y h1 h2⟩

theorem blinds : Blinds := fun p N key ok short => by
  refine Sim.under (Rel := BlindRel key) ?_ ⟨rfl, blinded_start⟩
  rintro x ⟨s, T⟩ ⟨_, arcs⟩ ⟨rfl, h⟩
  by_cases al : s.seen.Allows N x
  swap
  · have right : blindWith N key.pub (lateTest key) x (s.seen, arcs) = .pure (x.refuse, s.seen, arcs) := by
      cases x <;> exact if_neg al
    rw [onCells_refused N key _ _ _ T al, right]
    exact Coupled.pure ⟨rfl, rfl, h⟩
  cases x with
  | key => exact blindStep_of al rfl (blind_plain al (by simp) _) (Coupled.pure ⟨rfl, { h with sound := h.sound.note al _ }⟩)
  | nonce n known =>
    exact blindStep_of al rfl (blind_plain al (by simp) _) (coupled_sample _ fun r => { h with sound := h.sound.note al r })
  | kit κ known => exact blindStep_of al rfl (blind_plain al (by simp) _) (Coupled.pure ⟨rfl, { h with sound := h.sound.note al _ }⟩)
  | block b v => exact blindStep_of al rfl (blind_plain al (by simp) _) (Coupled.pure ⟨rfl, h.block al⟩)
  | start a π => exact blindStep_of al rfl (blind_plain al (by simp) _) (Coupled.pure ⟨rfl, h.start al⟩)
  | enter a j R u =>
    exact blindStep_of al rfl (blind_plain al (by simp) _) (coupled_sample _ fun r => { h with sound := h.sound.note al r })
  | round a J υ v => exact blind_round h al
  | spoilBlock b => exact blind_spoilBlock h al
  | spoilDither a => exact blind_spoilDither h al
  | top a slots =>
    refine blindStep_of al rfl (blind_plain al (by simp) _) ?_
    rw [Pub.body, lawWith_map, arc_read h al.1, PMF.pure_map]
    exact Coupled.pure ⟨rfl, { h with sound := h.sound.note al _ }⟩
  | settle a msg =>
    refine blindStep_of al rfl (blind_plain al (by simp) _) ?_
    rw [Pub.body, arc_read h al.1.1]
    exact Coupled.pure ⟨rfl, { h with sound := h.sound.note al _ }⟩
  | low a slots c => exact blind_low h al
  | mask a v => exact blindStep_of al rfl (blind_plain al (by simp) _) (coupled_sample _ fun r => h.mask al r)
  | check a v => exact blind_check ok short h al
  | truth a v => exact blind_truth h al
  | verdict a v => exact blind_verdict ok short h al

end MoulinCores.Late
