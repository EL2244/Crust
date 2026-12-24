import MoulinTables.Proof.Engine.Rules.Places

/-! # The program of a batch has its shape, and its gates take the values of their circuits -/
noncomputable section
namespace MoulinTables.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Frame Frame.Order
open MoulinCores.Run (Lin Quad Circuit val total drawn const times lin quad squared)
open MoulinCores.Circuits (Bit number square root lifted Roots weighed)
open MoulinCores.Run.Wired (Closed In all_left all_right all_squared closed_placed words_respects wire_plus)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-! ## The written wires, for a property that sums, constants and all maps keep -/
section Written
variable {view : F.Values → F.Values} {T : {k : Kind p.Party F.R.Slot} → (F.setting C C').Wire k → Prop} (hT : Closed (G := F.setting C C') view T)
  (hm : ∀ {k k' : Kind p.Party F.R.Slot} {w : (F.setting C C').Wire k} (m : k.Map k'), T w → T (w.map fun _ => m))
include hT
theorem all_upWire {r : F.Root} (hr : T (rootWire r)) (hv : ∀ e, view e (.square r) = e (.square r)) :
    In (G := F.setting C C') (slotOf r.item) T (upWire r) :=
  hT.times (words_respects F.words _) (fun e => by rw [hv]) (hT.plus ⟨hr, rfl⟩ (hT.const fun e => by rw [hv]))
theorem all_bitWire {l : F.Lifted} (hr : T (rootWire (.mask l))) (hv : ∀ e, view e (.square (.mask l)) = e (.square (.mask l)))
    (hl : ∀ e, view e (.lifted l) = e (.lifted l)) : In (G := F.setting C C') (slotOf l.item) T (bitWire l) :=
  hT.plus (hT.const fun e => by simp only [hl]) (hT.times (words_respects F.words _) (fun e => by simp only [hl]) (all_upWire hT hr hv))
include hm
omit hT in
theorem all_scaleTo {s} {m : Fin 22} (n c) {w : F.Line C C' (.ring m)} (hw : In (G := F.setting C C') s T w) :
    In (G := F.setting C C') s T (scaleTo n c w) := ⟨hm _ hw.1, hw.2⟩
theorem all_nonceWire {a : F.Index} (hr : ∀ r : F.Root, r.item = (true, a) → T (rootWire r))
    (hv : ∀ e, (∀ r : F.Root, r.item = (true, a) → view e (.square r) = e (.square r)) ∧
      ∀ l : F.Lifted, l.item = (true, a) → view e (.lifted l) = e (.lifted l)) (n c i) :
    In (G := F.setting C C') (F.nonceSlot a) T (nonceWire a n c i) := by
  rcases i with i | i <;> refine hT.total fun y hy => ?_ <;> rcases List.mem_cons.1 hy with rfl | hy
  · exact all_scaleTo hm _ _ (all_upWire hT (hr _ rfl) fun e => (hv e).1 _ rfl)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact all_scaleTo hm _ _ (all_bitWire hT (hr _ rfl) (fun e => (hv e).1 _ rfl) fun e => (hv e).2 _ rfl)
  · exact all_scaleTo hm _ _ (all_upWire hT (hr _ rfl) fun e => (hv e).1 _ rfl)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact all_scaleTo hm _ _ (all_bitWire hT (hr _ rfl) (fun e => (hv e).1 _ rfl) fun e => (hv e).2 _ rfl)
theorem all_coverProds {a : F.Index} (hr : ∀ r : F.Root, r.item = (true, a) → T (rootWire r))
    (hv : ∀ e, (∀ r : F.Root, r.item = (true, a) → view e (.square r) = e (.square r)) ∧
      ∀ l : F.Lifted, l.item = (true, a) → view e (.lifted l) = e (.lifted l))
    (hl : ∀ l, T (Wire.last (G := F.setting C C') (.ring 16) l)) (c) : ∀ t ∈ (coverForm (C := C) (C' := C') a c).prods,
    In (G := F.setting C C') (F.nonceSlot a) T t.1 ∧ In (G := F.setting C C') (F.nonceSlot a) T t.2 := by
  simp only [coverForm, List.forall_mem_append, List.forall_mem_map]
  exact ⟨fun i _ => ⟨hT.times (words_respects F.words _) (fun _ => rfl) ⟨hl _, rfl⟩, all_nonceWire hT hm hr hv _ _ _⟩,
    fun i _ => ⟨hT.times (words_respects F.words _) (fun _ => rfl) ⟨hl _, rfl⟩, all_nonceWire hT hm hr hv _ _ _⟩⟩
end Written

section Placed
variable {b : Prop}
theorem placed_draw (s k g) : In (G := F.setting C C') s ((o.program L).Placed b) (draw s k g) := ⟨placed_family _ _ _ _, rfl⟩
theorem placed_heldAt (x) : In (G := F.setting C C') (slotOf x.item) ((o.program L).Placed b) (held x) := ⟨placed_held _ _ _ _ _, rfl⟩
theorem placed_wide (a : F.Index) (i v) : In (G := F.setting C C') (F.nonceSlot a) ((o.program L).Placed b) (wideWire a i v) := by
  rcases v with (_ | _) | x
  exacts [placed_draw _ .bit _, placed_draw _ .bit _, placed_heldAt (.wide a i x)]
theorem placed_narrow (a : F.Index) (i v) : In (G := F.setting C C') (F.nonceSlot a) ((o.program L).Placed b) (narrowWire a i v) := by
  rcases v with (_ | _) | x
  exacts [placed_draw _ .bit _, placed_draw _ .bit _, placed_heldAt (.narrow a i x)]
theorem placed_toss (a : F.Index) (v) : In (G := F.setting C C') (F.kitSlot a) ((o.program L).Placed b) (tossWire a v) := by
  rcases v with _ | x
  exacts [placed_draw _ .bit _, placed_heldAt (.toss a x)]
theorem placed_cells (a : F.Index) (v) : In (G := F.setting C C') (F.kitSlot a) ((o.program L).Placed b) (cellsWire a v) := by
  rcases v with (_ | _) | x
  exacts [placed_draw _ .bit _, (closed_placed _ b).lin (fun _ => rfl) (Lin.reads_all _) fun v _ => placed_toss a v, placed_heldAt (.cells a x)]
theorem placed_lifted (l) : (liftedForm l).All (In (G := F.setting C C') (slotOf l.item) ((o.program L).Placed b)) := by
  rcases l with ⟨a, i, c⟩ | ⟨a, i, c⟩ | ⟨a, c⟩
  exacts [(closed_placed _ b).quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_wide a i v,
    (closed_placed _ b).quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_narrow a i v,
    (closed_placed _ b).quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_toss a v]
theorem placed_mapped {k k' : Kind p.Party F.R.Slot} {w : (F.setting C C').Wire k} (m : k.Map k') (h : (o.program L).Placed b w) :
    (o.program L).Placed b (w.map fun _ => m) := placed_map _ h _
end Placed

/-- The wires of a kept or open place are placed, and lie in the slot of the place. -/
theorem form_in {x S φ} (h : (o.program L).role x = .kept S φ ∨ ∃ how, (o.program L).role x = .opened S φ how) :
    φ.All (In (G := F.setting C C') (slotOf x.item) ((o.program L).Placed ((o.program L).Sealed ∧ ¬ (o.program L).Opens x .fixed))) := by
  have hx : o.Has x.item := has_of_role (L := L) fun z => by rcases h with h | ⟨_, h⟩ <;> cases z.symm.trans h
  have cl {b} := closed_placed (o.program L) b
  cases x with
  | square r => rw [role_square hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h; exact all_squared (placed_draw _ _ _)
  | wide a i x =>
    rw [role_wide hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_wide a i v
  | narrow a i x =>
    rw [role_narrow hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_narrow a i v
  | toss a x =>
    rw [role_toss hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_toss a v
  | cells a x =>
    rw [role_cells hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_cells a v
  | lifted l =>
    rw [role_lifted hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact ⟨(placed_lifted l).1, fun w hw => (List.mem_cons.1 hw).elim (· ▸ placed_draw _ .bit _) ((placed_lifted l).2 w)⟩
  | cover a c =>
    rw [role_cover hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    have := all_coverProds (a := a) cl placed_mapped (fun _ _ => (placed_draw _ _ _).1) (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ => placed_last (o.program L) (b := (o.program L).Sealed ∧ ¬ (o.program L).Opens (.cover a c) .fixed)
        ⟨sealed, fun z => nomatch (opens_fixed.1 z).2⟩ ⟨Nat.zero_lt_of_lt hx, rfl⟩) c
    refine ⟨fun t ht => ⟨(this t ht).1, (this t ht).2, (this t ht).1.2.trans (this t ht).2.2.symm⟩, fun y hy => ?_⟩
    cases List.mem_singleton.1 hy; exact cl.times (words_respects F.words _) (fun _ => rfl) (placed_draw _ _ _)
  | difference a =>
    rw [role_difference hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    refine ⟨nofun, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact placed_draw _ _ _
    · rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      · exact all_scaleTo placed_mapped _ _ (all_upWire cl (placed_draw _ _ _).1 fun _ => rfl)
      · exact all_scaleTo placed_mapped _ _ (all_bitWire cl (placed_draw _ _ _).1 (fun _ => rfl) fun _ => rfl)
theorem packs_of {x b} (hc : (o.program L).Checked x) (hr : (o.program L).round x = (o.program L).when (.bundle b)) :
    (o.program L).Packs x b := by
  unfold Program.Packs
  rcases hc with ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩
  · have := all_right (form_in (.inl e)); rw [e]; exact ⟨hr, this⟩
  · have := all_right (form_in (.inr ⟨how, e⟩)); rw [e]; exact ⟨hr, this⟩
/-- A ring with rows is one of the two that the batch names. -/
theorem into_mem {s c} (h : ((o.program L).into s c).isSome) : c = .two ∨ c = .more L.small := by
  rcases c with _ | m | _ | _
  exacts [.inl rfl, m.elim, .inr (by cases s <;> cases z : L.small <;> simp [Order.program, z] at h ⊢),
    .inr (by cases s <;> cases z : L.small <;> simp [Order.program, z] at h ⊢)]
theorem placed_out (s y u) (hu : (o.program L).out s y = some u) :
    (o.program L).Placed False u.wire ∧ ∀ j ∈ u.knows, (o.program L).Known j u.wire := by
  have cl := closed_placed (o.program L) False
  have own {s k l g} : (o.program L).Placed False (owned s k l g) ∧ ∀ j ∈ ({l} : Finset p.Party), (o.program L).Known j (owned s k l g) :=
    ⟨placed_family _ _ _ _, fun j hj => mem_singleton.1 hj ▸ known_known _ _ _⟩
  change o.out s y = some u at hu
  rcases s with _ | n | _ | s | _ | _ | _ | _
  · obtain ⟨a, j⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    exact ⟨(cl.lin (fun _ => rfl) (Lin.reads_all _) fun v _ => placed_cells a v).1, nofun⟩
  · obtain ⟨a, i⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    exact ⟨(all_nonceWire cl placed_mapped (fun _ _ => (placed_draw _ _ _).1) (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) _ _ _).1, nofun⟩
  · obtain ⟨a, i⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    exact ⟨(placed_draw _ .zero _).1, nofun⟩
  · obtain ⟨a, i⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    exact ⟨(placed_draw _ (.lane s) _).1, nofun⟩
  · rcases y with ⟨a, _ | c⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu <;> cases hu <;>
      exact ⟨(cl.plus (placed_draw _ .wide _) (cl.const fun _ => rfl)).1, nofun⟩
  · obtain ⟨a, l, b⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    exact own
  · obtain ⟨a, x⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    split
    exacts [own, ⟨(placed_draw _ .toss _).1, nofun⟩]
  · obtain ⟨a, l, b⟩ := y
    simp only [Order.out] at hu; split_ifs at hu <;> cases hu
    exacts [⟨(placed_draw _ .guard _).1, nofun⟩, own]

variable (hF : F.Ok)
include hF
theorem round_in (x : F.Spot) : 1 ≤ x.round ∧ x.round ≤ F.depth := by
  have c := hF.circuits
  unfold Frame.depth
  rcases x with _ | ⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩ | ⟨_, x⟩ | (_ | _ | _) | _ | _
  · simp only [Spot.round]; omega
  · have := c.1.1 x; simp only [Spot.round]; omega
  · have := c.2.1.1 x; simp only [Spot.round]; omega
  · have := c.2.2.layered.1 x; simp only [Spot.round]; omega
  · have := c.2.2.layered.2 x; simp only [Spot.round]; omega
  all_goals simp only [Spot.round]; omega
theorem fitted (panel : ∀ x S φ, ((o.program L).role x = .kept S φ ∨ ∃ how, (o.program L).role x = .opened S φ how) → (o.program L).Panel S φ)
    (checks : ∀ x, (o.program L).Checked x → (o.program L).Checks x.sort) (x) : (o.program L).Fitted x := by
  unfold Program.Fitted
  by_cases hx : o.Has x.item
  swap
  · rw [role_idle hx]; exact round_idle hx
  have r : 1 ≤ (o.program L).round x := (round_in hF x).1.trans_eq (round_has hx).symm
  have kept {S φ} (e : (o.program L).role x = .kept S φ) :=
    And.intro r (And.intro (panel _ _ _ (.inl e)) (And.intro (all_left (form_in (.inl e))) (checks x (.inl ⟨_, _, e⟩))))
  have opened {S φ how} (e : (o.program L).role x = .opened S φ how) :=
    And.intro r (And.intro (panel _ _ _ (.inr ⟨_, e⟩)) (And.intro (all_left (form_in (.inr ⟨_, e⟩))) (checks x (.inr ⟨_, _, _, e⟩))))
  cases x with
  | square r => have := opened (role_square hx); rwa [role_square hx]
  | wide a i x => have := kept (role_wide hx); rwa [role_wide hx]
  | narrow a i x => have := kept (role_narrow hx); rwa [role_narrow hx]
  | toss a x => have := kept (role_toss hx); rwa [role_toss hx]
  | cells a x => have := kept (role_cells hx); rwa [role_cells hx]
  | lifted l => have := opened (role_lifted hx); rwa [role_lifted hx]
  | cover a c => have := opened (role_cover hx); rwa [role_cover hx]
  | difference a => have := opened (role_difference hx); rwa [role_difference hx]
/-- **The shape.** -/
theorem shape {X : F.Rules C C'} (hX : X.Ok) (ho : o.Fits) : (o.program (X.layout o)).Shape X.profile where
  preparers := ⟨subset_rfl, hF.preparers⟩
  places x := ⟨fitted hF (hX o ho).1 (hX o ho).2.2.2.2.2.2.2.2.2.1 x, by
    by_cases hx : o.Has x.item
    exacts [(round_has hx).trans_le (round_in hF x).2, (round_idle hx).trans_le (Nat.zero_le _)]⟩
  depth := by change 1 ≤ F.depth; unfold Frame.depth; omega
  claims c := c.elim
  outputs := placed_out
  link hl := (not_linked hl).elim
  dealers _ hj := absurd hj (notMem_empty _)
  sides ι := ι.1.elim
  wide := (hX o ho).2.1
  narrow := (hX o ho).2.2.1
  rowed _ _ _ := mem_univ _
  lines := (hX o ho).2.2.2.1
  blocks c := ⟨((hX o ho).2.2.2.2.1 c).1, ((hX o ho).2.2.2.2.1 c).2, fun _ => mem_univ _⟩
  folds := (hX o ho).2.2.2.2.2.1
  packs x b h := let ⟨s, c, r⟩ := (hX o ho).2.2.2.2.2.2.2.1 x b h; ⟨s, packs_of c r⟩
  fair := (hX o ho).2.2.2.2.2.2.2.2.1
  rings R e := by
    cases e
    refine ⟨insert_nonempty _ _, subset_univ _, fun c h => ?_⟩
    have : c = .two ∨ c = .more (X.layout o).small := by
      rcases h with ⟨s, h⟩ | h | h
      · exact into_mem h
      · rcases c with _ | m | b
        exacts [.inl rfl, m.elim, .inr (congrArg _ (by_contra fun z => (hX o ho).2.2.2.2.2.2.2.2.2.2 (Bool.eq_not.2 z ▸ h)))]
      · exact (not_linked h.1).elim
    simpa using this

/-! ## Gates on a true run -/
variable {h : (F.setting C C').Hand} {x : p.Party → Unit} {named : F.Values} {r : ℕ}
/-- The run through round `r`. -/
abbrev run (o : F.Order) (L : F.Layout C C') (h : (F.setting C C').Hand) (x : p.Party → Unit) (named : F.Values) (r : ℕ) : F.Values :=
  (o.program L).run h x named r
/-- A place in use that has run holds its true reply. -/
theorem run_true {y} (hy : o.Has y.item) (hr : y.round ≤ r) : run o L h x named r y = (o.program L).truth h x (run o L h x named r) y :=
  run_formed _ h x named ((round_has hy).symm ▸ (round_in hF y).1) ((round_has hy).symm ▸ hr) (formed_has hy)
omit hF in
theorem keptAt_prior {y z : F.Spot} (hy : o.Has y.item) (hr : y.round < z.round) (e : F.Values) :
    keptAt h.t (prior o L z e) y = keptAt h.t e y := by rw [keptAt, keptAt, prior, before_has hy hr]
theorem wide_run {a} (ha : o.Has (true, a)) (hr : F.wide.gates.depth ≤ r) (i) :
    wideBits h.t (run o L h x named r) a i = F.wide.gates.wires () fun v => wideBits h.t 0 a i (.inl v) := by
  have hc := hF.circuits.1.1
  refine Circuit.solves hc () _ _ (fun v => by cases v <;> rfl) fun g => ?_
  have := run_true hF (L := L) (h := h) (x := x) (named := named) (y := .wide a i g) ha ((hc g).2.1.trans hr)
  rw [truth_wide h x _ ha] at this
  refine (show keptAt h.t _ (.wide a i g) = _ by rw [keptAt, this, add_sub_cancel]).trans (Quad.value_congr (hc g).2.2 () ?_)
  rintro ((_ | v) | v) hv
  exacts [rfl, rfl, keptAt_prior (y := .wide a i v) (z := .wide a i g) ha hv _]
theorem narrow_run {a} (ha : o.Has (true, a)) (hr : F.narrow.gates.depth ≤ r) (i) :
    narrowBits h.t (run o L h x named r) a i = F.narrow.gates.wires () fun v => narrowBits h.t 0 a i (.inl v) := by
  have hc := hF.circuits.2.1.1
  refine Circuit.solves hc () _ _ (fun v => by cases v <;> rfl) fun g => ?_
  have := run_true hF (L := L) (h := h) (x := x) (named := named) (y := .narrow a i g) ha ((hc g).2.1.trans hr)
  rw [truth_narrow h x _ ha] at this
  refine (show keptAt h.t _ (.narrow a i g) = _ by rw [keptAt, this, add_sub_cancel]).trans (Quad.value_congr (hc g).2.2 () ?_)
  rintro ((_ | v) | v) hv
  exacts [rfl, rfl, keptAt_prior (y := .narrow a i v) (z := .narrow a i g) ha hv _]
theorem toss_run {a} (ha : o.Has (false, a)) (hr : F.kit.toss.depth ≤ r) :
    tossBits h.t (run o L h x named r) a = F.kit.toss.wires () fun b => tot h.t (·.1.coin a b) := by
  have hc := hF.circuits.2.2.layered.1
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun g => ?_
  have := run_true hF (L := L) (h := h) (x := x) (named := named) (y := .toss a g) ha ((hc g).2.1.trans hr)
  rw [truth_toss h x _ ha] at this
  refine (show keptAt h.t _ (.toss a g) = _ by rw [keptAt, this, add_sub_cancel]).trans (Quad.value_congr (hc g).2.2 () ?_)
  rintro (v | v) hv
  exacts [rfl, keptAt_prior (y := .toss a v) (z := .toss a g) ha hv _]
theorem wideBits_prior {a} (ha : o.Has (true, a)) {z} (hz : F.wide.gates.depth < z.round) (e i) :
    wideBits h.t (prior o L z e) a i = wideBits h.t e a i := funext fun
  | .inl none | .inl (some _) => rfl
  | .inr g => keptAt_prior (y := .wide a i g) ha ((hF.circuits.1.1 g).2.1.trans_lt hz) _
theorem narrowBits_prior {a} (ha : o.Has (true, a)) {z} (hz : F.narrow.gates.depth < z.round) (e i) :
    narrowBits h.t (prior o L z e) a i = narrowBits h.t e a i := funext fun
  | .inl none | .inl (some _) => rfl
  | .inr g => keptAt_prior (y := .narrow a i g) ha ((hF.circuits.2.1.1 g).2.1.trans_lt hz) _
theorem tossBits_prior {a} (ha : o.Has (false, a)) {z} (hz : F.kit.toss.depth < z.round) (e) :
    tossBits h.t (prior o L z e) a = tossBits h.t e a := funext fun
  | .inl _ => rfl
  | .inr g => keptAt_prior (y := .toss a g) ha ((hF.circuits.2.2.layered.1 g).2.1.trans_lt hz) _
theorem cells_run {a} (ha : o.Has (false, a)) (hr : F.kit.toss.depth + F.kit.cells.depth ≤ r) :
    cellsBits h.t (run o L h x named r) a = F.kit.cells.wires () (Sum.elim
      (fun b => parity (rootAt h.t (.cell a ⟨15 + b.val, Nat.add_lt_add_left b.2 15⟩))) (F.kit.aboveBits fun b => tot h.t (·.1.coin a b))) := by
  have hc := hF.circuits.2.2.layered.2
  refine Circuit.solves hc _ _ _ (fun v => ?_) fun g => ?_
  · rcases v with b | b
    · rfl
    · exact congrArg ((F.kit.above b).value ()) (toss_run hF ha (by omega))
  have h1 := (hc g).1; have h2 := (hc g).2.1
  have := run_true hF (L := L) (h := h) (x := x) (named := named) (r := r) (y := .cells a g) ha (show _ + _ ≤ r by omega)
  rw [truth_cells h x _ ha] at this
  refine (show keptAt h.t _ (.cells a g) = _ by rw [keptAt, this, add_sub_cancel]).trans (Quad.value_congr (hc g).2.2 _ ?_)
  rintro ((v | v) | v) hv
  · rfl
  · exact congrArg ((F.kit.above v).value ()) (tossBits_prior hF (z := .cells a g) ha (show _ < _ + _ by omega) _)
  · exact keptAt_prior (y := .cells a v) (z := .cells a g) ha (Nat.add_lt_add_left hv _) _
/-- The bit under a lifted mask reads the gates of earlier rounds. -/
theorem liftedBit_prior {l} (hl : o.Has (Lifted.item l)) (e) : liftedBit h.t (prior o L (.lifted l) e) l = liftedBit h.t e l := by
  rcases l with ⟨a, i, b⟩ | ⟨a, i, b⟩ | ⟨a, b⟩
  exacts [congrArg ((F.wide.out b).value ()) (wideBits_prior hF (z := .lifted (.wide a i b)) hl (Nat.lt_succ_self _) e i), congrArg ((F.narrow.out b).value ()) (narrowBits_prior hF (z := .lifted (.narrow a i b)) hl (Nat.lt_succ_self _) e i),
    congrArg ((F.kit.low b).value ()) (tossBits_prior hF (z := .lifted (.low a b)) hl (Nat.lt_succ_self _) e)]

end MoulinTables.Run.Wired
