import MoulinTables.Proof.Two.Engine.Values.Wires
import MoulinCores.Proof.Circuits.Kit

/-! # Open places, public values and outputs on a true run -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain
open _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores.Run (Lin Quad Circuit quad lin squared)
open MoulinCores.Run.Wired (wire_const wire_draw_none wire_plus lin_value quad_value truth_kept truth_opened)
open MoulinCores.Circuits (Bit number number_lt number_eq number_fun low_add low_lt)
namespace Worth
/-- The top bits of 22. -/
theorem number_top (r : Row) (β : Fin 22 → Bit) : number β / 2 ^ r.lowBits = number fun b : Fin r.cellBits => β (r.topBit b) := by
  have e : (fun b : Fin r.cellBits => β (r.topBit b)) = fun b : Fin r.cellBits => MoulinCores.Circuits.pad β (r.lowBits + b.val) :=
    funext fun b => by rw [MoulinCores.Circuits.pad, dif_pos (show r.lowBits + b.val < 22 from (r.topBit b).2)]; rfl
  rw [e, number_fun fun l => MoulinCores.Circuits.pad β (r.lowBits + l), number_eq,
    (congrArg (MoulinCores.Circuits.low (MoulinCores.Circuits.pad β)) r.low_add_cell.symm).trans (low_add _ r.lowBits r.cellBits),
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (low_lt _ _), zero_add]
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}
  {h : (F.setting C C').Hand} {x : p.Party → Unit} {named : F.Values} {r : ℕ} {s : Pair}

/-! ## Roles and rounds -/
/-- The place is open. -/
def Shows : F.Spot → Prop | .square _ | .lifted _ | .cover .. | .difference _ | .gram .. => True | _ => False
theorem role_idle {y} (hy : ¬ o.Has y.index) : (o.program L).role y = .idle := if_neg hy
theorem role_of {y} (hy : o.Has y.index) :
    (Shows y ∧ ∃ φ how, (o.program L).role y = .opened (L.panel y) φ how) ∨ (¬ Shows y ∧ ∃ φ, (o.program L).role y = .kept (L.panel y) φ) := by
  cases y
  all_goals first | exact .inl ⟨trivial, _, _, if_pos hy⟩ | exact .inr ⟨id, _, if_pos hy⟩
theorem round_uses {y} (hy : o.Has y.index) : (o.program L).round y = y.round := if_pos hy
theorem formed {y} (hy : o.Has y.index) : (o.program L).Formed y := by
  unfold Program.Formed
  rcases role_of (L := L) hy with ⟨-, _, _, e⟩ | ⟨-, _, e⟩ <;> rw [e] <;> trivial
theorem opens_iff {y} : (∃ how, (o.program L).Opens y how) ↔ o.Has y.index ∧ Shows y := by
  refine ⟨fun ⟨_, _, _, e⟩ => ?_, fun ⟨u, k⟩ => ?_⟩
  · by_cases u : o.Has y.index
    · rcases role_of (L := L) u with ⟨k, -⟩ | ⟨-, _, e'⟩
      exacts [⟨u, k⟩, nomatch e.symm.trans e']
    · exact nomatch e.symm.trans (role_idle u)
  · rcases role_of (L := L) u with ⟨-, _, _, e⟩ | ⟨k', -⟩
    exacts [⟨_, _, _, e⟩, absurd k k']
theorem not_loose (y) : ¬ (o.program L).Loose y := fun ⟨_, _, _, e⟩ => by
  by_cases u : o.Has y.index
  · rcases role_of (L := L) u with ⟨-, _, _, e'⟩ | ⟨-, _, e'⟩ <;> exact nomatch e.symm.trans e'
  · exact nomatch e.symm.trans (role_idle u)
theorem pub_eq (e y) : (o.program L).pub e y = if o.Has y.index ∧ Shows y then e y else 0 := by
  unfold Program.pub
  by_cases u : o.Has y.index
  · rcases role_of (L := L) u with ⟨k, _, _, e'⟩ | ⟨k, _, e'⟩ <;> rw [e']
    exacts [(if_pos ⟨u, k⟩).symm, (if_neg fun z => k z.2).symm]
  · rw [role_idle u]; exact (if_neg fun z => u z.1).symm
/-- The replies that a place reads. -/
abbrev prior (o : F.Order) (L : F.Layout C C') (y : F.Spot) (e : F.Values) : F.Values := (o.program L).before y.round e
theorem prior_eq {y z : F.Spot} (hy : o.Has y.index) (hr : y.round < z.round) (e) : prior o L z e y = e y :=
  before_apply _ e ((round_uses hy).trans_lt hr)
theorem keptAt_prior {y z : F.Spot} (hy : o.Has y.index) (hr : y.round < z.round) (t e) : keptAt t (prior o L z e) y = keptAt t e y := by
  rw [keptAt, keptAt, prior_eq hy hr]
/-- The run through round `r`. -/
abbrev run (o : F.Order) (L : F.Layout C C') (h : (F.setting C C').Hand) (x : p.Party → Unit) (named : F.Values) (r : ℕ) : F.Values :=
  (o.program L).run h x named r
theorem run_true {y} (hy : o.Has y.index) (h1 : 1 ≤ y.round) (hr : y.round ≤ r) :
    run o L h x named r y = (o.program L).truth h x (run o L h x named r) y :=
  run_formed _ h x named ((round_uses hy).symm ▸ h1) ((round_uses hy).symm ▸ hr) (formed hy)

theorem kept' {y : F.Spot} {S φ e} (hy : (o.program L).role y = .kept S φ) : (o.program L).truth h x e y =
    (F.kind y.sort).pr ((o.program L).form φ 1 none h ((o.program L).before ((o.program L).round y) e)) - ∑ U, (h.t U).2 y := truth_kept hy
theorem opened' {y : F.Spot} {S φ how e} (hy : (o.program L).role y = .opened S φ how) : (o.program L).truth h x e y =
    (F.kind y.sort).pr ((o.program L).form φ 1 none h ((o.program L).before ((o.program L).round y) e)) := truth_opened hy

/-! ## Gates -/
theorem wide_run (hc : F.wide.gates.Layered) {a} (ha : o.Has a) (hr : F.wide.gates.depth ≤ r) (i) :
    wideAll h.t (run o L h x named r) a i = F.wide.gates.wires () (wideBits h.t a i) := by
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun g => ?_
  have := run_true (L := L) (h := h) (x := x) (named := named) (y := .wide a i g) ha (hc g).1 ((hc g).2.1.trans hr)
  rw [kept' (y := .wide a i g) (if_pos ha), round_uses (y := .wide a i g) ha,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_wide _ h _ a i v] at this
  refine (show keptAt h.t _ (.wide a i g) = _ from (congrArg (_ + ·) this).trans ((add_sub_cancel _ _).trans (prE_up _))).trans
    (Quad.value_congr (hc g).2.2 () ?_)
  rintro (v | v) hv
  exacts [rfl, keptAt_prior (y := .wide a i v) (z := .wide a i g) ha hv _ _]
theorem narrow_run (hc : F.narrow.gates.Layered) {a} (ha : o.Has a) (hr : F.narrow.gates.depth ≤ r) (i) :
    narrowAll h.t (run o L h x named r) a i = F.narrow.gates.wires () (narrowBits h.t a i) := by
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun g => ?_
  have := run_true (L := L) (h := h) (x := x) (named := named) (y := .narrow a i g) ha (hc g).1 ((hc g).2.1.trans hr)
  rw [kept' (y := .narrow a i g) (if_pos ha), round_uses (y := .narrow a i g) ha,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_narrow _ h _ a i v] at this
  refine (show keptAt h.t _ (.narrow a i g) = _ from (congrArg (_ + ·) this).trans ((add_sub_cancel _ _).trans (prE_up _))).trans
    (Quad.value_congr (hc g).2.2 () ?_)
  rintro (v | v) hv
  exacts [rfl, keptAt_prior (y := .narrow a i v) (z := .narrow a i g) ha hv _ _]
theorem toss_run (hc : F.kit.toss.Layered) {a} (ha : o.Has a) (hr : F.kit.toss.depth ≤ r) :
    tossAll h.t (run o L h x named r) a = F.kit.toss.wires () (coinBits h.t a) := by
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun g => ?_
  have := run_true (L := L) (h := h) (x := x) (named := named) (y := .toss a g) ha (hc g).1 ((hc g).2.1.trans hr)
  rw [kept' (y := .toss a g) (if_pos ha), round_uses (y := .toss a g) ha,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_toss _ h _ a v] at this
  refine (show keptAt h.t _ (.toss a g) = _ from (congrArg (_ + ·) this).trans ((add_sub_cancel _ _).trans (prE_up _))).trans
    (Quad.value_congr (hc g).2.2 () ?_)
  rintro (v | v) hv
  exacts [rfl, keptAt_prior (y := .toss a v) (z := .toss a g) ha hv _ _]
theorem tossAll_prior (hc : F.kit.toss.Layered) {a} (ha : o.Has a) {z : F.Spot} (hz : F.kit.toss.depth < z.round) (t e) :
    tossAll t (prior o L z e) a = tossAll t e a := funext fun
  | .inl _ => rfl
  | .inr g => keptAt_prior (y := .toss a g) ha ((hc g).2.1.trans_lt hz) _ _
theorem cells_run (hc : F.kit.toss.Layered) (hc' : F.kit.cells.Layered) {a} (ha : o.Has a) (hr : F.kit.toss.depth + F.kit.cells.depth ≤ r) :
    cellsAll h.t (run o L h x named r) a = F.kit.cells.wires () (Sum.elim (topBits h.t a) (F.kit.aboveBits (coinBits h.t a))) := by
  refine Circuit.solves hc' () _ _ (fun v => ?_) fun g => ?_
  · rcases v with b | b
    · rfl
    · exact congrArg ((F.kit.above b).value ()) (toss_run hc ha (by omega))
  have h1 := (hc' g).1; have h2 := (hc' g).2.1
  have := run_true (L := L) (h := h) (x := x) (named := named) (r := r) (y := .cells a g) ha
    (show 1 ≤ _ + _ by omega) (show _ + _ ≤ r by omega)
  rw [kept' (y := .cells a g) (if_pos ha), round_uses (y := .cells a g) ha,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_cells _ h _ a v] at this
  refine (show keptAt h.t _ (.cells a g) = _ from (congrArg (_ + ·) this).trans ((add_sub_cancel _ _).trans (prE_up _))).trans
    (Quad.value_congr (hc' g).2.2 () ?_)
  rintro ((v | v) | v) hv
  · rfl
  · exact congrArg ((F.kit.above v).value ()) (tossAll_prior (z := .cells a g) hc ha (show _ < _ + _ by omega) _ _)
  · exact keptAt_prior (y := .cells a v) (z := .cells a g) ha (Nat.add_lt_add_left hv _) _ _

/-! ## Open places -/
theorem truth_square {z : F.Root} (hz : o.Has z.index) (e) : (o.program L).truth h x e (.square z) = Over.shown h.t s (.square z) :=
  (opened' (y := .square z) (if_pos hz)).trans (is_squared _ h _ z).2
theorem truth_lifted {l : F.Lifted} (hl : o.Has l.index) (e) : (o.program L).truth h x e (.lifted l) =
    liftedAt h.t (prior o L (.lifted l) e) l + parity (rootOf h.t (.mask l)) := by
  have := form_lifted (o.program L) h (prior o L (.lifted l) e) l
  rw [form_one] at this
  rw [opened' (y := .lifted l) (if_pos hl), round_uses (y := .lifted l) hl, form_one, List.map_cons, List.sum_cons, add_left_comm, this,
    wire_parity, add_comm]
  exact (map_add F.prE _ _).trans (congrArg₂ (· + ·) (prE_up _) (prE_up _))
theorem lifted_run (ok : F.Ok) {l : F.Lifted} (hl : o.Has l.index) (hr : (Spot.lifted l).round ≤ r + 1) :
    (o.program L).truth h x (run o L h x named r) (.lifted l) = Over.shown h.t s (.lifted l) := by
  rw [truth_lifted hl]
  refine congrArg (· + _) ?_
  rcases l with ⟨a, i, b⟩ | ⟨a, i, b⟩ | ⟨a, b⟩
  · have c := ok.circuits.1.1
    refine congrArg ((F.wide.out b).value ()) (Eq.trans (funext fun v => ?_) (wide_run (L := L) (h := h) (x := x) (named := named) c hl (Nat.le_of_succ_le_succ hr) i))
    rcases v with v | g
    exacts [rfl, keptAt_prior (y := .wide a i g) (z := .lifted (.wide a i b)) hl (Nat.lt_succ_of_le (c g).2.1) _ _]
  · have c := ok.circuits.2.1.1
    refine congrArg ((F.narrow.out b).value ()) (Eq.trans (funext fun v => ?_) (narrow_run (L := L) (h := h) (x := x) (named := named) c hl (Nat.le_of_succ_le_succ hr) i))
    rcases v with v | g
    exacts [rfl, keptAt_prior (y := .narrow a i g) (z := .lifted (.narrow a i b)) hl (Nat.lt_succ_of_le (c g).2.1) _ _]
  · have c := ok.circuits.2.2.layered.1
    exact congrArg ((F.kit.low b).value ()) ((tossAll_prior c hl (Nat.lt_succ_self _) _ _).trans (toss_run c hl (Nat.le_of_succ_le_succ hr)))
/-- The last round of the lifted bits of a part. -/
def liftsBy (F : Frame p) (y : Bool) : ℕ := if y then max F.wide.gates.depth F.narrow.gates.depth + 1 else F.kit.toss.depth + 1
theorem lifted_le (l : F.Lifted) : 1 ≤ (Spot.lifted l).round ∧ (Spot.lifted l).round ≤ liftsBy F (liftedPart l).1 := by
  cases l <;> simp only [Spot.round, liftsBy, liftedPart, if_true, Bool.false_eq_true, if_false] <;> omega
theorem one_le_lifts (y) : 1 ≤ liftsBy F y := by unfold liftsBy; split_ifs <;> omega
theorem lifts_run (ok : F.Ok) {y : Bool × F.Index} (hy : o.Has y.2) (hr : liftsBy F y.1 ≤ r) : Lifts h.t (run o L h x named r) y := by
  refine ⟨fun z e => ?_, fun l e => ?_⟩
  · subst e
    rw [rootPart_index] at hy
    exact (run_true (y := .square z) hy le_rfl ((one_le_lifts _).trans hr)).trans (truth_square (s := 0) hy _)
  · subst e
    rw [liftedPart_index] at hy
    have := (lifted_le l).2.trans hr
    exact (run_true (y := .lifted l) hy (lifted_le l).1 this).trans (lifted_run (s := 0) ok hy (Nat.le_succ_of_le this))
theorem Lifts.prior {t e} {y : Bool × F.Index} (H : Lifts t e y) (hy : o.Has y.2) {z : F.Spot} (hz : liftsBy F y.1 < z.round) :
    Lifts t (prior o L z e) y := by
  refine ⟨fun w e => ?_, fun l e => ?_⟩
  · subst e; rw [rootPart_index] at hy; exact (prior_eq (y := .square w) hy ((one_le_lifts _).trans_lt hz) _).trans (H.1 w rfl)
  · subst e; rw [liftedPart_index] at hy; exact (prior_eq (y := .lifted l) hy ((lifted_le l).2.trans_lt hz) _).trans (H.2 l rfl)
theorem opened_run (ok : F.Ok) (hF : 0 < o.attempts → Fair s h) {y} (u : o.Has y.index) (k : Shows y) (hr : y.round ≤ r + 1) :
    (o.program L).truth h x (run o L h x named r) y = Over.shown h.t s y := by
  cases y
  case square => exact truth_square u _
  case lifted => exact lifted_run ok u hr
  case cover a c =>
    rw [opened' (y := .cover a c) (if_pos u), round_uses (y := .cover a c) u]
    exact (is_cover _ h (hF (Nat.zero_lt_of_lt u)) ((lifts_run (y := (true, a)) ok u (Nat.le_of_succ_le_succ hr)).prior u (Nat.lt_succ_self _)) c).2
  case difference a =>
    rw [opened' (y := .difference a) (if_pos u), round_uses (y := .difference a) u]
    exact (is_difference _ h ((lifts_run (y := (false, a)) ok u (Nat.le_of_succ_le_succ hr)).prior u (Nat.lt_succ_self _))).2
  case gram a i =>
    rw [opened' (y := .gram a i) (if_pos u)]
    exact pr_gram _ h (hF (Nat.zero_lt_of_lt u)) i
  all_goals exact k.elim
theorem one_le_round {y : F.Spot} (k : Shows y) : 1 ≤ y.round := by
  cases y
  case lifted l => exact (lifted_le l).1
  all_goals first | exact k.elim | exact le_rfl | exact Nat.succ_pos _
theorem shown_run (ok : F.Ok) (hF : 0 < o.attempts → Fair s h) {y} (u : o.Has y.index) (k : Shows y) (hr : y.round ≤ r) :
    run o L h x named r y = Over.shown h.t s y := (run_true u (one_le_round k) hr).trans (opened_run ok hF u k (Nat.le_succ_of_le hr))

/-! ## Known pieces and the hidden one -/
theorem sum_spread (few : p.seeds + 1 = Fintype.card (Sets p.Party p.f)) {β M : Type} [Zero β] [AddCommMonoid M] (φ : β → M)
    (g : Sets p.Party p.f → β) : ∑ i, φ (spread (C' := C') g i) + φ (g C') = ∑ U, φ (g U) := by
  have n : p.seeds = Fintype.card {U // U ≠ C'} := by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  rw [← add_sum_erase univ (fun U => φ (g U)) (mem_univ C'), add_comm, sum_subtype (p := (· ≠ C')) (univ.erase C') (by simp),
    ← ((finCongr n).trans (Fintype.equivFin {U // U ≠ C'}).symm).sum_comp]
  exact congrArg _ (sum_congr rfl fun i _ => congrArg φ (dif_pos (n ▸ i.2)))
theorem sum_spread₂ (few : p.seeds + 1 = Fintype.card (Sets p.Party p.f)) {β γ M : Type} [Zero β] [Zero γ] [AddCommMonoid M] (φ : β × γ → M)
    (g : Sets p.Party p.f → β) (g' : Sets p.Party p.f → γ) :
    ∑ i, φ (spread (C' := C') g i, spread (C' := C') g' i) + φ (g C', g' C') = ∑ U, φ (g U, g' U) := by
  rw [← sum_spread (C' := C') few φ fun U => (g U, g' U)]
  refine congrArg (· + _) (sum_congr rfl fun i _ => congrArg φ ?_)
  simp only [spread]; split_ifs <;> rfl
theorem cell_eq (few : p.seeds + 1 = Fintype.card (Sets p.Party p.f)) (t : F.Streams) (s a) : (attemptOf C' t s a).cell = number (topBits t a) := by
  have e : (attemptOf C' t s a).reply.2.2 + (attemptOf C' t s a).coin.1 + (∑ U, ((attemptOf C' t s a).known U).turn ((attemptOf C' t s a).spread U) +
      (attemptOf C' t s a).hidden.turn (attemptOf C' t s a).dither) = (number fun b => parity (rootOf t (.cell a b)) : ℕ) := by
    rw [show ∑ U, ((attemptOf C' t s a).known U).turn ((attemptOf C' t s a).spread U) + (attemptOf C' t s a).hidden.turn (attemptOf C' t s a).dither = _ from
      sum_spread₂ few (fun z : Piece p.row p.seeds × Piece p.row p.seeds => z.1.turn z.2) (fun U => (t U).1.piece a) fun U => (t U).1.round a]
    exact (by intros; ring : ∀ a b c : Dial, a - b - c + b + c = a) _ _ _
  rw [Attempt.cell, e, ZMod.val_cast_of_lt (number_lt _), cell_size]
  exact number_top _ _
theorem mask_eq (few : p.seeds + 1 = Fintype.card (Sets p.Party p.f)) (t : F.Streams) (s a) : maskOf (attemptOf C' t s a) =
    ((∑ U, ((t U).1.piece a).2.2.val + near (modulus p.seeds) (a := 2 ^ 22) (Over.shown t s (.difference a)) : ℕ) : Fm p.seeds) := by
  rw [maskOf, show ∑ U, ((attemptOf C' t s a).known U).2.2 + (attemptOf C' t s a).hidden.2.2 = _ from
    sum_spread few (fun z => z.2.2) fun U => (t U).1.piece a, Nat.cast_add, Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]; rfl
end Worth
open Worth

theorem valuesShown : ValuesShown := by
  intro p F C C' L o s h x named r ok P hF
  refine ⟨fun y how hy hr => ?_, not_loose, fun y => ?_⟩
  · obtain ⟨u, k⟩ := opens_iff.1 ⟨how, hy⟩
    exact opened_run ok hF u k (round_uses (L := L) u ▸ hr)
  · rw [pub_eq, opens_iff]
    by_cases u : o.Has y.index ∧ Shows y
    · rw [if_pos u]
      split_ifs with c
      · exact shown_run ok hF u.1 u.2 (round_uses (L := L) u.1 ▸ c.1)
      · exact run_of_lt _ h x named (not_le.1 fun z => c ⟨z, u⟩)
    · rw [if_neg u, if_neg fun z => u z.2]

theorem valuesOut : ValuesOut := by
  intro p F C C' L o s h x named r ok few P hF hr value a ha y
  have hr : F.depth ≤ r := hr
  unfold Frame.depth at hr
  have H := lifts_run (L := L) (h := h) (x := x) (named := named) (r := r) (y := (true, a)) ok ha (by simp only [liftsBy, if_true]; omega)
  refine ⟨fun i => ?_, fun i => ?_, fun i c u hu => ?_, fun i c u hu => ?_, fun i u hu => ?_, fun b u hu => ?_⟩
  · exact ((is_wide P h H _ (c := 1) (by rw [one_mul]) i).down F.down₁ (wide_n p.row ▸ ok.down₁.2.2)).trans (by rw [one_mul])
  · exact ((is_narrow P h H _ (c := 1) (by rw [one_mul]) i).down F.down₂ (narrow_n p.row ▸ ok.down₂.2.2)).trans (by rw [one_mul])
  · cases (if_pos ha).symm.trans hu
    refine (wire_scaled P h i _ _).trans (Eq.trans ?_ (res_val i _).symm)
    rw [show P.run h x named r (.cover a c) = _ from shown_run (y := .cover a c) ok hF ha trivial (show _ + 2 ≤ r by omega)]
    exact congrArg Nat.cast (congrArg₂ (· + ·) (sum_spread₂ few (fun z => scaled (modulus p.seeds) (z.1.1 c, z.2.1 c))
      (fun U => (h.t U).1.piece a) fun U => (h.t U).1.round a).symm (near_word p.row _ _))
  · cases (if_pos ha).symm.trans hu
    refine (wire_scaled P h i _ _).trans (Eq.trans ?_ (res_val i _).symm)
    rw [show P.run h x named r (.gram a c) = _ from shown_run (y := .gram a c) ok hF ha trivial (show 1 ≤ r by omega)]
    exact congrArg Nat.cast (congrArg₂ (· + ·) (sum_spread₂ few (fun z => scaled (modulus p.seeds) (z.1.2.1 c, z.2.2.1 c))
      (fun U => (h.t U).1.piece a) fun U => (h.t U).1.round a).symm rfl)
  · cases (if_pos ha).symm.trans hu
    refine (wire_scaled P h i _ _).trans ?_
    rw [show P.run h x named r (.difference a) = _ from shown_run (s := s) (y := .difference a) ok hF ha trivial (show _ + 2 ≤ r by omega),
      mask_eq few, res_val]
  · cases (if_pos ha).symm.trans hu
    refine (congrArg F.embE (lin_value P h _ _ _ _ _ (Lin.reads_all _) fun v _ => wire_cells P h _ a v)).trans ?_
    rw [cells_run ok.circuits.2.2.layered.1 ok.circuits.2.2.layered.2 ha (by omega), ok.circuits.2.2.verdict]
    have e : y.Passes b.val ↔ 0 ≤ ((number (topBits h.t a) : ℤ) - b.val - p.row.k₀ - 1) % p.row.cells + p.row.k₀ - p.row.cells + 1 +
        (F.kit.coin (coinBits h.t a)).2 := by
      rw [Attempt.Passes, cell_eq few]; rfl
    simp only [e]
    split_ifs
    exacts [(congrArg F.embE (map_one (upE F))).trans (map_one _), (congrArg F.embE (map_zero (upE F))).trans (map_zero _)]

end MoulinTables.Two.Run
