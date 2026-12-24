import RobustTables.Proof.Batches.Program.Places
import RobustTables.Proof.Batches.Program.Wires
import MoulinTables.Proof.Engine.CollectMatch

/-! # Open places, public values and outputs on a true run -/
noncomputable section
namespace RobustTables.Batch
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinTables.Run.Over (rootOf nonceX liftedBit shown wideBits narrowBits coinBits kitOf ownOf)
open MoulinTables.Run.Worth (Is Lifts keptAt wideAll narrowAll tossAll cellsAll topBits liftedAt wire_wide wire_narrow wire_toss wire_cells wire_parity
  form_lifted is_squared prE_up upE liftsBy lifted_le one_le_lifts cell_eq sum_spread)
open MoulinTables.Run.Over.Collect (wire_draw wire_owned)
open MoulinCores.Run (Lin Quad Circuit quad lin squared)
open MoulinCores.Run.Wired (wire_const wire_draw_none wire_plus lin_value quad_value truth_kept truth_opened)
open MoulinCores.Circuits (Bit number)
namespace Wiring
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : Request F} {L : F.Layout C C'}
  {h : (F.setting C C').Hand} {x : p.Party → Unit} {named : F.Values} {r : ℕ}

theorem keptAt_prior {y z : F.Spot} (hy : Uses o y) (hr : y.round < z.round) (t e) : keptAt t (prior o L z e) y = keptAt t e y := by
  rw [keptAt, keptAt, prior_eq hy hr]
/-- The run through round `r`. -/
abbrev run (o : Request F) (L : F.Layout C C') (h : (F.setting C C').Hand) (x : p.Party → Unit) (named : F.Values) (r : ℕ) : F.Values :=
  (o.program L).run h x named r
theorem run_true {y} (hy : Uses o y) (h1 : 1 ≤ y.round) (hr : y.round ≤ r) :
    run o L h x named r y = (o.program L).truth h x (run o L h x named r) y :=
  run_formed _ h x named ((round_uses hy).symm ▸ h1) ((round_uses hy).symm ▸ hr) (formed hy)
theorem kept' {y : F.Spot} {S φ e} (hy : (o.program L).role y = .kept S φ) : (o.program L).truth h x e y =
    (F.kind y.sort).pr ((o.program L).form φ 1 none h ((o.program L).before ((o.program L).round y) e)) - ∑ U, (h.t U).2 y := truth_kept hy
theorem opened' {y : F.Spot} {S φ how e} (hy : (o.program L).role y = .opened S φ how) : (o.program L).truth h x e y =
    (F.kind y.sort).pr ((o.program L).form φ 1 none h ((o.program L).before ((o.program L).round y) e)) := truth_opened hy

/-! ## Gates -/
theorem truth_wide {a i y} (ha : o.Has (true, a)) (e) : (o.program L).truth h x e (.wide a i y) =
    (F.wide.gates.form y).value () (wideAll h.t (prior o L (.wide a i y) e) a i) - ∑ U, (h.t U).2 (.wide a i y) := by
  rw [kept' (role_wide ha), round_uses (x := .wide a i y) ⟨ha, .inr trivial⟩,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_wide _ h _ a i v]
  exact congrArg (· - _) (prE_up _)
theorem truth_narrow {a i y} (ha : o.Has (true, a)) (e) : (o.program L).truth h x e (.narrow a i y) =
    (F.narrow.gates.form y).value () (narrowAll h.t (prior o L (.narrow a i y) e) a i) - ∑ U, (h.t U).2 (.narrow a i y) := by
  rw [kept' (role_narrow ha), round_uses (x := .narrow a i y) ⟨ha, .inr trivial⟩,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_narrow _ h _ a i v]
  exact congrArg (· - _) (prE_up _)
theorem truth_toss {a y} (ha : o.Has (false, a)) (e) : (o.program L).truth h x e (.toss a y) =
    (F.kit.toss.form y).value () (tossAll h.t (prior o L (.toss a y) e) a) - ∑ U, (h.t U).2 (.toss a y) := by
  rw [kept' (role_toss ha), round_uses (x := .toss a y) ⟨ha, .inr trivial⟩,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_toss _ h _ a v]
  exact congrArg (· - _) (prE_up _)
theorem truth_cells {a y} (ha : o.Has (false, a)) (e) : (o.program L).truth h x e (.cells a y) =
    (F.kit.cells.form y).value () (cellsAll h.t (prior o L (.cells a y) e) a) - ∑ U, (h.t U).2 (.cells a y) := by
  rw [kept' (role_cells ha), round_uses (x := .cells a y) ⟨ha, .inr trivial⟩,
    quad_value _ h _ _ _ _ _ (Quad.reads_all _) fun v _ => wire_cells _ h _ a v]
  exact congrArg (· - _) (prE_up _)
theorem wide_run (hc : F.wide.gates.Layered) {a} (ha : o.Has (true, a)) (hr : F.wide.gates.depth ≤ r) (i) :
    wideAll h.t (run o L h x named r) a i = F.wide.gates.wires () (wideBits h.t a i) := by
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun g => ?_
  have := run_true (L := L) (h := h) (x := x) (named := named) (y := .wide a i g) ⟨ha, .inr trivial⟩ (hc g).1 ((hc g).2.1.trans hr)
  rw [truth_wide ha] at this
  refine (show keptAt h.t _ (.wide a i g) = _ from (congrArg (_ + ·) this).trans (add_sub_cancel _ _)).trans (Quad.value_congr (hc g).2.2 () ?_)
  rintro (v | v) hv
  exacts [rfl, keptAt_prior (y := .wide a i v) (z := .wide a i g) ⟨ha, .inr trivial⟩ hv _ _]
theorem narrow_run (hc : F.narrow.gates.Layered) {a} (ha : o.Has (true, a)) (hr : F.narrow.gates.depth ≤ r) (i) :
    narrowAll h.t (run o L h x named r) a i = F.narrow.gates.wires () (narrowBits h.t a i) := by
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun g => ?_
  have := run_true (L := L) (h := h) (x := x) (named := named) (y := .narrow a i g) ⟨ha, .inr trivial⟩ (hc g).1 ((hc g).2.1.trans hr)
  rw [truth_narrow ha] at this
  refine (show keptAt h.t _ (.narrow a i g) = _ from (congrArg (_ + ·) this).trans (add_sub_cancel _ _)).trans (Quad.value_congr (hc g).2.2 () ?_)
  rintro (v | v) hv
  exacts [rfl, keptAt_prior (y := .narrow a i v) (z := .narrow a i g) ⟨ha, .inr trivial⟩ hv _ _]
theorem toss_run (hc : F.kit.toss.Layered) {a} (ha : o.Has (false, a)) (hr : F.kit.toss.depth ≤ r) :
    tossAll h.t (run o L h x named r) a = F.kit.toss.wires () (coinBits h.t a) := by
  refine Circuit.solves hc () _ _ (fun _ => rfl) fun g => ?_
  have := run_true (L := L) (h := h) (x := x) (named := named) (y := .toss a g) ⟨ha, .inr trivial⟩ (hc g).1 ((hc g).2.1.trans hr)
  rw [truth_toss ha] at this
  refine (show keptAt h.t _ (.toss a g) = _ from (congrArg (_ + ·) this).trans (add_sub_cancel _ _)).trans (Quad.value_congr (hc g).2.2 () ?_)
  rintro (v | v) hv
  exacts [rfl, keptAt_prior (y := .toss a v) (z := .toss a g) ⟨ha, .inr trivial⟩ hv _ _]
theorem tossAll_prior (hc : F.kit.toss.Layered) {a} (ha : o.Has (false, a)) {z : F.Spot} (hz : F.kit.toss.depth < z.round) (t e) :
    tossAll t (prior o L z e) a = tossAll t e a := funext fun
  | .inl _ => rfl
  | .inr g => keptAt_prior (y := .toss a g) ⟨ha, .inr trivial⟩ ((hc g).2.1.trans_lt hz) _ _
theorem cells_run (hc : F.kit.toss.Layered) (hc' : F.kit.cells.Layered) {a} (ha : o.Has (false, a)) (hr : F.kit.toss.depth + F.kit.cells.depth ≤ r) :
    cellsAll h.t (run o L h x named r) a = F.kit.cells.wires () (Sum.elim (topBits h.t a) (F.kit.aboveBits (coinBits h.t a))) := by
  refine Circuit.solves hc' () _ _ (fun v => ?_) fun g => ?_
  · rcases v with b | b
    · rfl
    · exact congrArg ((F.kit.above b).value ()) (toss_run hc ha (by omega))
  have h1 := (hc' g).1; have h2 := (hc' g).2.1
  have := run_true (L := L) (h := h) (x := x) (named := named) (r := r) (y := .cells a g) ⟨ha, .inr trivial⟩
    (show 1 ≤ _ + _ by omega) (show _ + _ ≤ r by omega)
  rw [truth_cells ha] at this
  refine (show keptAt h.t _ (.cells a g) = _ from (congrArg (_ + ·) this).trans (add_sub_cancel _ _)).trans (Quad.value_congr (hc' g).2.2 () ?_)
  rintro ((v | v) | v) hv
  · rfl
  · exact congrArg ((F.kit.above v).value ()) (tossAll_prior (z := .cells a g) hc ha (show _ < _ + _ by omega) _ _)
  · exact keptAt_prior (y := .cells a v) (z := .cells a g) ⟨ha, .inr trivial⟩ (Nat.add_lt_add_left hv _) _ _

/-! ## Open places -/
theorem truth_square {z : F.Root} (hz : o.Has z.item) (e) : (o.program L).truth h x e (.square z) = shown h.t 0 (.square z) :=
  (opened' (role_square hz)).trans (is_squared _ h _ z).2
theorem truth_lifted {l : F.Lifted} (hl : o.Has l.item) (e) : (o.program L).truth h x e (.lifted l) =
    liftedAt h.t (prior o L (.lifted l) e) l + parity (rootOf h.t (.mask l)) := by
  have := form_lifted (o.program L) h (prior o L (.lifted l) e) l
  rw [form_one] at this
  rw [opened' (role_lifted hl), round_uses (x := .lifted l) ⟨hl, .inl trivial⟩, form_one, List.map_cons, List.sum_cons, add_left_comm, this,
    wire_parity, add_comm]
  exact (map_add F.prE _ _).trans (congrArg₂ (· + ·) (prE_up _) (prE_up _))
theorem lifted_run (ok : F.Ok) {l : F.Lifted} (hl : o.Has l.item) (hr : (Spot.lifted l).round ≤ r + 1) :
    (o.program L).truth h x (run o L h x named r) (.lifted l) = shown h.t 0 (.lifted l) := by
  rw [truth_lifted hl]
  refine congrArg (· + _) ?_
  rcases l with ⟨a, i, b⟩ | ⟨a, i, b⟩ | ⟨a, b⟩
  · have c := ok.circuits.1.1
    refine congrArg ((F.wide.out b).value ()) (Eq.trans (funext fun v => ?_)
      (wide_run (L := L) (h := h) (x := x) (named := named) c hl (Nat.le_of_succ_le_succ hr) i))
    rcases v with v | g
    exacts [rfl, keptAt_prior (y := .wide a i g) (z := .lifted (.wide a i b)) ⟨hl, .inr trivial⟩ (Nat.lt_succ_of_le (c g).2.1) _ _]
  · have c := ok.circuits.2.1.1
    refine congrArg ((F.narrow.out b).value ()) (Eq.trans (funext fun v => ?_)
      (narrow_run (L := L) (h := h) (x := x) (named := named) c hl (Nat.le_of_succ_le_succ hr) i))
    rcases v with v | g
    exacts [rfl, keptAt_prior (y := .narrow a i g) (z := .lifted (.narrow a i b)) ⟨hl, .inr trivial⟩ (Nat.lt_succ_of_le (c g).2.1) _ _]
  · have c := ok.circuits.2.2.layered.1
    exact congrArg ((F.kit.low b).value ()) ((tossAll_prior c hl (Nat.lt_succ_self _) _ _).trans (toss_run c hl (Nat.le_of_succ_le_succ hr)))
theorem lifts_run (ok : F.Ok) {y} (hy : o.Has y) (hr : liftsBy F y.1 ≤ r) : Lifts h.t (run o L h x named r) y := by
  refine ⟨fun z e => ?_, fun l e => ?_⟩
  · subst e
    exact (run_true (y := .square z) ⟨hy, .inl trivial⟩ le_rfl ((one_le_lifts _).trans hr)).trans (truth_square hy _)
  · subst e
    have := (lifted_le l).2.trans hr
    exact (run_true (y := .lifted l) ⟨hy, .inl trivial⟩ (lifted_le l).1 this).trans (lifted_run ok hy (Nat.le_succ_of_le this))
theorem lifts_prior {t e y} (H : Lifts t e y) (hy : o.Has y) {z : F.Spot} (hz : liftsBy F y.1 < z.round) : Lifts t (prior o L z e) y := by
  refine ⟨fun w e => ?_, fun l e => ?_⟩
  · subst e; exact (prior_eq (y := .square w) ⟨hy, .inl trivial⟩ ((one_le_lifts _).trans_lt hz) _).trans (H.1 w rfl)
  · subst e; exact (prior_eq (y := .lifted l) ⟨hy, .inl trivial⟩ ((lifted_le l).2.trans_lt hz) _).trans (H.2 l rfl)
theorem opened_run (ok : F.Ok) {y} (u : o.Has y.item) (k : Shows y) (hr : y.round ≤ r + 1) :
    (o.program L).truth h x (run o L h x named r) y = shown h.t 0 y := by
  cases y
  case square => exact truth_square u _
  case lifted => exact lifted_run ok u hr
  case difference a =>
    rw [opened' (role_difference u), round_uses (x := .difference a) ⟨u, .inl trivial⟩]
    exact (is_difference _ h (lifts_prior (lifts_run ok u (Nat.le_of_succ_le_succ hr)) u (Nat.lt_succ_self _))).2
  all_goals exact k.elim
theorem one_le_round {y : F.Spot} (k : Shows y) : 1 ≤ y.round := by
  cases y
  case lifted l => exact (lifted_le l).1
  all_goals first | exact k.elim | exact le_rfl | exact Nat.succ_pos _
theorem shown_run (ok : F.Ok) {y} (u : o.Has y.item) (k : Shows y) (hr : y.round ≤ r) : run o L h x named r y = shown h.t 0 y :=
  (run_true ⟨u, .inl k⟩ (one_le_round k) hr).trans (opened_run ok u k (Nat.le_succ_of_le hr))
end Wiring
open Wiring

theorem valuesShown : ValuesShown := by
  intro p F C C' L o h x named r ok P
  refine ⟨fun y how hy hr => ?_, not_loose, fun y => ?_, fun y => opens_iff⟩
  · obtain ⟨u, k⟩ := opens_iff.1 ⟨how, hy⟩
    exact opened_run ok u k (round_uses (L := L) ⟨u, .inl k⟩ ▸ hr)
  · rw [pub_eq, opens_iff]
    by_cases u : o.Has y.item ∧ Shows y
    · rw [if_pos u]
      split_ifs with c
      · exact shown_run ok u.1 u.2 (round_uses (L := L) ⟨u.1, .inl u.2⟩ ▸ c.1)
      · exact run_of_lt _ h x named (not_le.1 fun z => c ⟨z, u⟩)
    · rw [if_neg u, if_neg fun z => u z.2]

theorem valuesOut : ValuesOut := by
  intro p F C C' L o h x named r ok few P hr s y u hu
  have hr : F.depth ≤ r := hr
  unfold Frame.depth at hr
  change o.out s y = some u at hu
  have own {s k l} (g : F.Sources → (F.kind k).V) := wire_owned P h (P.run h x named r) s k l g
  have all {s k} (g : F.Sources → (F.kind k).V) := wire_draw P h (P.run h x named r) s k g
  rcases s with _ | m | _ | s | _ | _ | _ | _
  · obtain ⟨a, b⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu with ha; cases hu
    refine (congrArg F.embE (lin_value P h _ _ _ _ _ (Lin.reads_all _) fun v _ => wire_cells P h _ a v)).trans ?_
    rw [cells_run ok.circuits.2.2.layered.1 ok.circuits.2.2.layered.2 (show o.Has (false, a) from ha) (by omega), ok.circuits.2.2.verdict]
    have e : (kitOf C' h.t a).Passes .three b.val ↔ 0 ≤ ((number (topBits h.t a) : ℤ) - b.val - 5) % 128 - 123 + (F.kit.coin (coinBits h.t a)).2 := by
      rw [Kit.Passes, cell_eq few]
      change 0 ≤ (_ - _ - (4 : ℕ) - 1) % (128 : ℕ) + (4 : ℕ) - (128 : ℕ) + 1 + ((F.kit.coin (coinBits h.t a)).2 : ℤ) ↔ _
      omega
    simp only [e]
    split_ifs
    exacts [(congrArg F.embE (map_one (upE F))).trans (map_one _), (congrArg F.embE (map_zero (upE F))).trans (map_zero _)]
  · obtain ⟨a, i⟩ := y
    simp only [Request.out] at hu; split_ifs at hu with ha; cases hu
    have H := lifts_run (L := L) (h := h) (x := x) (named := named) (r := r) (y := (true, a)) ok ha.1 (by simp only [liftsBy, if_true]; omega)
    obtain ⟨-, rfl⟩ := ha
    rcases i with i | i
    exacts [(is_wide P h H i).down F.down₁ ok.down₁.2.2, (is_narrow P h H i).down F.down₂ ok.down₂.2.2]
  · obtain ⟨a, i⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact all (k := .zero) _
  · obtain ⟨a, i⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact all (k := .lane s) _
  · rcases y with ⟨a, _ | c⟩
    swap
    · cases hu
    simp only [Request.out, Order.out] at hu; split_ifs at hu with ha; cases hu
    refine (wire_plus P h _ _ _).trans ?_
    rw [wire_const, draw, wire_draw_none, show P.run h x named r (.difference a) = _ from
      shown_run (y := .difference a) ok ha trivial (show _ + 2 ≤ r by omega), Kit.mask,
      show ∑ U, ((kitOf C' h.t a).known U).1 + (kitOf C' h.t a).hidden.1 = _ from sum_spread few id fun U => (h.t U).1.mask a, map_add, map_sum]
    rfl
  · obtain ⟨a, l, b⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact own (k := .key) _
  · obtain ⟨a, x⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    rcases x with b | ⟨l, _ | _ | _ | n, hn⟩
    exacts [all (k := .toss) _, own (k := .toss) _, all (k := .toss) _, all (k := .toss) _, absurd hn (by omega)]
  · obtain ⟨a, l, _ | _⟩ := y <;> simp only [Request.out, Order.out, Bool.false_eq_true, if_false, if_true] at hu <;> split_ifs at hu <;> cases hu
    exacts [own (k := .guard) _, all (k := .guard) _]

end RobustTables.Batch
