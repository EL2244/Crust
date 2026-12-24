import ExactSeeds.Prep.Proof.Exists
import ExactSeeds.Prep.Statement.Dealers
/-! # Limit: reading the order of a program may be hard -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Batch Lines Design
open SeedEngine (Setting)

variable {N : ℕ}
/-- The same design, with the bits `g r` added to the outputs on public values that no run has. -/
@[reducible] def marked (D : Design N) (g : BatchReq N → Out D.n → Bit) (l0 : Fin D.n) : Design N :=
  { D with gives := fun r y => ⟨(D.gives r y).coef,
      fun o => (D.gives r y).const o + if D.lines r ≤ l0 ∧ o.top l0 ≠ 0 then g r y else 0⟩ }
theorem since_marked (D : Design N) (g l0 r) : (marked D g l0).since r = D.since r := by funext x; cases x <;> rfl
theorem opened_marked (D : Design N) (g l0 o) : (marked D g l0).opened o = D.opened o := by funext x; cases x <;> rfl
theorem value_marked (D : Design N) (g l0 o) : (marked D g l0).value o .bit = D.value o .bit := by funext x; cases x <;> rfl
theorem before_marked (D : Design N) (g l0 r o ρ) : (marked D g l0).before r o ρ = D.before r o ρ := by
  unfold Design.before
  have d : (marked D g l0).decode r = D.decode r := rfl
  rw [d]
  refine congrArg (D.decode r) (funext fun p => ?_)
  cases p
  case opens x => cases x <;> rfl
  all_goals rfl
theorem eval_marked (D : Design N) (g l0 r o ρ) : (marked D g l0).eval r o ρ = D.eval r o ρ := by
  funext v x
  unfold Design.eval
  rw [since_marked, before_marked]
theorem through_marked (D : Design N) (g l0 r o v ρ) : (marked D g l0).through r o v ρ = D.through r o v ρ := by
  induction ρ with
  | zero => rfl
  | succ ρ ih => simp only [Design.through, ih, eval_marked]
theorem marked_computes (D : Design N) (g l0) (h : D.Computes) : (marked D g l0).Computes := by
  intro s ξ v hb hc
  obtain ⟨a, b⟩ := h s ξ v hb hc
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [through_marked, eval_marked, opened_marked]; exact a y
  · rw [through_marked, eval_marked, value_marked]
    refine Eq.trans ?_ (b y)
    unfold Design.eval
    refine congrArg₂ (· + ·) rfl ?_
    refine add_eq_left.2 (if_neg ?_)
    rintro ⟨h1, h2⟩
    refine h2 ?_
    have t : (⟨s, ξ, D.entries v⟩ : Run D.batch).top l0 = 0 := if_neg (not_lt.2 h1)
    simp only [Design.before, Design.decode]
    rw [Design.at', dif_pos l0.2]
    unfold Design.bits num
    refine Finset.sum_eq_zero fun i hi => ?_
    dsimp only
    rw [dif_pos (mem_range.1 hi)]
    change (if _ then bit ((⟨s, ξ, D.entries v⟩ : Run D.batch).top l0) i else 0 : Bit).val * _ = 0
    rw [t]
    simp [bit]
theorem marked_ok (D : Design N) (g l0) (h : D.Ok) : (marked D g l0).Ok :=
  let a := h.setting
  ⟨⟨a.one, a.within, a.field, a.char, a.order, a.pointE, a.slotE, a.pointQ, a.slotQ, a.free, a.sizes⟩, h.rows, h.unit,
    h.most, h.cover, h.times, marked_computes D g l0 h.computes⟩

theorem linear_const {D : Design N} {k} {α : Type} [Fintype α] (w : α → D.setting.Wire k) (c z) (e : D.setting.Replies)
    (h : ∀ a, (w a).const e = 0) : (linear w c z).const e = z e := by
  unfold linear
  induction (univ : Finset α).toList with
  | nil => rfl
  | cons a l ih =>
    change (SeedEngine.Kind.Map.times k (c e a)).map ((w a).const e) + _ = _
    rw [h a, map_zero, zero_add]
    exact ih
/-- Replies in which each bit that opens is 1. -/
def ones (D : Design N) : D.setting.Replies
  | .opens _ => (1 : Bit) | .enter _ => 0 | .node _ => 0 | .diff _ => 0 | .power .. => 0 | .sum _ => 0
theorem bit_const {D : Design N} (y : D.Order) (ρ x) :
    (bitWire y ρ x).const (ones D) = D.base.bits.up (x.const (seen y (ones D))) := by
  refine linear_const _ _ _ _ fun a => ?_
  split <;> exact (zero_add _).trans (map_zero (ZMod.castHom (dvd_refl 2) D.base.E))
theorem seen_top {D : Design N} (y : D.Order) (l : Fin D.n) : (seen y (ones D)).top l ≠ 0 := by
  simp only [seen, decode]
  rw [Design.at', dif_pos l.2]
  exact (by decide : bits 3 (fun _ : Fin 3 => (1 : Bit)) ≠ 0)
/-- **A picker can be a solver.** For each table `g` of bits on requests, marks keep the premises on a design. On the table of
indicators with these marks, each picker that reads the program of an order gives a request with the same bits of `g` at the
outputs `w₁` of the attempts. -/
theorem picker_inverts (D₀ : Design N) (g) (l0 : Fin D₀.n) (last : D₀.n ≤ l0 + 1) : let D := marked (Proof.Table.tabled D₀) g l0
    ((Proof.Table.tabled D₀).Ok → D.Ok) ∧ ∀ (π : D.Picker) (y y' : D.Order), y.Ok → π.get (program y) = some y' →
      ∀ (l : Fin D₀.n) e, l < 1536 * y.r.attempts.length → g y'.r (.w1 l e) = g y.r (.w1 l e) := by
  refine ⟨marked_ok _ g l0, fun π y y' ok h l e made => ?_⟩
  obtain ⟨ok', p⟩ := π.ok _ _ h
  have val (z : (marked (Proof.Table.tabled D₀) g l0).Order) (k : z.Ok) {u} (hu : (program z).out .bit (.w1 l e) = some u) :
      D₀.base.bits.pr (u.wire.const (ones _)) = g z.r (.w1 l e) := by
    have a : D₀.lines z.r + D₀.M ≤ D₀.n := k.fits.1 .nonce
    have b := NeZero.pos D₀.M
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hu
    cases (Option.ite_none_right_eq_some.1 hw).2
    refine (congrArg D₀.base.bits.pr (bit_const z _ _)).trans ((D₀.base.bits.pr_up _).trans ?_)
    exact (zero_add _).trans (if_pos ⟨(by omega : D₀.lines z.r ≤ l0), seen_top z l0⟩)
  have out : (program y).out .bit (.w1 l e) = some _ := congrArg (Option.map _) (if_pos made)
  exact (val y' ok' (p ▸ out)).symm.trans (val y ok out)
end ExactSeeds.Prep.Witness
