import RimeCapped.Levers.Proof.Any.Copy.Steps
import RimeCapped.Levers.Proof.Any.Copy.Joint
import RimeCapped.Levers.Proof.Any.Copy.Measures
/-! # Any T of N: the mean chance over pool, slots and tape, under the steps of the late box -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function MeasureTheory Common Levers.Row
open Flurry.Bridged (lintegral_mean measurable_mean)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ h : ℕ} {A : Mat} {x φ : Centre} {p p' : Box.Player G Prop} {T : Bytes → Option Out}
  {d d' : Desk G} {g g' : Ledger G} {m n : Name G} {c : Challenge}

instance (G : Sharing) : IsProbabilityMeasure (tapes G) := by unfold tapes; infer_instance
/-- The tape with a new value in one cell. -/
def Tape.renew (ω : Tape G) (b : Bool) (m : Name G) (h : m.2 < G.ρ.Qa) (a : Centre) : Tape G :=
  update ω m.1 (update (ω m.1) (b, ⟨m.2, h⟩) a)
theorem cell_renew_self (ω : Tape G) (b : Bool) (h : m.2 < G.ρ.Qa) (a : Centre) : (ω.renew b m h a).cell b m = a := by
  rw [Tape.cell, Tape.renew, update_self, at_update_self]
theorem cell_renew_ne (ω : Tape G) {b b' : Bool} (h : m.2 < G.ρ.Qa) (a : Centre) (ne : b' ≠ b ∨ n ≠ m) :
    (ω.renew b m h a).cell b' n = ω.cell b' n := by
  rw [Tape.cell, Tape.renew, Tape.cell]
  by_cases e : n.1 = m.1
  · rw [e, update_self, at_update_ne _ h a (ne.imp_right fun q e' => q (Prod.ext e e'))]
  · rw [update_of_ne e]
theorem measurable_renew {Y : Type} [MeasurableSpace Y] (b : Bool) (h : m.2 < G.ρ.Qa) {ω : Y → Tape G} {a : Y → Centre}
    (hω : Measurable ω) (ha : Measurable a) : Measurable fun y => (ω y).renew b m h (a y) :=
  measurable_update'.comp (hω.prodMk (measurable_update'.comp (((measurable_pi_apply m.1).comp hω).prodMk ha)))
/-- One cell of the tape may be drawn anew. -/
theorem lintegral_cell (b : Bool) (h : m.2 < G.ρ.Qa) {H : Tape G → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H ω ∂tapes G = ∫⁻ ω, ∫⁻ a, H (ω.renew b m h a) ∂standard ∂tapes G := by
  have anew {H : Tape G → ℝ≥0∞} (hH : Measurable H) :
      ∫⁻ ω, H ω ∂tapes G = ∫⁻ ω, ∫⁻ τ, H (update ω m.1 τ) ∂(Levers.tapes G.ρ) ∂tapes G := by
    have u : Measurable fun v : Tape G × Levers.Tape G.ρ => update v.1 m.1 v.2 := measurable_update'
    rw [← lintegral_prod (fun v : Tape G × Levers.Tape G.ρ => H (update v.1 m.1 v.2)) (hH.comp u).aemeasurable,
      ← lintegral_map hH u, tapes, map_update fun _ => Levers.tapes G.ρ]
  rw [anew hH, anew (H := fun ω => ∫⁻ a, H (ω.renew b m h a) ∂standard)
    (hH.comp (measurable_renew b h measurable_fst measurable_snd)).lintegral_prod_right']
  refine lintegral_congr fun ω => ?_
  rw [Levers.lintegral_cell (b, ⟨m.2, h⟩) (G := fun τ => H (update ω m.1 τ)) (hH.comp (measurable_update ω))]
  simp only [Tape.renew, update_self, update_idem]
theorem measurable_renewed (b : Bool) (h : m.2 < G.ρ.Qa) {H : Tape G × Centre → ℝ≥0∞} (hH : Measurable H) :
    Measurable fun v : (Tape G × Centre) × Centre => H (v.1.1.renew b m h v.2, v.1.2) :=
  hH.comp ((measurable_renew b h measurable_fst.fst measurable_snd).prodMk measurable_fst.snd)
theorem lintegral_renewed (b : Bool) (h : m.2 < G.ρ.Qa) {H : Tape G × Centre → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, ∫⁻ ξ, H (ω, ξ) ∂standard ∂tapes G = ∫⁻ ω, ∫⁻ ξ, ∫⁻ a, H (ω.renew b m h a, ξ) ∂standard ∂standard ∂tapes G := by
  rw [lintegral_cell b h hH.lintegral_prod_right']
  exact lintegral_congr fun ω => lintegral_lintegral_swap
    (hH.comp ((measurable_renew b h measurable_const measurable_fst).prodMk measurable_snd)).aemeasurable

/-- The vectors of all slots. The cell of an open slot holds the standard normal vector behind it. -/
def slotsOf (x : Centre) (ω : Tape G) (m : Name G) : Centre := slotOf G.ρ x (ω.cell false m)
/-- The mean chance when pool and slots are independent normal vectors with the precisions that the ledger gives. -/
def mixed (A : Mat) (x φ : Centre) (p : Box.Player G Prop) (T : Bytes → Option Out) (d : Desk G) (g : Ledger G) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ ξ, onTape false A φ 0 ω p T d g (poolOf x g ξ, slotsOf x ω) ∂standard ∂tapes G
section Measurable
variable {Y : Type} [MeasurableSpace Y]
theorem measurable_slotsOf {ω : Y → Tape G} (hω : Measurable ω) : Measurable fun y => slotsOf x (ω y) :=
  Measurable.of_eval fun m => (measurable_slotOf x).comp ((measurable_cell false m).comp hω)
theorem measurable_late {ω : Y → Tape G} {V : Y → Centre} {W : Y → Name G → Centre} (hω : Measurable ω) (hV : Measurable V)
    (hW : Measurable W) : Measurable fun y => onTape false A φ 0 (ω y) p T d g (V y, W y) :=
  (measurable_onTape false A φ p T d g).comp (f := fun y => (((0 : Centre), ω y), ((V y, W y) : Vectors G)))
    ((measurable_const.prodMk hω).prodMk (hV.prodMk hW))
theorem measurable_mixed : Measurable fun v : Tape G × Centre => onTape false A φ 0 v.1 p T d g (poolOf x g' v.2, slotsOf x v.1) :=
  measurable_late measurable_fst ((measurable_poolOf x g').comp measurable_snd) (measurable_slotsOf measurable_fst)
end Measurable

theorem mixed_ret (a : Prop) : mixed A x φ (.ret a) T d g = ind a := by
  simp only [mixed, onTape, worth_ret, lintegral_const, measure_univ, mul_one]
theorem mixed_mix {β : Type} {l : PMF β} {p' : β → Box.Player G Prop} {T' : β → Bytes → Option Out} {d' : β → Desk G}
    (eq : ∀ V ω s, onTape false A φ V ω p T d g s = mean l fun a => onTape false A φ V ω (p' a) (T' a) (d' a) g s) :
    mixed A x φ p T d g = mean l fun a => mixed A x φ (p' a) (T' a) (d' a) g := by
  simp only [mixed, eq]
  exact (lintegral_congr fun ω => lintegral_mean standard l fun a => measurable_mixed.comp measurable_prodMk_left).trans
    (lintegral_mean _ l fun a => measurable_mixed.lintegral_prod_right')
theorem mixed_slot (F : Fit G κ ℓ) (t : Tidy d' (g.1 + 1, g.2)) (o : Opens d d' m)
    (eq : ∀ V ω s, onTape false A φ V ω p T d g s = onTape false A φ V ω p' T d' (g.1 + 1, g.2)
      (s.1 - cutOf g s.1 (ω.cell false m), update s.2 m (cutOf g s.1 (ω.cell false m)))) :
    mixed A x φ p T d g = mixed A x φ p' T d' (g.1 + 1, g.2) := by
  have fresh (ω : Tape G) (a : Centre) (n : Name G) (h : d'.Fresh n) : (ω.renew false m o.lt a).cell false n = ω.cell false n :=
    cell_renew_ne ω o.lt a (.inr fun e => o.now (e ▸ h))
  have other (ω : Tape G) (a : Centre) {n : Name G} (h : n ≠ m) : slotsOf x (ω.renew false m o.lt a) n = slotsOf x ω n := by
    rw [slotsOf, cell_renew_ne ω o.lt a (.inr h), slotsOf]
  rw [mixed, mixed, lintegral_renewed false o.lt measurable_mixed, lintegral_renewed false o.lt measurable_mixed]
  refine lintegral_congr fun ω => ?_
  have law := open_joint F.row.1 t.psd x (H := fun v =>
    onTape false A φ 0 ω p' T d' (g.1 + 1, g.2) (v.1, update (slotsOf x ω) m v.2))
    (measurable_late measurable_const measurable_fst ((measurable_update _).comp measurable_snd))
  refine Eq.trans (lintegral_congr fun ξ => lintegral_congr fun a => ?_)
    (law.trans (lintegral_congr fun ξ => lintegral_congr fun a => ?_))
  · rw [eq, cell_renew_self]
    refine onTape_congr F A φ p' T t 0 0 ⟨rfl, fun n _ => ?_, fresh ω a, fun n _ => cell_renew_ne ω o.lt a (.inl (by simp))⟩
    by_cases c : n = m
    · simp only [c, update_self]
    · simp only [update_of_ne c, other ω a c]
  · symm
    refine onTape_congr F A φ p' T t 0 0 ⟨rfl, fun n _ => ?_, fresh ω a, fun n _ => cell_renew_ne ω o.lt a (.inl (by simp))⟩
    by_cases c : n = m
    · simp only [c, update_self, slotsOf, cell_renew_self]
    · simp only [update_of_ne c, other ω a c]
theorem mixed_close (F : Fit G κ ℓ) (t : Tidy d g) (t' : Tidy d' (g.1 - 1, g.2)) (o : Shuts d d' m)
    (eq : ∀ V ω s, onTape false A φ V ω p T d g s = onTape false A φ V ω p' T d' (g.1 - 1, g.2) (s.1 + s.2 m, s.2)) :
    mixed A x φ p T d g = mixed A x φ p' T d' (g.1 - 1, g.2) := by
  have h := t.lt o.was
  rw [mixed, mixed, lintegral_renewed false h measurable_mixed]
  refine lintegral_congr fun ω => ?_
  refine Eq.trans (lintegral_congr fun ξ => lintegral_congr fun a => ?_) (close_joint F.row.1 t.psd (t.pos o.was) x (H := fun V =>
    onTape false A φ 0 ω p' T d' (g.1 - 1, g.2) (V, slotsOf x ω)) (measurable_late measurable_const measurable_id measurable_const))
  rw [eq]
  refine onTape_congr F A φ p' T t' 0 0 ⟨?_, fun n hn => ?_, fun n hn => cell_renew_ne ω h a
    (.inr fun e => t.used o.was (o.fresh _ (e ▸ hn))), fun n _ => cell_renew_ne ω h a (.inl (by simp))⟩
  · simp only [slotsOf, cell_renew_self]
  · simp only [slotsOf, cell_renew_ne ω h a (n := n) (.inr fun e => o.now (e ▸ hn))]
theorem measurable_weighted (w shift u : Centre) (z : Pair) : Measurable fun v : Tape G × Centre =>
    .ofReal (bell w (cast z - (centreOf G.ρ c φ (slotsOf x v.1 m) (v.1.cell true n) + shift))) *
      onTape false A φ 0 v.1 p T d g' (poolOf x g v.2 + slotsOf x v.1 m - u, slotsOf x v.1) := by
  have s : Measurable fun v : Tape G × Centre => slotsOf x v.1 m := (measurable_pi_apply m).comp (measurable_slotsOf measurable_fst)
  exact ((measurable_bell _).comp (measurable_const.sub
    ((measurable_centreOf c φ s ((measurable_cell true n).comp measurable_fst)).add_const _))).ennreal_ofReal.mul
    (measurable_late measurable_fst ((((measurable_poolOf x g).comp measurable_snd).add s).sub_const _)
      (measurable_slotsOf measurable_fst))
/-- The weight of one summed response z, joined with the rest of the run. -/
theorem mixed_release (F : Fit G κ ℓ) (t : Tidy d g) (hn : n.2 < G.ρ.Qa) (hc : Peak G.ρ.P c) (h1 : 1 ≤ h) {I : G.ρ.Places}
    (t' : Tidy d' (g.1 - 1, (h, I, c) :: g.2)) (o : Shuts d d' m) (dead : ¬ d'.Live n) (shift : Centre) (z : Pair) :
    ∫⁻ ω, ∫⁻ ξ, .ofReal (bell (widened h G.ρ.η I) (cast z - (centreOf G.ρ c φ (slotsOf x ω m) (ω.cell true n) + shift))) *
      onTape false A φ 0 ω p T d' (g.1 - 1, (h, I, c) :: g.2) (poolOf x g ξ + slotsOf x ω m - takenOf h I c φ shift z, slotsOf x ω)
      ∂standard ∂tapes G =
    .ofReal (bell (widened h 0 I) (cast z - (turn G.ρ.υ1 G.ρ.υ2 c x - turn 1 1 c φ + shift))) *
      mixed A x φ p T d' (g.1 - 1, (h, I, c) :: g.2) := by
  have hm := t.lt o.was
  have w := measurable_weighted (A := A) (x := x) (φ := φ) (p := p) (T := T) (d := d') (g := g) (g' := (g.1 - 1, (h, I, c) :: g.2))
    (m := m) (n := n) (c := c) (widened h G.ρ.η I) shift (takenOf h I c φ shift z) z
  rw [lintegral_renewed true hn w, lintegral_renewed false hm (measurable_renewed _ hn w).lintegral_prod_right', mixed,
    ← lintegral_const_mul _ measurable_mixed.lintegral_prod_right']
  refine lintegral_congr fun ω => ?_
  refine Eq.trans (lintegral_congr fun ξ => lintegral_congr fun a => lintegral_congr fun a' => ?_)
    (release_joint F.row.1 t.psd (t.pos o.was) hc h1 I x φ shift z
      (H := fun V => onTape false A φ 0 ω p T d' (g.1 - 1, (h, I, c) :: g.2) (V, slotsOf x ω))
      (measurable_late measurable_const measurable_id measurable_const))
  have near (i : Name G) : ((ω.renew false m hm a).renew true n hn a').cell false i = (ω.renew false m hm a).cell false i :=
    cell_renew_ne _ hn a' (.inl (by simp))
  have own : slotsOf x ((ω.renew false m hm a).renew true n hn a') m = slotOf G.ρ x a := by rw [slotsOf, near, cell_renew_self]
  simp only [own, cell_renew_self]
  refine congrArg _ (onTape_congr F A φ p T t' 0 0 ⟨rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩)
  · simp only [slotsOf, near, cell_renew_ne ω hm a (n := i) (.inr fun e => o.now (e ▸ hi))]
  · rw [near, cell_renew_ne ω hm a (.inr fun e => t.used o.was (o.fresh _ (e ▸ hi)))]
  · rw [cell_renew_ne _ hn a' (.inr fun e => dead (e ▸ hi)), cell_renew_ne ω hm a (.inl (by simp))]
end RimeCapped.Levers.Any
