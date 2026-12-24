import Seed.Proof.PhaseBase
import Seed.Proof.PhasePoly
/-! # The algebra of the simulator's moves -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase
open Classical Finset Common
section Low
variable {F : Type} [Field F] {ι : Type}
theorem low_all {d : ℕ} {W : F → ι → F} : Low d W ↔ ∀ i, Low d fun x => W x i := ⟨fun h => h.apply, low_pi⟩
variable {M : Type} [AddCommGroup M] [Module F M] {d d' : ℕ} {g g' : F → M}
theorem Low.mono (h : Low d g) (hd : d ≤ d') : Low d' g := Uq.Poly.mono h (Nat.succ_le_succ hd)
theorem Low.add (h : Low d g) (h' : Low d g') : Low d fun x => g x + g' x := Uq.Poly.add h h'
theorem Low.sub (h : Low d g) (h' : Low d g') : Low d fun x => g x - g' x := Uq.Poly.sub h h'
theorem low_c (d : ℕ) (c : M) : Low d fun _ : F => c := low_const c
theorem Low.smul_const {s : F → F} (h : Low d s) (c : M) : Low d fun x => s x • c :=
  Uq.Poly.map (LinearMap.toSpanSingleton F M c) h
theorem Low.sum (s : Finset ι) {g : ι → F → M} (h : ∀ i ∈ s, Low d (g i)) : Low d fun x => ∑ i ∈ s, g i x :=
  Uq.Poly.sum s h
/-- Polynomials of degree at most d that agree on more than d points are equal. -/
theorem Low.eq_of (h : Low d g) (h' : Low d g') {J : Finset F} (hJ : d < #J) (e : ∀ j ∈ J, g j = g' j) : g = g' :=
  funext fun x => by rw [← Uq.through_poly h hJ x, ← Uq.through_poly h' hJ x, Uq.through_congr e]
end Low

namespace Game
open Core
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col]
theorem vanish_zero (C : Finset F) : vanish C 0 = 1 := by simp [vanish]
theorem vanish_mem {C : Finset F} (h0 : (0 : F) ∉ C) {x : F} (hx : x ∈ C) : vanish C x = 0 :=
  prod_eq_zero hx (by rw [div_self fun e => h0 (e ▸ hx), sub_self])
theorem low_vanish {C : Finset F} {d : ℕ} (hC : #C ≤ d) : Low d (vanish C) := by
  refine Low.mono ?_ hC
  clear hC
  induction C using Finset.induction_on with
  | empty => exact low_c 0 (1 : F)
  | insert h C hh ih =>
    have : Low 1 fun x : F => 1 - x / h := ⟨fun k => if k = 0 then 1 else - h⁻¹, fun x => by
      simp [sum_range_succ, div_eq_mul_inv, sub_eq_add_neg]⟩
    rw [card_insert_of_notMem hh, add_comm]
    rw [show vanish (insert h C) = fun x => (1 - x / h) * vanish C x from funext fun x => prod_insert hh]
    exact this.mul ih
theorem weight_off {U : Finset F} {j : F} (h : j ∉ U) (l : ℕ) : weight U j l = 0 := if_neg h
theorem weight_sum {U M : Finset F} (hU : U ⊆ M) {l' : ℕ} (hl : l' < #U) (l : ℕ) :
    ∑ j ∈ M, j ^ l' * weight U j l = if l = l' then 1 else 0 := by
  rw [← sum_subset hU fun j _ hj => by rw [weight_off hj, mul_zero]]
  have h := Lagrange.eq_interpolate (s := U) (v := id) (f := (Polynomial.X : Polynomial F) ^ l') (Set.injOn_id _)
    (by rw [Polynomial.degree_X_pow]; exact_mod_cast hl)
  have := congrArg (Polynomial.coeff · l) h
  simp only [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    id, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [this]
  exact sum_congr rfl fun j hj => by rw [weight, if_pos hj]

section Spread
variable {ι : Type} [Fintype ι] {pl : ι → I × ℕ} {U M : Finset F}
theorem spreadTo_off {j : F} (h : j ∉ U) (D : ι → F) : spreadTo pl U D j = 0 := by
  funext i; simp [spreadTo, weight_off h]
theorem spreadTo_zero (j : F) : spreadTo pl U (0 : ι → F) j = 0 := by funext i; simp [spreadTo]
theorem low_spreadTo {d : ℕ} {D : F → ι → F} (h : ∀ v, Low d (D · v)) (j : F) : Low d fun x => spreadTo pl U (D x) j :=
  low_all.2 fun i => Low.sum _ fun v _ => by
    split_ifs
    · simpa using (low_c 0 (weight U j (pl v).2)).mul (h v)
    · exact low_c _ _
theorem sum_spreadTo (hU : U ⊆ M) {D : ι → F} {v : ι} (hl : (pl v).2 < #U) (inj : ∀ v', pl v' = pl v → v' = v ∨ D v' =
    0)
    : ∑ j ∈ M, j ^ (pl v).2 * spreadTo pl U D j (pl v).1 = D v := by
  simp only [spreadTo, mul_sum]
  rw [sum_comm, sum_eq_single v]
  · simp only [if_true, ← mul_assoc, ← sum_mul, weight_sum hU hl, one_mul]
  · intro v' _ hv
    split_ifs with e
    · simp only [← mul_assoc, ← sum_mul, weight_sum hU hl]
      split_ifs with e'
      · rw [(inj v' (Prod.ext e e')).resolve_left hv, mul_zero]
      · rw [zero_mul]
    · simp
  · simp
end Spread

variable (w) in
/-- What the simulator's moves read: the first follower, the parties exposed then, the true polynomials, the target and
the solver's values. -/
structure Data where
  m : Member F w.τ
  C : Finset F
  W : F → V → F
  t : V → F
  u : (V → F) × (Tl → F)
namespace Data
variable (y : w.Data)
abbrev M : Finset F := active w.plan y.m
def ω (l : Dg) : F := y.t (w.base.digit l)
abbrev lin := w.base.lin (y.m.squares.getD 0) y.ω
abbrev cover := w.cover (y.m.squares.getD 0) y.ω
def d (x : F) : V → F := vanish y.C x • (y.u.1 - y.W 0)
def τ : F → Tl → F := through (insert 0 y.C) fun x => if x = 0 then y.u.2 else w.tail x
variable (w) in
/-- The change of the squares from the points a to the points b. -/
def gap (a b : V → F) (s : Slot w.τ) : F := ((w.base.square s).map fun v => a v ^ 2 - b v ^ 2).getD 0
/-- The shift that push leaves. -/
def pushed (δ : w.Shift) (U : Finset F) (d : F → V → F) : w.Shift := { δ with
  moved := δ.moved + d
  poly := fun κ j x => δ.poly κ j x + if κ then spreadTo (w.base.mask (active w.plan δ.m)) U
    (gap w ((δ.own + δ.moved) x) ((δ.own + δ.moved) x + d x)) j else spreadTo (w.base.place (active w.plan δ.m)) U (d
        x) j }
def first : w.Shift := pushed ⟨y.m, 0, y.ω, y.W, 0, some y.τ⟩ (y.M \ y.C) y.d
def rest (C : Finset F) (δ : w.Shift) (x : F) : V → F :=
  let T x := w.tail x - δ.tail.getD 0 x
  y.cover (T x) + vanish C x • (y.t - (y.W 0 + δ.moved 0) - y.cover (T 0))
/-- From the simulator's shift δ, with C exposed in the end, to a shift of real coins that gives the target. -/
def finish (C : Finset F) (δ : w.Shift) : w.Shift :=
  let p := pushed δ (y.M \ C) (y.rest C δ)
  { p with poly := fun κ j x => p.poly κ j x - if κ then vanish C x • p.poly true j 0 else 0 }

structure Ok : Prop where
  low : Low f y.W
  zero : 0 ∉ w.base.committee
  place : (w.base.place y.M).Injective ∧ (∀ v, (w.base.place y.M v).2 < #y.M - f) ∧
    Set.InjOn (w.base.mask y.M) {s | (w.base.square s).isSome} ∧ ∀ s, (w.base.mask y.M s).2 < #y.M - f
  sign : ∀ s, ∀ v ∈ w.base.square s, y.t v ^ 2 = y.W 0 v ^ 2
  solve : (∀ l, y.u.1 (w.base.digit l) = y.ω l) ∧ y.lin y.u = y.lin (y.t, w.tail 0)
  cover : ∀ t, (∀ l, y.cover t (w.base.digit l) = 0) ∧ y.lin (y.cover t, t) = 0
  tail : Low f w.tail
  small : y.C ⊆ w.base.committee ∧ #y.C ≤ f
/-- What a shift δ keeps, with C exposed so far. -/
structure Keeps (C : Finset F) (δ : w.Shift) : Prop where
  m : δ.m = y.m
  digits : δ.digits = y.ω
  own : δ.own = y.W
  low : Low f δ.moved
  deg : ∀ κ i, Low (degree w.τ κ) (δ.poly κ i)
  off : ∀ κ, ∀ i ∉ y.M \ y.C, δ.poly κ i = 0
  van : ∀ κ i, ∀ x ∈ y.C, δ.poly κ i x = 0
  const : ∀ i ∈ C, δ.poly true i 0 = 0
  values : ∀ x v, ∑ i ∈ y.M, i ^ (w.base.place y.M v).2 * δ.poly false i x (w.base.place y.M v).1 = δ.moved x v
  masks : ∀ x s, (w.base.square s).isSome →
    ∑ i ∈ y.M, i ^ (w.base.mask y.M s).2 * δ.poly true i x (w.base.mask y.M s).1 = gap w (y.W x) (y.W x + δ.moved x) s
/-- The values D and tails T open as those of the first move. -/
def Shows (D : F → V → F) (T : F → Tl → F) : Prop :=
  ∀ x, (∀ l, D x (w.base.digit l) = y.d x (w.base.digit l)) ∧ y.lin (D x, T x) = y.lin (y.d x, y.τ x)
def Tails (C : Finset F) (δ : w.Shift) : Prop :=
  ∃ T, δ.tail = some T ∧ Low f T ∧ (∀ x ∈ C, T x = w.tail x) ∧ y.Shows δ.moved T
/-- δ' leaves alone what δ gives to and from the parties of C. -/
def Agree (C : Finset F) (δ δ' : w.Shift) : Prop := δ'.m = δ.m ∧
  ∀ κ i x, i ∈ C ∨ x ∈ C → δ'.poly κ i x = δ.poly κ i x
theorem Agree.refl (C) (δ : w.Shift) : Agree C δ δ := ⟨rfl, fun _ _ _ _ => rfl⟩
theorem Agree.trans {C C' : Finset F} {δ δ' δ'' : w.Shift} (h : Agree C δ δ') (h' : Agree C' δ' δ'') (s : C ⊆ C') :
    Agree C δ δ'' := ⟨h'.1.trans h.1, fun κ i x a => (h'.2 κ i x (a.imp (@s i) (@s x))).trans (h.2 κ i x a)⟩

variable {y} (h : y.Ok) {C : Finset F} (hC : C ⊆ w.base.committee ∧ #C ≤ f)
include h hC
theorem Ok.room {l : ℕ} (hl : l < #y.M - f) : l < #(y.M \ C) := by
  have := le_card_sdiff C y.M
  omega
theorem Ok.van {x : F} (hx : x ∈ C) : vanish C x = 0 := vanish_mem (fun a => h.zero (hC.1 a)) hx
theorem Ok.sum_mask {a b : V → F} {s} (hs : (w.base.square s).isSome) : ∑ i ∈ y.M, i ^ (w.base.mask y.M s).2 *
    spreadTo (w.base.mask y.M) (y.M \ C) (gap w a b) i (w.base.mask y.M s).1 = gap w a b s :=
  sum_spreadTo sdiff_subset (h.room hC (h.place.2.2.2 s)) fun s' e => by
    cases hs' : w.base.square s' with
    | none => exact .inr (by simp [gap, hs'])
    | some v => exact .inl (h.place.2.2.1 (by simp [hs']) hs e)
theorem Ok.sum_place (D : V → F) (v) : ∑ i ∈ y.M, i ^ (w.base.place y.M v).2 *
    spreadTo (w.base.place y.M) (y.M \ C) D i (w.base.place y.M v).1 = D v :=
  sum_spreadTo sdiff_subset (h.room hC (h.place.2.1 v)) fun _ e => .inl (h.place.1 e)
omit h hC
theorem low_gap {a b : F → V → F} (ha : Low f a) (hb : Low f b) (s : Slot w.τ) :
    Low (2 * f) fun x => gap w (a x) (b x) s := by
  unfold gap
  cases w.base.square s with
  | none => exact low_c _ _
  | some v => exact (ha.apply v).sq.sub (hb.apply v).sq
theorem gap_self (a : V → F) : gap w a a = 0 := by funext s; cases e : w.base.square s <;> simp [gap, e]

/-- A push through the dealers outside C' of a change that vanishes on C. -/
theorem keeps_pushed (h : y.Ok) {C' : Finset F} (h0 : y.C ⊆ C) (h1 : C ⊆ C') (hC : C' ⊆ w.base.committee ∧ #C' ≤ f)
    {C'' : Finset F} (h2 : C'' ⊆ C') {δ : w.Shift} (hδ : y.Keeps C'' δ) {e : F → V → F} (lo : Low f e)
    (ez : ∀ x ∈ C, e x = 0) : y.Keeps C'' (pushed δ (y.M \ C') e) ∧ Agree C δ (pushed δ (y.M \ C') e) := by
  have sub : ∀ i ∉ y.M \ y.C, i ∉ y.M \ C' := fun i hi a => hi (sdiff_subset_sdiff Subset.rfl (h0.trans h1) a)
  have on : ∀ κ, ∀ i ∉ y.M \ C', ∀ x, (pushed δ (y.M \ C') e).poly κ i x = δ.poly κ i x := fun κ i hi x => by
    cases κ <;> simp [pushed, spreadTo_off hi]
  have ag : ∀ κ i x, i ∈ C ∨ x ∈ C → (pushed δ (y.M \ C') e).poly κ i x = δ.poly κ i x := by
    rintro κ i x (hi | hx)
    · exact on κ i (by simp [h1 hi]) x
    · cases κ <;> simp [pushed, ez x hx, gap_self, spreadTo_zero]
  have lw : Low f (δ.own + δ.moved) := hδ.own ▸ h.low.add hδ.low
  refine ⟨⟨hδ.m, hδ.digits, hδ.own, hδ.low.add lo, fun κ i => (hδ.deg κ i).add ?_, fun κ i hi => ?_, fun κ i x hx => ?_,
    fun i hi => ?_, fun x v => ?_, fun x s hs => ?_⟩, rfl, ag⟩
  · cases κ
    · exact low_spreadTo lo.apply i
    · exact low_spreadTo (low_gap lw (lw.add lo)) i
  · exact (funext (on κ i (sub i hi))).trans (hδ.off κ i hi)
  · rw [ag κ i x (.inr (h0 hx)), hδ.van κ i x hx]
  · rw [on true i (by simp [h2 hi]), hδ.const i hi]
  · simp only [pushed, hδ.m, Bool.false_eq_true, if_false, Pi.add_apply, mul_add, sum_add_distrib, hδ.values,
      h.sum_place hC]
  · simp only [pushed, hδ.m, if_true, Pi.add_apply, mul_add, sum_add_distrib, hδ.masks x s hs, h.sum_mask hC hs, hδ.own]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    simp [gap, hv, add_assoc]
theorem low_d (h : y.Ok) : Low f y.d := (low_vanish h.small.2).smul_const _
theorem keeps_first (h : y.Ok) : y.Keeps y.C y.first ∧ y.Tails y.C y.first := by
  have h0 : (0 : F) ∉ y.C := fun a => h.zero (h.small.1 a)
  refine ⟨(keeps_pushed h Subset.rfl Subset.rfl h.small Subset.rfl ⟨rfl, rfl, rfl, low_c _ 0, fun _ _ => low_c _ 0,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ => by simp [gap_self]⟩
    (low_d h) fun x hx => by simp [d, h.van h.small hx]).1, y.τ, rfl,
    low_through (by rw [card_insert_of_notMem h0]; exact Nat.succ_le_succ h.small.2) _, fun x hx => ?_,
    fun x => by simp [first, pushed]⟩
  rw [τ, Uq.through_node (mem_insert_of_mem hx), if_neg fun e : x = 0 => h0 (e ▸ hx)]

theorem keeps_finish [Fintype F] (h : y.Ok) (hC0 : y.C ⊆ C) (hC : C ⊆ w.base.committee ∧ #C ≤ f) {δ : w.Shift}
    (hδ : y.Keeps C δ) (ht : y.Tails C δ) : y.Keeps univ (y.finish C δ) ∧ Agree C δ (y.finish C δ) ∧
      y.Shows (y.finish C δ).moved w.tail ∧ y.W 0 + (y.finish C δ).moved 0 = y.t := by
  obtain ⟨T, e0, lT, hT, sh⟩ := ht
  have er : ∀ x, y.rest C δ x = y.cover (w.tail x - T x) +
      vanish C x • (y.t - (y.W 0 + δ.moved 0) - y.cover (w.tail 0 - T 0)) := fun x => by simp only [rest, e0,
          Option.getD_some]
  have lo : Low f (y.rest C δ) := by
    rw [funext er]
    exact Low.add (Uq.Poly.map y.cover (h.tail.sub lT)) ((low_vanish hC.2).smul_const _)
  obtain ⟨k, ag⟩ := keeps_pushed h hC0 Subset.rfl hC Subset.rfl hδ lo fun x hx => by simp [er, hT x hx, h.van hC hx]
  have end0 : y.W 0 + (δ.moved 0 + y.rest C δ 0) = y.t := by rw [er, vanish_zero, one_smul]; abel
  have d0 : y.d 0 = y.u.1 - y.W 0 := by rw [d, vanish_zero, one_smul]
  have ag' : ∀ κ i x, i ∈ C ∨ x ∈ C → (y.finish C δ).poly κ i x = (pushed δ (y.M \ C) (y.rest C δ)).poly κ i x := by
    rintro κ i x (hi | hx)
    · simp [finish, k.const i hi]
    · simp [finish, h.van hC hx]
  refine ⟨⟨k.m, k.digits, k.own, k.low, fun κ i => (k.deg κ i).sub ?_, fun κ i hi => ?_, fun κ i x hx => ?_,
    fun i _ => by simp [finish, vanish_zero], fun x v => ?_, fun x s hs => ?_⟩,
    ⟨rfl, fun κ i x a => (ag' κ i x a).trans (ag.2 κ i x a)⟩, fun x => ⟨fun l => ?_, ?_⟩, end0⟩
  · cases κ
    · exact low_c _ _
    · exact ((low_vanish hC.2).mono (show f ≤ 2 * f by omega)).smul_const _
  · funext x; simp [finish, k.off _ i hi]
  · rw [ag' κ i x (.inr (hC0 hx)), k.van κ i x hx]
  · simpa only [finish, Bool.false_eq_true, if_false, sub_zero] using k.values x v
  · simp only [finish, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
      mul_left_comm _ (vanish C x), ← mul_sum, k.masks _ s hs]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    rw [show y.W 0 + (pushed δ (y.M \ C) (y.rest C δ)).moved 0 = y.t from end0]
    simp [gap, hv, h.sign s v hv]
  · change δ.moved x _ + y.rest C δ x _ = _
    simp [er, (h.cover _).1, (sh x).1, (sh 0).1, d0, h.solve.1, ω]
  · change y.lin (δ.moved x + y.rest C δ x, _) = _
    have τ0 : y.τ 0 = y.u.2 := by rw [τ, Uq.through_node (mem_insert_self _ _), if_pos rfl]
    have e : ((δ.moved x + y.rest C δ x, w.tail x) : (V → F) × (Tl → F)) = (δ.moved x, T x) +
        (y.cover (w.tail x - T x), w.tail x - T x) + vanish C x • ((y.t, w.tail 0) - y.u - ((δ.moved 0, T 0) -
          (y.d 0, y.τ 0)) - (y.cover (w.tail 0 - T 0), w.tail 0 - T 0)) := by
      refine Prod.ext ?_ ?_
      · simp only [er, d0, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, add_assoc]
        congr 3
        abel
      · simp [τ0]
    rw [e]
    simp only [map_add, map_smul, map_sub y.lin, (h.cover _).2, (sh x).2, (sh 0).2, h.solve.2, sub_self, smul_zero,
        add_zero]
end Data

theorem push_shift (σ : w.State) (δ U d) : (push σ δ U d).shift = Data.pushed δ U d := rfl
theorem keeps_clean {y : w.Data} (h : y.Ok) {σ : w.State} {j : F} (hj : j ∉ σ.exposed) (hC0 : y.C ⊆ σ.exposed)
    (hC : insert j σ.exposed ⊆ w.base.committee ∧ #(insert j σ.exposed) ≤ f) (hδ : y.Keeps σ.exposed σ.shift)
    (ht : y.Tails σ.exposed σ.shift) : y.Keeps (insert j σ.exposed) (clean σ j).shift ∧
      y.Tails (insert j σ.exposed) (clean σ j).shift ∧ Data.Agree σ.exposed σ.shift (clean σ j).shift := by
  have hC' : σ.exposed ⊆ w.base.committee ∧ #σ.exposed ≤ f :=
    ⟨(subset_insert _ _).trans hC.1, (card_le_card (subset_insert _ _)).trans hC.2⟩
  obtain ⟨T, e0, lT, hT, sh⟩ := ht
  let t := (vanish σ.exposed j)⁻¹ • (w.tail j - T j)
  let δ : w.Shift := { σ.shift with
    tail := some fun x => T x + vanish σ.exposed x • t
    poly := fun κ i x => σ.shift.poly κ i x + if κ then vanish σ.exposed x •
      ((∑ l ∈ range (#y.M - f), weight (y.M \ insert j σ.exposed) i l * j ^ l) • σ.shift.poly true j 0 -
        if i = j then σ.shift.poly true j 0 else 0) else 0 }
  have ec : (clean σ j).shift = Data.pushed δ (y.M \ insert j σ.exposed) fun x => vanish σ.exposed x • y.cover t := by
    simp only [clean, e0, push_shift, hδ.m, hδ.digits, δ, t]
  have e : ∀ κ i x, δ.poly κ i x = σ.shift.poly κ i x + if κ then vanish σ.exposed x •
      ((∑ l ∈ range (#y.M - f), weight (y.M \ insert j σ.exposed) i l * j ^ l) • σ.shift.poly true j 0 -
        if i = j then σ.shift.poly true j 0 else 0) else 0 := fun _ _ _ => rfl
  have ag : ∀ κ i x, i ∈ σ.exposed ∨ x ∈ σ.exposed → δ.poly κ i x = σ.shift.poly κ i x := by
    rintro κ i x (hi | hx)
    · simp [e, weight_off (show i ∉ y.M \ insert j σ.exposed by simp [hi]), show i ≠ j from fun a => hj (a ▸ hi)]
    · simp [e, h.van hC' hx]
  have k : y.Keeps (insert j σ.exposed) δ := by
    refine ⟨hδ.m, hδ.digits, hδ.own, hδ.low, fun κ i => ?_, fun κ i hi => ?_, fun κ i x hx => ?_, fun i hi => ?_,
      fun x v => ?_, fun x s hs => ?_⟩
    · refine (hδ.deg κ i).add ?_
      cases κ
      · exact low_c _ _
      · exact ((low_vanish hC'.2).mono (show f ≤ 2 * f by omega)).smul_const _
    · funext x
      have : i ∉ y.M \ insert j σ.exposed := fun a =>
        hi (sdiff_subset_sdiff Subset.rfl (hC0.trans (subset_insert _ _)) a)
      rw [e, hδ.off κ i hi]
      by_cases a : i = j
      · simp [← a, hδ.off true i hi]
      · simp [weight_off this, a]
    · rw [ag κ i x (.inr (hC0 hx)), hδ.van κ i x hx]
    · rcases mem_insert.1 hi with rfl | hi
      · simp [e, weight_off, vanish_zero]
      · rw [ag true i 0 (.inl hi), hδ.const i hi]
    · simp only [e, Bool.false_eq_true, if_false, add_zero, hδ.values]; rfl
    · simp only [e, if_true, Pi.add_apply, mul_add, sum_add_distrib, hδ.masks x s hs]
      refine add_eq_left.2 ?_
      by_cases hA : j ∈ y.M
      · have hl := h.place.2.2.2 s
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_left_comm _ (vanish σ.exposed x), ← mul_sum, mul_sub,
          sum_sub_distrib, ite_apply, Pi.zero_apply, mul_ite, mul_zero, sum_ite_eq', if_pos hA]
        have : ∑ i ∈ y.M, i ^ (w.base.mask y.M s).2 * ∑ l ∈ range (#y.M - f),
            weight (y.M \ insert j σ.exposed) i l * j ^ l = j ^ (w.base.mask y.M s).2 := by
          simp only [mul_sum, ← mul_assoc]
          rw [sum_comm]
          simp only [← sum_mul, weight_sum sdiff_subset (h.room hC hl), ite_mul, one_mul, zero_mul, sum_ite_eq',
            mem_range, hl, if_true]
        simp only [← mul_assoc, ← sum_mul, this, sub_self]
      · simp [hδ.off true j (by simp [hA])]
  obtain ⟨k', ag'⟩ := Data.keeps_pushed h hC0 (subset_insert _ _) hC Subset.rfl k
    ((low_vanish hC'.2).smul_const (y.cover t)) fun x hx => by simp [h.van hC' hx]
  rw [ec]
  refine ⟨k', ⟨_, rfl, lT.add ((low_vanish hC'.2).smul_const _), fun x hx => ?_, fun x => ⟨fun l => ?_, ?_⟩⟩,
    rfl, fun κ i x a => (ag'.2 κ i x a).trans (ag κ i x a)⟩
  · rcases mem_insert.1 hx with rfl | hx
    · have : vanish σ.exposed x ≠ 0 := prod_ne_zero_iff.2 fun c hc a => hj (by
        have c0 : c ≠ 0 := fun b => h.zero (hC'.1 (b ▸ hc))
        rwa [(div_eq_one_iff_eq c0).1 (sub_eq_zero.1 a).symm])
      simp [t, smul_smul, mul_inv_cancel₀ this]
    · simp [h.van hC' hx, hT x hx]
  · change σ.shift.moved x _ + _ = _
    simp [(h.cover _).1, (sh x).1]
  · change y.lin ((σ.shift.moved x, T x) + vanish σ.exposed x • (y.cover t, t)) = _
    rw [map_add, map_smul, (h.cover _).2, smul_zero, add_zero, (sh x).2]
end Game
end Seed.Phase
