import Seed.Proof.Batch
/-! The map from the simulator's coins to real coins is one to one, and the claim follows. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Batch
open Classical Finset Polynomial
variable {F P R K : Type} [Field F] [Fintype P] [Fintype R] [Fintype K] {p : Plan F P R K} (g : Solver p)

/-- The simulator's last world, moved to the true values and rid of false constants. -/
def last (a : Index p → F) (ω : Coins p) (as : List (Act p)) : World F P R K :=
  strike p (fallen as) (move (fallen as) (shifts as) a (squaresOf a) (sim g a ω as))

variable (p) in
def coins (w : World F P R K) : Coins p :=
  (fun j r => (((w.1 j r).1.eval 0, fun m => (w.1 j r).1.coeff (m.val + 1)), fun m => (w.1 j r).2.coeff (m.val + 1)),
    fun k => ((w.2 k).eval 0, fun m => (w.2 k).coeff (m.val + 1)))

theorem world_coins {w : World F P R K} (hw : Deg p w) (hz : ∀ j r, (w.1 j r).2.eval 0 = 0) :
    world (coins p w) = w := by
  refine Prod.ext (funext fun j => funext fun r => Prod.ext (poly_of (hw.1 j r).1) ?_) (funext fun k => poly_of (hw.2 k))
  have := poly_of (hw.1 j r).2
  rwa [hz j r] at this

theorem last_spec (a : Index p → F) (ω : Coins p) {as : List (Act p)} (ho : Ordered as) (hD : #(fallen as) ≤ p.f) :
    world (coins p (last g a ω as)) = last g a ω as ∧ Keeps as (sim g a ω as) (last g a ω as) ∧
      ∀ i, (alpha (shifts as) (last g a ω as) i).eval 0 = a i := by
  have hw := inv g a ω as ho hD
  have hm := inv_move (as' := as) hw hD rfl a fun _ _ => rfl
  have hk := keeps_move hw hD (shifts as) (fun _ => rfl) ho a fun _ _ => rfl
  have ha := alpha_move_zero (shifts as) a (squaresOf a) (sim g a ω as) hD
  refine ⟨world_coins (deg_strike hD hm.deg) (zero_strike _ _), ⟨hk.agree.trans (agree_strike _ hm.zero) subset_rfl,
    fun hd t ht => ?_, fun c hc => ?_⟩, fun i => by rw [last, alpha_strike, ha]⟩
  · rw [hk.sq hd t ht, last, square, square, alpha_strike, zeta_strike]
    have := hm.sq hd t ht
    rw [square, eval_add, eval_pow, ha, squaresOf, if_pos ht] at this
    simpa using this
  · rw [hk.forms c hc, last]
    simp only [form, alpha_strike]

/-- The value parts of two worlds differ by d, and their extracted values at 0 agree. -/
def RelA (p : Plan F P R K) (d : World F P R K) (w w' : World F P R K) : Prop :=
  (∀ j r, (w.1 j r).1 = (w'.1 j r).1 + (d.1 j r).1) ∧ (∀ k, w.2 k = w'.2 k + d.2 k) ∧
    ∀ (E : Place p → Coef p) i, (alpha E w i).eval 0 = (alpha E w' i).eval 0
/-- The value parts are equal, and the masks differ by d, which is 0 at 0. -/
def RelZ (d : World F P R K) (w w' : World F P R K) : Prop :=
  (∀ j r, (w.1 j r).1 = (w'.1 j r).1) ∧ w.2 = w'.2 ∧
    ∀ j r, (w.1 j r).2 = (w'.1 j r).2 + (d.1 j r).2 ∧ (d.1 j r).2.eval 0 = 0

theorem RelA.move {d w w' : World F P R K} (h : RelA p d w w') {D : Finset P} (hD : #D ≤ p.f) (E : Place p → Coef p)
    (b : Index p → F) (y : Place p → F) : RelA p d (move D E b y w) (move D E b y w') := by
  refine ⟨fun j r => ?_, fun k => ?_, fun E' i => ?_⟩
  · simp only [Batch.move, h.1 j r, h.2.2 E]; ring
  · simp only [Batch.move, h.2.1 k, h.2.2 E]; ring
  · rw [alpha_move E E' b y w hD, alpha_move E E' b y w' hD, eval_add, eval_add, h.2.2 E', h.2.2 E]

theorem RelZ.alpha {d w w' : World F P R K} (h : RelZ d w w') (E : Place p → Coef p) (i : Index p) :
    alpha E w i = alpha E w' i := by
  cases i with
  | inl t => simp only [Batch.alpha, h.1]
  | inr k => simp only [Batch.alpha, h.2.1]

theorem RelZ.zero {d w w' : World F P R K} (h : RelZ d w w') (j : P) (r : R) :
    (w.1 j r).2.eval 0 = (w'.1 j r).2.eval 0 := by
  rw [(h.2.2 j r).1, eval_add, (h.2.2 j r).2, add_zero]

theorem RelZ.move {d w w' : World F P R K} (h : RelZ d w w') (D : Finset P) (E : Place p → Coef p)
    (b : Index p → F) (y : Place p → F) : RelZ d (move D E b y w) (move D E b y w') := by
  have hs : ∀ t, (square E w t).eval 0 = (square E w' t).eval 0 := fun t => by
    simp only [square, zeta, h.alpha E, eval_add, eval_finsetSum, eval_mul, h.zero]
  refine ⟨fun j r => ?_, ?_, fun j r => ⟨?_, (h.2.2 j r).2⟩⟩
  · simp only [Batch.move, h.1 j r, h.alpha E]
  · simp only [Batch.move, h.2.1, h.alpha E]
  · simp only [Batch.move, (h.2.2 j r).1, h.alpha E, hs]; ring

theorem RelZ.clean {d w w' : World F P R K} (h : RelZ d w w') (D : Finset P) (u : P) :
    RelZ d (clean p D u w) (clean p D u w') :=
  ⟨h.1, h.2.1, fun j r => ⟨by simp only [Batch.clean, h.zero u]; rw [(h.2.2 j r).1]; ring, (h.2.2 j r).2⟩⟩

theorem relA_sim (a : Index p → F) {d : World F P R K} {ω ω' : Coins p} (h : RelA p d (world ω) (world ω')) :
    ∀ as : List (Act p), #(fallen as) ≤ p.f → RelA p d (sim g a ω as) (sim g a ω' as)
  | [], _ => h
  | x :: as, hD => by
    have hD' := (Finset.card_le_card (fallen_sub x as)).trans hD
    have ih := relA_sim a h as hD'
    cases x with
    | corrupt u => exact ⟨ih.1, ih.2.1, fun E i => by
        have := ih.2.2 E i
        rwa [← alpha_clean (D := fallen as) u E (sim g a ω as), ← alpha_clean (D := fallen as) u E (sim g a ω' as)] at this⟩
    | squares E => exact ih.move hD' _ _ _
    | form c => exact ih.move hD' _ _ _
    | secret => exact ih

theorem relZ_sim (a : Index p → F) {d : World F P R K} {ω ω' : Coins p} (h : RelZ d (world ω) (world ω')) :
    ∀ as : List (Act p), RelZ d (sim g a ω as) (sim g a ω' as)
  | [] => h
  | .corrupt _ :: as => (relZ_sim a h as).clean _ _
  | .squares _ :: as => (relZ_sim a h as).move _ _ _ _
  | .form _ :: as => (relZ_sim a h as).move _ _ _ _
  | .secret :: as => relZ_sim a h as

theorem world_inj {ω ω' : Coins p} (h : world ω = world ω') : ω = ω' := by
  refine Prod.ext (funext fun j => funext fun r => ?_) (funext fun k => ?_)
  · have := congrFun (congrFun (congrArg Prod.fst h) j) r
    have h1 := poly_inj (congrArg Prod.fst this)
    have h2 := poly_inj (congrArg Prod.snd this)
    exact Prod.ext (Prod.ext h1.1 h1.2) h2.2
  · have := poly_inj (congrFun (congrArg Prod.snd h) k)
    exact Prod.ext this.1 this.2

/-- From the ideal tape to real coins, with the simulator's own values kept aside. -/
def lift (as : List (Act p)) (z : (Index p → F) × Coins p) : (Index p → F) × Coins p :=
  (fun i => (alpha 0 (world z.2) i).eval 0, coins p (last g z.1 z.2 as))

theorem lift_inj {as : List (Act p)} (ho : Ordered as) (hD : #(fallen as) ≤ p.f) : Function.Injective (lift g as) := by
  rintro ⟨a, ω⟩ ⟨a', ω'⟩ h
  have s := last_spec g a ω ho hD
  have s' := last_spec g a' ω' ho hD
  have hl : last g a ω as = last g a' ω' as := by
    rw [← s.1, ← s'.1]; exact congrArg world (congrArg Prod.snd h)
  obtain rfl : a = a' := funext fun i => by rw [← s.2.2 i, hl, s'.2.2 i]
  have h0 : ∀ i, (alpha 0 (world ω) i).eval 0 = (alpha 0 (world ω') i).eval 0 := congrFun (congrArg Prod.fst h)
  have rA : RelA p (world ω - world ω') (world ω) (world ω') := by
    refine ⟨fun j r => by simp, fun k => by simp, fun E i => ?_⟩
    have := h0 i
    cases i with
    | inl t =>
      simp only [alpha, eval_add] at this ⊢
      rw [add_right_cancel this]
    | inr k => exact this
  have mA := (relA_sim g a rA as hD).move hD (shifts as) a (squaresOf a)
  have e1 : ∀ j r, ((world ω).1 j r).1 = ((world ω').1 j r).1 := fun j r => by
    have h1 := mA.1 j r
    have h2 : ((last g a ω as).1 j r).1 = ((last g a ω' as).1 j r).1 := by rw [hl]
    have h3 : ((world ω - world ω').1 j r).1 = 0 := left_eq_add.mp (h2.symm.trans h1)
    exact sub_eq_zero.mp h3
  have e2 : (world ω).2 = (world ω').2 := funext fun k => by
    have h1 := mA.2.1 k
    have h2 : (last g a ω as).2 k = (last g a ω' as).2 k := by rw [hl]
    have h3 : (world ω - world ω').2 k = 0 := left_eq_add.mp (h2.symm.trans h1)
    exact sub_eq_zero.mp h3
  have rZ : RelZ (world ω - world ω') (world ω) (world ω') :=
    ⟨e1, e2, fun j r => ⟨by simp, by simp [world, pair, poly_zero]⟩⟩
  have mZ := (relZ_sim g a rZ as).move (fallen as) (shifts as) a (squaresOf a)
  have e3 : ∀ j r, ((world ω).1 j r).2 = ((world ω').1 j r).2 := fun j r => by
    have h2 : ((last g a ω as).1 j r).2 = ((last g a ω' as).1 j r).2 := by rw [hl]
    simp only [last, strike, mZ.zero j r] at h2
    have h3 : ((world ω - world ω').1 j r).2 = 0 := left_eq_add.mp ((sub_left_injective h2).symm.trans (mZ.2.2 j r).1)
    exact sub_eq_zero.mp h3
  rw [world_inj (Prod.ext (funext fun j => funext fun r => Prod.ext (e1 j r) (e3 j r)) e2)]

theorem chance_snd {Act Out A T : Type} [Fintype A] [Nonempty A] [Fintype T] (sys : Adaptive.System Act Out T)
    (env : Adaptive.Env Act Out) (n : ℕ) (W : List (Act × Out) → Prop) :
    Adaptive.chance (fun as x (z : A × T) => sys as x z.2) env n W = Adaptive.chance sys env n W := by
  have hv : ∀ (z : A × T) n, Adaptive.view (fun as x (z : A × T) => sys as x z.2) env z n =
      Adaptive.view sys env z.2 n := fun z n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Adaptive.view, ih]
  have e : {z : A × T // W (Adaptive.view (fun as x (z : A × T) => sys as x z.2) env z n)} ≃
      A × {t : T // W (Adaptive.view sys env t n)} :=
    { toFun := fun z => (z.1.1, ⟨z.1.2, hv z.1 n ▸ z.2⟩)
      invFun := fun z => ⟨(z.1, z.2.1), (hv (z.1, z.2.1) n).symm ▸ z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold Adaptive.chance
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Nat.card_eq_fintype_card (α := A)]
  push_cast
  rw [mul_div_mul_left _ _ hA]

theorem claim : Claim := by
  intro F P R K _ _ _ _ _ p g env n W hW
  rw [← chance_snd (A := Index p → F) (real p)]
  refine (Adaptive.chance_eq (ideal g) _ (fun as => Ordered as ∧ #(fallen as) ≤ p.f) rfl (fun as h => ?_) env n W hW).symm
  refine ⟨Equiv.ofBijective (lift g as) (Finite.injective_iff_bijective.mp (lift_inj g h.1 h.2)), fun z => ?_⟩
  have s := last_spec g z.1 z.2 h.1 h.2
  exact replay_eq g z.1 _ z.2 _ as h.1 h.2 (s.1.symm ▸ s.2.1) fun _ i => by
    have := s.2.2 i
    rwa [← s.1] at this
end Seed.Batch
