import QuantumJoin.JoinedSystem
import QuantumLedger.RealWidthInstance
import QuantumEngine.LinearAmpTheorem
/-! The whole argument, end to end. -/
open Finset Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace LedgerJoin
open QuantumRewinding QueryEngine BindingLedger BindingLedger.Par
variable {W X Y Pt K Rs Pl Key Wd Mx : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key]
  (π : Key → ℝ) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl}

/-- The hypotheses of the linear bound (FullL) for one use, less the word facts, the weight of bad labels, the energy on Theta and Lin. -/
structure Engine (ν : QueryEngine.Num) (U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β) : Prop where
  ok : ∀ κ, (U κ).Ok ν.e ν.cb ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb
  n0 : 0 < ν.n
  r0 : 0 < ν.r
  par : ν.P.Hyp
  hν : ν.P.ν = ν.Φ.ν
  c0 : 0 < 1 - ν.P.e2 - (ν.η + ν.Φ.ζ)
  hC : 1 ≤ ν.P.C
  eT : ν.eT = 0
  entry : AdvIn π (fun κ => (U κ).inst) ν.cm ν.r ν.n ν.Cd ν.Ch
  run : AdvRun π (fun κ => (U κ).inst) ν.Φ ν.lb (fun κ => ((U κ).inst).amp ν.Φ ν.P ν.n) ν.Cf ν.Xc
/-- The hypotheses of onceL on the second use, less the word facts, the count, the weight of bad labels and Lin. -/
structure Again (ν ν' : QueryEngine.Num) {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} (C : ∀ κ, QueryEngine.Charge (U κ)) : Prop where
  two : ν'.n = 2
  cm0 : ∀ i, 0 < ν'.cm i
  cm1 : ∀ κ Z i, 1 + (U κ).M.eps Z i / (U κ).τ Z i ≤ ν'.cm i
  η0 : 0 ≤ ν'.η
  fit : ∀ κ, (C κ).inst.P.Fit ν'.Φ ν'.cm ν'.r ν'.t
  same : ν'.r = ν.r ∧ ν'.t = ν.t ∧ ν'.lb = ν.lb
  e1 : 1.03 * ν.P.e1 ≤ ν'.P.e1
  r0 : 0 < ν'.r
  par : ν'.P.Hyp
  hν : ν'.P.ν = ν'.Φ.ν
  c0 : 0 < 1 - ν'.P.e2 - (ν'.η + ν'.Φ.ζ)
  hC : 1 ≤ ν'.P.C
  run : AdvRun π (fun κ => (C κ).inst) ν'.Φ ν'.lb (fun κ => (C κ).inst.amp ν'.Φ ν'.P ν'.n) ν'.Cf ν'.Xc
/-- The parameters of Amp, linear form. -/
structure Lin (ν : QueryEngine.Num) (y : ℝ) : Prop where
  δ1 : ν.P.δ < 1
  hy : (ν.n : ℝ) ≤ y
  a1 : ν.a y ≤ 1 / 4
variable {π}
theorem Engine.use {ν : QueryEngine.Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} (h : Engine π ν U) (κ) :
    (U κ).Ok ν.e ν.cb ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb := h.ok κ
theorem Engine.fullL {ν : QueryEngine.Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} (h : Engine π ν U) {y} (l : Lin ν y)
    (w : ∀ κ u, (U κ).M.W u) (x : ν.Xb = 0) : FullL π ν y U (fun κ u => (U κ).M.valid u = ∅) fun _ _ => False :=
  ⟨⟨⟨fun κ u _ _ => w κ u, by simp [Inst.b, x], h.n0, h.r0, h.par, l.δ1, h.hν, h.c0, h.hC, l.hy, l.a1, h.run⟩,
    (sum_eq_zero fun κ _ => mul_eq_zero_of_right _ ((h.use κ).inst.ops.eT_zero _ fun _ c => c)).le.trans h.eT.ge, h.entry⟩, h.use⟩
theorem charge_ok {ν ν' : QueryEngine.Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} (h : Engine π ν U) {C : ∀ κ, QueryEngine.Charge (U κ)}
    (c : ∀ κ, (C κ).Ok ν') (e : ν'.r = ν.r ∧ ν'.t = ν.t ∧ ν'.lb = ν.lb) (κ) :
    (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η :=
  ⟨by rw [e.1, e.2.1, e.2.2]; exact (h.use κ).hyp.charge (c κ).count, (h.use κ).std.once_ok (h.use κ).hyp (c κ).cm0 (c κ).cm1,
    (c κ).fit, (𝒯 κ).comp.φ_norm, (c κ).η0, fun _ v => absurd rfl v⟩
theorem uni_norm {m : Matrix W W ℂ} (h : UniM m) (v : W → ℂ) : ∑ w, ‖m.mulVec v w‖ ^ 2 = ∑ w, ‖v w‖ ^ 2 := by
  have e : ∀ u : W → ℂ, ((∑ w, ‖u w‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    simp [dotProduct, Complex.conj_mul']
  refine Complex.ofReal_injective ?_
  rw [e, e, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h.1, Matrix.vecMul_one]
/-- A coin cell keeps its uniform law. -/
theorem cell_law (T : Two W X Y Pt (Vl K k Rs)) (z : Pt) (E : Vl K k Rs → Prop) :
    ‖pj (fun b => E (b.2 z)) T.comp.φ‖ ^ 2 = share E := by
  have n : ∀ D g t, ∑ w, ‖T.vec D g t w‖ ^ 2 = 1 := fun D g t => by
    induction t with
    | zero => exact (uni_norm (T.uv 0) _).trans T.unit
    | succ t ih => rw [Two.vec, uni_norm (T.uv _), uni_norm (T.un _ _), uni_norm (T.uo _ _), ih]
  have s : ∀ (H : X → Y) g, (∑ w, if E (g z) then ‖T.real H g w‖ ^ 2 else 0) = if E (g z) then 1 else 0 := fun H g => by
    split_ifs; exacts [n _ _ _, sum_const_zero]
  have c : (∑ g : Pt → Vl K k Rs, if E (g z) then (1 : ℝ) else 0) = #{v | E v} * Fintype.card ({j // j ≠ z} → Vl K k Rs) := by
    rw [← (Equiv.funSplitAt z _).symm.sum_comp, Fintype.sum_prod_type]
    simp [← sum_filter]
  have p : ∀ (A : Type) [Fintype A] [Nonempty A], (Fintype.card A : ℝ) ≠ 0 := fun A _ _ => by simp
  rw [T.comp_pr fun _ g => E (g z), Two.Pr, share]
  simp only [s, c, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_mul_left _ _ (p _), Fintype.card_congr (Equiv.funSplitAt z _), Fintype.card_prod, Nat.cast_mul,
    mul_div_mul_right _ _ (p _)]

/-- The ledger inside the run. The matrix is read from the coin cell z0. -/
structure Run {Γ : ℕ} {β : Bg} (S : ∀ κ, Seal (𝒯 κ) pl Γ β) (P : Key → Mx → Par Wd) where
  z0 : Pt
  μ : Vl K k Rs → Mx
  out : ∀ κ a, W → Out (P κ a)
  /-- the first point of the proof at each position of the output -/
  pos : Key → W → ℕ → Pt
  /-- the mined forms with the ports of the reader's bodies -/
  items : ∀ κ (b : B2 W X Y Pt (Vl K k Rs)), List (P κ (μ (b.2 z0))).Item
  chain : ∀ κ b, (S κ).Pi b → chain (items κ b) = (out κ _ b.1.1).ch
  /-- native rules, Tie, Approve's tests, ranges of named openings -/
  clean : ∀ κ b, (S κ).Pi b → ((out κ _ b.1.1).view (items κ b)).Clean
namespace Run
variable {Γ : ℕ} {β : Bg} {ϵ : ℝ} {S : ∀ κ, Seal (𝒯 κ) pl Γ β} {P : Key → Mx → Par Wd} (R : Run S P)
abbrev par (κ : Key) (g : Pt → Vl K k Rs) : Par Wd := P κ (R.μ (g R.z0))
abbrev of (κ : Key) (w : W) (g : Pt → Vl K k Rs) : Out (R.par κ g) := R.out κ _ w
abbrev view (κ : Key) (b : B2 W X Y Pt (Vl K k Rs)) : View (R.par κ b.2) := (R.out κ _ b.1.1).view (R.items κ b)
variable (π 𝒯) in
/-- The mean chance that the final measurement meets p. -/
def pr (p : Key → B2 W X Y Pt (Vl K k Rs) → Prop) : ℝ := ∑ κ, π κ * ‖pj (p κ) (𝒯 κ).comp.φ‖ ^ 2
variable (π) in
/-- The chances of False and Flag on Π, of a matrix that does not bind, and of the clear collisions. -/
def pFalse : ℝ := pr π 𝒯 fun κ b => (S κ).Pi b ∧ (R.view κ b).Fls
variable (π) in
def pFlag (s : Bool) : ℝ := pr π 𝒯 fun κ b => (S κ).Pi b ∧ (R.out κ _ b.1.1).Flag s (R.items κ b)
variable (π) in
def pEither (s : Bool) : ℝ :=
  pr π 𝒯 fun κ b => (S κ).Pi b ∧ ((R.view κ b).Fls ∨ (R.out κ _ b.1.1).Flag s (R.items κ b))
variable (π) in
def pLoose : ℝ := pr π 𝒯 fun κ b => ¬ (R.par κ b.2).Bind
variable (π) in
def col254 : ℝ := pr π 𝒯 fun κ b => Col (R.par κ b.2).bits (R.view κ b).short
variable (π) in
def colω : ℝ := pr π 𝒯 fun κ b => Col (R.par κ b.2).cut (R.view κ b).wide
/-- On Π every mined form is selected and its label is the chain's own. -/
structure All {ν : QueryEngine.Num} (U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β) (L : ∀ κ, Led (U κ).M (P κ)) : Prop where
  val : ∀ κ, ∃ om, (L κ).All om
  sel : ∀ κ b, (S κ).Pi b → ∀ m u, (R.items κ b)[m]? = some u → ∃ v, (U κ).M.occ v b ∧ R.pos κ b.1.1 m = v.1 ∧
    (⟨_, (L κ).lbl v⟩ : Σ a, (P κ a).Label) = ⟨_, (R.view κ b).label u⟩
/-- The reading copies the matrix from its cell. -/
def Mat {ν : QueryEngine.Num} (U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β) (L : ∀ κ, Led (U κ).M (P κ)) : Prop :=
  ∀ κ v b, (U κ).M.occ v b → (L κ).mx v.2.2 = R.μ (b.2 R.z0)
/-- The second use, for onceL: N = a charge of the run at this position has Ref; Brk searches the calls. -/
def charge {ν : QueryEngine.Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} (L : ∀ κ, Led (U κ).M (P κ)) (s : Bool) (κ : Key) :
    QueryEngine.Charge (U κ) where
  N z Z b := ∃ χ, (R.out κ _ b.1.1).Charged s (R.pos κ b.1.1 · = z) ((L κ).lbl (z, (U κ).M.msg z b 0, Z)) χ
  hw := (U κ).M.hw
  Brk u b w := if h : ∃ χ, (R.out κ _ b.1.1).Charged s (R.pos κ b.1.1 · = u.1) ((L κ).lbl u) χ then (L κ).find u
    (((L κ).wit u.2.2 u.2.1 w).calls ((L κ).lbl u).x.f ++ h.choose.calls ++ ((L κ).lbl u).calls) else (u.2.1, u.2.1)
variable {R}
theorem All.fls {ν : QueryEngine.Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {L} (a : R.All U L) {κ b} (p : (S κ).Pi b) (h : (R.view κ b).Fls) :
    ∃ v, (U κ).M.valid v = ∅ ∧ (U κ).M.occ v b := by
  obtain ⟨u, hu, no⟩ := h
  obtain ⟨v, o, -, e⟩ := a.sel κ b p _ u (List.getElem?_of_mem hu).choose_spec
  obtain ⟨om, l⟩ := a.val κ
  exact ⟨v, eq_empty_of_forall_notMem fun Ω h => no
    ((congrArg (fun s : Σ a, (P κ a).Label => ∃ Ω, Val s.2 Ω) e).mp ⟨_, (l.valid v Ω).1 h⟩), o⟩
variable (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1) (hS : ∀ κ, (S κ).Ok ϵ)
include π0 in
theorem pr_or (p r : Key → B2 W X Y Pt (Vl K k Rs) → Prop) : pr π 𝒯 (fun κ b => p κ b ∨ r κ b) ≤ pr π 𝒯 p + pr π 𝒯 r := by
  simp only [pr, ← sum_add_distrib, ← mul_add]
  exact sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (pj_le_or (fun _ h => h) _) (π0 κ)
include π0 π1 in
/-- At real widths, with a uniform matrix, the matrix fails to bind with chance at most 2^-63. -/
theorem pr_bind {m : ℕ} (D : Key → RealWidths.Free m) (R : Run S fun κ => (D κ).par)
    (u : ∀ E, share (fun v => E (R.μ v)) = share E) : R.pLoose π ≤ 1 / 2 ^ 63 :=
  (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left (((cell_law (𝒯 κ) R.z0 fun v => ¬ ((D κ).par (R.μ v)).Bind).trans
    (u fun α => ¬ ((D κ).par α).Bind)).trans_le (RealWidths.bind_share _)) (π0 κ)).trans (by rw [← sum_mul, π1, one_mul])
include π0 in
theorem pr_mono {p r : Key → B2 W X Y Pt (Vl K k Rs) → Prop} (h : ∀ κ b, p κ b → r κ b) : pr π 𝒯 p ≤ pr π 𝒯 r :=
  sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ((pj_le_or (r := fun _ => False) (fun b c => .inl (h κ b c)) _).trans_eq
    (by rw [pj_false (p := fun _ => False) fun _ => id]; simp)) (π0 κ)
include π0 in
theorem either_le (s) : R.pEither π s ≤ R.pFalse π + R.pFlag π s :=
  (pr_mono π0 fun _ _ h => and_or_left.mp h).trans (pr_or π0 _ _)
section engines
variable {ν ν' : QueryEngine.Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {L : ∀ κ, Led (U κ).M (P κ)} {s : Bool}
theorem All.either (a : R.All U L) (κ b) (h : (S κ).Pi b ∧ ((R.view κ b).Fls ∨ (R.out κ _ b.1.1).Flag s (R.items κ b))) :
    ∃ u, (U κ).M.occ u b ∧ ((U κ).M.valid u = ∅ ∨ (R.charge L s κ).N u.1 u.2.2 b) := by
  rcases h.2 with f | ⟨m, i, o, c, u, sl, hu, χ, e, f⟩
  · exact (a.fls h.1 f).imp fun _ z => ⟨z.2, .inl z.1⟩
  · obtain ⟨⟨z, ms, Z⟩, oc, ps, l⟩ := a.sel κ b h.1 m u hu
    obtain rfl : (U κ).M.msg z b 0 = ms := oc.1.2
    exact ⟨_, oc, .inr ((congrArg (fun l : Σ a, (P κ a).Label => ∃ χ, (R.out κ _ b.1.1).Charged s (R.pos κ b.1.1 · = z) l.2 χ) l).mpr
      ⟨χ, m, i, o, c, u.1, sl, by rw [← R.chain κ b h.1, List.getElem?_map, hu]; rfl, ps, e, f⟩)⟩
theorem charge_W (κ) (u : (U κ).M.U) (c : ¬ ¬ (P κ ((L κ).mx u.2.2)).Bind) : (R.charge L s κ).inst.M.W u := fun b w h r _ => by
  obtain ⟨z, ms, Z⟩ := u
  obtain rfl : (U κ).M.msg z b 0 = ms := h.2
  obtain ⟨_, _, _, _, _, -, -, -, -, f⟩ := h.1.2.choose_spec
  exact (congrArg ((U κ).M.Coll (U κ).M.hw) (dif_pos h.1.2)).mpr
    ((L κ).found _ (charge_collides (not_not.mp c) f ((L κ).rows _ _ _ f.sound r)))
/-- At most as many points are charged as slots are named: Charge.Ok.count holds with n' = 2. -/
theorem charge_count (mat : R.Mat U L) {n} (h : ∀ κ a w, (R.out κ a w).slots.length ≤ n) (κ b) :
    (univ.filter fun z => (U κ).M.Sel z ((U κ).M.lab z b) b ∧ (R.charge L s κ).N z ((U κ).M.lab z b) b).card ≤ n := by
  refine le_trans (card_le_card (t := ((R.out κ (R.μ (b.2 R.z0)) b.1.1).slots.map fun x => R.pos κ b.1.1 x.1).toFinset)
    fun z hz => ?_) ((List.toFinset_card_le _).trans (by rw [List.length_map]; exact h _ _ _))
  obtain ⟨sl, χ, m, i, o, c, y, hm, -, e, -⟩ := (mem_filter.1 hz).2
  have := mat κ (z, (U κ).M.msg z b 0, (U κ).M.lab z b) b ⟨⟨sl, rfl⟩, rfl⟩
  exact List.mem_toFinset.2 ((congrArg (fun a => z ∈ (R.out κ a b.1.1).slots.map fun x => R.pos κ b.1.1 x.1) this).mp
    (List.mem_map.2 ⟨_, hm, e⟩))
theorem again_ok (A : Again π ν ν' (R.charge L s)) (mat : R.Mat U L) (h : ∀ κ a w, (R.out κ a w).slots.length ≤ 2) (κ) :
    (R.charge L s κ).Ok ν' := ⟨fun b => by convert A.two ▸ charge_count mat h κ b, A.cm0, A.cm1 κ, A.η0, A.fit κ⟩
include π0
theorem charge_loose (mat : R.Mat U L) :
    ∑ κ, π κ * (R.charge L s κ).inst.p (fun u => ¬ (P κ ((L κ).mx u.2.2)).Bind) ≤ R.pLoose π :=
  pr_mono π0 fun κ b ⟨v, c, h⟩ d => c ((congrArg (fun a => (P κ a).Bind) (mat κ v b ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩)).mpr d)
variable (E : Engine π ν U)
include π1 E
variable (a : R.All U L) (x : ν.Xb = 0)
include a x
theorem false_lin {y} (l : Lin ν y) : R.pFalse π ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  (pr_mono π0 fun _ _ h => a.fls h.1 h.2).trans ((E.fullL l (fun κ => (a.val κ).choose_spec.W) x).bound π0 π1)
variable (A : Again π ν ν' (R.charge L s)) (mat : R.Mat U L) (x' : R.pLoose π ≤ ν'.Xb)
  (h2 : ∀ κ a w, (R.out κ a w).slots.length ≤ 2)
include A mat x' h2
theorem once_lin {y y'} (l : Lin ν y) (l' : Lin ν' y') :
    R.pEither π s ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 :=
  (pr_mono π0 a.either).trans (onceL π0 π1 (E.fullL l (fun κ => (a.val κ).choose_spec.W) x) (again_ok A mat h2) A.same.1 A.same.2.1
    A.same.2.2 ⟨fun κ u _ => charge_W κ u, (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left
      ((charge_ok E (again_ok A mat h2) A.same κ).b_le (A.two ▸ two_pos) _) (π0 κ)).trans ((charge_loose π0 mat).trans x'), (A.two ▸ two_pos), A.r0, A.par, l'.δ1,
      A.hν, A.c0, A.hC, l'.hy, l'.a1, A.run⟩ A.e1).2
end engines
include π0 π1
include hS
theorem base (win : Key → W → (Pt → Vl K k Rs) → Prop) (e short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → (R.par κ b.2).Bind → ¬ short κ b → e κ b) :
    ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ win κ w g) ≤
      kap β Γ (Fintype.card Y) ϵ + R.pLoose π + pr π 𝒯 (fun κ b => (S κ).Pi b ∧ e κ b) + pr π 𝒯 short := by
  have := top0 π0 π1 S hS (univ : Finset Unit) (fun _ κ b => (S κ).Pi b ∧ e κ b) (fun _ => pr π 𝒯 fun κ b => (S κ).Pi b ∧ e κ b)
    (fun _ _ => le_rfl) (fun κ w g => (S κ).acc w g ∧ win κ w g) (fun _ _ _ h => h.1) _
    (pr_or π0 short fun κ b => ¬ (R.par κ b.2).Bind) fun κ b h p n => ⟨(), mem_univ _, p,
      force κ b h.2 p (by_contra fun c => n (.inr c)) fun c => n (.inl c)⟩
  simp only [univ_unique, sum_singleton] at this
  unfold pLoose; linarith
theorem first : ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ (R.of κ w g).EvA) ≤
    kap β Γ (Fintype.card Y) ϵ + R.pLoose π + R.pFalse π + (R.colω π + R.col254 π) :=
  (base π0 π1 hS _ _ _ fun κ b h p bd n => (Out.evA (R.chain κ b p) bd (R.clean κ b p)
    (by simpa only [View.Clr, List.append_nil] using n) h)).trans (add_le_add le_rfl (pr_or π0 _ _))
theorem second (s : Bool) : ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ ((R.of κ w g).EvA ∨ (R.of κ w g).EvB)) ≤
    kap β Γ (Fintype.card Y) ϵ + R.pLoose π + R.pEither π s + (R.colω π + R.col254 π) :=
  (base π0 π1 hS _ _ _ fun κ b h p bd n => by
    have nc : ¬ (R.view κ b).Clr [] [] := by simpa only [View.Clr, List.append_nil] using n
    exact h.elim (fun h => .inl (Out.evA (R.chain κ b p) bd (R.clean κ b p) nc h))
      (Out.evB (R.chain κ b p) bd (R.clean κ b p) nc s)).trans (add_le_add le_rfl (pr_or π0 _ _))
theorem three (s : Bool) (nm : ∀ κ a w, (R.out κ a w).Names) :
    ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ (R.of κ w g).Three) ≤
    kap β Γ (Fintype.card Y) ϵ + R.pLoose π + R.pEither π s + (R.colω π + R.col254 π) := by
  refine le_trans ?_ (second π0 π1 hS s)
  simp only [← Two.comp_pr]
  exact pr_mono π0 fun κ b h => ⟨h.1, (Out.three _ h.2).imp_right (nm _ _ _).2⟩
theorem all_events (s : Bool) (Rev : Key → W → ℕ → Prop) (J : ∀ κ a, W → Job (P κ a)) (frz : Key → W → (Pt → Vl K k Rs) → Prop)
    (hf : ∀ κ b, (S κ).Pi b → frz κ b.1.1 b.2 → (J κ _ b.1.1).Frz (R.view κ b) (Rev κ b.1.1) ∧
      ((J κ _ b.1.1).Shown (R.view κ b) (fun _ => True) → (J κ _ b.1.1).Shown (R.view κ b) (· ∈ (R.out κ _ b.1.1).slots))) :
    ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ ((R.of κ w g).EvA ∨ (R.of κ w g).EvB ∨
      Lost (R.of κ w g).A (R.of κ w g).lg (R.of κ w g).ch ∨ (R.of κ w g).EvT (Rev κ w) ∨ frz κ w g)) ≤
    kap β Γ (Fintype.card Y) ϵ + R.pLoose π + R.pEither π s +
      (pr π 𝒯 (fun κ b => (R.view κ b).Clr ((J κ _ b.1.1).wide (R.view κ b)) ((J κ _ b.1.1).short (R.view κ b))) +
      (pr π 𝒯 (fun κ b => (R.view κ b).Forge (Rev κ b.1.1)) + (pr π 𝒯 (fun κ b => Miss (R.view κ b).A (R.view κ b).lg) +
       pr π 𝒯 fun κ b => (J κ _ b.1.1).Repeat (R.view κ b)))) := by
  refine (base π0 π1 hS _ _ _ fun κ b h p bd n => ?_).trans (add_le_add le_rfl ((pr_or π0 _ _).trans
    (add_le_add le_rfl ((pr_or π0 _ _).trans (add_le_add le_rfl (pr_or π0 _ _))))))
  simp only [not_or] at n
  have nc : ¬ (R.view κ b).Clr [] [] := fun c => n.1 c.mono
  have e := R.chain κ b p
  have cl := R.clean κ b p
  rcases h with h | h | h | h | h
  · exact .inl (Out.evA e bd cl nc h)
  · exact Out.evB e bd cl nc s h
  · exact .inl (Out.evA e bd cl nc (.inr (.inr (.inr (.inr ⟨h, n.2.2.1⟩)))))
  · exact .inr ((Out.evT e bd cl nc s h).resolve_right n.2.1)
  · obtain ⟨f, nm⟩ := hf κ b p h
    obtain ⟨c, all⟩ := View.frz_at bd cl n.1 f s
    obtain ⟨i, hi, z, hz, u, hu, j, sh⟩ := c.resolve_left n.2.2.2
    obtain ⟨m, hm⟩ := List.getElem?_of_mem hu
    obtain ⟨i, hi, z, hz, m, u, hm, j, sh, sl⟩ := nm ⟨i, hi, z, hz, m, u, hm, j, sh, trivial⟩
    have hu := List.mem_of_getElem? hm
    exact .inr ⟨m, j, _, _, u, sl, hm, (all i hi z hz u hu j sh).resolve_right fun g =>
      n.2.1 ⟨_, f.1.acct.1, f.1.acct.2, _, f.1.named i hi z hz, u, hu, j, sh.1, g⟩⟩
end Run
end LedgerJoin
