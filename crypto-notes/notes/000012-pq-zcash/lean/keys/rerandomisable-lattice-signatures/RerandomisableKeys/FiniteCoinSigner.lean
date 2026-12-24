import RerandomisableKeys.GaussianSigner
/-! The signer as a program on finite coins: a sampler under pi, one table draw a place, and one test have the sweep's law.
    With the ring's geometry this gives Impl from the tables' inequalities: the witness is x = s + (r, -e). -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning.ManyMessageSet
open DecisionTreeGames Classical Finset Function NegacyclicNorm Real
open scoped ENNReal
section
variable {Ω Λ Z : Type} [Fintype Ω] [Fintype Λ]
noncomputable def eav (f : Ω → ℝ≥0∞) : ℝ≥0∞ := ∑ ω, (Fintype.card Ω : ℝ≥0∞)⁻¹ * f ω
theorem law_sum (g : Ω → Option Z) (φ : Z → ℝ≥0∞) : eav (fun ω => (g ω).elim 0 φ) = ∑' z, law g z * φ z := by
  simp only [law, eav, sum_mul]; rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun ω _ => ?_
  cases g ω with
  | none => simp
  | some v => rw [tsum_eq_single v fun z e => by simp [Ne.symm e]]; simp
theorem eav_prod (f : Ω × Λ → ℝ≥0∞) : eav f = eav fun a => eav fun b => f (a, b) := by
  simp only [eav, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_sum, ← mul_assoc]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
theorem eav_const [Nonempty Ω] (c) : eav (fun _ : Ω => c) = c := by simp [eav, ← mul_assoc, ENNReal.mul_inv_cancel]
theorem eav_cons {m} (f : (Fin (m + 1) → Ω) → ℝ≥0∞) : eav f = eav fun a => eav fun ω => f (Fin.cons a ω) := by
  rw [← eav_prod fun p : Ω × (Fin m → Ω) => f (Fin.cons p.1 p.2), eav, eav, ← (Fin.consEquiv fun _ => Ω).sum_comp,
    Fintype.card_congr (Fin.consEquiv fun _ => Ω)]; rfl
theorem law_fresh (g : Ω → Λ → Option Z) (o : Ω × Z) : law (fun ω : Ω × Λ => (g ω.1 ω.2).map (ω.1, ·)) o =
    (Fintype.card Ω : ℝ≥0∞)⁻¹ * eav fun y => (g o.1 y).elim 0 fun z => if z = o.2 then 1 else 0 := by
  refine Eq.trans (b := eav fun ω : Ω × Λ => if ω.1 = o.1 then (g o.1 ω.2).elim 0 fun z => if z = o.2 then 1 else 0 else 0)
    (sum_congr rfl fun ω _ => ?_) (by rw [eav_prod, eav, sum_eq_single o.1 (fun c _ e => by simp [e, eav]) (by simp)]; simp)
  by_cases e : ω.1 = o.1
  · cases q : g o.1 ω.2 <;> simp [Prod.ext_iff, e, q]
  · cases g ω.1 ω.2 <;> simp [Prod.ext_iff, e]
end
section
variable {Y I C0 Cs Ca Cm : Type} [AddCommGroup Y] {P : Pub Y I} (x : Wit P) [Fintype C0] [Fintype Cs] [Fintype Ca] [Fintype Cm] [Nonempty Cs] [Nonempty Ca]
  [Nonempty Cm] (s0 : C0 → Option Y) (st : I → Y → Bool → Cs → Option ℤ) (ac : Y → Y → ℝ≥0∞ → Ca → Bool) (c : I → Bool)
/-- one table draw a place; the second part is prod K / h -/
noncomputable def Wit.steps : (l : List I) → (Fin l.length → Cs) → Y → ℝ≥0∞ → Option (Y × ℝ≥0∞)
  | [], _, y, w => some (y, w)
  | i :: l, ω, y, w => (st i (x.org i y) (c i) (ω 0)).bind fun j =>
      steps l (Fin.tail ω) (x.org i y + j • x.v i) (w * x.K i (x.org i y) (P.co i y) / x.h i (x.org i y) j)
/-- the sampler, the table draws and the test; the last coin is the simulator's -/
noncomputable def Wit.trial (l : List I) (ω : C0 × (Fin l.length → Cs) × Ca × Cm) : Option Y := (s0 ω.1).bind fun y =>
  (x.steps st c l ω.2.1 y 1).bind fun r => if ac y r.1 (P.D r.1 * r.2 / (P.π y * P.W0)) ω.2.2.1 then some r.1 else none
variable {s0 st ac c}
theorem steps_inv {α} {g : Y → α} (l) (h : x.Inv g l) : ∀ ω y w r, x.steps st c l ω y w = some r → g r.1 = g y := by
  induction l with
  | nil => intro ω y w r e; cases e; rfl
  | cons i l ih =>
    intro ω y w r e
    obtain ⟨j, _, e⟩ := Option.bind_eq_some_iff.1 e
    rw [ih (fun k m => h k (.tail _ m)) _ _ _ _ e, mv_eq, h i (.head _)]
theorem trial_law (hs : ∀ i o p j, law (st i o p) j = if j ∈ P.J p then x.h i o j else 0)
    (ha : ∀ y z q, x.acc y z q = eav fun b => if ac y z q b then 1 else 0) (φ : Y → ℝ≥0∞) :
    eav (fun ω => (x.trial (Cm := Cm) s0 st ac c P.l ω).elim 0 φ) =
      ∑' y, law s0 y * x.sweep c (fun z w => x.acc y z (P.D z * w / (P.π y * P.W0)) * φ z) P.l y 1 := by
  have a : ∀ (k : Y → ℝ≥0∞ → ℝ≥0∞) l y w, eav (fun ω => (x.steps st c l ω y w).elim 0 fun r => k r.1 r.2) = x.sweep c k l y w := fun k l => by
    induction l with
    | nil => exact fun y w => eav_const (k y w)
    | cons i l ih =>
      intro y w
      refine (eav_cons _).trans ((congrArg eav (funext fun b => ?_)).trans ((law_sum (st i (x.org i y) (c i)) fun j => x.sweep c k l _ _).trans
        (tsum_congr fun j => by rw [hs, ite_mul, zero_mul])))
      simp only [Wit.steps, Fin.cons_zero, Fin.tail_cons]
      cases st i (x.org i y) (c i) b; exact eav_const 0; exact ih ..
  rw [← law_sum, eav_prod]
  refine congrArg eav (funext fun u => ?_)
  simp only [Wit.trial]
  cases s0 u with
  | none => simp [eav]
  | some y =>
    simp only [Option.bind_some, Option.elim_some, ← a, eav_prod, eav_const]
    refine congrArg eav (funext fun ω => ?_)
    cases x.steps st c P.l ω y 1 with
    | none => simp [eav]
    | some r =>
      rw [Option.elim_some, ha, eav, eav, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      by_cases h : ac y r.1 (P.D r.1 * r.2 / (P.π y * P.W0)) b = true <;> simp [h, eav_const]
/-- Impl's fields real and miss, for a sampler under pi that fails with chance at most dl -/
theorem trial_impl [Fintype I] (hs : ∀ i o p j, law (st i o p) j = if j ∈ P.J p then x.h i o j else 0)
    (ha : ∀ y z q, x.acc y z q = eav fun b => if ac y z q b then 1 else 0) {dl} (h0 : (∀ y, law s0 y ≤ P.π y) ∧ 1 ≤ ∑' y, law s0 y + dl) {l} (hl : P.l = l) :
    let L := law fun ω : (I → Bool) × _ => (x.trial (Cm := Cm) s0 st ac ω.1 l ω.2).map (ω.1, ·)
    let M := fun o : (I → Bool) × Y => (Fintype.card (I → Bool) : ℝ≥0∞)⁻¹ * x.pass (fun _ => o.1) fun z => if z = o.2 then 1 else 0
    (∀ o, L o ≤ M o) ∧ ∑' o, M o ≤ ∑' o, L o + dl := by
  subst hl
  simp only [law_fresh fun c => x.trial (Cm := Cm) s0 st ac c P.l]
  refine ⟨fun o => mul_le_mul_right ((trial_law x hs ha _).trans_le (ENNReal.tsum_le_tsum fun y => mul_le_mul_left (h0.1 y) _)) _, ?_⟩
  rw [← eav_const (Ω := I → Bool) dl, ENNReal.tsum_prod', ENNReal.tsum_prod', tsum_fintype, tsum_fintype, eav.eq_1 (Ω := I → Bool), ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  simp only [ENNReal.tsum_mul_left, ← mul_add]
  refine mul_le_mul_right ?_ _
  have e := trial_law (Cm := Cm) (s0 := s0) (c := c) x hs ha fun _ => 1
  have f := pass_sum x (fun _ => c) fun _ => 1
  simp only [law_sum, mul_ite, mul_one, mul_zero, tsum_ite_eq] at e f ⊢
  have fin : ∑' y, law s0 y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum h0.1).trans_eq P.π1)
  rw [← f, e]
  refine le_trans (ENNReal.tsum_le_tsum fun y => ?_) (ENNReal.tsum_add.trans_le (add_le_add_right
    (show ∑' y, (P.π y - law s0 y) ≤ dl from ENNReal.le_of_add_le_add_left fin (ENNReal.tsum_add.symm.trans_le
      ((tsum_congr fun y => add_tsub_cancel_of_le (h0.1 y)).trans_le (P.π1.trans_le h0.2)))) _))
  simp only [mul_one]
  refine (mul_le_mul_left le_add_tsub _).trans ((add_mul ..).trans_le (add_le_add_right (mul_le_of_le_one_right zero_le
    ((sweep_le x (k' := fun z w => w * 0) (ε := 1) (B := ⊤) (fun z w _ => ?_) _ _ _ le_top).trans ?_)) _))
  · rw [mul_zero, zero_add, ha, ← eav_const (Ω := Ca) 1]
    exact sum_le_sum fun b _ => mul_le_mul_right (by dsimp only; split <;> simp [eav_const]) _
  · have := back_le x c (fun _ => 0) 0 (by simp) P.l y
    rw [sweep_lin]; simp_all
end
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {N : NegacyclicNorm.Neg d K} {ι κ : Type} [Fintype ι] [Fintype κ] (p : Par N ι κ)
abbrev Zt (N : NegacyclicNorm.Neg d K) (ι κ : Type) := N.R × (ι ⊕ κ → N.R)
/-- |emb y|^2 = a |y0|^2 + b |(y1, y2)|^2 -/
noncomputable def emb (a b : ℝ) : Zt N ι κ →+ EuclideanSpace ℝ (Option (ι ⊕ κ) × Fin d) :=
  .mk' (fun y => .toLp 2 fun q => q.1.elim (√a * N.b.repr y.1 q.2) fun j => √b * N.b.repr (y.2 j) q.2) fun y z => by
    ext ⟨_ | j, i⟩ <;> simp [mul_add]
def dir (x : ι ⊕ κ → N.R) (i : Fin d) : Zt N ι κ := (⟨N.X, Algebra.self_mem_adjoin_singleton ℤ _⟩ : N.R) ^ i.val • (1, x)
theorem dir_norm {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (x : ι ⊕ κ → N.R) (i) : ‖emb a b (dir x i)‖ ^ 2 = a + b * nv N x ^ 2 := by
  have n : ∀ y, ∑ i, N.b.repr y i ^ 2 = N.nrm y ^ 2 := fun y => (sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
  have o : ∑ j, N.b.repr (N.X ^ i.val) j ^ 2 = 1 := by simp [← N.hb, Finsupp.single_apply]
  simp [EuclideanSpace.norm_sq_eq, emb, dir, Fintype.sum_prod_type, Fintype.sum_option, mul_pow, sq_sqrt a0, sq_sqrt b0, ← mul_sum, o, nv_sq,
    -Fintype.sum_sum_type]
  simp [n, nrm_X_pow]
/-- A class and its builds. α = V ln 2 / 2^P; tables are functions of (build, α, a) and obey the table inequalities for α in range. l also names r. -/
structure Tab {Kl : Type} (P : Kl → Pub (Zt N ι κ) (Fin d)) where
  (Mu Sk C0 Cs Ca Cm : Type)
  [fS : Fintype Sk] [nS : Nonempty Sk] [f0 : Fintype C0] [n0 : Nonempty C0] [fs : Fintype Cs] [ns : Nonempty Cs] [fa : Fintype Ca] [na : Nonempty Ca]
  [fm : Fintype Cm] [nm : Nonempty Cm]
  sk : Sk → ι ⊕ κ → N.R
  skS : ∀ k, p.PS (sk k)
  (a b Z Rlo Rhi : ℝ)
  pos : 0 < a ∧ 0 ≤ b
  ls : List (Fin d)
  pub : ∀ l, (P l).l = ls ∧ (∀ i y, ((P l).co i y : ℝ) = N.b.repr y.1 i) ∧ (∀ y, (P l).D y = .ofReal (exp (-‖emb a b y‖ ^ 2) / Z)) ∧
    (∀ c, ∀ j ∈ (P l).J c, j % 2 = if c then 1 else 0) ∧ .ofReal ((∑' n : ℤ, exp (-π ^ 2 * n ^ 2 / (4 * (a + b * (Rhi + p.S) ^ 2)))) / 2) ≤ (P l).e
  off : Kl → p.Y → ι ⊕ κ → N.R          -- (r, -e); rk = t0 + f off
  ok : Kl → p.Y → Prop
  rng : ∀ l t, ok l t → Rlo ≤ nv N (off l t) ∧ nv N (off l t) ≤ Rhi
  (Kt ht : Kl → ℝ → ℝ → ℤ → ℝ≥0∞)
  st : Kl → ℝ → ℝ → Bool → Cs → Option ℤ
  tab : ∀ l u, Rlo - p.S ≤ u → u ≤ Rhi + p.S → let α := a + b * u ^ 2; (∀ c, ∑' j, Kt l α c j = 1) ∧ (∀ c j, Kt l α c j ≤ (P l).a * gE α c j) ∧
    (∀ c q, ∀ j ∈ (P l).J q, ht l α c j ≠ 0 ∧ (P l).b * gE α c j ≤ ht l α c j) ∧ ∀ c q j, law (st l α c q) j = if j ∈ (P l).J q then ht l α c j else 0
  ac : Kl → Zt N ι κ → Zt N ι κ → ℝ≥0∞ → Ca → Bool
  acc : ∀ l y z x, let q := eav fun c => if ac l y z x c then 1 else 0; q ≤ x ∧ (x ≤ 1 → x ≤ q + (P l).ηs)
  s0 : Kl → C0 → Option (Zt N ι κ)
  dl : ℝ≥0∞
  pi : ∀ l, (∀ y, law (s0 l) y ≤ (P l).π y) ∧ 1 ≤ ∑' y, law (s0 l) y + dl
  hi : p.Y → p.W1
attribute [instance] Tab.fS Tab.nS Tab.f0 Tab.n0 Tab.fs Tab.ns Tab.fa Tab.na Tab.fm Tab.nm
variable {p} {Kl : Type} {P : Kl → Pub (Zt N ι κ) (Fin d)} (T : Tab p P)
def Tab.x (l : Kl) (k : T.Sk) := T.sk k + T.off l (p.f (T.sk k))
theorem Tab.range (l k) (h : T.ok l (p.f (T.sk k))) : T.Rlo - p.S ≤ nv N (T.x l k) ∧ nv N (T.x l k) ≤ T.Rhi + p.S := by
  have a := nv_sub N (T.x l k) (T.sk k); have b := nv_sub N (T.off l (p.f (T.sk k))) (0 - T.sk k); have c := nv_sub N 0 (T.sk k)
  rw [show nv N (0 : ι ⊕ κ → N.R) = 0 by simp [nv]] at c
  rw [Tab.x, add_sub_cancel_left] at a; rw [zero_sub, sub_neg_eq_add, add_comm, ← zero_sub] at b
  have := T.rng l _ h; have := p.hS _ (T.skS k); unfold Tab.x; constructor <;> linarith
noncomputable def Tab.wit (l k) (h : T.ok l (p.f (T.sk k))) : Wit (P l) :=
  have r := T.range l k h; have t := T.tab l _ r.1 r.2; have u := T.pub l
  gauss (P l) (emb T.a T.b) u.2.2.1 u.2.2.2.1 u.2.2.2.2 (dir (T.x l k))
    (fun i j => Int.cast_injective (α := ℝ) (by simp [u.2.1, dir, ← N.hb, Finsupp.single_apply, eq_comm])) (dir_norm T.pos.1.le T.pos.2 _)
    (add_pos_of_pos_of_nonneg T.pos.1 (mul_nonneg T.pos.2 (sq_nonneg _)))
    (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nv_nonneg ..) r.2 2) T.pos.2) _) _ _ t.1 t.2.1
    (fun c q => ⟨t.2.2.1 c q, by
      simp only [← t.2.2.2]; simpa [ex, avg_const] using le_self_add.trans_eq (ex_law (T.st l _ c q) (fun _ => 1) fun _ => zero_le_one)⟩) _ (T.acc l)
abbrev Tab.Nn := T.C0 × (Fin T.ls.length → T.Cs) × T.Ca × T.Cm
noncomputable def Tab.hiF (l : Kl) (t : p.Y) (y : Zt N ι κ) : p.W1 := T.hi (p.f y.2 - y.1 • (t + p.f (T.off l t)))
noncomputable def Tab.tr (l : Kl) (k : T.Sk) (c : Fin d → Bool) (ω : T.Nn) : Option (Zt N ι κ) := if h : T.ok l (p.f (T.sk k)) then
  (T.wit l k h).trial (T.s0 l) (fun i o => T.st l (T.a + T.b * nv N (T.x l k) ^ 2) (inner ℝ (emb T.a T.b o) (emb T.a T.b (dir (T.x l k) i)))) (T.ac l) c
    T.ls ω else none
/-- any challenge read from Hi F(y) is constant on the witness's lines, so sweep_law and view_bound apply -/
theorem Tab.inv (l k h) : (T.wit l k h).Inv (T.hiF l (p.f (T.sk k))) (P l).l := fun i _ y j => by
  rw [Tab.hiF, Tab.hiF, ← map_add, ← Tab.x, ← F_line p.f (T.x l k) (j * (⟨N.X, Algebra.self_mem_adjoin_singleton ℤ _⟩ : N.R) ^ i.val) y, mul_smul,
    Int.cast_smul_eq_zsmul]; rfl
/-- what is left to supply: the simulator, Sp, the point mass -/
noncomputable def Tab.impl (sm : Kl → (Fin d → Bool) × T.Nn → Option ((Fin d → Bool) × Zt N ι κ)) {γ m : ℝ} (γ1 : 1 ≤ γ) (m0 : 0 ≤ m)
    (above : ∀ l (o : (Fin d → Bool) × Zt N ι κ), (∃ l k c y, T.tr l k c y = some o.2) → (Fintype.card (Fin d → Bool) : ℝ≥0∞)⁻¹ *
      (if Fits (P l) (fun _ => o.1) (P l).l o.2 then (P l).D o.2 / (P l).W0 else 0) ≤ .ofReal γ * law (sm l) o)
    (rate : ∀ l, T.dl + (P l).d ≠ ⊤ ∧ ∑' o, law (sm l) o + (T.dl + (P l).d) ≤ ∑' o : (Fin d → Bool) × Zt N ι κ, (Fintype.card (Fin d → Bool) : ℝ≥0∞)⁻¹ *
      if Fits (P l) (fun _ => o.1) (P l).l o.2 then (P l).D o.2 / (P l).W0 else 0)
    (par : N.R → Fin d → Bool) (Sp : N.R → Prop) (spec : ∀ z, Sp z → Spec N p.T0 z) (y0 : Kl → T.C0 → Zt N ι κ) (hy : ∀ l u y, T.s0 l u = some y → y0 l u = y)
    (g2 : ∀ l t w, Pr (fun ω : T.Nn => T.hiF l t (y0 l ω.1) = w) ≤ m) : Impl p P :=
  have f := fun l k h => trial_impl (Cm := T.Cm) (T.wit l k h) (fun _ _ => (T.tab l _ (T.range l k h).1 (T.range l k h).2).2.2.2 _) (fun _ _ _ => rfl) (T.pi l) (T.pub l).1
  { T with
    Nn := T.Nn, wit := T.wit, hiF := T.hiF, y0 l ω := y0 l ω.1, tr := T.tr, sm, γ, γ1, box := {z | ∃ l k c y, T.tr l k c y = some z}
    inbox l k c y _ e := ⟨l, k, c, y, e⟩, par, Sp, spec, m, m0, g2
    above l o m := by convert above l o m
    rate := by convert rate
    path l k c y z e := by
      unfold Tab.tr at e; split at e; swap; · cases e
      next h =>
      obtain ⟨u, a, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨r, b, e⟩ := Option.bind_eq_some_iff.1 e
      split at e <;> cases e
      rw [hy _ _ _ a]; exact steps_inv _ _ ((T.pub l).1 ▸ T.inv l k h) _ _ _ _ b
    real l k h := by simp only [Tab.tr, dif_pos h]; convert (f l k h).1
    miss l k h := by simp only [Tab.tr, dif_pos h]; convert (f l k h).2 }
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.Tab.impl
#print axioms EitherOrderSigning.ManyMessageSet.Tab.wit
#print axioms EitherOrderSigning.ManyMessageSet.Tab.inv
#print axioms EitherOrderSigning.ManyMessageSet.trial_impl
