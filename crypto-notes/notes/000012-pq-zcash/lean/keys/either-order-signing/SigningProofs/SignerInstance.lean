import SigningProofs.ParameterInstance
import RerandomisableKeys.FiniteCoinSigner
/-! The many-message signer at the page's parameters, on given tables: keys, shifts, the two norm tests, Hi, the spectral test,
    a simulator that reads no key, and the point mass of the commitment. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning.ManyMessageSet
open Classical Finset NegacyclicNorm Real DecisionTreeGames
open scoped ENNReal
section
variable {Z : Type} (S : Finset Z) (n : Z → ℕ) (M : ℕ)
/-- M coins, of which n z give z, for z in S -/
abbrev Coins := (Σ z : S, Fin (n z)) ⊕ Fin (M - ∑ z ∈ S, n z)
def draw : Coins S n M → Option Z := Sum.elim (fun u => some u.1) fun _ => none
theorem card_coins (h : ∑ z ∈ S, n z ≤ M) : Fintype.card (Coins S n M) = M := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_coe_sort S n]; omega
theorem coins_ne {S : Finset Z} {n k} (h : ∑ z ∈ S, n z ≤ 2 ^ k) : Nonempty (Coins S n (2 ^ k)) :=
  Fintype.card_pos_iff.1 (by rw [card_coins _ _ _ h]; positivity)
theorem law_draw (h : ∑ z ∈ S, n z ≤ M) (z) : law (draw S n M) z = if z ∈ S then (n z : ℝ≥0∞) / M else 0 := by
  rw [law, card_coins _ _ _ h, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [draw, Sum.elim_inl, Sum.elim_inr, Option.some.injEq, reduceCtorEq, if_false, sum_const_zero, add_zero, sum_const, card_univ, Fintype.card_fin]
  rw [sum_coe_sort S fun y => n y • if y = z then (M : ℝ≥0∞)⁻¹ else 0]
  simp [div_eq_mul_inv]
end
theorem law_last {A B C D E Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (g : E → Option Z) (z) : law (fun ω : A × B × C × D × E => g ω.2.2.2.2) z = law g z := by
  have e : ∀ {Ω : Type} [Fintype Ω] (f : Ω → Option Z), law f z = eav fun ω => if f ω = some z then 1 else 0 := fun f => by simp [law, eav]
  have s : ∀ {A Ω : Type} [Fintype A] [Nonempty A] [Fintype Ω] (f : Ω → Option Z), law (fun ω : A × Ω => f ω.2) z = law f z := fun {A} _ _ _ _ f => by
    rw [e, e, eav_prod]; exact eav_const (Ω := A) (eav fun ω => if f ω = some z then 1 else 0)
  exact (s fun ω : B × C × D × E => g ω.2.2.2).trans ((s fun ω : C × D × E => g ω.2.2).trans ((s fun ω : D × E => g ω.2).trans (s g)))
/-- a table for a distribution T: weights (1 - 2^-190) T out of 2^256, rounded up -/
noncomputable def wts {Z : Type} (T : Z → ℝ≥0∞) (z : Z) : ℕ := ⌈(1 - 1 / 2 ^ 190) * (T z).toReal * 2 ^ 256⌉₊
theorem wts_bd {Z : Type} (S : Finset Z) (c : #S ≤ 2 ^ 29) (T : Z → ℝ≥0∞) (h : ∑' z, T z = 1) :
    ∑ z ∈ S, wts T z ≤ 2 ^ 256 ∧ ∀ z, .ofReal (1 - 1 / 2 ^ 190) * T z ≤ (wts T z : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have f : ∀ z, T z ≠ ⊤ := fun z => ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum z).trans_eq h)
  have k : (0 : ℝ) < 1 - 1 / 2 ^ 190 := by norm_num
  refine ⟨Nat.cast_le (α := ℝ).1 ?_, fun z => ?_⟩
  · have s : ∑ z ∈ S, (T z).toReal ≤ 1 := by
      rw [← ENNReal.toReal_sum fun z _ => f z]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (ENNReal.sum_le_tsum S).trans_eq h)
    rw [Nat.cast_sum]
    refine (sum_le_sum fun z _ => (Nat.ceil_lt_add_one (by positivity)).le).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_one]
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right k.le s) (by positivity)) (Nat.cast_le.2 c)).trans (by norm_num)
  · rw [← ENNReal.ofReal_toReal (f z), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 256), ← ENNReal.ofReal_div_of_pos (by positivity),
      ← ENNReal.ofReal_mul k.le]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact Nat.le_ceil _
theorem tsum_pi {ι X : Type} [Fintype ι] (g : ι → X → ℝ≥0∞) : ∑' f : ι → X, ∏ i, g i (f i) = ∏ i, ∑' x, g i x := by
  have a : ∀ n (g : Fin n → X → ℝ≥0∞), ∑' f : Fin n → X, ∏ i, g i (f i) = ∏ i, ∑' x, g i x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro g
      rw [← (Fin.consEquiv fun _ => X).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← ih, ← ENNReal.tsum_mul_right]
      simp [Fin.consEquiv, Fin.prod_univ_succ, ENNReal.tsum_mul_left]
  let e := Fintype.equivFin ι
  rw [← e.symm.prod_comp, ← a, ← (e.arrowCongr (.refl X)).symm.tsum_eq]
  exact tsum_congr fun f => by rw [← e.symm.prod_comp]; simp
theorem eav_pi {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)] (g : ∀ i, Ω i → ℝ≥0∞) :
    eav (fun ω : ∀ i, Ω i => ∏ i, g i (ω i)) = ∏ i, eav (g i) := by
  simp only [eav, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun ω _ => congrArg (· * _) (ENNReal.prod_inv_distrib fun _ _ _ _ _ => .inr (ENNReal.natCast_ne_top _))

variable {K : Type} [CommRing K] [Algebra ℝ K] (N : NegacyclicNorm.Neg 256 K)
abbrev Zs := Zt N (Fin 10) (Fin 6)
/-- a shift, with coefficients in [-192, 191] -/
abbrev Shift := Fin 10 → I → Fin 384
def rOf (r : Shift) (j : Fin 10) (i : I) : ℤ := r j i - 192
/-- a secret, with coefficients in [-2, 2] -/
noncomputable def skOf (k : Fin 10 ⊕ Fin 6 → I → Fin 5) (j : Fin 10 ⊕ Fin 6) : N.R := el N fun i => (k j i).val - 2
variable (A : Fin 6 → Fin 10 → I → ℤ) (b0 : Fin 6 → I → ℤ)
/-- t + A r in [0, q), for t = f(s) + b0 -/
noncomputable def sh (r : Shift) (y : (fPar N A b0).Y) (k : Fin 6) (i : I) : ℤ :=
  rep N ((y + (fPar N A b0).b0 + (fPar N A b0).f (Sum.elim (fun j => el N (rOf r j)) 0)) k) i
/-- t + A r = 512 t1 + e modulo q: a coefficient in [q - 256, q) has t1 = 0 and e < 0 -/
noncomputable def t1Of (r : Shift) (y : (fPar N A b0).Y) (k : Fin 6) (i : I) : ℤ := (sh N A b0 r y k i + 256) % 8380417 / 512
noncomputable def eOf (r : Shift) (y : (fPar N A b0).Y) (k : Fin 6) (i : I) : ℤ := (sh N A b0 r y k i + 256) % 8380417 % 512 - 256
noncomputable def offOf (r : Shift) (y : (fPar N A b0).Y) : Fin 10 ⊕ Fin 6 → N.R := Sum.elim (fun j => el N (rOf r j)) fun k => el N fun i => -eOf N A b0 r y k i
/-- the range of t1 and the two tests on norms -/
def okOf (r : Shift) (y : (fPar N A b0).Y) : Prop := (∀ k i, t1Of N A b0 r y k i < 8380417 / 512) ∧
  (∑ j, ∑ i, rOf r j i ^ 2) ∈ Icc 29428153 31807993 ∧ (∑ k, ∑ i, (2 * eOf N A b0 r y k i + 1) ^ 2) ∈ Icc 121964986 137280274
def Hi (u : ℕ) : Fin (2 ^ 8) := ⟨(u + 16368) / 32736 % 256, Nat.mod_lt _ (by norm_num)⟩
/-- the verifier's spectral test, on integers -/
def SpTest (z : N.R) : Prop := ∀ b < 128, ∀ t < 4,
  |∑ u : Fin 256, N.b.repr z u * round (1024 * cos (π * ((u.val + 64 * t) * (2 * b + 1) % 512 : ℕ) / 256))| ≤ 67800
noncomputable def parity (z : N.R) (i : Fin 256) : Bool := ∃ m : ℤ, N.b.repr z i = 2 * m + 1

theorem mk_rep {N : NegacyclicNorm.Neg 256 K} (y : Rq N) : mk N (fun i => rep N y i) = y := (mk_onto N y).choose_spec
theorem mk_dvd {N : NegacyclicNorm.Neg 256 K} {u v : I → ℤ} (h : mk N u = mk N v) (i) : 8380417 ∣ u i - v i := by
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  obtain ⟨c, rfl⟩ := el_onto N c
  have e' : el N (fun i => u i + -1 * v i) = el N fun i => 0 + 8380417 * c i := by
    rw [el_lin, el_lin, show el N (fun _ => 0) = 0 by simp [el, RoundingExtraction.ev]]; push_cast; linear_combination -e
  have := (el_repr N _ i).symm.trans ((congrArg (fun x : N.R => N.b.repr x i) e').trans (el_repr N _ i))
  exact ⟨c i, by have : u i + -1 * v i = 0 + 8380417 * c i := by exact_mod_cast this
                 linarith⟩
/-- the trial's key is the shifted key, 512 t1 - b0 -/
theorem off_key (r y k) : (y + (fPar N A b0).f (offOf N A b0 r y)) k = mk N (fun i => 512 * t1Of N A b0 r y k i) - (fPar N A b0).b0 k := by
  have e := mk_rep ((y + (fPar N A b0).b0 + (fPar N A b0).f (Sum.elim (fun j => el N (rOf r j)) 0)) k)
  have z : (0 : Fin 6 → N.R) = fun _ => el N fun _ => 0 := funext fun _ => by simp [el, RoundingExtraction.ev]
  have f : (fPar N A b0).f (offOf N A b0 r y) k = (fPar N A b0).f (Sum.elim (fun j => el N (rOf r j)) 0) k + mk N fun i => -eOf N A b0 r y k i := by
    rw [z, offOf, f_el, f_el, mk_add]; exact mk_eq N fun i => by simp
  rw [Pi.add_apply, f, eq_sub_iff_add_eq, show ∀ a b c d : Rq N, a + (b + c) + d = a + d + b + c from fun _ _ _ _ => by ring]
  refine (congrArg (· + _) e.symm).trans ((mk_add ..).trans (mk_eq N fun i => ?_))
  show _ ∣ sh N A b0 r y k i + _ - _
  simp only [eOf, t1Of]; omega
/-- a solution of t + A r = 512 t1 + e modulo q in these ranges is (t1Of, eOf) -/
theorem round_eq (r y k i) {t1 e : ℤ} (a : t1 ∈ Ico 0 (8380417 / 512)) (b : e ∈ Ico (-256) 256) (c : 8380417 ∣ sh N A b0 r y k i - (512 * t1 + e)) :
    t1Of N A b0 r y k i = t1 ∧ eOf N A b0 r y k i = e := by
  obtain ⟨g, c⟩ := c
  rw [mem_Ico] at a b
  have : (sh N A b0 r y k i + 256) % 8380417 = 512 * t1 + e + 256 := by
    rw [show sh N A b0 r y k i + 256 = 512 * t1 + e + 256 + 8380417 * g by linarith, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [eOf, t1Of, this]; omega
/-- okOf is the test of Rand: t + A r = 512 t1 + e modulo q has a solution with t1 in [0, q / 512) and e in [-256, 256), and r and e pass the tests on norms -/
theorem okOf_iff (r y) : okOf N A b0 r y ↔ ∃ t1 e : Fin 6 → I → ℤ,
    (∀ k i, t1 k i ∈ Ico 0 (8380417 / 512) ∧ e k i ∈ Ico (-256) 256 ∧ 8380417 ∣ sh N A b0 r y k i - (512 * t1 k i + e k i)) ∧
    (∑ j, ∑ i, rOf r j i ^ 2) ∈ Icc 29428153 31807993 ∧ (∑ k, ∑ i, (2 * e k i + 1) ^ 2) ∈ Icc 121964986 137280274 := by
  refine ⟨fun h => ⟨_, eOf N A b0 r y, fun k i => ⟨mem_Ico.2 ⟨?_, h.1 k i⟩, mem_Ico.2 ?_, ?_⟩, h.2⟩, fun ⟨t1, e, h, n⟩ => ?_⟩
  iterate 3 (simp only [eOf, t1Of]; omega)
  have u := fun k i => round_eq N A b0 r y k i (h k i).1 (h k i).2.1 (h k i).2.2
  exact ⟨fun k i => (u k i).1 ▸ (mem_Ico.1 (h k i).1).2, n.1, by simpa only [(u _ _).2] using n.2⟩
theorem off_rng (r y) (h : okOf N A b0 r y) : √59694655 ≤ nv N (offOf N A b0 r y) ∧ nv N (offOf N A b0 r y) ≤ √66370634 := by
  obtain ⟨-, h1, h2⟩ := h
  rw [mem_Icc, ← Fintype.sum_prod_type'] at h1 h2
  have e : nv N (offOf N A b0 r y) = √((∑ p : Fin 10 × I, rOf r p.1 p.2 ^ 2 + ∑ p : Fin 6 × I, eOf N A b0 r y p.1 p.2 ^ 2 : ℤ)) := by
    simp only [nv, offOf, Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, el_repr, Int.cast_neg, neg_sq]; push_cast; rfl
  have c := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p : Fin 6 × I => eOf N A b0 r y p.1 p.2)
  have x : ∑ p : Fin 6 × I, (2 * eOf N A b0 r y p.1 p.2 + 1) ^ 2 = 4 * ∑ p : Fin 6 × I, eOf N A b0 r y p.1 p.2 ^ 2 + 4 * ∑ p : Fin 6 × I, eOf N A b0 r y p.1 p.2 + 1536 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, show (1536 : ℤ) = ∑ _ : Fin 6 × I, 1 by simp, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [show (#(univ : Finset (Fin 6 × I)) : ℤ) = 1536 by simp] at c
  rw [e]; rw [x] at h2
  generalize ∑ p : Fin 6 × I, eOf N A b0 r y p.1 p.2 ^ 2 = S, ∑ p : Fin 6 × I, eOf N A b0 r y p.1 p.2 = E, ∑ p : Fin 10 × I, rOf r p.1 p.2 ^ 2 = R at *
  have u : S ≤ 34562641 := by nlinarith [sq_nonneg (E + 230400)]
  have l : 30266502 ≤ S := by nlinarith [sq_nonneg (E - 215600)]
  constructor <;> refine sqrt_le_sqrt ?_ <;> norm_cast <;> omega
theorem spTest_spec (z) (h : SpTest N z) : Spec N (fPar N A b0).T0 z := sp_spec N z fun φ t l => by
  obtain ⟨b, q, e⟩ := re_root (ζ := φ N.X) (by rw [← map_pow, N.hX]; simp)
  exact ⟨_, fun u => by rw [e, abs_sub_comm]; exact abs_sub_round _, h b q t l⟩

variable {N A b0} {P : Pub (Zs N) (Fin 256)} (T : Tab (fPar N A b0) fun _ : Unit => P) (hR : T.Rlo ≤ √59694655 ∧ √66370634 ≤ T.Rhi)
/-- the signer: the tables of T with the page's keys, shifts, tests and Hi; Cm: coins that only the simulator reads -/
noncomputable def tabAt (Mu Cm : Type) [Fintype Cm] [Nonempty Cm] : Tab (fPar N A b0) fun _ : Shift => P where
  Mu := Mu; Sk := Fin 10 ⊕ Fin 6 → I → Fin 5; C0 := T.C0; Cs := T.Cs; Ca := T.Ca; Cm := Cm
  sk := skOf N
  skS k := ps_box N _ _ _ fun j i => by rw [skOf, el_repr]; have := (k j i).isLt; exact_mod_cast (show |((k j i).val : ℤ) - 2| ≤ 2 by rw [abs_le]; omega)
  a := T.a; b := T.b; Z := T.Z; Rlo := T.Rlo; Rhi := T.Rhi; pos := T.pos; ls := T.ls
  pub _ := T.pub ()
  off := offOf N A b0; ok := okOf N A b0
  rng r y h := ⟨hR.1.trans (off_rng N A b0 r y h).1, (off_rng N A b0 r y h).2.trans hR.2⟩
  Kt _ := T.Kt (); ht _ := T.ht (); st _ := T.st (); tab _ := T.tab ()
  ac _ := T.ac (); acc _ := T.acc (); s0 _ := T.s0 (); dl := T.dl; pi _ := T.pi ()
  hi y k i := Hi (rep N (y k) i)
/-- the target: a uniform challenge, and D / W0 on its parities -/
noncomputable def target (P : Pub (Zs N) (Fin 256)) (o : (Fin 256 → Bool) × Zs N) : ℝ≥0∞ :=
  (Fintype.card (Fin 256 → Bool) : ℝ≥0∞)⁻¹ * if Fits P (fun _ => o.1) P.l o.2 then P.D o.2 / P.W0 else 0
/-- the 256 + 4096 coefficients of a point -/
abbrev Ix := Option (Fin 10 ⊕ Fin 6) × Fin 256
noncomputable def ofCo (g : Ix → ℤ) : Zs N := (el N fun i => g (none, i), fun j => el N fun i => g (some j, i))
noncomputable def crd (z : Zs N) (q : Ix) : ℝ := N.b.repr (q.1.elim z.1 z.2 : N.R) q.2
theorem crd_ofCo (g q) : crd (ofCo (N := N) g) q = g q := by
  obtain ⟨_ | j, i⟩ := q; exacts [el_repr N (fun i => g (none, i)) i, el_repr N (fun i => g (some j, i)) i]
theorem ofCo_bij : Function.Bijective (ofCo (N := N)) :=
  ⟨fun g g' e => funext fun q => by exact_mod_cast (crd_ofCo g q).symm.trans (e ▸ crd_ofCo g' q), fun z => by
    obtain ⟨a, e⟩ := el_onto N z.1; choose v h using fun j => el_onto N (z.2 j)
    exact ⟨fun q => q.1.elim (a q.2) (v · q.2), Prod.ext e (funext h)⟩⟩
/-- what the tables must give beyond Tab: the set J, the target's mass, the loss d, and bounded masks with independent coefficients -/
structure TabFacts {B : Type} (β : B → ℤ) where
  all : ∀ i, i ∈ P.l
  J : ∀ c j, j ∈ P.J c ↔ j ∈ Icc (-8 : ℤ) 7 ∧ j % 2 = if c then 1 else 0
  p : ℝ
  mass : ∑' o, target P o = .ofReal p ∧ 1 / 3 ≤ p ∧ p ≤ 1 ∧ T.dl + P.d ≤ .ofReal (5 / 4 / 2 ^ 168)
  C : Type
  [fC : Fintype C]
  e : T.C0 ≃ C × OneMessageSigner.Vec 10 B
  y0 : T.C0 → Zs N
  hy : ∀ u y, T.s0 () u = some y → y0 u = y
  bd : ∀ u q, |crd (y0 u) q| ≤ q.1.elim 32 fun _ => 2 ^ 18
  (z0 : C → N.R) (z2 : C → Fin 6 → N.R)
  co : ∀ u, y0 u = (z0 (e u).1, Sum.elim (fun j => el N fun i => β ((e u).2 (j, i))) (z2 (e u).1))
attribute [instance] TabFacts.fC
/-- the Gaussian weight of one coefficient; those of z0 lie in [-8, 7] -/
noncomputable def wt (q : Ix) (j : ℤ) : ℝ≥0∞ :=
  q.1.elim (if j ∈ Icc (-8 : ℤ) 7 then .ofReal (exp (-(T.a * j ^ 2))) else 0) fun _ => .ofReal (exp (-(T.b * j ^ 2)))
noncomputable def tbl (q : Ix) : ℤ → ℕ := wts fun j => wt T q j / ∑' j, wt T q j
noncomputable def rng27 : Finset ℤ := Icc (-2 ^ 27) (2 ^ 27)
theorem rng27_ok : #rng27 ≤ 2 ^ 29 ∧ ∀ j, j ∈ rng27 ↔ |j| ≤ 2 ^ 27 := ⟨by rw [rng27, Int.card_Icc]; norm_num, fun j => by rw [rng27, mem_Icc, abs_le]⟩
attribute [irreducible] rng27
def par0 (g : Ix → ℤ) (i : Fin 256) : Bool := g (none, i) % 2 = 1
variable {T} {B : Type} [Fintype B] [Nonempty B] {β : B → ℤ} (U : TabFacts T β)
noncomputable def passN : ℕ := ⌊(U.p - 5 / 4 / 2 ^ 168) * 2 ^ 256⌋₊
/-- one 256-bit coin for passing, and one for each coefficient -/
abbrev SimC := Coins {()} (fun _ => passN U) (2 ^ 256) × ∀ q, Coins rng27 (tbl T q) (2 ^ 256)
/-- The simulator reads no key and no shift. It fails at a fixed rate, draws each coefficient from its table, and answers with the parities of z0. -/
noncomputable def sim (c : SimC U) : Option ((Fin 256 → Bool) × Zs N) :=
  let g q := (draw _ _ _ (c.2 q)).getD 0
  if draw _ _ _ c.1 = some () then some (par0 g, ofCo g) else none
include U in
theorem target_eq (c g) : target P (c, ofCo g) = if c = par0 g then (Fintype.card (Fin 256 → Bool) : ℝ≥0∞)⁻¹ * (.ofReal (1 / T.Z) / P.W0) * ∏ q, wt T q (g q) else 0 := by
  have u := T.pub ()
  have co : ∀ i, P.co i (ofCo g) = g (none, i) := fun i => by exact_mod_cast (u.2.1 i (ofCo g)).trans (crd_ofCo g (none, i))
  have D : P.D (ofCo g) = .ofReal (1 / T.Z) * ∏ q : Ix, .ofReal (exp (-(q.1.elim T.a (fun _ => T.b) * g q ^ 2))) := by
    rw [u.2.2.1, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, mul_comm, ← ENNReal.ofReal_mul (exp_pos _).le, mul_one_div,
      EuclideanSpace.norm_sq_eq, sum_neg_distrib]
    refine congrArg (fun x => ENNReal.ofReal (exp (-x) / T.Z)) (sum_congr rfl fun ⟨o, i⟩ _ => ?_)
    rw [← crd_ofCo (N := N) g, Real.norm_eq_abs, sq_abs]
    cases o
    · exact (mul_pow _ _ 2).trans (by rw [sq_sqrt T.pos.1.le]; rfl)
    · exact (mul_pow _ _ 2).trans (by rw [sq_sqrt T.pos.2]; rfl)
  have f : Fits P (fun _ => c) P.l (ofCo g) ↔ c = par0 g ∧ ∀ i, g (none, i) ∈ Icc (-8 : ℤ) 7 := by
    simp only [Fits, U.all, forall_true_left, co, U.J, forall_and, funext_iff, par0, and_comm]
    refine and_congr_left fun _ => forall_congr' fun i => ?_
    cases c i <;> simp <;> omega
  simp only [target, f]
  by_cases e : c = par0 g
  swap; · simp [e]
  by_cases m : ∀ i, g (none, i) ∈ Icc (-8 : ℤ) 7
  · rw [if_pos ⟨e, m⟩, if_pos e, D, mul_assoc, ENNReal.mul_div_right_comm]
    refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun ⟨o, i⟩ _ => ?_))
    cases o; exacts [(if_pos (m i)).symm, rfl]
  · obtain ⟨i, h⟩ := not_forall.1 m
    rw [if_neg fun a => m a.2, if_pos e, prod_eq_zero (mem_univ (none, i)) (if_neg h), mul_zero, mul_zero]
include U in
theorem target_prod : (∀ q, ∑' j, wt T q j / ∑' j, wt T q j = 1) ∧
    ∀ g, target P (par0 g, ofCo g) = .ofReal U.p * ∏ q, wt T q (g q) / ∑' j, wt T q j := by
  have s : ENNReal.ofReal U.p = (Fintype.card (Fin 256 → Bool) : ℝ≥0∞)⁻¹ * (.ofReal (1 / T.Z) / P.W0) * ∏ q, ∑' j, wt T q j := by
    rw [← U.mass.1, ENNReal.tsum_prod', ENNReal.tsum_comm, ← (Equiv.ofBijective _ ofCo_bij).tsum_eq, ← tsum_pi, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun g => by simp only [Equiv.ofBijective_apply, target_eq U, tsum_ite_eq]
  have p0 : ENNReal.ofReal U.p ≠ 0 := by have := U.mass.2.1; simp; linarith
  have e := fun g => (target_eq U (par0 g) g).trans (if_pos rfl)
  generalize (Fintype.card (Fin 256 → Bool) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (1 / T.Z) / P.W0) = k at s e
  have z : ∀ q, ∑' j, wt T q j ≠ 0 := fun q e => p0 (by rw [s, prod_eq_zero (mem_univ q) e, mul_zero])
  have t : ∀ q, ∑' j, wt T q j ≠ ⊤ := fun q e => ENNReal.ofReal_ne_top (s.trans (by
    rw [← mul_prod_erase _ _ (mem_univ q), e, ENNReal.top_mul (prod_ne_zero_iff.2 fun _ _ => z _), ENNReal.mul_top fun e => p0 (by rw [s, e, zero_mul])]))
  refine ⟨fun q => by simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel (z q) (t q)], fun g => ?_⟩
  rw [e, s, mul_assoc, ← prod_mul_distrib]
  exact congrArg (_ * ·) (prod_congr rfl fun q _ => (ENNReal.mul_div_cancel (z q) (t q)).symm)
theorem pass_num {p n M x : ℝ} (a : 1 / 3 ≤ p) (b : p ≤ 1) (m : M = 2 ^ 256) (g : (p - 5 / 4 / 2 ^ 168) * M ≤ n + 1) (k : 1 - 4352 / 2 ^ 190 ≤ x) :
    p ≤ 1 / (1 - 1 / 2 ^ 166) * (n / M * x) := by
  have M0 : 0 < M := by rw [m]; positivity
  have h : p - 5 / 4 / 2 ^ 168 - 1 / 2 ^ 256 ≤ n / M := by rw [le_div_iff₀ M0, sub_mul, ← m, one_div_mul_cancel M0.ne']; linarith
  have d : (5 : ℝ) / 4 / 2 ^ 168 + 1 / 2 ^ 256 ≤ 1 / 3 := by norm_num
  rw [one_div_mul_eq_div, le_div_iff₀ (by norm_num)]
  refine le_trans ?_ (mul_le_mul h k (by norm_num) (le_trans (by linarith) h))
  norm_num at a b ⊢; linarith
theorem pass_bd {n : ℕ} (e : n = 4352) : passN U ≤ 2 ^ 256 ∧ (passN U : ℝ) / (2 ^ 256 : ℕ) ≤ U.p - 5 / 4 / 2 ^ 168 ∧
    U.p ≤ 1 / (1 - 1 / 2 ^ 166) * (passN U / (2 ^ 256 : ℕ) * (1 - 1 / 2 ^ 190) ^ n) := by
  obtain ⟨-, a, b, -⟩ := U.mass
  have d : (5 : ℝ) / 4 / 2 ^ 168 ≤ 1 / 3 := by norm_num
  have c : ((2 ^ 256 : ℕ) : ℝ) = 2 ^ 256 := by norm_num
  have f := Nat.floor_le (show 0 ≤ (U.p - 5 / 4 / 2 ^ 168) * 2 ^ 256 from mul_nonneg (by linarith) (by positivity))
  refine ⟨Nat.cast_le (α := ℝ).1 (f.trans ?_), (div_le_iff₀ (by positivity)).2 (by rw [c]; exact f), pass_num a b c (by rw [c]; exact (Nat.lt_floor_add_one _).le) ?_⟩
  · rw [c]; exact mul_le_of_le_one_left (by positivity) (by linarith [show (0 : ℝ) ≤ 5 / 4 / 2 ^ 168 by positivity])
  · have k := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 ^ 190) by norm_num) n
    rw [sub_eq_add_neg 1 (1 / 2 ^ 190 : ℝ)]
    refine le_trans (le_of_eq ?_) k
    rw [e]; norm_num
theorem sim_law : (∑' o, law (sim U) o ≤ .ofReal (U.p - 5 / 4 / 2 ^ 168)) ∧
    ∀ g, (∀ q, g q ∈ rng27) → target P (par0 g, ofCo g) ≤ .ofReal (1 / (1 - 1 / 2 ^ 166)) * law (sim U) (par0 g, ofCo g) := by
  have e : ∀ {Ω Z : Type} [Fintype Ω] (f : Ω → Option Z) z, law f z = eav fun ω => if f ω = some z then 1 else 0 := fun f z => by simp [law, eav]
  have w := fun q => wts_bd rng27 rng27_ok.1 _ ((target_prod U).1 q)
  have b := pass_bd U (show #(univ : Finset Ix) = 4352 by simp)
  have a : (eav fun c => if draw {()} (fun _ => passN U) (2 ^ 256) c = some () then 1 else 0) = .ofReal (passN U / (2 ^ 256 : ℕ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    convert (e _ _).symm.trans ((law_draw {()} (fun _ => passN U) (2 ^ 256) (by simpa using b.1) ()).trans (if_pos (mem_singleton_self _)))
  have : ∀ q, Nonempty (Coins rng27 (tbl T q) (2 ^ 256)) := fun q => coins_ne (w q).1
  refine ⟨?_, fun g m => ?_⟩
  · have := law_sum (sim U) fun _ => 1
    simp only [mul_one] at this
    rw [← this, eav_prod]
    refine le_trans (le_of_eq (congrArg eav (funext fun c => ?_))) (a.trans_le (ENNReal.ofReal_le_ofReal b.2.1))
    refine Eq.trans (congrArg eav (funext fun _ => ?_)) (eav_const _)
    simp only [sim]; split <;> rfl
  · rw [(target_prod U).2]
    have : ENNReal.ofReal (passN U / (2 ^ 256 : ℕ)) * ∏ q, (tbl T q (g q) : ℝ≥0∞) / (2 ^ 256 : ℕ) ≤ law (sim U) (par0 g, ofCo g) := by
      rw [e, ← a, prod_congr rfl fun q _ => ((law_draw rng27 (tbl T q) _ (w q).1 (g q)).trans (if_pos (m q))).symm.trans (e _ _), ← eav_pi, eav_prod]
      simp only [eav, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
      refine sum_le_sum fun c _ => sum_le_sum fun d _ => mul_le_mul_right ?_ _
      rw [mul_left_comm]; refine mul_le_mul_right ?_ _
      by_cases h : draw _ _ _ c = some () ∧ ∀ q, draw _ _ _ (d q) = some (g q)
      · simp only [sim, h.1, h.2, Option.getD_some, if_true, prod_const_one, mul_one, le_refl]
      · rcases not_and_or.1 h with h | h
        · rw [if_neg h, zero_mul]; exact zero_le
        · obtain ⟨q, h⟩ := not_forall.1 h
          rw [prod_eq_zero (mem_univ q) (if_neg h), mul_zero]; exact zero_le
    refine le_trans ?_ (mul_le_mul_right ((mul_le_mul_right (prod_le_prod' fun q _ => (w q).2 (g q)) _).trans this) _)
    rw [prod_mul_distrib, prod_const, ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_pow (by norm_num), ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (by positivity)), mul_assoc (1 / _ : ℝ)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal b.2.2) _
theorem steps_bd {Y I Cs : Type} [AddCommGroup Y] {P : Pub Y I} (x : Wit P) {st : I → Y → Bool → Cs → Option ℤ} {c} (φ : Y →+ ℝ) {b : ℝ} (hv : ∀ i, |φ (x.v i)| ≤ b)
    (hj : ∀ i o p u j, st i o p u = some j → |j| ≤ 8) (l) : ∀ ω y w r, x.steps st c l ω y w = some r → (∀ i, |P.co i y| ≤ 32) →
    |φ r.1| ≤ |φ y| + l.length * (40 * b) := by
  induction l with
  | nil => intro ω y w r e _; cases e; simp
  | cons i l ih =>
    intro ω y w r e h
    obtain ⟨j, a, e⟩ := Option.bind_eq_some_iff.1 e
    have a := hj _ _ _ _ _ a
    have := ih _ _ _ _ e fun k => by
      by_cases q : k = i
      · rw [q, co_mv]; omega
      · simpa [mv_eq, x.cv, q] using h k
    have d : |((j - P.co i y : ℤ) : ℝ)| ≤ 40 := by have := h i; exact_mod_cast (show |j - P.co i y| ≤ 40 by rw [abs_le] at *; omega)
    rw [mv_eq, map_add, map_zsmul, zsmul_eq_mul] at this
    have := abs_add_le (φ y) ((j - P.co i y : ℤ) * φ (x.v i))
    have := mul_le_mul d (hv i) (abs_nonneg _) (by norm_num)
    rw [abs_mul] at *; push_cast [List.length_cons] at *; linarith
include U in
theorem out_bd {Mu Cm} [Fintype Cm] [Nonempty Cm] {l k c y z} (e : (tabAt T hR Mu Cm).tr l k c y = some z) (q) : |crd z q| ≤ 2 ^ 27 := by
  unfold Tab.tr at e; split at e; swap; · cases e
  next h =>
  obtain ⟨y0, a, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨r, b, e⟩ := Option.bind_eq_some_iff.1 e
  split at e <;> cases e
  obtain rfl := U.hy _ _ a
  have R := (tabAt T hR Mu Cm).range l k h
  have n : nv N ((tabAt T hR Mu Cm).x l k) ≤ 8275 := (nv_add N _ _).trans (by
    have := (fPar N A b0).hS _ ((tabAt T hR Mu Cm).skS k)
    have := (off_rng N A b0 l _ h).2.trans (sqrt_le_iff.2 ⟨by norm_num, (by norm_num : (66370634 : ℝ) ≤ 8147 ^ 2)⟩)
    change _ ≤ (128 : ℝ) at *; change nv N ((tabAt T hR Mu Cm).sk k) + nv N (offOf N A b0 l _) ≤ _; linarith)
  let φ : Zs N →+ ℝ := .mk' (crd · q) fun u v => by obtain ⟨_ | j, i⟩ := q <;> simp [crd]
  have s := steps_bd _ φ (b := 8276) (fun i => ?_) (fun i o p u j e => ?_) _ _ _ _ _ b fun i => by
    have : |(P.co i (U.y0 y.1) : ℝ)| ≤ 32 := (congrArg abs ((T.pub ()).2.1 i _)).trans_le (U.bd y.1 (none, i))
    exact_mod_cast this
  · have : (T.ls.length : ℝ) ≤ 256 := by exact_mod_cast ((T.pub ()).1 ▸ P.nd).length_le_card.trans_eq (Fintype.card_fin _)
    have u : |crd (U.y0 y.1) q| ≤ 2 ^ 18 := (U.bd y.1 q).trans (by cases q.1 <;> norm_num)
    change |crd r.1 q| ≤ |crd (U.y0 y.1) q| + T.ls.length * _ at s; linarith
  · have d := dir_norm zero_le_one zero_le_one ((tabAt T hR Mu Cm).x l k) i
    have := PiLp.norm_apply_le (emb 1 1 (dir ((tabAt T hR Mu Cm).x l k) i)) q
    refine le_trans (le_of_eq ?_) (this.trans (abs_le_of_sq_le_sq' (d.trans_le ?_) (by norm_num)).2)
    · obtain ⟨_ | j, i⟩ := q <;> simp [emb, φ, crd] <;> rfl
    · nlinarith [nv_nonneg N ((tabAt T hR Mu Cm).x l k)]
  · have g : ∀ x u, T.st () (T.a + T.b * nv N ((tabAt T hR Mu Cm).x l k) ^ 2) x p u = some j → j ∈ P.J p := fun x u e => byContradiction fun m => by
      have := (T.tab () _ R.1 R.2).2.2.2 x p j
      rw [if_neg m, law, sum_eq_zero_iff] at this
      exact absurd ((if_pos e).symm.trans (this u (mem_univ _))) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
    have m := g _ u e
    exact abs_le.2 (by have := mem_Icc.1 ((U.J p j).1 m).1; omega)
open OneMessageSigner in
def matOf (A : Fin 6 → Fin 10 → I → ℤ) (k : Fin 6) (j : Fin 10) (i : I) : Fq := A k j i
open OneMessageSigner in
/-- the largest point mass of Hi(o + A y1), over all offsets o -/
noncomputable def massOf (β : B → ℤ) (A : Fin 6 → Fin 10 → I → Fq) : ℝ := univ.sup' univ_nonempty fun j : Vec 6 Fq × Vec 6 (Fin (2 ^ 8)) =>
  Pr fun y : Vec 10 B => ∀ p, Hi (j.1 p + Aq A (fun p => β (y p)) p).val = j.2 p
open OneMessageSigner in
theorem le_mass (A) (o : Vec 6 Fq) (w : Vec 6 (Fin (2 ^ 8))) : Pr (fun y : Vec 10 B => ∀ p, Hi (o p + Aq A (fun p => β (y p)) p).val = w p) ≤ massOf β A :=
  le_sup' (fun j : Vec 6 Fq × Vec 6 (Fin (2 ^ 8)) => Pr fun y : Vec 10 B => ∀ p, Hi (j.1 p + Aq A (fun p => β (y p)) p).val = j.2 p) (mem_univ (o, w))
theorem hiF_split {p : Par N (Fin 10) (Fin 6)} {Kl} {P : Kl → _} (T : Tab p P) (l t z0 v2) :
    ∃ o : p.Y, ∀ v1, T.hiF l t (z0, Sum.elim v1 v2) = T.hi (o + p.f (Sum.elim v1 0)) :=
  ⟨p.f (Sum.elim 0 v2) - z0 • (t + p.f (T.off l t)), fun v1 => by
    rw [Tab.hiF, sub_add_eq_add_sub, ← map_add]; congr 3; ext1 j; cases j <;> simp⟩
theorem rep_mk (v : I → ℤ) (i) : rep N (mk N v) i = ((v i : ℤ) : OneMessageSigner.Fq).val := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8380417).2 (mk_dvd (mk_rep (mk N v)) i)
  rw [this]; exact ((congrArg _ (Int.cast_natCast _)).trans (ZMod.val_cast_of_lt (Fin.isLt _))).symm
open OneMessageSigner in
theorem spread {Mu Cm} [Fintype Cm] [Nonempty Cm] (l t w) : Pr (fun ω : (tabAt T hR Mu Cm).Nn => (tabAt T hR Mu Cm).hiF l t (U.y0 ω.1) = w) ≤ massOf β (matOf A) := by
  have : Nonempty U.C := ⟨(U.e (Classical.arbitrary _)).1⟩
  rw [Pr, avg_prod]
  refine (avg_mono fun u => (avg_const (ind ((tabAt T hR Mu Cm).hiF l t (U.y0 u) = w))).le).trans ?_
  rw [← avg_bij U.e.symm.bijective, avg_prod]
  refine avg_le fun c => ?_
  obtain ⟨o, ho⟩ := hiF_split (tabAt T hR Mu Cm) l t (U.z0 c) (U.z2 c)
  refine le_trans (avg_mono fun y => ind_mono fun h p => ?_) (le_mass _ (fun p => (rep N (o p.1) p.2 : ℕ)) fun p => w p.1 p.2)
  rw [← h, U.co, Equiv.apply_symm_apply, ho]
  show Hi _ = Hi (rep N (o p.1 + (fPar N A b0).f _ p.1) p.2)
  rw [show (0 : Fin 6 → N.R) = fun _ => el N fun _ => 0 from funext fun _ => by simp [el, RoundingExtraction.ev], f_el]
  conv_rhs => rw [← mk_rep (o p.1), mk_add, rep_mk]
  refine congrArg (fun x : Fq => Hi x.val) ?_
  push_cast; simp only [nm_cast, Aq, Int.cast_zero, mul_zero, add_zero, one_mul]; rfl
instance : Nonempty (SimC U) :=
  ⟨(coins_ne (by simpa using (pass_bd U rfl).1)).some, fun q => (coins_ne (wts_bd rng27 rng27_ok.1 _ ((target_prod U).1 q)).1).some⟩
/-- the signer with its simulator: gamma = 1 / (1 - 2^-166) -/
noncomputable def signer (Mu : Type) : Impl (fPar N A b0) fun _ : Shift => P :=
  have L : ∀ o, law (fun ω : (Fin 256 → Bool) × (tabAt T hR Mu (SimC U)).Nn => sim U ω.2.2.2.2) o = _ := law_last _
  (tabAt T hR Mu (SimC U)).impl (fun _ ω => sim U ω.2.2.2.2) (γ := 1 / (1 - 1 / 2 ^ 166)) (m := massOf β (matOf A)) (by norm_num)
    ((avg_nonneg fun _ => ind_nonneg _).trans (spread hR U (Mu := Mu) (Cm := Unit) (fun _ _ => 0) 0 fun _ _ => 0))
    (fun _ ⟨c, z⟩ ⟨_, _, _, _, e⟩ => by
      obtain ⟨g, rfl⟩ := ofCo_bij.2 z
      rw [L]; show target P (c, ofCo g) ≤ _
      by_cases h : c = par0 g
      · exact h ▸ (sim_law U).2 g fun q => (rng27_ok.2 _).2 (by exact_mod_cast crd_ofCo (N := N) g q ▸ out_bd hR U e q)
      · rw [target_eq U, if_neg h]; exact zero_le)
    (fun _ => ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top U.mass.2.2.2, by
      have p := U.mass.2.1
      have : (5 : ℝ) / 4 / 2 ^ 168 ≤ 1 / 3 := by norm_num
      refine le_trans ?_ U.mass.1.ge
      simp only [L]
      exact (add_le_add (sim_law U).1 U.mass.2.2.2).trans ((ENNReal.ofReal_add (by linarith) (by positivity)).ge.trans_eq (by rw [sub_add_cancel]))⟩)
    (parity N) (SpTest N) (spTest_spec N A b0) (fun _ => U.y0) (fun _ => U.hy) (spread hR U)
theorem signer_eq (Mu) : (signer hR U Mu).γ = 1 / (1 - 1 / 2 ^ 166) ∧ (signer hR U Mu).m = massOf β (matOf A) := by
  unfold signer Tab.impl; exact ⟨by dsimp only, by dsimp only⟩
theorem gamma_pow {R : ℕ} (h : R ≤ 2 ^ 103) : (1 / (1 - 1 / 2 ^ 166) : ℝ) ^ R ≤ 1 + 1 / 2 ^ 62 := by
  have b := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 ^ 166) by norm_num) R
  have r : (R : ℝ) * (1 / 2 ^ 166) ≤ 2 ^ 103 * (1 / 2 ^ 166) := by gcongr; exact_mod_cast h
  rw [one_div_pow, div_le_iff₀ (by positivity), sub_eq_add_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_trans (show 1 - 2 ^ 103 * (1 / 2 ^ 166 : ℝ) ≤ _ by linarith) b) (by positivity))
  norm_num
open OneMessageSigner in
/-- the mean of the point mass over matrices is at most 2^-5344 -/
theorem mass_mean (pt : ∀ v : Fq, Pr (fun b => (β b : Fq) = v) ≤ 1 / 2 ^ 14) :
    avg (fun a : MatPar => massOf β (matOf fun k j i => (a.1 k j i).val)) ≤ (1 / 2 ^ 167) ^ 32 := by
  have c := chi (fun b => (β b : Fq)) pt le_rfl (fun u => Hi u.val) fun u u' e => by
    have := u.val_lt; have := u'.val_lt
    simp only [Hi, Fin.mk.injEq] at e
    have : ∃ d : ℤ, d ∈ Icc (-33248 : ℤ) 33248 ∧ (8380417 : ℤ) ∣ (u.val - u'.val) - d := by
      simp only [mem_Icc]
      by_cases a : (u.val - u'.val : ℤ) ≤ 33248
      · by_cases b : -33248 ≤ (u.val - u'.val : ℤ)
        exacts [⟨_, ⟨b, a⟩, by simp⟩, ⟨u.val - u'.val + 8380417, by omega, by simp⟩]
      · exact ⟨u.val - u'.val - 8380417, by omega, by simp⟩
    obtain ⟨d, m, v⟩ := this
    exact mem_image.2 ⟨d, m, by simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8380417).2 v⟩
  have bij : Function.Bijective fun (a : Fin 6 → Fin 10 → I → Fin 8380417) => matOf fun k j i => (a k j i).val := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a a' e => funext₃ fun k j i => Fin.ext ?_, by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]⟩
    have := congrArg ZMod.val (congrFun₃ e k j i)
    simpa only [matOf, Int.cast_natCast, ZMod.val_cast_of_lt (Fin.isLt _)] using this
  rw [avg_prod]; simp only [avg_const]
  rw [avg_bij bij (massOf β)]
  refine (abs_le_of_sq_le_sq' (((avg_sq _).trans c).trans_eq ?_) (by positivity)).2
  rw [← pow_mul _ 32 2, mul_comm 32 2, pow_mul, div_pow 1 (2 ^ 167), ← pow_mul 2 167 2, one_pow]
end EitherOrderSigning.ManyMessageSet
namespace EitherOrderSigning
open LedgerRules LedgerRules.Safe DecisionTreeGames Classical ManyMessageSet
/-- auth_many_set for the page's signer on the tables T, with its simulator's loss and point mass put in: up to 2^94 requests of 512 trials -/
theorem auth_many_tables {W Sd Mu Nu B : Type} [DecidableEq W] [Fintype W] [Fintype Sd] [Nonempty Sd] [Fintype Mu] [Nonempty Mu] [Fintype Nu] [Fintype B] [Nonempty B]
    {n} [NeZero n] (G : Cls W) {P} {T : ∀ a, Tab (parSet a) fun _ : Unit => P} (hR : ∀ a, (T a).Rlo ≤ √59694655 ∧ √66370634 ≤ (T a).Rhi)
    {β : B → ℤ} (U : ∀ a, TabFacts (T a) β) (pt : ∀ v : OneMessageSigner.Fq, Pr (fun b => (β b : OneMessageSigner.Fq) = v) ≤ 1 / 2 ^ 14) :
    let J a := signer (hR a) (U a) Mu
    haveI : ∀ a, Fintype (J a).Mu := fun _ => ‹_›; haveI : ∀ a, Nonempty (J a).Mu := fun _ => ‹_›
    ∀ (κ : ∀ a, HashEnv W (J a).sig n) on' C (A : Fam (fun a => (J a).sig) (fun _ => lay ..) fun a => frontJ (κ a) G Sd on' Nu C) {Q qt q w : ℕ},
    (∀ a x, (A a x).Le Q qt q []) → qt ≤ 2 ^ 94 → ∀ {ee eSIS eLWE : ℝ}, Ee q ee → w = 2 ^ 256 → Fintype.card Sd = w → Fintype.card Mu = w ^ 2 →
    advSIS 512 A q (fun a => (J a).emb) (1.458 * 1595771) ≤ eSIS → (∀ k d, advLWE 512 A q k d ≤ eLWE) →
    let R := 512 * qt; let Q := Q + 1; let M := Q + R + 2
    mean 512 A true ≤ mean 512 A false + ((Q + n) * n / w + 2 * (n + 3 * R) * (Q + n + 3 * R) / w ^ 2) +
      (1 + 1 / 2 ^ 62) * (ee * (q + 2) * (17 * M / w + √(17 * M * eSIS) + 2 * R * (Q + R + 1) * (1 / 2 ^ 167) ^ 32) + 2 * ee * n * eLWE) := by
  intro J κ on' C A Q qt q w b hq ee eSIS eLWE he hw sd mu si ky R Q' M
  have e0 := he.1
  have l0 : 0 ≤ eLWE := (abs_nonneg _).trans (ky 0 true)
  have g := gamma_pow (R := R) (by omega)
  have m := (avg_mono fun a => (signer_eq (hR a) (U a) Mu).2.le).trans (mass_mean pt)
  letI : ∀ a, Fintype (J a).Mu := fun _ => ‹_›; haveI : ∀ a, Nonempty (J a).Mu := fun _ => ‹_›
  have h := auth_many_set G J κ on' C A b he hw sd (fun a => ⟨(signer_eq (hR a) (U a) Mu).1, mu⟩) m si ky
  refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_right g ?_) _)
  generalize ((1 : ℝ) / 2 ^ 167) ^ 32 = μ, (by positivity : 0 ≤ ((1 : ℝ) / 2 ^ 167) ^ 32) = μ0
  positivity
end EitherOrderSigning
#print axioms EitherOrderSigning.ManyMessageSet.signer
#print axioms EitherOrderSigning.ManyMessageSet.off_key
#print axioms EitherOrderSigning.ManyMessageSet.okOf_iff
#print axioms EitherOrderSigning.ManyMessageSet.round_eq
#print axioms EitherOrderSigning.auth_many_tables
