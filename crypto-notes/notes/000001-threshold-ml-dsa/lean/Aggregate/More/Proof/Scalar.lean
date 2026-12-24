import Aggregate.Circuit.Proof.Chi.Top
import Aggregate.Inner.Proof.Verifier.Top
import Aggregate.More.Proof.Bare
import Aggregate.More.Proof.Rest
import Aggregate.Outer.Proof.Verifier.Of
open Aggregate.Circuit Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.Keccak Compressed

/-! # The two proofs with scalar folds: round errors -/

noncomputable section
namespace Aggregate.More
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open scoped TensorProduct

variable {K E F : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E] {κ : ℚ}
  [Field F] [Algebra K F] [CharP F 2] {S : Type}
attribute [local irreducible] chance
set_option linter.unusedSectionVars false

/-! ## The two switches -/

/-- True slices, twisted and summed, give the table at the twisted point. -/
theorem twisted (β : Module.Basis (Fin 64) (ZMod 2) K) {mu : ℕ} {W : ℕ → K} {rp : ℕ → F} {s : Fin 64 → F}
    (h : Slices β mu W rp s) (i : ℕ) : ∑ z : Fin 64, algebraMap K F (β z) * s z ^ 2 ^ i =
      ∑ y ∈ range (2 ^ mu), eqv mu (fun b => rp b ^ 2 ^ i) y * algebraMap K F (W y) := by
  let S : Sys K F F := ⟨⟨mu, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, fun _ _ _ _ => 0, 0, 0, β, []⟩
  simp only [funext h, RingSwitch.frob_sum, Finset.mul_sum, mul_pow, Front.eqv_frob]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [word_eq S (W y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [mul_comm, S, *]

theorem slices_self (β : Module.Basis (Fin 64) (ZMod 2) K) (mu : ℕ) (W : ℕ → K) (rp : ℕ → F) :
    ∃ s, Slices β mu W rp s := ⟨_, fun _ => rfl⟩

variable (X : System K E)
theorem ring_true {W : ℕ → K} {rp : ℕ → E} {s : Fin 64 → E} (hs : Slices X.β X.ly.mu W rp s) (ch : E × E) :
    X.sys.valueOf W (ringWeight X.ly.mu ch rp) = ringClaim X.β ch s := by
  simp only [ringClaim, twisted X.β hs, Sys.valueOf, ringWeight, eqPt_bits, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem ring_off {W : ℕ → K} {rp : ℕ → E} {s : Fin 64 → E} (h : ¬ Slices X.β X.ly.mu W rp s) :
    chance {ch : E × E | ¬ Off X W (ringClaim X.β ch s, ringWeight X.ly.mu ch rp)} ≤
      (2 ^ 32 + 2 ^ 31 : ℕ) / (Fintype.card E : ℚ) := by
  obtain ⟨s', hs⟩ := slices_self X.β X.ly.mu W rp
  refine le_trans (chance_mono fun ch hc => ?_) (ring_parts X.β (s := s) (s' := s') fun e => h (e ▸ hs))
  have hc' : X.sys.valueOf W (ringWeight X.ly.mu ch rp) = ringClaim X.β ch s := not_not.1 hc
  exact hc'.symm.trans (ring_true X hs ch)

theorem prod_tensor (n : ℕ) (p : ℕ → E) (a : ℕ → F) :
    ∏ b ∈ range n, ((1 + p b) ⊗ₜ[K] (1 : F) + (1 : E) ⊗ₜ[K] a b) =
      ∑ y ∈ range (2 ^ n), eqv n p y ⊗ₜ[K] eqv n a y := by
  induction n with
  | zero => simp [eqv, Algebra.TensorProduct.one_def]
  | succ n ih =>
    rw [prod_range_succ, ih, sum_pow_succ, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have hy := mem_range.1 hy
    have two : ∀ x : E, ∀ z : F, x ⊗ₜ[K] z + x ⊗ₜ[K] z = 0 := fun x z => by
      rw [← TensorProduct.add_tmul, CharTwo.add_self_eq_zero, TensorProduct.zero_tmul]
    rw [eqv_low hy, eqv_low hy, eqv_high hy, eqv_high hy]
    simp only [mul_add, mul_one, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
    rw [add_assoc, add_assoc, add_assoc, add_assoc, two, add_zero]

variable (ζ : Module.Basis (Fin 3) K F)
theorem limbs_weight (δ : ℕ → E) (rp : ℕ → F) (s : Fin 64 → F) (p : ℕ → E) :
    (limbs X.β ζ X.ly.mu δ rp s).2 p = ∑ y ∈ range (2 ^ X.ly.mu), eqv X.ly.mu p y * ∑ i ∈ range 64, ∑ l : Fin 3,
      eqv 8 δ (i + 64 * l) * algebraMap K E (ζ.repr (eqv X.ly.mu (fun b => rp b ^ 2 ^ i) y) l) := by
  simp only [limbs, prod_tensor, map_sum, Finsupp.finsetSum_apply, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_sum]
  rw [sum_comm (s := range (2 ^ X.ly.mu))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem aff_limbs (δ : ℕ → E) (rp : ℕ → F) (s : Fin 64 → F) :
    AffOn (Set.Iio X.ly.mu) (limbs X.β ζ X.ly.mu δ rp s).2 := by
  rw [funext (limbs_weight X ζ δ rp s)]
  exact AffOn.sum _ fun _ _ => (AffOn.eqv _ _).mul_const _

theorem limbs_true {W : ℕ → K} {rp : ℕ → F} {s : Fin 64 → F} (hs : Slices X.β X.ly.mu W rp s) (δ : ℕ → E) :
    X.sys.valueOf W (limbs X.β ζ X.ly.mu δ rp s).2 = (limbs X.β ζ X.ly.mu δ rp s).1 := by
  rw [Sys.valueOf, sum_congr rfl fun y hy => by rw [limbs_weight, sum_eqv_bits (n := X.ly.mu) (mem_range.1 hy)]]
  simp only [limbs, twisted X.β hs, map_sum, Finsupp.finsetSum_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun y _ => ?_
  rw [mul_comm _ (algebraMap K F (W y)), ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
  ring

theorem limbs_off {W : ℕ → K} {rp : ℕ → F} {s : Fin 64 → F} (h : ¬ Slices X.β X.ly.mu W rp s) :
    chance {δ : Fin 8 → E | ¬ Off X W (limbs X.β ζ X.ly.mu (pt0 δ) rp s)} ≤ (8 : ℕ) / (Fintype.card E : ℚ) := by
  obtain ⟨s', hs⟩ := slices_self X.β X.ly.mu W rp
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hli : LinearIndependent (ZMod 2) (fun z => algebraMap K F (X.β z)) :=
    X.β.linearIndependent.map' ((algebraMap K F).toAddMonoidHom.toZModLinearMap 2)
      (LinearMap.ker_eq_bot.2 (algebraMap K F).injective)
  obtain ⟨i, hi⟩ := RingSwitch.exists_twisted_sum_ne_zero _ hli (fun z => s z + s' z) fun e =>
    h ((funext fun z => CharTwo.add_eq_zero.1 (congrFun e z) : s = s') ▸ hs)
  let gap (j : ℕ) : E := if hl : j / 64 < 3 then
    algebraMap K E (ζ.repr (∑ z : Fin 64, algebraMap K F (X.β z) * (s z + s' z) ^ 2 ^ (j % 64)) ⟨j / 64, hl⟩) else 0
  obtain ⟨l, hl⟩ : ∃ l, ζ.repr (∑ z : Fin 64, algebraMap K F (X.β z) * (s z + s' z) ^ 2 ^ (i : ℕ)) l ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hi (ζ.repr.injective (by rw [map_zero]; exact Finsupp.ext hn))
  have at' : ∀ i < 64, ∀ l : Fin 3, gap (i + 64 * l) =
      algebraMap K E (ζ.repr (∑ z : Fin 64, algebraMap K F (X.β z) * (s z + s' z) ^ 2 ^ i) l) := fun i hi l => by
    have e1 : (i + 64 * l) / 64 = l := by omega
    have e2 : (i + 64 * l) % 64 = i := by omega
    simp only [gap, e1, e2, l.2, dif_pos]
  refine le_trans (chance_mono fun δ hc => ?_) (chance_zero
    (f := fun δ => ∑ i ∈ range 64, ∑ l : Fin 3, eqv 8 δ (i + 64 * l) * gap (i + 64 * l))
    (AffOn.sum _ fun _ _ => AffOn.sum _ fun _ _ => (AffOn.eqv _ _).mul_const _) ⟨bitsOf (i + 64 * l), ?_⟩)
  · have hc' : X.sys.valueOf W (limbs X.β ζ X.ly.mu (pt0 δ) rp s).2 = (limbs X.β ζ X.ly.mu (pt0 δ) rp s).1 := not_not.1 hc
    have tr : X.sys.valueOf W (limbs X.β ζ X.ly.mu (pt0 δ) rp s).2 = _ := limbs_true X ζ hs (pt0 δ)
    show _ = (0 : E)
    rw [← CharTwo.add_eq_zero.2 (hc'.symm.trans tr)]
    simp only [limbs, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun l _ => ?_
    rw [at' i (mem_range.1 hi), ← mul_add, ← map_add, ← Finsupp.add_apply, ← map_add, ← sum_add_distrib]
    simp only [RingSwitch.frob_add, mul_add]
  · have lt : ∀ i < 64, ∀ l : Fin 3, i + 64 * (l : ℕ) < 2 ^ 8 := fun i hi l => by have := l.2; omega
    rw [sum_eq_single (i : ℕ) (fun j hj hne => sum_eq_zero fun l' _ => by
        rw [eqv_bits (lt i i.2 l) (lt j (mem_range.1 hj) l'), if_neg (by have := mem_range.1 hj; have := i.2; omega),
          zero_mul]) (fun hn => absurd (mem_range.2 i.2) hn),
      sum_eq_single l (fun l' _ hne => by
        rw [eqv_bits (lt i i.2 l) (lt i i.2 l'), if_neg (fun e => hne (Fin.ext (by omega))), zero_mul]) (by simp),
      eqv_bits (lt i i.2 l) (lt i i.2 l), if_pos rfl, one_mul, at' i i.2]
    exact (_root_.map_ne_zero _).2 hl

/-! ## From the switch to the opening -/

/-- The tests on a system. -/
structure Fit (X : System K E) (P : Plan) (cols : ℕ) : Prop where
  ok : X.sys.Ok
  three : 3 ≤ X.ly.sl
  free : LinearIndependent K fun i : Fin 4 => X.Y ^ (i : ℕ)
  fits : Fits X.ly
  size : P.c₀.n + P.k₀ = X.ly.mu
  top : cols * 2 ^ P.c₀.n = X.ly.top ∧ 64 * 2 ^ X.ly.lu ∣ X.ly.cut ∧ cols ≤ 2 ^ P.k₀

/-- One table, from the draw of the switch's coins and the row point on. -/
theorem switched {C : Type} [Fintype C] [Nonempty C] {P : Plan} {cols : ℕ} (hX : Fit X P cols) (W : ℕ → K)
    (bits : C → Linear E) (sample : Linear E) {a : ℕ} {ε : ℚ}
    (hε : ((a + 2 ^ (X.ly.m + 1) + 2 ^ X.ly.sl + 5 : ℕ) : ℚ) / Fintype.card E ≤ ε)
    (h : chance {c | ¬ Off X W (bits c)} ≤ (a : ℚ) / Fintype.card E ∨ Off X W sample ∨ ¬ X.sys.Items1to4 W) :
    Doomed (ENNReal.ofReal ε) (fun c => ¬ Off X W c) (draw (C × E) fun d => rest X (bits d.1) sample (powers d.2)) := by
  have small : ∀ n : ℕ, n ≤ a + 2 ^ (X.ly.m + 1) + 2 ^ X.ly.sl + 5 → (n : ℚ) / Fintype.card E ≤ ε := fun n hn =>
    le_trans (by gcongr) hε
  have p1 := Nat.zero_le (2 ^ (X.ly.m + 1))
  have p2 := Nat.zero_le (2 ^ X.ly.sl)
  generalize hp : 2 ^ (X.ly.m + 1) = pm at small p1
  have go := rest_doomed X (lay_of_ok hX.ok) hX.three hX.free (small _ (by omega)) W
  have none : chance (∅ : Set (C × E)) ≤ ε := by rw [chance_empty]; simpa using small 0 (Nat.zero_le _)
  rcases h with h | h | h
  · exact doomed_draw_of {d | d.1 ∈ {c | ¬ Off X W (bits c)}} (by rw [chance_fst]; exact h.trans (small a (by omega)))
      fun d hd => go _ _ _ (.inl (not_not.1 hd))
  · exact doomed_draw_of ∅ none fun d _ => go _ _ _ (.inr (.inl h))
  by_cases h12 : X.sys.Items12 W
  swap
  · refine doomed_draw_of {d | d.1 ∈ (∅ : Set C) ∨ d.2 ∈ {t | X.sys.rowTotal W (powers t) (powers t X.ly.m) = 0}}
      ((chance_fst_or_snd_le ∅ (fun _ => _) (x := 0) (by rw [chance_empty]) (by positivity) fun _ _ =>
        chance_powers (aff_rowTotal X.sys W) (exists_rowTotal_ne' X.sys hX.ok h12)).trans
        (by rw [zero_add]; exact small _ (by show 2 ^ (X.ly.m + 1) ≤ _; rw [hp]; omega))) fun d hd =>
      go _ _ _ (.inr (.inr (.inr (.inl fun e => hd (.inr ?_)))))
    have e' : (0 : E) = X.sys.rowTotal W (powers d.2) 0 := e.trans (rowSum_top X.sys W _ _ _)
    simpa only [Set.mem_ofPred_eq, Sys.rowTotal, lam_eq] using e'.symm
  by_cases h3 : ∀ x < 2 ^ X.ly.m, X.sys.MW W 3 x = 0
  swap
  · push Not at h3
    obtain ⟨x, hx, h3⟩ := h3
    refine doomed_draw_of ∅ none fun d _ => go _ _ _ (.inr (.inr (.inr (.inr ⟨x, hx, ?_⟩))))
    rwa [ext_bits X.sys W 3 hx fun b hb => by simp [Sys.mixPt, show b < X.ly.m from hb]]
  · refine doomed_draw_of ∅ none fun d _ => go _ _ _ (.inr (.inr (.inl ?_)))
    by_contra hc
    push Not at hc
    exact h ⟨h12, h3, fun i hi => (stGap_eq_zero X.sys).1 (hc i hi)⟩

theorem doomed_family {ι : Type} (I : Set ι) {L : ℕ} (hI : I.encard ≤ L) {ε : ℚ} (h0 : 0 ≤ ε) {R : ι → S → Prop}
    {p : Prot S} (h : ∀ i ∈ I, Doomed (ENNReal.ofReal ε) (R i) p) (hκ : L * ε ≤ κ) :
    Doomed (ENNReal.ofReal κ) (fun s => ∃ i ∈ I, R i s) p := by
  have hfin : I.Finite := Set.finite_of_encard_le_coe hI
  refine (Doomed.list hfin.toFinset _ R fun z hz => h z (hfin.mem_toFinset.1 hz)).mono ?_
    fun s ⟨i, hi, hr⟩ => ⟨i, hfin.mem_toFinset.2 hi, hr⟩
  rw [hfin.encard_eq_coe_toFinset_card] at hI
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (by exact_mod_cast hκ : (L : ℝ) * ε ≤ κ))
  gcongr
  exact_mod_cast hI

theorem bind_always {T : Type} {I R : S → Prop} {R' : T → Prop} {q : S → Prot T} {κ : ENNReal}
    (hq : ∀ s, I s → ¬ R s → Doomed κ R' (q s)) : ∀ {p : Prot S}, Always I p → Doomed κ R p → Doomed κ R' (p.bind q)
  | .done none, _, _ => trivial
  | .done (some s), hI, h => hq s hI h
  | .send _ _, hI, h => fun m => bind_always hq (hI m) (h m)
  | .chal _ _ _, hI, h => doomed_chal_of_bad _ h fun c hc => bind_always hq (hI c) (not_not.mp hc)

variable {X} {cm : ℕ → K} {P : Plan} {cols : ℕ} {f : Tab K}
theorem value_words (hX : Fit X P cols) (a : Tab K) (w : (ℕ → E) → E) :
    X.sys.valueOf (P.words a) w = Open.val (P.c₀.n + P.k₀) w (Open.flat E P.c₀.n P.k₀ a) := by
  rw [Sys.valueOf, show X.sys.ly.mu = P.c₀.n + P.k₀ from hX.size.symm]
  exact sum_congr rfl fun u hu => by simp only [Plan.words, Open.flat, if_pos (mem_range.1 hu)]

/-- A member of the list is zero from the top on, so it breaks one of the five items. -/
theorem broken (hX : Fit X P cols) {a : Tab K} (ha : a ∈ Inner.listAt cm P.group (range cols) f)
    (h : ¬ X.sys.Witness (P.words a)) : ¬ Item5 X.β X.ly (P.words a) ∨ ¬ X.sys.Items1to4 (P.words a) := by
  by_contra hn
  push Not at hn
  refine h ⟨fun y hy => ?_, hn.2, hn.1⟩
  have h1 : cols * 2 ^ P.c₀.n ≤ X.ly.phys y := hX.top.1.le.trans (top_le_phys hX.fits.2.2.2.1 hX.top.2.1 hy)
  show P.words a (X.ly.phys y) = 0
  unfold Plan.words
  split_ifs
  · exact ha.1 _ _ (.inl fun hc => absurd ((Nat.le_div_iff_mul_le (by positivity)).2 h1) (not_le.2 (mem_range.1 hc)))
  · rfl

/-- From the draw of the switch's coins to the end, for the whole list. -/
theorem closing (hcm : Cantor cm) (hX : Fit X P cols) (hP : P.Ok (Fintype.card E) κ) {A₀ : Ask P.c₀} {A₁ : Ask P.c₁}
    (h₀ : A₀.Misses) (h₁ : A₁.Misses) {C : Type} [Fintype C] [Nonempty C] (bits : C → Linear E) (sample : Linear E)
    (hb : ∀ c, AffOn (Set.Iio X.ly.mu) (bits c).2) (hs : AffOn (Set.Iio X.ly.mu) sample.2) {n : ℕ}
    (hκ : P.c₀.L * (((n + 2 ^ (X.ly.m + 1) + 2 ^ X.ly.sl + 5 : ℕ) : ℚ) / Fintype.card E) ≤ κ)
    (h : ∀ a ∈ Inner.listAt cm P.group (range cols) f, chance {c | ¬ Off X (P.words a) (bits c)} ≤ (n : ℚ) / Fintype.card E ∨
      Off X (P.words a) sample ∨ ¬ X.sys.Items1to4 (P.words a)) :
    Doomed (ENNReal.ofReal κ) (fun _ => True) (draw (C × E) fun d => (rest X (bits d.1) sample (powers d.2)).bind
      (opening cm P A₀ A₁ (wordE E (range cols) f))) := by
  refine bind_always (p := draw (C × E) fun d => rest X (bits d.1) sample (powers d.2)) (fun c hc hn => ?_)
    (fun d => rest_aff X (lay_of_ok hX.ok) hX.three (hb _) hs _)
    (doomed_family _ (listAt_encard hcm P.group 0 P.c₀.mp hP.1 (range cols) f) (by positivity)
      (fun a ha => switched X hX _ bits sample le_rfl (h a ha)) hκ)
  refine opening_doomed hcm hP h₀ h₁ _ (hX.size ▸ hc) fun T hT e => ?_
  obtain ⟨a, ha, rfl⟩ := inL_group hcm P.group 0 P.c₀.mp hP.1 (range_subset_range.2 hX.top.2.2) f T hT
  exact hn ⟨a, ha, not_not.2 ((value_words hX a _).trans e)⟩

theorem middle_doomed (hcm : Cantor cm) (hX : Fit X P cols) (hP : P.Ok (Fintype.card E) κ) (c0 : P.c₀.Ok) (c1 : P.c₁.Ok)
    (h1 : P.c₀.L * (((2 ^ (9 + X.ly.fv) + 8 : ℕ) : ℚ) / Fintype.card E) ≤ κ)
    (h2 : P.c₀.L * (((2 ^ 32 + 2 ^ 31 + 2 ^ (X.ly.m + 1) + 2 ^ X.ly.sl + 5 : ℕ) : ℚ) / Fintype.card E) ≤ κ)
    (h : ∀ a ∈ Inner.listAt cm P.group (range cols) f, ¬ X.sys.Witness (P.words a)) :
    Doomed (ENNReal.ofReal κ) (fun _ => True) (middle cm X P cols f) := by
  refine Doomed.bind (fun o ho => closing hcm hX hP (families_misses c0) (families_misses c1)
    (fun ch => (ringClaim X.β ch o.2, ringWeight X.ly.mu ch o.1)) (0, 0)
    (fun _ => aff_ringWeight _ _ _) (AffOn.const _ (0 : E)) h2 fun a ha => ?_)
    (doomed_family _ (listAt_encard hcm P.group 0 P.c₀.mp hP.1 (range cols) f) (by positivity)
      (R := fun a (o : (ℕ → E) × (Fin 64 → E)) => Slices X.β X.ly.mu (P.words a) o.1 o.2 ∧ X.sys.Items1to4 (P.words a)) (fun a ha => ?_) h1)
  · by_cases hs : Slices X.β X.ly.mu (P.words a) o.1 o.2
    · exact .inr (.inr fun h4 => ho ⟨a, ha, hs, h4⟩)
    · exact .inl (ring_off X hs)
  · rcases broken hX ha (h a ha) with h5 | h4
    · exact (bare_doomed X.β hX.fits le_rfl h5).mono le_rfl fun _ h => h.1
    · exact (doomed_of_false _ _).mono le_rfl fun _ h => h4 h.2

theorem high_doomed [Fintype F] (hcm : Cantor cm) (hX : Fit X P cols) (hP : P.Ok (Fintype.card E) κ)
    (h0 : P.c₀.L * (P.c₀.L * (((2 ^ X.ly.mu : ℕ) : ℚ) / Fintype.card E)) ≤ κ) (h1 : Iop.pass (powG 1) / Fintype.card F ≤ κ)
    (h2 : P.c₀.L * (((8 + 2 ^ (X.ly.m + 1) + 2 ^ X.ly.sl + 5 : ℕ) : ℚ) / Fintype.card E) ≤ κ)
    (h : ∀ a ∈ Inner.listAt cm P.group (range cols) f, ¬ X.sys.Witness (P.words a)) :
    Doomed (ENNReal.ofReal κ) (fun _ => True) (high cm X P cols f ζ) := by
  let at' (z : E) (a : Tab K) := X.sys.valueOf (P.words a) (eqPt X.ly.mu (powers z))
  let T (a : Tab K) (u : ℕ) := algebraMap K E (P.words a u)
  refine doomed_draw_of _ ((chance_pairs _ (listAt_encard hcm P.group 0 P.c₀.mp hP.1 (range cols) f)
    (fun a b => {z | P.words a ≠ P.words b ∧ at' z a + at' z b = 0}) (by positivity) fun a _ b _ => ?_).trans h0)
    fun z hz v => ?_
  · by_cases e : P.words a = P.words b
    · exact le_trans (chance_mono (B := ∅) fun z h => h.1 e) (by rw [chance_empty]; positivity)
    · obtain ⟨u, hu⟩ := Function.ne_iff.1 e
      have hu' : u < 2 ^ X.ly.mu := by
        by_contra hn
        rw [← hX.size] at hn
        exact hu (by simp only [Plan.words, if_neg hn])
      have := ext_gap (T := T a) (T' := T b) hu' fun e => hu ((algebraMap K E).injective e)
      exact le_trans (chance_mono fun z h => h.2) (chance_powers this.1 this.2)
  refine Doomed.bind (R := fun o => ∃ a ∈ Inner.listAt cm P.group (range cols) f, at' z a = v ∧
      Slices X.β X.ly.mu (P.words a) o.1 o.2 ∧ X.sys.Items1to4 (P.words a))
    (fun o ho => closing hcm hX hP (uniform_misses _) (uniform_misses _) _ _
      (fun _ => aff_limbs X ζ _ _ _) (AffOn.eqPt_right _ _) h2 fun a ha => ?_) ?_
  · by_cases hs : Slices X.β X.ly.mu (P.words a) o.1 o.2
    · exact .inr (or_iff_not_imp_left.2 fun hv h4 => ho ⟨a, ha, not_not.1 hv, hs, h4⟩)
    · exact .inl (limbs_off X ζ hs)
  by_cases hex : ∃ a ∈ Inner.listAt cm P.group (range cols) f, at' z a = v ∧ X.sys.Items1to4 (P.words a)
  · obtain ⟨a, ha, hv, h4⟩ := hex
    refine (layers_sound K F X.β X.ly κ _ hX.fits h1 ((broken hX ha (h a ha)).resolve_right (not_not.2 h4))).mono
      le_rfl fun o ⟨b, hb, hv', hs, _⟩ => ?_
    by_cases e : P.words a = P.words b
    · exact e ▸ hs
    · exact absurd ⟨a, ha, b, hb, e, by rw [hv, hv', CharTwo.add_self_eq_zero]⟩ hz
  · exact (doomed_of_false _ _).mono le_rfl fun _ ⟨a, ha, hv, _, h4⟩ => hex ⟨a, ha, hv, h4⟩

/-! ## The pinned systems -/

instance (c : Open.Code) : Decidable c.Ok := by unfold Open.Code.Ok; infer_instance
instance (P : Plan) (Q : ℕ) (κ : ℚ) : Decidable (P.Ok Q κ) := by unfold Plan.Ok; infer_instance

/-- The tests on a layout. -/
def Pinned.Laid (y : Pinned) : Prop :=
  (y.ly.mu ≤ y.MU ∧ y.ly.m ≤ y.M ∧ y.ly.sl ≤ y.ly.mu ∧ 2 ^ y.ly.sl ≤ y.ly.top ∧ y.ly.lu + 6 ≤ y.ly.mu ∧
    y.ly.top % 2 ^ y.ly.sl = 0 ∧ powG (y.ly.m + 7) ≤ 56 ∧ 3 ≤ y.ly.sl) ∧
  (4 ≤ y.ly.lu ∧ 1 ≤ y.ly.nb + y.ly.na ∧ y.ly.mu ≤ 29 ∧ y.ly.lu + 6 ≤ y.ly.mu ∧ y.ly.nn ≤ y.ly.nb ∧
    y.ly.nb + y.ly.na ≤ 2 ^ (y.ly.mu - 6 - y.ly.lu)) ∧ y.plan.c₀.n + y.plan.k₀ = y.ly.mu ∧
  y.cols * 2 ^ y.plan.c₀.n = y.ly.top ∧ y.ly.cut % (64 * 2 ^ y.ly.lu) = 0 ∧ y.cols ≤ 2 ^ y.plan.k₀
instance (y : Pinned) : Decidable y.Laid := by unfold Pinned.Laid; infer_instance

theorem fit {y : Pinned} (h : y.Laid) {ty Ms stmt} (h1 : ty < 2 ^ y.lty) (h2 : stmt.length ≤ 2 ^ y.ly.sl) :
    Fit (y.system ty Ms stmt) y.plan y.cols := by
  obtain ⟨⟨a, b, c, d, e, g, i, j⟩, k, l, m, n, o⟩ := h
  exact ⟨⟨fun _ h _ => h, a, b, c, d, e, Nat.dvd_of_mod_eq_zero g, h2, h1, Nat.zero_le _, i⟩, j,
    Chi.root_powers mod4 mod4_monic mod4_natDegree, k, l, m, Nat.dvd_of_mod_eq_zero n, o⟩

/-- The lines of a middle system, and of a system near category 3. -/
def MiddleOk (κ : ℚ) (y : Pinned) : Prop := y.Laid ∧ y.plan.Ok (2 ^ 256) κ ∧ y.plan.c₀.Ok ∧ y.plan.c₁.Ok ∧
  y.plan.c₀.L * (((2 ^ (9 + y.ly.fv) + 8 : ℕ) : ℚ) / (2 ^ 256 : ℕ)) ≤ κ ∧
  y.plan.c₀.L * (((2 ^ 32 + 2 ^ 31 + 2 ^ (y.ly.m + 1) + 2 ^ y.ly.sl + 5 : ℕ) : ℚ) / (2 ^ 256 : ℕ)) ≤ κ
@[inherit_doc MiddleOk]
def HighOk (κ : ℚ) (y : Pinned) : Prop := y.Laid ∧ y.plan.Ok (2 ^ 256) κ ∧
  y.plan.c₀.L * (y.plan.c₀.L * (((2 ^ y.ly.mu : ℕ) : ℚ) / (2 ^ 256 : ℕ))) ≤ κ ∧ Iop.pass (powG 1) / (2 ^ 192 : ℕ) ≤ κ ∧
  y.plan.c₀.L * (((8 + 2 ^ (y.ly.m + 1) + 2 ^ y.ly.sl + 5 : ℕ) : ℚ) / (2 ^ 256 : ℕ)) ≤ κ
instance (κ y) : Decidable (MiddleOk κ y) := by unfold MiddleOk; infer_instance
instance (κ y) : Decidable (HighOk κ y) := by unfold HighOk; infer_instance

theorem middles_ok : ∀ y ∈ middles, MiddleOk (1 / 2 ^ 218) y := by decide +kernel
theorem highs_ok : ∀ y ∈ highs, HighOk (1 / 2 ^ 206) y := by decide +kernel

theorem Proof.middleRounds : MiddleRounds := fun y hy ty Ms stmt f ⟨h1, h2, h⟩ => by
  obtain ⟨a, b, c, d, e, g⟩ := middles_ok y hy
  rw [← Top.card_E4] at b e g
  exact middle_doomed cantor_ok (fit a h1 h2) b c d e g h

theorem Proof.highRounds : HighRounds := fun F _ _ _ ζ y hy ty Ms stmt f ⟨h1, h2, h⟩ => by
  obtain ⟨a, b, c, d, e⟩ := highs_ok y hy
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap Fields.K F).injective 2
  have hF : Fintype.card F = 2 ^ 192 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ζ.equivFun.toEquiv, Nat.card_fun, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Module.finrank_eq_card_basis Fields.β]
    simp
  rw [← Top.card_E4] at b c e
  rw [← hF] at d
  exact high_doomed ζ cantor_ok (fit a h1 h2) b c d e h

/-- Controls: one query less at either level misses the target, at these list parameters. -/
theorem query_needed : (∀ y ∈ middles, ¬ { y.plan with c₀.queries := y.plan.c₀.queries - 1 }.Ok (2 ^ 256) (1 / 2 ^ 218) ∧
      ¬ { y.plan with c₁.queries := y.plan.c₁.queries - 1 }.Ok (2 ^ 256) (1 / 2 ^ 218)) ∧
    ∀ y ∈ highs, ¬ { y.plan with c₀.queries := y.plan.c₀.queries - 1 }.Ok (2 ^ 256) (1 / 2 ^ 206) ∧
      ¬ { y.plan with c₁.queries := y.plan.c₁.queries - 1 }.Ok (2 ^ 256) (1 / 2 ^ 206) := by decide +kernel

end Aggregate.More
