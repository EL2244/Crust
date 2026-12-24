import Nunatak.Band.Proof.Fourier
/-! # The bound by squares, with weights on types

For one value of z and one pattern, the Cauchy–Schwarz inequality and Parseval's identity bound the class's share by the
root of its squared moduli times its count. The centre is at most uniform on the class, so each value of the centre holds at
most a share q^-1536 of the points of z. The Cauchy–Schwarz inequality over patterns, with the weights of the types, and
then over the values of z, gives the bound. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Common Common.Regularity Common.Regularity.Chars
open scoped BigOperators ComplexConjugate

/-- The sum over all frequencies of the characters at a vector is `q^1536` at zero and zero elsewhere. -/
theorem sum_char (d : Vec 6 Fq) :
    ∑ f : Vec 6 Fq, (ZMod.stdAddChar (∑ k, f k * d k) : ℂ) = if d = 0 then (q : ℂ) ^ 1536 else 0 := by
  have h := Gyre.Band.Core.orth (ZMod.isPrimitive_stdAddChar q) d
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    div_eq_iff (pow_ne_zero _ (by norm_num [q]))] at h
  simp only [mul_comm (d _)] at h
  rw [h]
  split_ifs <;> ring

/-- Parseval's identity for a sum of characters at points. -/
theorem parseval_points {Ω : Type} (S : Finset Ω) (b : Ω → Vec 6 Fq) (D : Ω → ℝ) :
    ∑ f : Vec 6 Fq, ‖∑ ω ∈ S, (ZMod.stdAddChar (∑ k, f k * b ω k) : ℂ) * D ω‖ ^ 2 =
      (q : ℝ) ^ 1536 * ∑ ω ∈ S, ∑ ω' ∈ S, if b ω = b ω' then D ω * D ω' else 0 := by
  have sq (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e (f : Vec 6 Fq) (ω ω' : Ω) : (ZMod.stdAddChar (∑ k, f k * b ω k) : ℂ) * D ω *
      (conj (ZMod.stdAddChar (∑ k, f k * b ω' k) : ℂ) * D ω') =
      D ω * D ω' * ZMod.stdAddChar (∑ k, f k * (b ω - b ω') k) := by
    rw [← AddChar.map_neg_eq_conj]
    have h : (ZMod.stdAddChar (∑ k, f k * b ω k) : ℂ) * ZMod.stdAddChar (-∑ k, f k * b ω' k) =
        ZMod.stdAddChar (∑ k, f k * (b ω - b ω') k) := by
      rw [← AddChar.map_add_eq_mul, ← sum_neg_distrib, ← sum_add_distrib]
      exact congrArg _ (sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring)
    rw [← h]
    ring
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum]
  simp only [sq, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum, e]
  rw [sum_comm]
  have inner (ω ω' : Ω) : ∑ f : Vec 6 Fq, (D ω : ℂ) * D ω' * ZMod.stdAddChar (∑ k, f k * (b ω - b ω') k) =
      ((q : ℝ) ^ 1536 * if b ω = b ω' then D ω * D ω' else 0 : ℝ) := by
    rw [← mul_sum, sum_char]
    simp only [sub_eq_zero]
    split_ifs <;> push_cast <;> ring
  calc ∑ ω ∈ S, ∑ f : Vec 6 Fq, ∑ ω' ∈ S, (D ω : ℂ) * D ω' * ZMod.stdAddChar (∑ k, f k * (b ω - b ω') k)
      = ∑ ω ∈ S, ∑ ω' ∈ S, ∑ f : Vec 6 Fq, (D ω : ℂ) * D ω' * ZMod.stdAddChar (∑ k, f k * (b ω - b ω') k) :=
        sum_congr rfl fun ω _ => sum_comm
    _ = _ := by
        simp only [inner]
        push_cast
        rw [mul_sum]
        exact sum_congr rfl fun ω _ => by rw [mul_sum]

/-- The points that share a centre. -/
theorem pairs_le {Ω : Type} (S : Finset Ω) (b : Ω → Vec 6 Fq) (D : Ω → ℝ) (K : ℝ)
    (hK : ∀ b0, (#{ω ∈ S | b ω = b0} : ℝ) ≤ K) (hD : ∀ ω, |D ω| ≤ 1) :
    ∑ ω ∈ S, ∑ ω' ∈ S, (if b ω = b ω' then D ω * D ω' else 0) ≤ K * #{ω ∈ S | D ω ≠ 0} := by
  have half (ω ω' : Ω) : (if b ω = b ω' then D ω * D ω' else 0) ≤
      ((if b ω' = b ω then D ω ^ 2 else 0) + if b ω = b ω' then D ω' ^ 2 else 0) / 2 := by
    split_ifs with h1 h2 <;> first | nlinarith [sq_nonneg (D ω - D ω')] | exact absurd h1.symm ‹_›
  refine (sum_le_sum fun ω _ => sum_le_sum fun ω' _ => half ω ω').trans ?_
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun ω ω' => if b ω = b ω' then D ω' ^ 2 else 0)]
  have each (ω : Ω) : ∑ ω' ∈ S, (if b ω' = b ω then D ω ^ 2 else 0) ≤ K * if D ω = 0 then 0 else 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    split_ifs with h
    · rw [h]; simp
    · have d2 : D ω ^ 2 ≤ 1 := by
        have := hD ω
        nlinarith [abs_nonneg (D ω), sq_abs (D ω)]
      have k0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK 0)
      calc (#{ω' ∈ S | b ω' = b ω} : ℝ) * D ω ^ 2 ≤ K * 1 :=
            mul_le_mul (hK (b ω)) d2 (sq_nonneg _) k0
        _ = _ := rfl
  have tot : ∑ ω ∈ S, ∑ ω' ∈ S, (if b ω' = b ω then D ω ^ 2 else 0) ≤ K * #{ω ∈ S | D ω ≠ 0} := by
    refine (sum_le_sum fun ω _ => each ω).trans_eq ?_
    rw [← mul_sum, card_filter]
    push_cast
    simp only [ite_not]
  linarith

/-- The share of one class of points. -/
theorem class_le {Ω : Type} (S : Finset Ω) (b : Ω → Vec 6 Fq) (D : Ω → ℝ) (hD : ∀ ω, |D ω| ≤ 1)
    (F : Finset (Vec 6 Fq)) (M : Vec 6 Fq → ℂ) (K : ℝ) (hK : ∀ b0, (#{ω ∈ S | b ω = b0} : ℝ) ≤ K) :
    ‖∑ ω ∈ S, (∑ f ∈ F, (ZMod.stdAddChar (∑ k, f k * b ω k) : ℂ) * M f) * D ω‖ ≤
      √(∑ f ∈ F, ‖M f‖ ^ 2) * √((q : ℝ) ^ 1536 * (K * #{ω ∈ S | D ω ≠ 0})) := by
  let g (f : Vec 6 Fq) : ℂ := ∑ ω ∈ S, (ZMod.stdAddChar (∑ k, f k * b ω k) : ℂ) * D ω
  have e : ∑ ω ∈ S, (∑ f ∈ F, (ZMod.stdAddChar (∑ k, f k * b ω k) : ℂ) * M f) * D ω = ∑ f ∈ F, M f * g f := by
    simp only [g, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun f _ => sum_congr rfl fun ω _ => by ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt F (fun f => ‖M f‖) fun f => ‖g f‖).trans ?_
  gcongr
  calc ∑ f ∈ F, ‖g f‖ ^ 2 ≤ ∑ f : Vec 6 Fq, ‖g f‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => sq_nonneg _
    _ = (q : ℝ) ^ 1536 * ∑ ω ∈ S, ∑ ω' ∈ S, (if b ω = b ω' then D ω * D ω' else 0) := parseval_points S b D
    _ ≤ _ := mul_le_mul_of_nonneg_left (pairs_le S b D K hK hD) (by positivity)

/-- The sum over patterns of the weighted squared moduli is the product of the sums over types. -/
theorem sum_patterns {T : Type} [Fintype T] (a a' : T → ℝ) (u : Fin (5 * 256) → T → ℝ) (v : Fin (6 * 256) → T → ℝ) :
    ∑ π : Vec 5 T × Vec 6 T, ((∏ i, a (π.1 i)) * ∏ k, a' (π.2 k)) * ((∏ k, v k (π.2 k)) * ∏ i, u i (π.1 i)) =
      (∏ k, ∑ τ, a' τ * v k τ) * ∏ i, ∑ τ, a τ * u i τ := by
  rw [Fintype.sum_prod_type, Fintype.prod_sum (fun k τ => a' τ * v k τ), Fintype.prod_sum (fun i τ => a τ * u i τ),
    sum_mul_sum, sum_comm]
  refine sum_congr rfl fun π2 _ => sum_congr rfl fun π1 _ => ?_
  simp only [prod_mul_distrib]
  ring

/-- The Cauchy–Schwarz inequality for sums of roots. -/
theorem sum_sqrt_le {ι : Type} (s : Finset ι) (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∑ i ∈ s, √(u i * v i) ≤ √(∑ i ∈ s, u i) * √(∑ i ∈ s, v i) := by
  simp only [Real.sqrt_mul (hu _)]
  exact Real.sum_sqrt_mul_sqrt_le s hu hv

/-- A value of the centre holds at most a share `q^-1536` of the points of z, within one pattern. -/
theorem count_le_of_flat {Ω Z T : Type} [Fintype Ω] (r : Run Ω Z T) (hflat : r.Flat) (z : Z)
    (π : Vec 5 T × Vec 6 T) (b0 : Vec 6 Fq) :
    (#{ω ∈ (univ.filter (r.z · = z)).filter (r.pattern · = π) | r.centre ω = b0} : ℝ) ≤
      #(univ.filter (r.z · = z)) / (q : ℝ) ^ 1536 := by
  have hf := hflat z π (fun b => if b = b0 then 1 else 0) fun b => by split_ifs <;> norm_num
  simp only [expect_eq_sum_div_card, sum_ite_eq', mem_univ, if_true, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at hf
  have l1 : ∑ ω ∈ univ.filter (r.z · = z), (if r.pattern ω = π then (if r.centre ω = b0 then (1 : ℝ) else 0) else 0) =
      #{ω ∈ (univ.filter (r.z · = z)).filter (r.pattern · = π) | r.centre ω = b0} := by
    rw [← sum_filter, sum_boole]
  rw [l1] at hf
  rcases Nat.eq_zero_or_pos #(univ.filter (r.z · = z)) with h | h
  · have : #{ω ∈ (univ.filter (r.z · = z)).filter (r.pattern · = π) | r.centre ω = b0} = 0 := by
      refine Nat.eq_zero_of_le_zero (le_trans (card_le_card ?_) h.le)
      exact (filter_subset _ _).trans (filter_subset _ _)
    rw [this, h]
    simp
  · have hpos : (0 : ℝ) < #(univ.filter (r.z · = z)) := by exact_mod_cast h
    rw [div_le_iff₀ hpos] at hf
    have eq : ((q : ℕ) : ℝ) = 8380417 := by norm_num [q]
    rw [eq]
    push_cast at hf
    exact hf.trans_eq (by ring)

theorem squares : Squares := by
  intro Ω Z T _ _ r A F D a a' C hflat hD ha hC
  let M (z : Z) (π : Vec 5 T × Vec 6 T) (f : Vec 6 Fq) : ℂ :=
    (∏ k, meanChar (r.shapeW z k (π.2 k)) (-f k)) * ∏ i, meanChar (r.shapeY z i (π.1 i)) (adj A f i)
  let wt (π : Vec 5 T × Vec 6 T) : ℝ := (∏ i, a (π.1 i)) * ∏ k, a' (π.2 k)
  let X (z : Z) : ℝ := ∑ f ∈ F, (∏ k, ∑ τ, a' τ * ‖meanChar (r.shapeW z k τ) (-f k)‖ ^ 2) *
    ∏ i, ∑ τ, a τ * ‖meanChar (r.shapeY z i τ) (adj A f i)‖ ^ 2
  let fib (z : Z) : Finset Ω := univ.filter (r.z · = z)
  let H (ω : Ω) : ℂ := waveOn A F (r.Y ω) (r.W ω) (r.centre ω) * D ω
  have hH (z : Z) (π : Vec 5 T × Vec 6 T) (ω : Ω) (hω : ω ∈ (fib z).filter (r.pattern · = π)) :
      H ω = (∑ f ∈ F, (ZMod.stdAddChar (∑ k, f k * r.centre ω k) : ℂ) * M z π f) * D ω := by
    have h := mem_filter.1 hω
    have h1 : r.z ω = z := (mem_filter.1 h.1).2
    simp only [H, waveOn, M, Run.Y, Run.W, h1, h.2, mul_assoc]
  have wt0 (π : Vec 5 T × Vec 6 T) : 0 < wt π :=
    mul_pos (prod_pos fun i _ => (ha _).1) (prod_pos fun k _ => (ha _).2)
  have X0 (z : Z) : 0 ≤ X z :=
    sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun k _ => sum_nonneg fun τ _ => mul_nonneg (ha τ).2.le (sq_nonneg _))
      (prod_nonneg fun i _ => sum_nonneg fun τ _ => mul_nonneg (ha τ).1.le (sq_nonneg _))
  have cls (z : Z) (π : Vec 5 T × Vec 6 T) :
      ‖∑ ω ∈ (fib z).filter (r.pattern · = π), H ω‖ ≤
        √(∑ f ∈ F, ‖M z π f‖ ^ 2) * √(#(fib z) * #{ω ∈ (fib z).filter (r.pattern · = π) | D ω ≠ 0}) := by
    rw [sum_congr rfl (hH z π)]
    refine (class_le _ r.centre D hD F (M z π) (#(fib z) / (q : ℝ) ^ 1536)
      (count_le_of_flat r hflat z π)).trans_eq ?_
    congr 2
    field_simp
    rfl
  have sumW (z : Z) : ∑ π, wt π * ∑ f ∈ F, ‖M z π f‖ ^ 2 = X z := by
    simp only [M, norm_mul, norm_prod, mul_pow, ← prod_pow, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun f _ => sum_patterns a a' (fun i τ => ‖meanChar (r.shapeY z i τ) (adj A f i)‖ ^ 2)
      (fun k τ => ‖meanChar (r.shapeW z k τ) (-f k)‖ ^ 2)
  have sumP (z : Z) :
      ∑ π, (#{ω ∈ (fib z).filter (r.pattern · = π) | D ω ≠ 0} : ℝ) / wt π ≤ #(fib z) * C := by
    have e : ∑ π, (#{ω ∈ (fib z).filter (r.pattern · = π) | D ω ≠ 0} : ℝ) / wt π =
        ∑ ω ∈ fib z, (if D ω = 0 then 0 else 1 / wt (r.pattern ω)) := by
      rw [← sum_fiberwise (fib z) r.pattern]
      refine sum_congr rfl fun π _ => ?_
      rw [card_filter, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun ω hω => ?_
      rw [(mem_filter.1 hω).2]
      split_ifs <;> simp_all
    rw [e]
    have hc := hC z
    rw [expect_eq_sum_div_card] at hc
    rcases Nat.eq_zero_or_pos #(fib z) with h | h
    · rw [card_eq_zero.1 h, sum_empty]; simp
    · have hpos : (0 : ℝ) < #(fib z) := by exact_mod_cast h
      rw [div_le_iff₀ hpos] at hc
      linarith
  have fibre (z : Z) : ‖∑ ω ∈ fib z, H ω‖ ≤ #(fib z) * √(C * X z) := by
    rw [← sum_fiberwise (fib z) r.pattern]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun π _ => cls z π).trans ?_)
    have e (π : Vec 5 T × Vec 6 T) : √(∑ f ∈ F, ‖M z π f‖ ^ 2) *
        √(#(fib z) * #{ω ∈ (fib z).filter (r.pattern · = π) | D ω ≠ 0}) =
        √((#(fib z) * #{ω ∈ (fib z).filter (r.pattern · = π) | D ω ≠ 0} / wt π) *
          (wt π * ∑ f ∈ F, ‖M z π f‖ ^ 2)) := by
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
      congr 1
      field_simp [(wt0 π).ne']
    simp only [e]
    refine (sum_sqrt_le _ _ _ (fun π => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (wt0 π).le)
      (fun π => mul_nonneg (wt0 π).le (sum_nonneg fun _ _ => sq_nonneg _))).trans ?_
    rw [sumW]
    have s1 : ∑ π, (#(fib z) * #{ω ∈ (fib z).filter (r.pattern · = π) | D ω ≠ 0} / wt π : ℝ) ≤
        #(fib z) * (#(fib z) * C) := by
      simp only [mul_div_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sumP z) (Nat.cast_nonneg _)
    calc √(∑ π, (#(fib z) * #{ω ∈ (fib z).filter (r.pattern · = π) | D ω ≠ 0} / wt π : ℝ)) * √(X z)
        ≤ √(#(fib z) * (#(fib z) * C)) * √(X z) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt s1) (Real.sqrt_nonneg _)
      _ = √(#(fib z) * (#(fib z) * C) * X z) := (Real.sqrt_mul' _ (X0 z)).symm
      _ = √((#(fib z) * #(fib z)) * (C * X z)) := by ring_nf
      _ = #(fib z) * √(C * X z) := by
        rw [Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)]
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Run.gap]
  obtain ⟨ω0⟩ := hΩ
  have C0 : 0 ≤ C := by
    have hc := hC (r.z ω0)
    refine le_trans (expect_nonneg fun ω _ => ?_) hc
    split_ifs
    · exact le_rfl
    · exact (one_div_pos.2 (wt0 (r.pattern ω))).le
  have total : ‖∑ ω, H ω‖ ≤ √(Fintype.card Ω) * √(C * ∑ ω, X (r.z ω)) := by
    rw [← sum_fiberwise_of_maps_to (g := r.z) (t := univ.image r.z) fun ω _ => mem_image_of_mem r.z (mem_univ ω)]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ => fibre z).trans ?_)
    have e (z : Z) : (#(fib z) : ℝ) * √(C * X z) = √(#(fib z) * (#(fib z) * (C * X z))) := by
      rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)]
    simp only [e]
    refine (sum_sqrt_le _ _ _ (fun z => Nat.cast_nonneg _)
      (fun z => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg C0 (X0 z)))).trans ?_
    have n1 : ∑ z ∈ univ.image r.z, (#(fib z) : ℝ) = Fintype.card Ω := by
      rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun ω _ => mem_image_of_mem r.z (mem_univ ω), card_univ]
    have n2 : ∑ z ∈ univ.image r.z, (#(fib z) : ℝ) * (C * X z) = C * ∑ ω, X (r.z ω) := by
      rw [mul_sum, ← sum_fiberwise_of_maps_to (g := r.z) (t := univ.image r.z)
        fun ω _ => mem_image_of_mem r.z (mem_univ ω)]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2], sum_const, nsmul_eq_mul]
    rw [n1, n2]
  have N0 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos_iff.2 ⟨ω0⟩
  show ‖𝔼 ω, H ω‖ ≤ √(C * 𝔼 ω, X (r.z ω))
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast, mul_div_assoc',
    Real.sqrt_div' _ N0.le, div_le_div_iff₀ N0 (Real.sqrt_pos.2 N0)]
  calc ‖∑ ω, H ω‖ * √(Fintype.card Ω : ℝ) ≤ √(Fintype.card Ω : ℝ) * √(C * ∑ ω, X (r.z ω)) * √(Fintype.card Ω : ℝ) :=
        mul_le_mul_of_nonneg_right total (Real.sqrt_nonneg _)
    _ = √(C * ∑ ω, X (r.z ω)) * Fintype.card Ω := by
        rw [mul_comm (√(Fintype.card Ω : ℝ)), mul_assoc, Real.mul_self_sqrt N0.le]

end Nunatak.Band
