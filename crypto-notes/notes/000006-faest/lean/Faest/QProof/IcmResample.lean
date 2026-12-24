import Faest.QProof.IcmResampleA
/-! The resampling lemma. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal
variable {κ n m d : Nat} {α Ω : Type}

def lin (s t : Rat) (ψ χ : QState d) : QState d := fun w => s * ψ w + t * χ w

/-- The value of a program is a quadratic form. -/
theorem run_lin (H : Fn m) (p : QProg (RO m) m d α) (f) (s t : Rat) (ψ χ) :
    p.run H (lin s t ψ χ) f + (s * s - t * t) * p.run H χ f =
      p.run H (lin t s ψ χ) f + (s * s - t * t) * p.run H ψ f := by
  unfold QProg.run
  induction p generalizing ψ χ with
  | pure a =>
    have : qnorm (lin s t ψ χ) + t * t * qnorm ψ + s * s * qnorm χ =
        qnorm (lin t s ψ χ) + s * s * qnorm ψ + t * t * qnorm χ := by
      simp only [qnorm_eq, ← lsum_mul_left, ← lsum_add, lin]; exact lsum_congr fun w _ => by grind
    simp only [QProg.runK_pure]; grind
  | unif j k ih =>
    have := avg_congr fun i => ih i ψ χ
    simpa only [avg_add, avg_mul_left, QProg.runK_unif] using this
  | query q k ih => exact ih _ _ _
  | gate U _ k ih =>
    have : ∀ s t, applyGate U (lin s t ψ χ) = lin s t (applyGate U ψ) (applyGate U χ) := fun s t => by
      funext i; simp only [applyGate_eq, lin, ← lsum_mul_left, ← lsum_add]; exact lsum_congr fun w _ => by grind
    simp only [QProg.runK_gate, this]; exact ih _ _
  | measure b k ih =>
    have : ∀ v s t, cut b v (lin s t ψ χ) = lin s t (cut b v ψ) (cut b v χ) := fun v s t => by
      funext i; simp only [cut, lin]; split <;> grind
    have k1 := ih true (cut b true ψ) (cut b true χ)
    have k0 := ih false (cut b false ψ) (cut b false χ)
    simp only [QProg.runK_measure, this]; grind
  | qquery x put _ k ih => exact ih (fun w => ψ (put (H (x w)) w)) fun w => χ (put (H (x w)) w)

theorem run_close (H : Fn m) (p : QProg (RO m) m d Bool) (t : Rat) (ψ χ) :
    4 * t * p.run H ψ b2r + 2 * t * qnorm χ ≤ 4 * t * p.run H χ b2r + 2 * t * qnorm ψ +
      2 * t * t * (qnorm ψ + qnorm χ) + qnorm (qsub ψ χ) := by
  have h := run_QF H p fun a => b2r_range a
  have h1 := run_lin H p b2r (t + 1) (t - 1) ψ χ
  have h2 := h.le (lin (t + 1) (t - 1) ψ χ)
  have h3 := h.nonneg (lin (t - 1) (t + 1) ψ χ)
  have h4 : qnorm (lin (t + 1) (t - 1) ψ χ) + 2 * t * qnorm χ ≤
      2 * t * qnorm ψ + 2 * t * t * qnorm ψ + 2 * t * t * qnorm χ + qnorm (qsub ψ χ) := by
    simp only [qnorm_eq, ← lsum_mul_left, ← lsum_add, lin, qsub]
    exact lsum_mono fun w _ => by have := sq_pos (t * (ψ w - χ w)); grind
  grind

theorem foldl_undo (l : List (Triple κ n)) (E : Cipher κ n) :
    l.reverse.foldl Cipher.swapIn (l.foldl Cipher.swapIn E) = E := by
  induction l generalizing E with
  | nil => rfl
  | cons T l ih => simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, ih, List.foldl_nil, swapIn_swapIn]

theorem icm_foldl (l : List (Triple κ n)) (f : Cipher κ n → Rat) : icm (fun E => f (l.foldl Cipher.swapIn E)) = icm f := by
  induction l generalizing f with
  | nil => rfl
  | cons T l ih => exact (icm_swapIn T fun E => f (l.foldl Cipher.swapIn E)).trans (ih f)

theorem lsum_index {β : Type} (l : List β) {b} (hl : l.length ≤ b) (f : β → Rat) :
    lsum l f = lsum (List.range b) fun i => l[i]?.elim 0 f := by
  induction l generalizing b with
  | nil => simp [lsum_zero]
  | cons a l ih =>
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by simp at hl; omega⟩
    rw [List.range_succ_eq_map, lsum_cons, lsum_cons, lsum_map, ih (b := b) (by simpa using hl)]; rfl

theorem moved_nonneg' (T : Triple κ n) (Ψ : CState κ n d) : 0 ≤ moved T Ψ := expect_nonneg _ fun _ => qnorm_nonneg _

/-- The draw, for values that differ by a multiple of the distance of the states. -/
theorem draw_le {σ : Type} (D : Prog Sig.empty (List (Triple κ n) × σ)) {b : Nat} {K : Rat} (hb : D.Always (·.1.length ≤ b))
    (hK : ∀ (i : Nat) T, (D.bind fun r => .pure (r.1[i]? == some T)).prob ≤ K / (2 ^ κ * 2 ^ n * 2 ^ n))
    (R : Rec κ n) (Ψ : CState κ n d) {x y : List (Triple κ n) × σ → Rat} {a e : Rat} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hx : ∀ r, x r ≤ nn Ψ) (hy : ∀ r, 0 ≤ y r)
    (hxy : ∀ r, x r ≤ y r + a * dist (fun E => Ψ (r.1.reverse.foldl Cipher.swapIn E)) Ψ + e * nn Ψ) :
    D.expect x ≤ D.expect y + a * b * b * K * pot R Ψ + (e + 2 * b * K / (2 ^ κ * 2 ^ n) * R.length) * nn Ψ := by
  have hb' : All (·.1.length ≤ b) D := by
    clear hK
    induction D with
    | pure r => exact hb
    | unif j k ih => exact fun i => ih i (hb i)
    | query q => exact q.elim
  have hm := fun i : Nat => expect_moved (R := R) (Ψ := Ψ) D (fun r => r.1[i]?) (K := K) fun T => by
    have := hK i T
    simpa only [prob_eq, expect_bind, expect_pure, beq_iff_eq] using this
  have hN := nn_nonneg' Ψ
  have key : D.expect x ≤ D.expect fun r => y r + e * nn Ψ +
      a * b * lsum (List.range b) (fun i => r.1[i]?.elim 0 fun T => ind (Miss R T) * moved T Ψ) +
      nn Ψ * lsum (List.range b) fun i => r.1[i]?.elim 0 fun T => ind (¬Miss R T) := by
    refine expect_mono_on hb' fun r hr => ?_
    rw [← lsum_index _ hr, ← lsum_index _ hr]
    have p1 : 0 ≤ lsum r.1 fun T => ind (Miss R T) * moved T Ψ :=
      lsum_nonneg fun T _ => Rat.mul_nonneg (ind_nonneg _) (moved_nonneg' T Ψ)
    have p2 := Rat.mul_nonneg (Rat.mul_nonneg ha (Rat.natCast_nonneg (a := b))) p1
    by_cases hM : ∀ T ∈ r.1, Miss R T
    · have d1 := dist_foldl (Ψ := Ψ) r.1.reverse
      rw [lsum_perm (List.reverse_perm _), List.length_reverse,
        lsum_congr (g := fun T => ind (Miss R T) * moved T Ψ) fun T hT => by rw [ind_true (hM T hT), Rat.one_mul]] at d1
      have d2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hr) p1
      have d3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans d1 d2) ha
      have d4 := Rat.mul_nonneg hN (lsum_nonneg (l := r.1) fun T _ => ind_nonneg (¬Miss R T))
      have := hxy r
      grind
    · obtain ⟨T, hT⟩ := Classical.not_forall.1 hM
      obtain ⟨hT, hT'⟩ := Classical.not_imp.1 hT
      have d1 := le_lsum_of_mem (f := fun T => ind (¬Miss R T)) (fun T _ => ind_nonneg _) hT
      simp only [ind_true hT'] at d1
      have d2 := Rat.mul_le_mul_of_nonneg_left d1 hN
      have := hx r
      have := hy r
      have := Rat.mul_nonneg he hN
      grind
  simp only [expect_add, expect_mul_left, expect_const, expect_lsum] at key
  have s1 := lsum_le_length_mul (l := List.range b) fun i _ => (hm i).1
  have s2 := lsum_le_length_mul (l := List.range b) fun i _ => (hm i).2
  rw [List.length_range] at s1 s2
  have t1 := Rat.mul_le_mul_of_nonneg_left s1 (Rat.mul_nonneg ha (Rat.natCast_nonneg (a := b)))
  have t2 := Rat.mul_le_mul_of_nonneg_left s2 hN
  simp only [Rat.div_def] at t2 ⊢
  grind

theorem has_leaf {S : Sig} (hS : ∀ q, Nonempty (S.R q)) (A : QProg S m d α) : Nonempty α := by
  induction A with
  | pure a => exact ⟨a⟩
  | unif _ _ ih => exact ih 0
  | query q _ ih => exact (hS q).elim ih
  | gate _ _ _ ih => exact ih
  | measure _ _ ih => exact ih true
  | qquery _ _ _ _ ih => exact ih

theorem ev_noOracle_eq (H : Fn m) (p : Prog Sig.empty α) (f) : (p.noOracle : Prog (RO m) α).ev H f = p.expect f := by
  induction p with
  | pure a => rfl
  | unif j k ih => rw [expect_unif]; exact avg_congr ih
  | query q => exact q.elim

theorem dist_comm (Ψ Φ : CState κ n d) : dist Ψ Φ = dist Φ Ψ := congrArg icm (funext fun _ => qnorm_qsub_comm _ _)

theorem best {x y r rr h : Rat} (hr : 0 ≤ r) (hrr : rr ≤ r * r) (k : ∀ t > 0, x ≤ y + 1 / (4 * t) * rr + t + h) :
    x - y ≤ r + h := by
  by_cases r0 : r = 0
  · refine Rat.not_lt.1 fun hlt => ?_
    obtain ⟨t, e⟩ : ∃ t, 2 * t = x - y - h := ⟨(x - y - h) / 2, by grind⟩
    have := k t (by grind)
    have := Rat.mul_le_mul_of_nonneg_left hrr (Rat.le_of_lt (one_div_pos (t := 4 * t) (by grind)))
    generalize 1 / (4 * t) = v at *
    subst r0; grind
  · obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t := ⟨r / 2, by grind⟩
    have := k t (by grind)
    have := Rat.mul_le_mul_of_nonneg_left hrr (Rat.le_of_lt (one_div_pos (t := 4 * t) (by grind)))
    have e : 1 / (4 * t) * (4 * t) = 1 := Rat.div_mul_cancel (by grind)
    generalize 1 / (4 * t) = v at *
    have : v * (2 * t * (2 * t)) = v * (4 * t) * t := by grind
    rw [e] at this; grind

theorem quarter {v t x y N D : Rat} (hv : 0 < v) (e : v * (4 * t) = 1)
    (k : 4 * t * x + 2 * t * N ≤ 4 * t * y + 2 * t * N + 2 * t * t * (N + N) + D) : x ≤ 1 * y + v * D + t * N := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (show 4 * t * x ≤ 4 * t * (y + t * N) + D by grind) (Rat.le_of_lt hv)
  rw [Rat.mul_add, ← Rat.mul_assoc v (4 * t), ← Rat.mul_assoc v (4 * t), e] at h1
  grind

theorem resample : Resample := by
  intro κ n m d Ω σ A q c b K D F hA hD P P₀ P₁ rr h
  have hN : (0 : Rat) < 2 ^ κ * 2 ^ n := Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))
  have hK : 0 ≤ K := by
    obtain ⟨ω⟩ := has_leaf (fun q => by cases q <;> infer_instance) A
    have h1 := Rat.le_trans (by rw [prob_eq]; exact expect_nonneg _ fun _ => ind_nonneg _) ((hD ω).2 0 (0, 0, 0))
    have h2 : (0 : Rat) < 2 ^ κ * 2 ^ n * 2 ^ n := Rat.mul_pos hN (Rat.pow_pos (by decide))
    have := Rat.mul_nonneg h1 (Rat.le_of_lt h2)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt h2)] at this
  have hb : (0 : Rat) ≤ b := Rat.natCast_nonneg
  let T0 : Cipher κ n → List (Triple κ n) → Cipher κ n := fun E _ => E
  let T1 : Cipher κ n → List (Triple κ n) → Cipher κ n := fun E l => l.foldl Cipher.swapIn E
  -- the common part: a comparison for each draw gives one for the games
  have main : ∀ (T T' : Cipher κ n → List (Triple κ n) → Cipher κ n) (u a e : Rat), 0 ≤ u → 0 ≤ a → 0 ≤ e →
      (∀ H ω r (Ψ : CState κ n d), icm (fun E => (F ω r (T E r.1)).run H (Ψ E) b2r) ≤
        u * icm (fun E => (F ω r (T' E r.1)).run H (Ψ E) b2r) +
          a * dist (fun E => Ψ (r.1.reverse.foldl Cipher.swapIn E)) Ψ + e * nn Ψ) →
      P T ≤ u * P T' + a * rr + e + h := by
    intro T T' u a e hu ha he hc
    let G (T : Cipher κ n → List (Triple κ n) → Cipher κ n) (E : Cipher κ n) :=
      (A.given E).bind fun ω => (QProg.ofProg (D ω).noOracle).bind fun r => F ω r (T E r.1)
    obtain ⟨N, e1⟩ := expect_large (idealCipher κ n) (G T)
    obtain ⟨N', e2⟩ := expect_large (idealCipher κ n) (G T')
    obtain ⟨L, -, hL⟩ := exists_covers (max N N')
    show (idealCipher κ n).expect (fun E => probQROM (G T E)) ≤
      u * (idealCipher κ n).expect (fun E => probQROM (G T' E)) + _ + _ + _
    rw [e1 L (hL.mono (by omega)), e2 L (hL.mono (by omega))]
    have fix : ∀ H, icm (fun E => (G T E).run H (qinit d) b2r) ≤
        u * icm (fun E => (G T' E).run H (qinit d) b2r) + (a * rr + e + h) := fun H => by
      have eG : ∀ T E, (G T E).run H (qinit d) b2r = runC H (roH H) (ans E) (ans E) A () (qinit d)
          fun ω _ χ => (D ω).expect fun r => (F ω r (T E r.1)).run H χ b2r := fun T E => by
        simp only [G, run_bind, run_given, runK_ofProg, ev_noOracle_eq]
      have qf := fun ω r E => run_QF H (F ω r E) fun a => b2r_range a
      have hg : 0 ≤ 2 * b * K / (2 ^ κ * 2 ^ n) := by
        have := div_le_div_right' (Rat.le_of_lt hN) (show 0 ≤ 2 * b * K by have := Rat.mul_nonneg hb hK; grind)
        rwa [Rat.div_def 0, Rat.zero_mul] at this
      have ha' : 0 ≤ a * b * b * K := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg ha hb) hb) hK
      have j := joint (H := H) (h := roH H)
        (K0 := fun E ω _ χ => (D ω).expect fun r => (F ω r (T E r.1)).run H χ b2r)
        (K1 := fun E ω _ χ => u * (D ω).expect fun r => (F ω r (T' E r.1)).run H χ b2r)
        (fun E ω _ => by simp only [QF.zero (qf _ _ _), expect_const])
        (fun E ω _ => by simp only [QF.zero (qf _ _ _), expect_const, Rat.mul_zero]) ha' he hg
        (fun ω _ R Ψ => by
          have := draw_le (D ω) (hD ω).1 (hD ω).2 R Ψ ha he
            (x := fun r => icm fun E => (F ω r (T E r.1)).run H (Ψ E) b2r)
            (y := fun r => u * icm fun E => (F ω r (T' E r.1)).run H (Ψ E) b2r)
            (fun r => expect_mono _ fun E => (qf _ _ _).le _)
            (fun r => Rat.mul_nonneg hu (expect_nonneg _ fun E => (qf _ _ _).nonneg _)) fun r => hc H ω r Ψ
          simp only [icm, expect_mul_left] at this ⊢
          rwa [expect_comm, expect_comm (D ω)] at this) A hA () [] fun _ => qinit d
      have n1 : nn (fun _ : Cipher κ n => qinit d) ≤ 1 := expect_le _ fun _ => qn_qinit
      have c1 : 0 ≤ e + h + a * rr := by
        have := Rat.mul_nonneg hg (Rat.natCast_nonneg (a := c))
        have := Rat.mul_nonneg (Rat.mul_nonneg ha' (Rat.natCast_nonneg (a := q))) (Rat.le_of_lt (Rat.inv_pos.2 hN))
        simp only [h, rr, Rat.div_def] at *; grind
      have c2 := Rat.mul_le_mul_of_nonneg_left n1 c1
      simp only [runC_mul_left, pot_const, icm, expect_mul_left, List.length_nil] at j
      simp only [eG, icm]
      simp only [h, rr, Rat.div_def] at *; grind
    have := Es_mono (L := L) (H := fun _ => 0) fix
    rw [Es_add, Es_mul_left, Es_of_free (free_const (fun _ => True) _) fun _ _ => trivial] at this
    simp only [E0, icm] at this ⊢; grind
  have back : ∀ H ω r (Ψ : CState κ n d), icm (fun E => (F ω r (T1 E r.1)).run H (Ψ E) b2r) =
      icm fun E => (F ω r E).run H (Ψ (r.1.reverse.foldl Cipher.swapIn E)) b2r := fun H ω r Ψ => by
    rw [← icm_foldl r.1 fun E => (F ω r E).run H (Ψ (r.1.reverse.foldl Cipher.swapIn E)) b2r]
    simp only [foldl_undo, T1]
  refine ⟨fun r hr hrr => ?_, fun η hη => ?_⟩
  · have both : ∀ t > 0, P₀ ≤ P₁ + 1 / (4 * t) * rr + t + h ∧ P₁ ≤ P₀ + 1 / (4 * t) * rr + t + h := fun t ht => by
      have h4 : 0 < 1 / (4 * t) := one_div_pos (by grind)
      have h5 : 1 / (4 * t) * (4 * t) = 1 := Rat.div_mul_cancel (by grind)
      have cl : ∀ (H : Fn m) ω r (Ψ Φ : CState κ n d), nn Φ = nn Ψ → icm (fun E => (F ω r E).run H (Ψ E) b2r) ≤
          1 * icm (fun E => (F ω r E).run H (Φ E) b2r) + 1 / (4 * t) * dist Ψ Φ + t * nn Ψ := fun H ω r Ψ Φ e => by
        have := expect_mono (idealCipher κ n) fun E => run_close H (F ω r E) t (Ψ E) (Φ E)
        simp only [expect_add, expect_mul_left] at this
        simp only [nn, icm] at e
        rw [e] at this
        exact quarter h4 h5 this
      have nf : ∀ l (Ψ : CState κ n d), nn (fun E => Ψ (List.foldl Cipher.swapIn E l)) = nn Ψ := fun l Ψ =>
        icm_foldl l fun E => qnorm (Ψ E)
      have k0 := main T0 T1 1 _ t (by decide) (Rat.le_of_lt h4) (Rat.le_of_lt ht) fun H ω r Ψ => by
        have := cl H ω r Ψ _ (nf r.1.reverse Ψ)
        rw [back, dist_comm]; exact this
      have k1 := main T1 T0 1 _ t (by decide) (Rat.le_of_lt h4) (Rat.le_of_lt ht) fun H ω r Ψ => by
        have := cl H ω r _ Ψ (nf r.1.reverse Ψ).symm
        rw [back]; rwa [nf] at this
      simp only [Rat.one_mul] at k0 k1
      exact ⟨k0, k1⟩
    exact ⟨best hr hrr fun t ht => (both t ht).1, best hr hrr fun t ht => (both t ht).2⟩
  · have h1 := one_div_pos hη
    have := main T0 T1 (1 + η) (1 + 1 / η) 0 (by grind) (by grind) Rat.le_refl fun H ω r Ψ => by
      have := Tri.expect (idealCipher κ n) (fun E => (run_QF H (F ω r E) fun a => b2r_range a).close (Ψ E)
        (Ψ (r.1.reverse.foldl Cipher.swapIn E))) η hη
      rw [back, dist_comm]; simp only [dist, icm, T0]; grind
    rw [Rat.add_zero] at this; exact this

end Faest.QI
