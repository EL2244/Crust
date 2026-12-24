import Model.S2.Box1
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}

def hdw (e₂ e₃ : Rat) (np d : Nat) : Rat := (1 + e₂⁻¹) * ((2 * np : Nat) * w256) + (1 + e₃⁻¹) * (d * w384)
def lin (γ e₁ e₂ e₃ : Rat) (N M q np d a b : Nat) : Rat :=
  (2 * d : Nat) * cA N M + a * cO γ N + b * w256 + (1 + e₁⁻¹) * (q * (4 * (w256 + M * w384))) +
  (hdw e₂ e₃ np d + (1 + e₁⁻¹) * (M * w384)) * (4 * (q + d : Nat))

section
variable {γ e₁ e₂ e₃ : Rat} (hγ : 0 ≤ γ) (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃)
include h₁ h₂ h₃ in
theorem fac_one (q np d : Nat) : 1 ≤ facB e₁ e₂ e₃ q np d :=
  one_mul2 (one_mul2 (one_pw (one_add h₁) _) (one_pw (one_add h₂) _)) (one_pw (one_add h₃) _)
include h₂ h₃ in
theorem hdw_nn (np d : Nat) : 0 ≤ hdw e₂ e₃ np d :=
  Rat.add_nonneg (mnn (cinv h₂) (cast_nn _ w256_nn)) (mnn (cinv h₃) (cast_nn _ w384_nn))
theorem p_nn (M : Nat) : (0 : Rat) ≤ w256 + M * w384 := Rat.add_nonneg w256_nn (cast_nn _ w384_nn)
include hγ h₁ h₂ h₃ in
theorem lin_nn (N M q np d a b : Nat) : 0 ≤ lin γ e₁ e₂ e₃ N M q np d a b :=
  Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (cast_nn _ cA_nn) (cast_nn _ (Rat.add_nonneg cB_nn
    (mnn (by decide) (mnn (cast_nn N hγ) w256_nn))))) (cast_nn _ w256_nn)) (mnn (cinv h₁) (cast_nn _ (mnn (by decide) (p_nn M)))))
    (mnn (Rat.add_nonneg (hdw_nn h₂ h₃ _ _) (mnn (cinv h₁) (cast_nn _ w384_nn))) (mnn (by decide) Rat.natCast_nonneg))
theorem hdw_add (np d x y : Nat) :
    hdw e₂ e₃ (np + x) (d + y) = hdw e₂ e₃ np d + (1 + e₂⁻¹) * ((2 * x : Nat) * w256) + (1 + e₃⁻¹) * (y * w384) := by
  unfold hdw
  rw [Nat.mul_add, Rat.natCast_add, Rat.natCast_add]; ar
theorem fac_add (q np d x y : Nat) :
    facB e₁ e₂ e₃ q (np + x) (d + y) = (1 + e₁) ^ y * ((1 + e₂) ^ (2 * x) * (1 + e₃) ^ y * facB e₁ e₂ e₃ q np d) := by
  unfold facB
  rw [← Nat.add_assoc, Nat.mul_add, pw_add, pw_add (1 + e₂), pw_add (1 + e₃)]; grind
theorem fac_qry (q np d : Nat) : facB e₁ e₂ e₃ (q + 1) np d = (1 + e₁) * ((1 + e₁) * facB e₁ e₂ e₃ q np d) := by
  unfold facB
  rw [show 2 * (q + 1) + d = 2 * q + d + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
theorem lin_qry (N M q np d a b : Nat) : lin γ e₁ e₂ e₃ N M (q + 1) np d a b = lin γ e₁ e₂ e₃ N M q np d a b +
    (hdw e₂ e₃ np d + (1 + e₁⁻¹) * (M * w384)) * 4 + (1 + e₁⁻¹) * (4 * (w256 + M * w384)) := by
  unfold lin
  rw [show q + 1 + d = q + d + 1 by omega, Rat.natCast_add (q + d), Rat.natCast_add q 1]
  have : ((1 : Nat) : Rat) = 1 := rfl
  rw [this]; ar
include h₂ h₃ in
theorem lin_add (N M q np d a b x y u v : Nat) : lin γ e₁ e₂ e₃ N M q np d a b + (y * cA N M + u * cO γ N + v * w256) + y * cA N M +
    (hdw e₂ e₃ np d + (1 + e₁⁻¹) * (M * w384)) * (4 * y) ≤ lin γ e₁ e₂ e₃ N M q (np + x) (d + y) (a + u) (b + v) := by
  have t := mnn (Rat.add_nonneg (mnn (cinv h₂) (cast_nn (2 * x) w256_nn)) (mnn (cinv h₃) (cast_nn y w384_nn)))
    (mnn (show (0 : Rat) ≤ 4 by decide) (Rat.natCast_nonneg (a := q + d + y)))
  unfold lin
  rw [hdw_add, ← Nat.add_assoc, Nat.mul_add, Rat.natCast_add (2 * d), Rat.natCast_add a, Rat.natCast_add b, Rat.natCast_mul 2 y]
  rw [Rat.natCast_add (q + d)] at t ⊢
  have : ((2 : Nat) : Rat) = 2 := rfl
  rw [this]
  generalize hdw e₂ e₃ np d = H at *
  ar
end

theorem U_weight {s : ISt K} {g : Gh K} {k : SB.KS K} {h : BH K} {c o : Nat} (H : SB.Full cd h s g k c o) (hu : ∀ x ∈ R.pts, ¬ Unread s x)
    (Ψ : Fam R) : U s g k (fun r => (tabs (univ Big) R.y0 zs).E fun t => Skel.lsum R.uB fun b =>
      (if look r.1.ro (R.pt b) = look (ovl R.pts s) (R.pt b) then 0 else 1) * (Ψ t b * Ψ t b)) ≤
      (w256 + s.names.length * w384) * Nf (univ Big) zs Ψ := by
  rw [U_E]
  unfold Nf Reg.nrm
  rw [← E_mul_left]
  refine E_mono _ fun t => ?_
  rw [U_lsum, ← Skel.lsum_mul_left]
  refine lsum_le fun b _ => ?_
  have e : (fun r : RS K => (if look r.1.ro (R.pt b) = look (ovl R.pts s) (R.pt b) then (0 : Rat) else 1) * (Ψ t b * Ψ t b)) =
      fun r => (Ψ t b * Ψ t b) * (if look r.1.ro (R.pt b) = look (ovl R.pts s) (R.pt b) then (0 : Rat) else 1) :=
    funext fun r => Rat.mul_comm _ _
  rw [e, U_smul, Rat.mul_comm]
  exact Rat.mul_le_mul_of_nonneg_right (U_diff H (pt_mem b) (hu _ (pt_mem b))) (fam_sq _)

attribute [local irreducible] U FR XI XL Nf Dn Pt Dx tabs rest facB lin hdw fillL ovl unifT in
set_option maxHeartbeats 400000 in
theorem run_le {δ γ e₁ e₂ e₃ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) (hn : zs.Nodup)
    (hz : ∀ x ∈ R.pts, x ∈ zs) (N M : Nat) (T : TT R) : ∀ h s g k c o (Ψ : Fam R) q np d a b, SB.Full cd h s g k c o →
      T.Budget (fun _ => 0) 1 q → T.Budget S2.isPair 0 np → T.Budget BQ.isCall 0 d → T.Budget BQ.isOwn 0 a → T.Budget BQ.isCheck 0 b →
      c + 2 * d ≤ N → o + a ≤ M → U s g k (FR zs cd nk cm T h Ψ) ≤ facB e₁ e₂ e₃ q np d *
        (XI zs cd nk cm T h Ψ (s, k) + rest zs M (1 + e₁⁻¹) (lin γ e₁ e₂ e₃ N M q np d a b) (hdw e₂ e₃ np d) s Ψ) := by
  have p0 := cinv h₁
  have g1 := one_add h₁
  have F1 := fac_one h₁ h₂ h₃
  have L0 := lin_nn hγ h₁ h₂ h₃ N M
  have W0 := hdw_nn h₂ h₃
  induction T with
  | ret x =>
    intro h s g k c o Ψ q np d a b _ _ _ _ _ _ _ _
    have x0 := mnn (Nf_nonneg (uY := univ Big) (zs := zs) Ψ) (ind_nonneg x)
    have h1 : U s g k (FR zs cd nk cm (.ret x) h Ψ) ≤ Nf (univ Big) zs Ψ * ind x := U_le_const x0 fun r => le_of_eq' (FR_ret x)
    have z := rest_nn (zs := zs) (M := M) p0 (L0 q np d a b) (W0 np d) s Ψ
    have f1 := Rat.mul_le_mul_of_nonneg_right (F1 q np d) (Rat.add_nonneg x0 z)
    rw [XI_ret]
    grind
  | coin D f ih =>
    intro h s g k c o Ψ q np d a b H b1 b2 b3 b4 b5 hc ho
    rw [show FR zs cd nk cm (.coin D f) h Ψ = fun r => D.E fun x => FR zs cd nk cm (f x) h Ψ r from funext fun r => FR_coin D f, U_E, XI_coin]
    refine Rat.le_trans (E_mono_supp fun x hx => ih x h s g k c o Ψ q np d a b H (b1 x hx) (b2 x hx) (b3 x hx) (b4 x hx) (b5 x hx) hc ho) ?_
    rw [E_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left (E_add_le D _ (rest_nn p0 (L0 ..) (W0 ..) s Ψ)) (ge0 (F1 ..))
  | meas I f ih =>
    intro h s g k c o Ψ q np d a b H b1 b2 b3 b4 b5 hc ho
    rw [show FR zs cd nk cm (.meas I f) h Ψ = fun r => Skel.lsum I.l fun o => FR zs cd nk cm (f o) h (fun t => R.app (I.M o) (Ψ t)) r from
      funext fun r => FR_meas I f, U_lsum, XI_meas]
    refine Rat.le_trans (lsum_le fun x _ => ih x h s g k c o _ q np d a b H (b1 x) (b2 x) (b3 x) (b4 x) (b5 x) hc ho) ?_
    rw [Skel.lsum_mul_left, Skel.lsum_add]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (rest_meas p0 (L0 ..) (W0 ..) I)) (ge0 (F1 ..))
  | qry u T ih =>
    intro h s g k c o Ψ q np d a b H b1 b2 b3 b4 b5 hc ho
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := b1.1; omega⟩
    have n0 : 0 ≤ Nf (univ Big) zs Ψ := Nf_nonneg _
    have L1 : 0 ≤ lin γ e₁ e₂ e₃ N M (q' + 1) np d a b := L0 ..
    have F2 := one_mul2 g1 (F1 q' np d)
    have one : ∀ s', (fillL R.pts s).Supp s' → U s' g k (FR zs cd nk cm (.qry u T) h Ψ) ≤ (1 + e₁) * facB e₁ e₂ e₃ q' np d *
        (XI zs cd nk cm T h (fun t => R.orc (Q.over u (Q.over (ovl R.pts s') t)) (Ψ t)) (s', k) +
          rest zs M (1 + e₁⁻¹) (lin γ e₁ e₂ e₃ N M (q' + 1) np d a b) (hdw e₂ e₃ np d) s' Ψ) := fun s' hs' => by
      have H' := Full_fill H hs'
      have i := ih h s' g k c o (fun t => R.orc (Q.over u (Q.over (ovl R.pts s') t)) (Ψ t)) q' np d a b H' b1.2 b2.2 b3.2 b4.2 b5.2 hc ho
      have a1 := U_mono (s := s') (g := g) (k := k) fun _ _ r _ =>
        FR_qry (zs := zs) (cd := cd) (nk := nk) (cm := cm) (h := h) (Ψ := Ψ) (r := r) h₁ u (ovl R.pts s') T
      rw [U_add, U_smul, U_smul, U_smul] at a1
      have a2 := Rat.le_trans (U_weight (zs := zs) H' (fill_read hs') Ψ) (Rat.mul_le_mul_of_nonneg_right
        (Rat.add_le_add_left.2 (cast_le (Nat.le_trans H'.bd.names (show o ≤ M by omega)) w384_nn)) n0)
      have a3 := Rat.le_trans i (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2
        (rest_qry (M := M) (Ψ := Ψ) p0 (L0 q' np d a b) (W0 np d) hn u (ovl R.pts s') (fill_read hs'))) (ge0 (F1 ..)))
      have k0 := mnn (mnn p0 (mnn (show (0 : Rat) ≤ 4 by decide) (p_nn M))) n0
      refine ar_up (A := (1 + e₁⁻¹) * (4 * (w256 + M * w384)) * Nf (univ Big) zs Ψ + 0 * Dn (univ Big) zs s'.ro Ψ)
        (Z' := rest zs M (1 + e₁⁻¹) (lin γ e₁ e₂ e₃ N M q' np d a b + (hdw e₂ e₃ np d + (1 + e₁⁻¹) * (M * w384)) * 4) (hdw e₂ e₃ np d) s' Ψ)
        ?_ (ge0 g1) (F1 ..)
        Rat.le_refl (by rw [rest_add, Rat.add_zero, lin_qry]; exact Rat.le_refl) (XI_nonneg ..)
        (rest_nn p0 (Rat.add_nonneg (L0 ..) (mnn (Rat.add_nonneg (W0 ..) (mnn p0 (cast_nn _ w384_nn))) (by decide))) (W0 ..) _ _)
        (by rw [Rat.zero_mul, Rat.add_zero]; exact k0)
      have a4 := Rat.mul_le_mul_of_nonneg_left a3 (ge0 g1)
      have a5 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left a2 (show (0 : Rat) ≤ 4 by decide)) p0
      have a6 := Rat.mul_le_mul_of_nonneg_right g1 k0
      refine Rat.le_trans a1 (Rat.le_trans (add_le' a4 a5) ?_)
      rw [Rat.zero_mul, Rat.add_zero, Rat.mul_add (1 + e₁)]
      refine Rat.add_le_add_left.2 (Rat.le_trans (le_of_eq' ?_) a6)
      ar
    have a0 := fill_le (nk := nk) (cm := cm) hn H h₁ (.qry u T) h Ψ R.pts hz
    have b0 := E_mono_supp one
    rw [E_mul_left] at b0
    have d0 := E_fill (fill_mass R.pts s) (fun s' => XI zs cd nk cm T h (fun t => R.orc (Q.over u (Q.over (ovl R.pts s') t)) (Ψ t)) (s', k))
      (fun s' => rest zs M (1 + e₁⁻¹) (lin γ e₁ e₂ e₃ N M (q' + 1) np d a b) (hdw e₂ e₃ np d) s' Ψ) (rest_nn p0 L1 (W0 ..) s Ψ)
      fun s' hs' => rest_fill p0 L1 (W0 ..) (op_le H (by omega)) hs'
    rw [XI_qry, fac_qry]
    have S0 := mnn p0 (lsum_nn zs (fun x => x ∈ R.pts ∧ Unread s x) fun x => Dx_nonneg (uY := univ Big) (zs := zs) x Ψ)
    have b' := Rat.mul_le_mul_of_nonneg_left b0 (ge0 g1)
    have t := one_mul2 g1 F2
    have d' := Rat.mul_le_mul_of_nonneg_left d0 (ge0 t)
    have s1 := Rat.mul_le_mul_of_nonneg_right t S0
    clear ih one b0 d0 F1 L0 W0
    grind
  | ask q₀ f ih =>
    intro h s g k c o Ψ q np d a b H b1 b2 b3 b4 b5 hc ho
    by_cases hf : Fair cd h q₀
    case neg =>
      exact Rat.le_trans (U_zero fun _ _ r _ => FR_unfair hf)
        (mnn (ge0 (F1 ..)) (Rat.add_nonneg (XI_nonneg ..) (rest_nn p0 (L0 ..) (W0 ..) s Ψ)))
    obtain ⟨np, rfl⟩ : ∃ x, np = x + S2.isPair q₀ := ⟨np - S2.isPair q₀, by have := b2.1; omega⟩
    obtain ⟨d, rfl⟩ : ∃ x, d = x + q₀.isCall := ⟨d - q₀.isCall, by have := b3.1; omega⟩
    obtain ⟨a, rfl⟩ : ∃ x, a = x + q₀.isOwn := ⟨a - q₀.isOwn, by have := b4.1; omega⟩
    obtain ⟨b, rfl⟩ : ∃ x, b = x + q₀.isCheck := ⟨b - q₀.isCheck, by have := b5.1; omega⟩
    have IH : ∀ x s g k c o Ψ, SB.Full cd ((q₀, x) :: h) s g k c o → c ≤ N - 2 * d → o ≤ M - a →
        U s g k (FR zs cd nk cm (f x) ((q₀, x) :: h) Ψ) ≤ facB e₁ e₂ e₃ q np d * (XI zs cd nk cm (f x) ((q₀, x) :: h) Ψ (s, k) +
          rest zs M (1 + e₁⁻¹) (lin γ e₁ e₂ e₃ N M q np d a b) (hdw e₂ e₃ np d) s Ψ) := fun x s g k c o Ψ H hc' ho' =>
      ih x _ s g k c o Ψ q np d a b H (b1.2 x) (by simpa using b2.2 x) (by simpa using b3.2 x) (by simpa using b4.2 x)
        (by simpa using b5.2 x) (by omega) (by omega)
    have la := lin_add (γ := γ) (e₁ := e₁) h₂ h₃ N M q np d a b (S2.isPair q₀) q₀.isCall q₀.isOwn q₀.isCheck
    have t2 := mnn (cinv h₂) (cast_nn (2 * S2.isPair q₀) w256_nn)
    have t3 := mnn (cinv h₃) (cast_nn q₀.isCall w384_nn)
    have g2 := one_pw (one_add h₂) (2 * S2.isPair q₀)
    have g3 := one_pw (one_add h₃) q₀.isCall
    have v0 : 0 ≤ hdw e₂ e₃ np d + (1 + e₁⁻¹) * (M * w384) := Rat.add_nonneg (W0 ..) (mnn p0 (cast_nn _ w384_nn))
    have A0 : (0 : Rat) ≤ cA N M := cA_nn
    have n0 : 0 ≤ Nf (univ Big) zs Ψ := Nf_nonneg _
    by_cases pk : ∃ x, Peek s q₀ x
    · obtain ⟨x, pk⟩ := pk
      obtain rfl := pk.1
      have i1 : (BQ.ro x : BQ K).isCall = 1 := rfl
      have main : U s g k (FR zs cd nk cm (.ask (.ro x) f) h Ψ) ≤ facB e₁ e₂ e₃ q np d * (XI zs cd nk cm (.ask (.ro x) f) h Ψ (s, k) +
          rest zs M (1 + e₁⁻¹) (lin γ e₁ e₂ e₃ N M q np d a b + (hdw e₂ e₃ np d + (1 + e₁⁻¹) * (M * w384)) * 4) (hdw e₂ e₃ np d) s Ψ) +
          (w256 + s.names.length * w384) * Nf (univ Big) zs Ψ := by
        cases e : look s.ro x with
        | some y =>
          refine Rat.le_trans (U_free H (FR_fn _ _ _) (F' := FR zs cd nk cm (f (.big y)) ((.ro x, .big y) :: h) Ψ) (FR_fn _ _ _).nn pk.2.2
            fun r hr => FR_peek_some (hr.trans e)) (Rat.add_le_add_right.2 ?_)
          rw [XI_peek_some pk e]
          refine Rat.le_trans (IH _ s g k _ o Ψ (Full_peek H x y) (by omega) (by omega)) (Rat.mul_le_mul_of_nonneg_left
            (Rat.add_le_add_left.2 (rest_mono ?_ Rat.le_refl)) (ge0 (F1 ..)))
          have := mnn v0 (show (0 : Rat) ≤ 4 by decide); grind
        | none =>
          refine Rat.le_trans (U_free H (FR_fn _ _ _) (F' := fun r => Skel.lsum (univ Big) fun y =>
            FR zs cd nk cm (f (.big y)) ((.ro x, .big y) :: h) (cut (fun g => g x) y Ψ) r)
            (fun r => lsum_nonneg fun y _ => (FR_fn _ _ _).nn r) pk.2.2 fun r hr => FR_peek_none (hr.trans e)) (Rat.add_le_add_right.2 ?_)
          rw [XI_peek_none pk e, U_lsum]
          refine Rat.le_trans (lsum_le fun y _ => IH _ s g k _ o _ (Full_peek H x y) (by omega) (by omega)) ?_
          rw [Skel.lsum_mul_left, Skel.lsum_add]
          exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (rest_read p0 (L0 ..) (W0 ..) hn pk.2.2)) (ge0 (F1 ..))
      have pr := Rat.mul_le_mul_of_nonneg_right (probe_cA (N := N) (M := M) H (by omega)) n0
      refine ar_up (g := 1) (A := cA N M * Nf (univ Big) zs Ψ + 0 * Dn (univ Big) zs s.ro Ψ)
        (Z' := rest zs M (1 + e₁⁻¹) (lin γ e₁ e₂ e₃ N M q np d a b + (hdw e₂ e₃ np d + (1 + e₁⁻¹) * (M * w384)) * 4) (hdw e₂ e₃ np d) s Ψ)
        ?_ zero_le_one' (F1 q np d) ?_ ?_
        (XI_nonneg ..) (rest_nn p0 (Rat.add_nonneg (L0 ..) (mnn v0 (by decide))) (W0 ..) s Ψ)
        (by rw [Rat.zero_mul, Rat.add_zero]; exact mnn A0 n0)
      · rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero]; exact Rat.le_trans main (Rat.add_le_add_left.2 pr)
      · rw [fac_add, ← Rat.mul_assoc]
        exact Rat.mul_le_mul_of_nonneg_right (one_mul2 (one_pw g1 _) (one_mul2 g2 g3)) (ge0 (F1 ..))
      · rw [rest_add]
        refine rest_mono (Rat.le_trans ?_ la) (by rw [hdw_add]; grind)
        have z1 := cast_nn (BQ.ro x : BQ K).isOwn (Rat.add_nonneg (cB_nn (N := N)) (mnn (show (0 : Rat) ≤ 2 by decide) (mnn (cast_nn N hγ) w256_nn)))
        have z2 := cast_nn (BQ.ro x : BQ K).isCheck w256_nn
        have e1 : ((1 : Nat) : Rat) = 1 := rfl
        rw [i1, e1]; unfold cO
        clear la main pr IH ih L0 W0 F1
        generalize SB.cA N M = A at *; generalize SB.cB N = B at *; generalize hdw e₂ e₃ np d = D at *
        generalize lin γ e₁ e₂ e₃ N M q np _ a b = Z at *
        ar
    · have ln := need_len s q₀
      have κ0 : 0 ≤ SB.cost γ N M q₀ := Rat.add_nonneg (Rat.add_nonneg (cast_nn _ cA_nn) (cast_nn _ (Rat.add_nonneg cB_nn
        (mnn (by decide) (mnn (cast_nn N hγ) w256_nn))))) (cast_nn _ w256_nn)
      have core : ∀ e : Rat, 0 < e → (1 + e) ^ (if S2.isPair q₀ = 1 then 2 else q₀.isCall) ≤ (1 + e₂) ^ (2 * S2.isPair q₀) * (1 + e₃) ^ q₀.isCall →
          (1 + e⁻¹) * (if S2.isPair q₀ = 1 then 2 * w256 else q₀.isCall * w384) ≤
            (1 + e₂⁻¹) * ((2 * S2.isPair q₀ : Nat) * w256) + (1 + e₃⁻¹) * (q₀.isCall * w384) →
          U s g k (FR zs cd nk cm (.ask q₀ f) h Ψ) ≤ facB e₁ e₂ e₃ q (np + S2.isPair q₀) (d + q₀.isCall) *
            (XI zs cd nk cm (.ask q₀ f) h Ψ (s, k) + rest zs M (1 + e₁⁻¹)
              (lin γ e₁ e₂ e₃ N M q (np + S2.isPair q₀) (d + q₀.isCall) (a + q₀.isOwn) (b + q₀.isCheck))
              (hdw e₂ e₃ (np + S2.isPair q₀) (d + q₀.isCall)) s Ψ) := fun e he x1 x2 => by
        have θ0 : 0 ≤ (1 + e⁻¹) * (if S2.isPair q₀ = 1 then 2 * w256 else q₀.isCall * w384) := mnn (cinv he) (by
          split
          · exact mnn (by decide) w256_nn
          · exact cast_nn _ w384_nn)
        have G1 := one_mul2 (one_pw (one_add he) (if S2.isPair q₀ = 1 then 2 else q₀.isCall)) (F1 q np d)
        have l1 := Rat.add_nonneg (L0 q np d a b) κ0
        have w1 := Rat.add_nonneg (W0 np d) θ0
        have r := noted (nk := nk) (cm := cm) (N := N) (f := f) (c₁ := N - 2 * d - q₀.isCall) h₁ hn G1 l1 w1 (show o ≤ M by omega) hf
          (fun s g k c Ψ H hc' hd => held hK hγ h₁ hn (F1 q np d) (L0 ..) (W0 ..) IH (Nat.sub_le _ _) (Nat.sub_le _ _) hf he H
            (by omega) (by omega) hd Ψ) (need s q₀) s g k c Ψ H (by omega) (fun _ m => m) fun _ m => .inl m
        rw [XI_ask hf pk]
        refine ar_up (g := 1) (A := 0) (by rw [Rat.one_mul, Rat.add_zero]; exact r) zero_le_one' (one_mul2 (one_pw g1 _) G1) ?_ ?_
          (XL_nonneg _) (rest_nn p0 (Rat.add_nonneg l1 (cast_nn _ A0)) w1 s Ψ) Rat.le_refl
        · rw [Rat.one_mul, fac_add]
          exact mul_le' (pw_le g1 ln) (Rat.mul_le_mul_of_nonneg_right x1 (ge0 (F1 ..))) (ge0 (one_pw g1 _)) (ge0 G1)
        · rw [Rat.add_zero]
          refine rest_mono (Rat.le_trans ?_ la) (by rw [hdw_add, Rat.add_assoc]; exact Rat.add_le_add_left.2 x2)
          have y1 := cast_le ln A0
          have y2 := mnn v0 (mnn (show (0 : Rat) ≤ 4 by decide) (Rat.natCast_nonneg (a := q₀.isCall)))
          unfold SB.cost
          clear r la IH ih L0 W0 F1 x1 x2 κ0 l1
          generalize SB.cA N M = A at *; generalize SB.cO γ N = B at *; generalize hdw e₂ e₃ np d = D at *
          generalize lin γ e₁ e₂ e₃ N M q np d a b = Z at *
          ar
      by_cases ip : S2.isPair q₀ = 1
      · refine core e₂ h₂ ?_ ?_ <;> rw [if_pos ip]
        · have := Rat.mul_le_mul_of_nonneg_left g3 (ge0 g2)
          rw [Rat.mul_one, ip] at this; rw [ip]; exact this
        · have e2 : ((2 * 1 : Nat) : Rat) = 2 := rfl
          rw [ip, e2]; grind
      · refine core e₃ h₃ ?_ ?_ <;> rw [if_neg ip]
        · have := Rat.mul_le_mul_of_nonneg_right g2 (ge0 g3)
          rwa [Rat.one_mul] at this
        · grind

end E2E.S2.Bx

namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2.Bx
theorem hopBoxQ (K : Kem1) : StmtBoxQ K := by
  intro cd δ γ hK e₁ e₂ e₃ h₁ h₂ h₃ R nk cm q np n m nc T b1 b2 b3 b4 b5 zs hn hz τ
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx⟩ := exists_supp' hK.gen_mass
    obtain ⟨r, _⟩ := exists_supp' (hK.enc_mass x.1)
    exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hK.spread x hx r.1)
  have H : SB.Full (K := K) cd [] { τ := τ } { cd := cd } {} 0 0 :=
    ⟨⟨by simp, by simp, by simp, by simp, by simp [look], by simp, by simp [look], by simp [look], by simp, by simp, by simp, by simp,
      by simp, fun _ _ _ _ _ _ _ w => (nomatch w.1)⟩, fun _ _ _ _ _ w => (nomatch w.1), rfl,
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, by simp [kindAt, makers], rfl, by simp, by simp [Car],
      by simp [makers]⟩
  have r := run_le (nk := nk) (cm := cm) hK hγ h₁ h₂ h₃ hn hz (2 * n) m T [] { τ := τ } { cd := cd } {} 0 0 (fun _ => R.v0) q np n m nc H
    b1 b2 b3 b4 b5 (by omega) (by omega)
  have N1 : Nf (univ Big) zs (fun _ => R.v0) = 1 := Nf_v0 full_big
  have fn := FR_fn (zs := zs) (cd := cd) (nk := nk) (cm := cm) T [] fun _ => R.v0
  rw [N1] at fn
  have s0 : FR zs cd nk cm T [] (fun _ => R.v0) ({ τ := τ }, {}) ≤ U { τ := τ } { cd := cd } {} (FR zs cd nk cm T [] fun _ => R.v0) := by
    show _ ≤ (Dist.pure _).E _
    rw [E_pure]
    exact Vg_ge ⟨fn.resp, fn.nn, fn.le⟩ ⟨by simp, by simp, by simp⟩
      ⟨rfl, fun _ => rfl, by simp, fun _ _ _ => rfl, rfl, fun x => by
        split
        · rename_i t; exact (ent_none rfl (tree_not_vk t) (by simp)).symm
        · rfl, fun _ => rfl, rfl, rfl, rfl⟩
  have t := Rat.le_trans s0 r
  unfold rest at t
  rw [N1, Dn_const, Pt_const, Rat.mul_one, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero] at t
  simp only [FR, XI, Wf, over_nil] at t
  refine Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 ?_) (ge0 (fac_one h₁ h₂ h₃ ..)))
  have d := δBox_ge hγ nc m (2 * n)
  unfold lin errB hdw
  exact Rat.add_le_add_right.2 (Rat.add_le_add_right.2 d)

end E2E.S2
