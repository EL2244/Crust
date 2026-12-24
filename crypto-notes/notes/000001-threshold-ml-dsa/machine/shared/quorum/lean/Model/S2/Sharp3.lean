import Model.S2.Sharp2
namespace E2E.S2.Sx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
open E2E.S2.Bx hiding rest rest_add rest_mono rest_nn rest_record rest_read rest_meas rest_qry rest_fill rest_step
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat} [Kap]

def hdw (e₃ : Rat) (d : Nat) : Rat := (1 + e₃⁻¹) * (d * w384)
def lin (γ e₁ e₃ : Rat) (N M q r d a b : Nat) : Rat :=
  (2 * d : Nat) * cA N M + a * cO γ N + b * w256 + (1 + e₁⁻¹) * (q * (4 * (w256 + M * w384))) +
  (hdw e₃ d + (1 + e₁⁻¹) * (M * w384) + Kap.κ) * (4 * (q + r : Nat))

section
variable {γ e₁ e₃ : Rat} (hγ : 0 ≤ γ) (h₁ : 0 < e₁) (h₃ : 0 < e₃)
include h₃ in
theorem hdw_nn (d : Nat) : 0 ≤ hdw e₃ d := mnn (cinv h₃) (cast_nn _ w384_nn)
include hγ h₁ h₃ in
theorem lin_nn (N M q r d a b : Nat) : 0 ≤ lin γ e₁ e₃ N M q r d a b :=
  Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (cast_nn _ cA_nn) (cast_nn _ (Rat.add_nonneg cB_nn
    (mnn (by decide) (mnn (cast_nn N hγ) w256_nn))))) (cast_nn _ w256_nn)) (mnn (cinv h₁) (cast_nn _ (mnn (by decide) (p_nn M)))))
    (mnn (Rat.add_nonneg (Rat.add_nonneg (hdw_nn h₃ _) (mnn (cinv h₁) (cast_nn _ w384_nn))) Kap.nn) (mnn (by decide) Rat.natCast_nonneg))
theorem hdw_add (d y : Nat) : hdw e₃ (d + y) = hdw e₃ d + (1 + e₃⁻¹) * (y * w384) := by
  unfold hdw
  rw [Rat.natCast_add]; ar
theorem lin_qry (N M q r d a b : Nat) : lin γ e₁ e₃ N M (q + 1) r d a b = lin γ e₁ e₃ N M q r d a b +
    (hdw e₃ d + (1 + e₁⁻¹) * (M * w384) + Kap.κ) * 4 + (1 + e₁⁻¹) * (4 * (w256 + M * w384)) := by
  unfold lin
  rw [show q + 1 + r = q + r + 1 by omega, Rat.natCast_add (q + r), Rat.natCast_add q 1]
  have : ((1 : Nat) : Rat) = 1 := rfl
  rw [this]; ar
include h₃ in
theorem lin_add (N M q r d a b x y u v : Nat) : lin γ e₁ e₃ N M q r d a b + (y * cA N M + u * cO γ N + v * w256) + y * cA N M +
    (hdw e₃ d + (1 + e₁⁻¹) * (M * w384) + Kap.κ) * (4 * x) ≤ lin γ e₁ e₃ N M q (r + x) (d + y) (a + u) (b + v) := by
  have t := mnn (mnn (cinv h₃) (cast_nn y w384_nn)) (mnn (show (0 : Rat) ≤ 4 by decide) (Rat.natCast_nonneg (a := q + r + x)))
  unfold lin
  rw [hdw_add, ← Nat.add_assoc, Nat.mul_add, Rat.natCast_add (2 * d), Rat.natCast_add a, Rat.natCast_add b, Rat.natCast_mul 2 y]
  rw [Rat.natCast_add (q + r)] at t ⊢
  have : ((2 : Nat) : Rat) = 2 := rfl
  rw [this]
  generalize hdw e₃ d = H at *
  ar
end
theorem pk_one {s : ISt K} {x : Call K} (h : Peek s (.ro x) x) : isPk (BQ.ro x : BQ K) = 1 := by
  have := h.2.1
  cases x with
  | pub c => exact (this trivial).elim
  | key v c => cases c <;> first | rfl | exact (this trivial).elim

theorem pr_zero {α : Type} (ok : Call K → Prop) (st : KStep K) (g : Call K → Big) {F : α → Tab K → S2.KS K → Rat} (hF : ∀ a t k, F a t k = 0)
    (P : OK K α) (t : Tab K) (k : S2.KS K) : Pl.pr ok st g F P t k = 0 := by
  induction P generalizing t k with
  | ret a => exact hF a t k
  | coin d κ ih => exact (E_congr _ fun b => ih b t k).trans (E_zero _)
  | ask q κ ih =>
    cases q with
    | inr q => exact (E_congr (st k q) fun r => ih (.inr r.1) t r.2).trans (E_zero _)
    | inl c =>
      simp only [Pl.pr]
      split
      · split <;> exact ih ..
      · rfl
theorem PV_never (ok : Call K → Prop) (g : Call K → Big) {T : TT R} (n : NeverQ T) (h : BH K) (r : RS K) (v : R.V) :
    Pl.PV ok cd nk cm g T h r v = 0 := by
  induction T generalizing h r v with
  | ret b => cases n; exact Rat.mul_zero _
  | coin d f ih => exact (E_congr _ fun b => ih b (n b) h r v).trans (E_zero _)
  | meas I f ih => exact (Skel.lsum_congr fun o _ => ih o (n o) h r _).trans (Skel.lsum_zero _)
  | qry u T ih => rw [Pl.PV_qry]; exact ih n h r _
  | ask q f ih =>
    rw [Pl.PV_ask]
    split
    · exact pr_zero _ _ _ (fun (a : BA K × ISt K) t k => ih a.1 (n a.1) _ _ _) ..
    · rfl
section
variable {f : BA K → TT R} {h : BH K} {Ψ : Fam R} {a : Nat}
theorem FR_never {T : TT R} (n : NeverQ T) (r : RS K) : FR zs cd nk cm T h Ψ r = 0 :=
  (E_congr _ fun g => PV_never (· ∈ zs) _ n h (setRo r []) (Ψ g)).trans (E_zero _)
theorem FR_tell (hf : Fair cd h (.tell a)) (r : RS K) : FR zs cd nk cm (.ask (.tell a) f) h Ψ r =
    FR zs cd nk cm (f (.bytes (jval r.1 a))) ((.tell a, .bytes (jval r.1 a)) :: h) Ψ r :=
  E_congr _ fun g => (Pl.PV_step (· ∈ zs) hf).trans (R_tell (setRo r [])
    (fun y => Pl.PV (· ∈ zs) cd nk cm (Q.over r.1.ro g) (f y.1) ((.tell a, y.1) :: h) (setRo y.2 []) (Ψ g)) a)
theorem XI_tell (hf : Fair cd h (.tell a)) (s : ISt K) (k : SB.KS K) : XI zs cd nk cm (.ask (.tell a) f) h Ψ (s, k) =
    (istep cd nk cm (s, k) (.tell a)).E fun y => XI zs cd nk cm (f y.1) ((.tell a, y.1) :: h) Ψ y.2 :=
  (XI_ask hf fun ⟨_, p⟩ => nomatch p.1).trans XL_nil
end

attribute [local irreducible] U FR XI XL Nf Dn Pt Dx tabs rest facB lin hdw fillL ovl unifT in
set_option maxHeartbeats 400000 in
theorem run_le {δ γ e₁ e₂ e₃ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) (hn : zs.Nodup)
    (hκ : Kap.κ = (1 + e₂⁻¹) * w256)
    (hz : ∀ x ∈ R.pts, x ∈ zs) (N M : Nat) {T T' : TT R} (ct : CutsQ T T') : ∀ h s g k c o (Ψ : Fam R) q np rr d a b, SB.Full cd h s g k c o →
      T.Budget (fun _ => 0) 1 q → T.Budget S2.isPair 0 np → T.Budget isPk 0 rr → T.Budget BQ.isCall 0 d → T.Budget BQ.isOwn 0 a → T.Budget BQ.isCheck 0 b →
      c + 2 * d ≤ N → o + a ≤ M → U s g k (FR zs cd nk cm T h Ψ) ≤ facB e₁ e₂ e₃ q np d *
        (XI zs cd nk cm T' h Ψ (s, k) + rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M q rr d a b) (hdw e₃ d) s Ψ) := by
  have p0 := cinv h₁
  have g1 := one_add h₁
  have F1 := fac_one h₁ h₂ h₃
  have L0 := lin_nn hγ h₁ h₃ N M
  have W0 := hdw_nn h₃
  have top : ∀ (T : TT R) h h' s g k Ψ q np rr d a b, U s g k (FR zs cd nk cm T h Ψ) ≤ facB e₁ e₂ e₃ q np d *
      (XI zs cd nk cm (.ret true) h' Ψ (s, k) + rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M q rr d a b) (hdw e₃ d) s Ψ) :=
      fun T h h' s g k Ψ q np rr d a b => by
    have x0 := Nf_nonneg (uY := univ Big) (zs := zs) Ψ
    have h1 : U s g k (FR zs cd nk cm T h Ψ) ≤ Nf (univ Big) zs Ψ := U_le_const x0 (FR_fn T h Ψ).le
    have z := rest_nn (zs := zs) (M := M) p0 (L0 q rr d a b) (W0 d) s Ψ
    have f1 := Rat.mul_le_mul_of_nonneg_right (F1 q np d) (Rat.add_nonneg x0 z)
    rw [XI_ret, ind_true, Rat.mul_one]
    grind
  induction ct with
  | win T => intro h s g k c o Ψ q np rr d a b _ _ _ _ _ _ _ _ _; exact top ..
  | lose T' n =>
    intro h s g k c o Ψ q np rr d a b _ _ _ _ _ _ _ _ _
    exact Rat.le_trans (U_zero fun _ _ r _ => FR_never n r)
      (mnn (ge0 (F1 ..)) (Rat.add_nonneg (XI_nonneg ..) (rest_nn p0 (L0 ..) (W0 ..) s Ψ)))
  | @tell t f f₂ _ e ih =>
    intro h s g k c o Ψ q np rr d a b H b1 b2 br b3 b4 b5 hc ho
    by_cases hf : Fair cd h (.tell t)
    case neg =>
      exact Rat.le_trans (U_zero fun _ _ r _ => FR_unfair hf)
        (mnn (ge0 (F1 ..)) (Rat.add_nonneg (XI_nonneg ..) (rest_nn p0 (L0 ..) (W0 ..) s Ψ)))
    rw [XI_tell hf]
    by_cases hv : isVal (s.name t)
    · obtain ⟨v, z⟩ := val_cases hv
      rw [I_tell_val z]
      refine Rat.le_trans (U_mono fun G _ r hr => le_of_eq' ?_) (ih v _ s g k c o Ψ q np rr d a b (Full_tell H t v)
        ((b1.2 _).mono (Nat.sub_le _ _)) ((b2.2 _).mono (Nat.sub_le _ _)) ((br.2 _).mono (Nat.sub_le _ _)) ((b3.2 _).mono (Nat.sub_le _ _))
        ((b4.2 _).mono (Nat.sub_le _ _)) ((b5.2 _).mono (Nat.sub_le _ _)) hc ho)
      rw [FR_tell hf, val_at_val hr H.inv z]
    · rw [I_tell_hid hv]
      dsimp only
      rw [e]; exact top ..
  | @coin _ D f f₂ _ ih =>
    intro h s g k c o Ψ q np rr d a b H b1 b2 br b3 b4 b5 hc ho
    rw [show FR zs cd nk cm (.coin D f) h Ψ = fun r => D.E fun x => FR zs cd nk cm (f x) h Ψ r from funext fun r => FR_coin D f, U_E, XI_coin]
    refine Rat.le_trans (E_mono_supp fun x hx => ih x hx h s g k c o Ψ q np rr d a b H (b1 x hx) (b2 x hx) (br x hx) (b3 x hx) (b4 x hx) (b5 x hx) hc ho) ?_
    rw [E_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left (E_add_le D _ (rest_nn p0 (L0 ..) (W0 ..) s Ψ)) (ge0 (F1 ..))
  | @meas _ I f f₂ _ ih =>
    intro h s g k c o Ψ q np rr d a b H b1 b2 br b3 b4 b5 hc ho
    rw [show FR zs cd nk cm (.meas I f) h Ψ = fun r => Skel.lsum I.l fun o => FR zs cd nk cm (f o) h (fun t => R.app (I.M o) (Ψ t)) r from
      funext fun r => FR_meas I f, U_lsum, XI_meas]
    refine Rat.le_trans (lsum_le fun x _ => ih x h s g k c o _ q np rr d a b H (b1 x) (b2 x) (br x) (b3 x) (b4 x) (b5 x) hc ho) ?_
    rw [Skel.lsum_mul_left, Skel.lsum_add]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (rest_meas p0 (L0 ..) (W0 ..) I)) (ge0 (F1 ..))
  | @qry u T T' _ ih =>
    intro h s g k c o Ψ q np rr d a b H b1 b2 br b3 b4 b5 hc ho
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := b1.1; omega⟩
    have n0 : 0 ≤ Nf (univ Big) zs Ψ := Nf_nonneg _
    have L1 : 0 ≤ lin γ e₁ e₃ N M (q' + 1) rr d a b := L0 ..
    have F2 := one_mul2 g1 (F1 q' np d)
    have one : ∀ s', (fillL R.pts s).Supp s' → U s' g k (FR zs cd nk cm (.qry u T) h Ψ) ≤ (1 + e₁) * facB e₁ e₂ e₃ q' np d *
        (XI zs cd nk cm T' h (fun t => R.orc (Q.over u (Q.over (ovl R.pts s') t)) (Ψ t)) (s', k) +
          rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M (q' + 1) rr d a b) (hdw e₃ d) s' Ψ) := fun s' hs' => by
      have H' := Full_fill H hs'
      have i := ih h s' g k c o (fun t => R.orc (Q.over u (Q.over (ovl R.pts s') t)) (Ψ t)) q' np rr d a b H' b1.2 b2.2 br.2 b3.2 b4.2 b5.2 hc ho
      have a1 := U_mono (s := s') (g := g) (k := k) fun _ _ r _ =>
        FR_qry (zs := zs) (cd := cd) (nk := nk) (cm := cm) (h := h) (Ψ := Ψ) (r := r) h₁ u (ovl R.pts s') T
      rw [U_add, U_smul, U_smul, U_smul] at a1
      have a2 := Rat.le_trans (U_weight (zs := zs) H' (fill_read hs') Ψ) (Rat.mul_le_mul_of_nonneg_right
        (Rat.add_le_add_left.2 (cast_le (Nat.le_trans H'.bd.names (show o ≤ M by omega)) w384_nn)) n0)
      have a3 := Rat.le_trans i (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2
        (rest_qry (M := M) (Ψ := Ψ) p0 (L0 q' rr d a b) (W0 d) hn u (ovl R.pts s') (fill_read hs'))) (ge0 (F1 ..)))
      have k0 := mnn (mnn p0 (mnn (show (0 : Rat) ≤ 4 by decide) (p_nn M))) n0
      refine ar_up (A := (1 + e₁⁻¹) * (4 * (w256 + M * w384)) * Nf (univ Big) zs Ψ + 0 * Dn (univ Big) zs s'.ro Ψ)
        (Z' := rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M q' rr d a b + (hdw e₃ d + (1 + e₁⁻¹) * (M * w384) + Kap.κ) * 4) (hdw e₃ d) s' Ψ)
        ?_ (ge0 g1) (F1 ..)
        Rat.le_refl (by rw [rest_add, Rat.add_zero, lin_qry]; exact Rat.le_refl) (XI_nonneg ..)
        (rest_nn p0 (Rat.add_nonneg (L0 ..) (mnn (Rat.add_nonneg (Rat.add_nonneg (W0 ..) (mnn p0 (cast_nn _ w384_nn))) Kap.nn) (by decide))) (W0 ..) _ _)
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
    have d0 := E_fill (fill_mass R.pts s) (fun s' => XI zs cd nk cm T' h (fun t => R.orc (Q.over u (Q.over (ovl R.pts s') t)) (Ψ t)) (s', k))
      (fun s' => rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M (q' + 1) rr d a b) (hdw e₃ d) s' Ψ) (rest_nn p0 L1 (W0 ..) s Ψ)
      fun s' hs' => rest_fill p0 L1 (W0 ..) (op_le H (by omega)) hs'
    rw [XI_qry, fac_qry]
    have S0 := mnn p0 (lsum_nn zs (fun x => x ∈ R.pts ∧ Unread s x) fun x => Dx_nonneg (uY := univ Big) (zs := zs) x Ψ)
    have b' := Rat.mul_le_mul_of_nonneg_left b0 (ge0 g1)
    have t := one_mul2 g1 F2
    have d' := Rat.mul_le_mul_of_nonneg_left d0 (ge0 t)
    have s1 := Rat.mul_le_mul_of_nonneg_right t S0
    clear ih one b0 d0 F1 L0 W0
    grind
  | @ask q₀ f f₂ nt _ ih =>
    intro h s g k c o Ψ q np rr d a b H b1 b2 br b3 b4 b5 hc ho
    by_cases hf : Fair cd h q₀
    case neg =>
      exact Rat.le_trans (U_zero fun _ _ r _ => FR_unfair hf)
        (mnn (ge0 (F1 ..)) (Rat.add_nonneg (XI_nonneg ..) (rest_nn p0 (L0 ..) (W0 ..) s Ψ)))
    obtain ⟨np, rfl⟩ : ∃ x, np = x + S2.isPair q₀ := ⟨np - S2.isPair q₀, by have := b2.1; omega⟩
    obtain ⟨rr, rfl⟩ : ∃ x, rr = x + isPk q₀ := ⟨rr - isPk q₀, by have := br.1; omega⟩
    obtain ⟨d, rfl⟩ : ∃ x, d = x + q₀.isCall := ⟨d - q₀.isCall, by have := b3.1; omega⟩
    obtain ⟨a, rfl⟩ : ∃ x, a = x + q₀.isOwn := ⟨a - q₀.isOwn, by have := b4.1; omega⟩
    obtain ⟨b, rfl⟩ : ∃ x, b = x + q₀.isCheck := ⟨b - q₀.isCheck, by have := b5.1; omega⟩
    have IH : ∀ x s g k c o Ψ, SB.Full cd ((q₀, x) :: h) s g k c o → c ≤ N - 2 * d → o ≤ M - a →
        U s g k (FR zs cd nk cm (f x) ((q₀, x) :: h) Ψ) ≤ facB e₁ e₂ e₃ q np d * (XI zs cd nk cm (f₂ x) ((q₀, x) :: h) Ψ (s, k) +
          rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M q rr d a b) (hdw e₃ d) s Ψ) := fun x s g k c o Ψ H hc' ho' =>
      ih x _ s g k c o Ψ q np rr d a b H (b1.2 x) (by simpa using b2.2 x) (by simpa using br.2 x) (by simpa using b3.2 x) (by simpa using b4.2 x)
        (by simpa using b5.2 x) (by omega) (by omega)
    have la := lin_add (γ := γ) (e₁ := e₁) h₃ N M q rr d a b (isPk q₀) q₀.isCall q₀.isOwn q₀.isCheck
    have t3 := mnn (cinv h₃) (cast_nn q₀.isCall w384_nn)
    have g2 := one_pw (one_add h₂) (2 * S2.isPair q₀)
    have g3 := one_pw (one_add h₃) q₀.isCall
    have v0 : 0 ≤ hdw e₃ d + (1 + e₁⁻¹) * (M * w384) + Kap.κ := Rat.add_nonneg (Rat.add_nonneg (W0 ..) (mnn p0 (cast_nn _ w384_nn))) Kap.nn
    have A0 : (0 : Rat) ≤ cA N M := cA_nn
    have n0 : 0 ≤ Nf (univ Big) zs Ψ := Nf_nonneg _
    by_cases pk : ∃ x, Peek s q₀ x
    · obtain ⟨x, pk⟩ := pk
      obtain rfl := pk.1
      have i1 : (BQ.ro x : BQ K).isCall = 1 := rfl
      have main : U s g k (FR zs cd nk cm (.ask (.ro x) f) h Ψ) ≤ facB e₁ e₂ e₃ q np d * (XI zs cd nk cm (.ask (.ro x) f₂) h Ψ (s, k) +
          rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M q rr d a b + (hdw e₃ d + (1 + e₁⁻¹) * (M * w384) + Kap.κ) * 4) (hdw e₃ d) s Ψ) +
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
        (Z' := rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M q rr d a b + (hdw e₃ d + (1 + e₁⁻¹) * (M * w384) + Kap.κ) * 4) (hdw e₃ d) s Ψ)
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
        rw [i1, pk_one pk, e1]; unfold cO
        clear la main pr IH ih L0 W0 F1
        generalize cA N M = ca at *
        ar
    · have ln := need_len s q₀
      have κ0 : 0 ≤ SB.cost γ N M q₀ := Rat.add_nonneg (Rat.add_nonneg (cast_nn _ cA_nn) (cast_nn _ (Rat.add_nonneg cB_nn
        (mnn (by decide) (mnn (cast_nn N hγ) w256_nn))))) (cast_nn _ w256_nn)
      have core : ∀ e θ : Rat, 0 < e → 0 ≤ θ → (1 + e) ^ (if S2.isPair q₀ = 1 then 2 else q₀.isCall) ≤ (1 + e₂) ^ (2 * S2.isPair q₀) * (1 + e₃) ^ q₀.isCall →
          θ ≤ (1 + e₃⁻¹) * (q₀.isCall * w384) →
          (∀ s g k c Ψ, SB.Full cd h s g k c o → c ≤ N - 2 * d - q₀.isCall → (∀ x ∈ need s q₀, Done s x) →
            U s g k (FR zs cd nk cm (.ask q₀ f) h Ψ) ≤ (1 + e) ^ (if S2.isPair q₀ = 1 then 2 else q₀.isCall) * facB e₁ e₂ e₃ q np d *
              (XL zs cd nk cm q₀ f₂ h Ψ [] s k + rest zs M (1 + e₁⁻¹) (lin γ e₁ e₃ N M q rr d a b + SB.cost γ N M q₀) (hdw e₃ d + θ) s Ψ)) →
          U s g k (FR zs cd nk cm (.ask q₀ f) h Ψ) ≤ facB e₁ e₂ e₃ q (np + S2.isPair q₀) (d + q₀.isCall) *
            (XI zs cd nk cm (.ask q₀ f₂) h Ψ (s, k) + rest zs M (1 + e₁⁻¹)
              (lin γ e₁ e₃ N M q (rr + isPk q₀) (d + q₀.isCall) (a + q₀.isOwn) (b + q₀.isCheck)) (hdw e₃ (d + q₀.isCall)) s Ψ) :=
          fun e θ he θ0 x1 x2 HH => by
        have G1 := one_mul2 (one_pw (one_add he) (if S2.isPair q₀ = 1 then 2 else q₀.isCall)) (F1 q np d)
        have l1 := Rat.add_nonneg (L0 q rr d a b) κ0
        have w1 := Rat.add_nonneg (W0 d) θ0
        have r := noted (nk := nk) (cm := cm) (N := N) (f := f) (c₁ := N - 2 * d - q₀.isCall) h₁ hn G1 l1 w1 (show o ≤ M by omega) hf
          HH (need s q₀) s g k c Ψ H (by omega) (fun _ m => m) fun _ m => .inl m
        rw [XI_ask hf pk]
        refine ar_up (g := 1) (A := 0) (by rw [Rat.one_mul, Rat.add_zero]; exact r) zero_le_one' (one_mul2 (one_pw g1 _) G1) ?_ ?_
          (XL_nonneg _) (rest_nn p0 (Rat.add_nonneg l1 (cast_nn _ A0)) w1 s Ψ) Rat.le_refl
        · rw [Rat.one_mul, fac_add]
          exact mul_le' (pw_le g1 ln) (Rat.mul_le_mul_of_nonneg_right x1 (ge0 (F1 ..))) (ge0 (one_pw g1 _)) (ge0 G1)
        · rw [Rat.add_zero]
          refine rest_mono (Rat.le_trans ?_ la) (by rw [hdw_add]; exact Rat.add_le_add_left.2 x2)
          have y1 := cast_le ln A0
          have y2 := mnn v0 (mnn (show (0 : Rat) ≤ 4 by decide) (Rat.natCast_nonneg (a := isPk q₀)))
          unfold SB.cost
          clear r la IH ih L0 W0 F1 x1 x2 κ0 l1 HH
          generalize cA N M = ca at *
          ar
      by_cases ip : S2.isPair q₀ = 1
      · refine core e₂ 0 h₂ Rat.le_refl ?_ t3 fun s g k c Ψ H hc' hd => ?_
        · rw [if_pos ip]
          have := Rat.mul_le_mul_of_nonneg_left g3 (ge0 g2)
          rw [Rat.mul_one, ip] at this; rw [ip]; exact this
        · rw [Rat.add_zero]
          exact heldP hK hγ h₁ hn (F1 q np d) (L0 ..) (W0 ..) IH (Nat.sub_le _ _) (Nat.sub_le _ _) hf nt h₂ hκ ip H (by omega) (by omega) hd Ψ
      · refine core e₃ _ h₃ t3 ?_ Rat.le_refl fun s g k c Ψ H hc' hd => ?_
        · rw [if_neg ip]
          have := Rat.mul_le_mul_of_nonneg_right g2 (ge0 g3)
          rwa [Rat.one_mul] at this
        · have := held hK hγ h₁ hn (F1 q np d) (L0 ..) (W0 ..) IH (Nat.sub_le _ _) (Nat.sub_le _ _) hf nt h₃ H (by omega) (by omega) hd Ψ
          rwa [show (if S2.isPair q₀ = 1 then 2 * w256 else q₀.isCall * w384) = q₀.isCall * w384 from if_neg ip] at this

end E2E.S2.Sx

namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2.Bx
theorem hopBoxS (K : Kem1) : StmtBoxS K := by
  intro cd δ γ hK e₁ e₂ e₃ h₁ h₂ h₃ R nk cm q np rr n m nc T T' ct b1 b2 br b3 b4 b5 zs hn hz τ
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx⟩ := exists_supp' hK.gen_mass
    obtain ⟨r, _⟩ := exists_supp' (hK.enc_mass x.1)
    exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hK.spread x hx r.1)
  have H : SB.Full (K := K) cd [] { τ := τ } { cd := cd } {} 0 0 :=
    ⟨⟨by simp, by simp, by simp, by simp, by simp [look], by simp, by simp [look], by simp [look], by simp, by simp, by simp, by simp,
      by simp, fun _ _ _ _ _ _ _ w => (nomatch w.1)⟩, fun _ _ _ _ _ w => (nomatch w.1), rfl,
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, by simp [kindAt, makers], rfl, by simp, by simp [Car],
      by simp [makers]⟩
  have r := @Sx.run_le K R zs cd nk cm ⟨(1 + e₂⁻¹) * w256, mnn (cinv h₂) w256_nn⟩ δ γ e₁ e₂ e₃ hK hγ h₁ h₂ h₃ hn rfl hz (2 * n) m T T' ct [] { τ := τ } { cd := cd } {} 0 0 (fun _ => R.v0) q np rr n m nc H
    b1 b2 br b3 b4 b5 (by omega) (by omega)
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
  unfold Sx.rest rest at t
  rw [N1, Dn_const, Dn_const, Pt_const, Rat.mul_one, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero, Rat.add_zero] at t
  simp only [FR, XI, Wf, over_nil] at t
  refine Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 ?_) (ge0 (fac_one h₁ h₂ h₃ ..)))
  have d := δBox_ge' hγ nc m (2 * n)
  have k : ∀ {a b c x y z : Rat}, a + y ≤ b → x ≤ y → a + c + z ≤ b + c + z - x := fun _ _ => by grind
  unfold Sx.lin errS Sx.hdw
  exact k d Rat.le_refl

end E2E.S2
