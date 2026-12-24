import Model.SB.Step4
import Model.SB.JMain
import Model.SB.Draw
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1} {nk cm : Nat} {cd : Codec}

noncomputable def VR (cd : Codec) (nk cm : Nat) (T : BP K Bool) (h : BH K) (r : RS K) : Rat :=
  (T.run (fair cd (boxJSys K cd nk cm false)).step (h, r)).E fun y => ind y.1
noncomputable def VI (cd : Codec) (nk cm : Nat) (T : BP K Bool) (h : BH K) (s : ISt K × KS K) : Rat :=
  (T.run (fair cd (boxISys K cd nk cm true false)).step (h, s)).E fun y => ind y.1
theorem VR_ask (q : BQ K) (f : BA K → BP K Bool) (h r) : VR cd nk cm (.ask q f) h r =
    if Fair cd h q then (rstep cd nk cm r q).E fun y => VR cd nk cm (f y.1) ((q, y.1) :: h) y.2 else 0 := by
  unfold VR; simp only [Prog.run, E_bind, fair]
  split
  · rw [E_map]; rfl
  · exact E_zero_dist _
theorem VI_ask (q : BQ K) (f : BA K → BP K Bool) (h s) : VI cd nk cm (.ask q f) h s =
    if Fair cd h q then (istep cd nk cm s q).E fun y => VI cd nk cm (f y.1) ((q, y.1) :: h) y.2 else 0 := by
  unfold VI; simp only [Prog.run, E_bind, fair]
  split
  · rw [E_map]; rfl
  · exact E_zero_dist _
theorem VI_nonneg (T : BP K Bool) (h s) : 0 ≤ VI cd nk cm T h s := E_nonneg _ fun _ => ind_nonneg _
theorem Fn_VR (T : BP K Bool) (h : BH K) : Fn (VR cd nk cm T h) := by
  refine ⟨?_, fun _ => E_nonneg _ fun _ => ind_nonneg _, fun _ => E_le_const _ (by decide) fun _ _ => ind_le_one _⟩
  induction T generalizing h with
  | ret x => intro r r' _; simp only [VR, Prog.run, E_pure]
  | coin d f ih => intro r r' hs; simp only [VR, Prog.run, E_bind]; exact E_congr _ fun b => ih b h r r' hs
  | ask q f ih =>
    intro r r' hs; rw [VR_ask, VR_ask]; split
    · exact (Fn.step (F := fun a => VR cd nk cm (f a) ((q, a) :: h)) (fun a => ⟨ih a _, fun _ => E_nonneg _ fun _ => ind_nonneg _,
        fun _ => E_le_const _ (by decide) fun _ _ => ind_le_one _⟩) q).resp r r' hs
    · rfl

theorem never_run {Q A σ : Type} {T : Prog Q A Bool} (n : Never T) (st : Step σ Q A) (x : σ) : ((T.run st x).E fun y => ind y.1) ≤ 0 := by
  induction T generalizing x with
  | ret b => cases n; simp only [Prog.run, E_pure]; exact Rat.le_refl
  | ask q f ih => simp only [Prog.run, E_bind]; exact E_le_const _ Rat.le_refl fun r _ => ih r.1 (n r.1) r.2
  | coin d f ih => simp only [Prog.run, E_bind]; exact E_le_const _ Rat.le_refl fun b _ => ih b (n b) x
theorem ar_tl {u v a a' b d d' A O w : Rat} (c1 : a = a' + 1) (c3 : d = d' + 1) (h1 : 0 ≤ A) (h2 : 0 ≤ O)
    (h : u ≤ v + (d' * A + a' * O + b * w)) : u ≤ v + (d * A + a * O + b * w) := by subst c1 c3; grind
theorem ar_run {v a a' qa b b' qb d d' qd A O w : Rat} (c1 : a = a' + qa) (c2 : b = b' + qb) (c3 : d = d' + qd) :
    v + (d' * A + a' * O + b' * w) + (qd * A + qa * O + qb * w) = v + (d * A + a * O + b * w) := by grind
theorem run_le {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (N M : Nat) {T T' : BP K Bool} (ct : Cuts T T') :
    ∀ h s g k c o a b d, Full cd h s g k c o → Prog.Budget BQ.isOwn T a → Prog.Budget BQ.isCheck T b → Prog.Budget BQ.isCall T d →
      c + d ≤ N → o + a ≤ M → U s g k (VR cd nk cm T h) ≤ VI cd nk cm T' h (s, k) + (d * cA N M + a * cO γ N + b * w256) := by
  have z2 : 0 ≤ cO γ N := Rat.add_nonneg cB_nn (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (cast_nn N hγ) w256_nn))
  have nn : ∀ a b d : Nat, 0 ≤ (d : Rat) * cA N M + a * cO γ N + b * w256 := fun a b d =>
    Rat.add_nonneg (Rat.add_nonneg (cast_nn d cA_nn) (cast_nn a z2)) (cast_nn b w256_nn)
  have top : ∀ (T : BP K Bool) (h h' : BH K) s g k x (a b d : Nat),
      U s g k (VR cd nk cm T h) ≤ VI cd nk cm (.ret true) h' x + (d * cA N M + a * cO γ N + b * w256) := fun T h h' s g k x a b d => by
    have h1 : U s g k (VR cd nk cm T h) ≤ 1 := U_le_const (by decide) (Fn_VR T h).le
    have h2 : VI cd nk cm (.ret true) h' x = 1 := by simp only [VI, Prog.run, E_pure]; rfl
    rw [h2]; exact Rat.le_trans h1 (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (add_le' Rat.le_refl (nn a b d)))
  induction ct with
  | win T => intro h s g k c o a b d _ _ _ _ _ _; exact top ..
  | lose T' n =>
    intro h s g k c o a b d _ _ _ _ _ _
    exact Rat.le_trans (U_le_const Rat.le_refl fun r => never_run n _ _) (Rat.add_nonneg (VI_nonneg _ _ _) (nn a b d))
  | @tell t f f' _ e ih =>
    intro h s g k c o a b d H ha hb hd hc he
    by_cases hf : Fair cd h (.tell t)
    · rw [VI_ask, if_pos hf]
      by_cases hv : isVal (s.name t)
      · cases z : s.name t <;> rw [z] at hv <;> first | exact hv.elim | skip
        rename_i v
        have h1 : U s g k (VR cd nk cm (.ask (.tell t) f) h) =
            U s g k fun r => (rstep cd nk cm r (.tell t)).E fun y => VR cd nk cm (f y.1) ((.tell t, y.1) :: h) y.2 := by
          congr 1; funext r; rw [VR_ask, if_pos hf]
        have a1 : 1 ≤ a := ha.1
        have d1 : 1 ≤ d := hd.1
        rw [h1, I_tell_val z]
        have c1 : (a : Rat) = (a - 1 : Nat) + (1 : Nat) := by rw [← Rat.natCast_add]; congr 1; omega
        have c3 : (d : Rat) = (d - 1 : Nat) + (1 : Nat) := by rw [← Rat.natCast_add]; congr 1; omega
        exact ar_tl c1 c3 cA_nn z2 (Rat.le_trans (U_tell H.inv z fun x => VR cd nk cm (f x) ((.tell t, x) :: h))
          (ih v _ s g k _ _ (a - 1) b (d - 1) (H.tell t v) (ha.2 _) (hb.2 _) (hd.2 _) (by omega) (by omega)))
      · rw [I_tell_hid hv]; dsimp only; rw [e]; exact top ..
    · have h1 : U s g k (VR cd nk cm (.ask (.tell t) f) h) ≤ 0 := U_le_const Rat.le_refl fun r => by rw [VR_ask, if_neg hf]; exact Rat.le_refl
      exact Rat.le_trans h1 (Rat.add_nonneg (VI_nonneg _ _ _) (nn a b d))
  | @coin β D f f' _ ih =>
    intro h s g k c o a b d H ha hb hd hc he
    have h1 : U s g k (VR cd nk cm (.coin D f) h) = U s g k fun r => D.E fun x => VR cd nk cm (f x) h r := by
      congr 1; funext r; simp only [VR, Prog.run, E_bind]
    have h2 : VI cd nk cm (.coin D f') h (s, k) = D.E fun x => VI cd nk cm (f' x) h (s, k) := by simp only [VI, Prog.run, E_bind]
    rw [h1, h2]
    exact Rat.le_trans (U_coin D fun x => Fn_VR (f x) h)
      (E_le_add D (nn a b d) fun x hx => ih x hx h s g k c o a b d H (ha x hx) (hb x hx) (hd x hx) hc he)
  | @ask q f f' nt _ ih =>
    intro h s g k c o a b d H ha hb hd hc he
    by_cases hf : Fair cd h q
    · have h1 : U s g k (VR cd nk cm (.ask q f) h) =
          U s g k fun r => (rstep cd nk cm r q).E fun y => VR cd nk cm (f y.1) ((q, y.1) :: h) y.2 := by
        congr 1; funext r; rw [VR_ask, if_pos hf]
      have a1 := ha.1; have b1 := hb.1; have d1 := hd.1
      have h2 := step_all (nk := nk) (cm := cm) (N := N) (M := M) hK hγ (F := fun x => VR cd nk cm (f x) ((q, x) :: h))
        (X := fun y => VI cd nk cm (f' y.1) ((q, y.1) :: h) y.2)
        ⟨H, fun x => Fn_VR _ _, fun _ => VI_nonneg _ _ _, nn (a - q.isOwn) (b - q.isCheck) (d - q.isCall), by omega, by omega, hf,
          fun x s' g' k' H' => ih x _ s' g' k' _ _ _ _ _ H' (ha.2 x) (hb.2 x) (hd.2 x) (by omega) (by omega)⟩ fun t e => absurd e (nt t)
      rw [h1, VI_ask, if_pos hf]
      have c1 : (a : Rat) = (a - q.isOwn : Nat) + q.isOwn := by rw [← Rat.natCast_add]; congr 1; omega
      have c2 : (b : Rat) = (b - q.isCheck : Nat) + q.isCheck := by rw [← Rat.natCast_add]; congr 1; omega
      have c3 : (d : Rat) = (d - q.isCall : Nat) + q.isCall := by rw [← Rat.natCast_add]; congr 1; omega
      exact Rat.le_trans h2 (le_of_eq' (ar_run c1 c2 c3))
    · have h1 : U s g k (VR cd nk cm (.ask q f) h) ≤ 0 := U_le_const Rat.le_refl fun r => by rw [VR_ask, if_neg hf]; exact Rat.le_refl
      exact Rat.le_trans h1 (Rat.add_nonneg (VI_nonneg _ _ _) (nn a b d))

theorem ar_δ {n m c γ u v w : Rat} (_h1 : 0 ≤ n * u) (_h2 : 0 ≤ m * (n * v)) (_h3 : 0 ≤ n * (n * w)) (_h4 : 0 ≤ m * (n * γ * u)) :
    n * (u + m * v + n * w) + m * (3 * (n * v) + 2 * (n * γ * u)) + c * u + c * u ≤
      1 * n * u + 2 * c * u + 2 * m * n * γ * u + 4 * m * n * v + 1 * n * n * w := by grind
theorem δBox_ge' {γ : Rat} (hγ : 0 ≤ γ) (nc m n : Nat) :
    (n : Rat) * cA n m + m * cO γ n + nc * w256 + nc / 2 ^ 256 ≤ δBox γ nc m n := by
  have d : ∀ (x : Rat) (k : Nat), x / 2 ^ k = x * (1 / 2 ^ k) := fun x k => by simp only [Rat.div_def, Rat.one_mul]
  unfold δBox
  rw [d (1 * n), d ((2 * nc : Nat) : Rat), Rat.natCast_mul 2 nc, d (2 * m * n * γ), d (4 * m * n), d (1 * n * n), d (nc : Rat) 256]
  exact ar_δ (cast_nn n w256_nn) (cast_nn m (cast_nn n w384_nn)) (cast_nn n (cast_nn n w512_nn))
    (cast_nn m (Rat.mul_nonneg (cast_nn n hγ) w256_nn))
theorem δBox_ge {γ : Rat} (hγ : 0 ≤ γ) (nc m n : Nat) : (n : Rat) * cA n m + m * cO γ n + nc * w256 ≤ δBox γ nc m n :=
  Rat.le_trans (Rat.le_trans (le_of_eq' (Rat.add_zero _).symm)
    (add_le' Rat.le_refl (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))))) (δBox_ge' hγ nc m n)
theorem exists_supp' {α : Type} {d : Dist α} (h : d.mass = 1) : ∃ x, d.Supp x := by
  apply Classical.byContradiction; intro c
  have : d.mass = d.E fun _ => 0 := E_congr_supp fun x hx => absurd ⟨x, hx⟩ c
  rw [E_zero, h] at this; exact absurd this (by decide)

end E2E.SB

namespace E2E.RO
open MM Fields Classical Skel Skel.Dist E2E E2E.SB
theorem hopBox (K : Kem1) : StmtBox K := by
  intro cd δ γ hK nk cm nc m n T T' ct hc hm hn
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx⟩ := exists_supp' hK.gen_mass
    obtain ⟨r, _⟩ := exists_supp' (hK.enc_mass x.1)
    exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hK.spread x hx r.1)
  have H : Full (K := K) cd [] {} { cd := cd } {} 0 0 :=
    ⟨⟨by simp, by simp, by simp, by simp, by simp [look], by simp, by simp [look], by simp [look], by simp, by simp, by simp, by simp,
      by simp, fun _ _ _ _ _ _ _ w => (nomatch w.1)⟩, fun _ _ _ _ _ w => (nomatch w.1), rfl,
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, rfl, by simp [kindAt, makers], rfl, by simp, by simp [Car],
      by simp [makers]⟩
  have h1 := run_le (nk := nk) (cm := cm) hK hγ n m ct [] {} { cd := cd } {} 0 0 m nc n H hm hc hn (by omega) (by omega)
  have h2 : VR cd nk cm T [] ({}, {}) ≤ U {} { cd := cd } {} (VR cd nk cm T []) := by
    show _ ≤ (Dist.pure _).E _
    rw [E_pure]
    exact Vg_ge (Fn_VR T []) ⟨by simp, by simp, by simp⟩
      ⟨rfl, fun _ => rfl, by simp, fun _ _ _ => rfl, rfl, fun x => by
        split
        · rename_i t; exact (ent_none rfl (tree_not_vk t) (by simp)).symm
        · rfl, fun _ => rfl, rfl, rfl, rfl⟩
  have h3 : (T.out (fair cd (boxJSys K cd nk cm false))).Pr id = VR cd nk cm T [] ({}, {}) := by
    simp only [Dist.Pr, Prog.out, fair, boxJSys, over, kemSys, E_map, E_bind, E_pure, VR, id]
  have h4 : (T'.out (fair cd (boxISys K cd nk cm true false))).Pr id = VI cd nk cm T' [] ({}, {}) := by
    simp only [Dist.Pr, Prog.out, fair, boxISys, over, kemSys, E_map, E_bind, E_pure, VI, id]
  refine Rat.le_trans (Rat.add_le_add_right.2 (hopJ K cd nk cm false T).1) ?_
  rw [h3, h4]
  refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.le_trans h2 h1)) ?_
  rw [Rat.add_assoc]; exact Rat.add_le_add_left.2 (δBox_ge' hγ nc m n)
end E2E.RO
