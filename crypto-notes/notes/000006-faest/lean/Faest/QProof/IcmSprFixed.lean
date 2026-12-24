import Faest.QProof.IcmSpr
import Faest.Spec.QIdealSanity
/-! A4 when the opened vectors are fixed before the game. -/
namespace Faest.QI.Spr
open Prog hiding pure bind
open Ideal Ideal.Spr Ctx SimBad
variable {C : Ctx} {H : Fn C.P.M} {d : Nat}

theorem ancs_one (δ : C.Chal) (β : Nat) :
    lsum (ancs β) (fun α => ind (α ∈ C.revealed δ)) ≤ ind (C.hidden δ β = false) := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    rw [ancs]; split
    · exact ind_nonneg _
    · have h := ih ((β - 1) / 2) (by omega)
      rw [lsum]
      by_cases e : β ∈ C.revealed δ
      · obtain ⟨-, -, h1, h2⟩ := (mem_revealed _ _).1 e
        rw [ind_false (p := C.hidden δ ((β - 1) / 2) = false) (by simp [h2])] at h
        rw [ind_true e, ind_true h1]; grind
      · rw [ind_false e, Rat.zero_add]
        by_cases hb : C.hidden δ β = true
        · exact Rat.le_trans h (ind_mono fun q => by rw [hidden_parent hb] at q; cases q)
        · rw [ind_true (p := C.hidden δ β = false) (by simpa using hb)]; exact Rat.le_trans h (ind_le_one _)

theorem pairs_on (hP : ParamsOK C.P) (δ : C.Chal) :
    lsum (pairs C) (fun pr => ind (pr.1 ∈ C.revealed δ)) ≤ 2 * C.P.L := by
  have h : C.tweaked.length ≤ 2 * C.P.L := by
    have := Params.sum_N hP
    simp only [tweaked, List.length_append, List.length_map, List.length_range, List.length_flatMap]
    have e : (List.map (fun a => C.P.N a) (List.range C.P.tau)).sum = C.P.L := this
    omega
  rw [pairs, lsum_flatMap]
  refine Rat.le_trans (lsum_le_length_mul (c := 1) fun n _ => ?_) ?_
  · rw [lsum_map]; exact Rat.le_trans (ancs_one δ n.1) (ind_le_one _)
  · have := Levels.cast h
    simp only [Rat.natCast_mul, Rat.natCast_ofNat] at this
    grind

theorem pairs_le (hP : ParamsOK C.P) (δ : C.Chal) {g : Nat × Nat × Nat → Rat} {c : Rat} (hc : 0 ≤ c)
    (h : ∀ pr ∈ pairs C, g pr ≤ c) : lsum (pairs C) (fun pr => ind (pr.1 ∈ C.revealed δ) * g pr) ≤ 2 * C.P.L * c := by
  refine Rat.le_trans (lsum_mono fun pr e => Rat.mul_le_mul_of_nonneg_left (h pr e) (ind_nonneg _)) ?_
  rw [lsum_mul_right]
  exact Rat.mul_le_mul_of_nonneg_right (pairs_on hP δ) hc

noncomputable def virtOn (δ : C.Chal) (F : Tgt C → Rat) : Rat := virt fun x => ind (x.α ∈ C.revealed δ) * F x

theorem act_on {K : Nat} (hH : ¬FatK K (h4 H)) (mu δ) {F : Tgt C → Rat} (hF : ∀ x, 0 ≤ F x) :
    (avg fun p => avg fun v : Vector C.Key (C.revealed δ).length => act (h4 H) ⟨mu, δ, p, v.toList⟩ F) ≤ K * virtOn δ F := by
  refine Rat.le_trans (avg_mono fun p => avg_mono fun v => lsum_mono fun pr _ => ?_)
    (act_le hH mu δ fun x => Rat.mul_nonneg (ind_nonneg _) (hF x))
  by_cases e : pr.1 ∈ C.revealed δ
  · simp only [tgt, ind_true e, Rat.one_mul, Rat.le_refl]
  · simp only [ind_false e, Rat.zero_mul, Rat.le_refl]

theorem V_on {K : Nat} (hH : ¬FatK K (h4 H)) {F : Tgt C → Rat} (hF : ∀ x, 0 ≤ F x) (X : QProg C.SprSig C.P.M d (Out C)) :
    ∀ δs l ψ, C.Follows X δs → V H X l ψ (fun r χ => lsum r.2 (act (h4 H) · F) * qnorm χ) ≤
      (lsum l (act (h4 H) · F) + lsum δs fun δ => K * virtOn δ F) * qnorm ψ := by
  have hv (δs : List C.Chal) : 0 ≤ lsum δs fun δ => K * virtOn δ F := lsum_nonneg fun _ _ =>
    Rat.mul_nonneg Rat.natCast_nonneg (virt_nonneg fun x => Rat.mul_nonneg (ind_nonneg _) (hF x))
  have nn (δs : List C.Chal) (l : List (SprCall C)) := Rat.add_nonneg (lsum_nonneg (l := l) fun s _ => act_nonneg (H := h4 H) hF s) (hv δs)
  unfold V
  induction X with
  | pure a =>
    intro n l ψ _
    have := Rat.mul_nonneg (hv n) (H3.qn_nonneg ψ)
    rw [runK_sim_pure]; grind
  | unif j k ih => exact fun n l ψ h => by rw [runK_sim_unif]; exact avg_le fun i => ih i n l ψ (h i)
  | gate U hU k ih =>
    exact fun n l ψ h => Rat.le_trans (ih n l _ h) (Rat.mul_le_mul_of_nonneg_left (hU ψ) (nn n l))
  | measure b k ih =>
    intro n l ψ h
    rw [runK_sim_measure, ← H3.qn_cut b ψ, Rat.mul_add]
    exact Levels.add (ih true n l _ (h true)) (ih false n l _ (h false))
  | qquery x put hk k ih =>
    intro n l ψ h
    rw [runK_sim_qquery, ← H3.qn_put hk (ovr (fun _ => none) H) ψ]
    exact ih n l _ h
  | query q k ih =>
    intro n l ψ h
    rw [runK_sim_query]
    cases q with
    | ro q => exact ih _ n l ψ (h _)
    | new mu δ =>
      obtain ⟨h1, h⟩ := h
      obtain ⟨n, rfl⟩ : ∃ t, n = δ :: t := by cases n <;> simp_all
      rw [ev_new]
      refine Rat.le_trans (avg_mono fun p => avg_mono fun v => ih _ n _ ψ (h _)) ?_
      have a := Rat.mul_le_mul_of_nonneg_right (act_on hH mu δ hF) (H3.qn_nonneg ψ)
      simp only [lsum, avg_mul_right, avg_add, avg_const]
      grind

theorem icm_on (hP : ParamsOK C.P) {K : Nat} {δs} (hH : ¬FatK K (h4 H)) {F : Tgt C → C.Ciph → Rat} (hF : ∀ x E, 0 ≤ F x E)
    {c : Rat} (hc : 0 ≤ c) (h : ∀ x, Good C x.n → cexp [] (F x) ≤ c) {B : C.Ciph → QProg C.SprSig C.P.M d (Out C)}
    (hq : ∀ E, C.Follows (B E) δs) :
    icm (fun E => V H (B E) [] (qinit d) fun r χ => lsum r.2 (act (h4 H) · (F · E)) * qnorm χ) ≤
      K * δs.length * (2 * C.P.L) * c := by
  refine Rat.le_trans (expect_mono (g := fun E => lsum δs fun δ => K * virtOn δ fun x => F x E) _ fun E => ?_) ?_
  · refine Rat.le_trans (V_on hH (hF · E) _ δs [] _ (hq E)) ?_
    have := Rat.mul_le_mul_of_nonneg_left (qn_qinit (d := d)) (lsum_nonneg (l := δs) fun δ _ =>
      Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (show 0 ≤ virtOn δ fun x => F x E from
        virt_nonneg fun x => Rat.mul_nonneg (ind_nonneg _) (hF x E)))
    simp only [lsum]; grind
  · rw [expect_lsum]
    refine Rat.le_trans (lsum_le_length_mul (c := K * (2 * C.P.L * c)) fun δ _ => ?_) (by grind)
    rw [expect_mul_left]
    refine Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg
    simp only [virtOn, virt, avg_mul_left, expect_lsum, expect_mul_left, expect_avg_comm]
    refine pairs_le hP δ hc fun pr e => avg_le fun v => avg_le fun k => ?_
    have := h ⟨v, k, pr.1, pr.2⟩ (good_pairs hP e)
    rwa [cexp_nil] at this

attribute [local irreducible] avg Prog.bits Prog.vec preimages

variable {E : C.Ciph} {K : Nat} {pr : Nat × Nat × Nat} {f : Tgt C → Out C → Rat}

theorem plant_on (hH : ¬FatK K (h4 H)) (hf : ∀ x o, 0 ≤ f x o) (B : C.QAdv C.SprSig d (Out C)) :
    ∀ δs, C.Follows (B.given E) δs → ∀ l ψ, runC H (hSpr H) (ans E) (ans E) B l ψ (fun o l χ =>
      lsum l (fun s => ind (pr.1 ∈ C.revealed s.δ) * f (tgt (h4 H) s pr) o) * qnorm χ) ≤
    lsum l (fun s => U E H B ψ fun o => ind (pr.1 ∈ C.revealed s.δ) * f (tgt (h4 H) s pr) o) +
      lsum (List.range δs.length) fun j => ind (pr.1 ∈ C.revealed (δs.getD j 0)) * PL H E K pr f B ψ j := by
  induction B with
  | pure a =>
    intro n _ l ψ
    have := lsum_nonneg (l := List.range n.length) fun j _ => Rat.mul_nonneg (ind_nonneg (pr.1 ∈ C.revealed (n.getD j 0)))
      (PL_nonneg (H := H) (E := E) (K := K) (pr := pr) hf (.pure a) ψ j)
    simp only [runC, U, lsum_mul_right]
    grind
  | unif m k ih =>
    intro n h l ψ
    have e : PL H E K pr f (.unif m k) ψ = fun j => avg fun i => PL H E K pr f (k i) ψ j := by
      funext j
      simp only [PL, runC, ← avg_lsum]
      rw [avg_congr fun _ => avg_comm _, avg_comm]
    simp only [runC, U, e, ← avg_mul_left, ← avg_lsum, ← avg_add]
    exact avg_mono fun i => ih i n (h i) l ψ
  | query q k ih =>
    intro n h l ψ
    rcases q with (q | ⟨mu, δ⟩) | c | u
    · exact ih (H q) n (h _) l ψ
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨n, rfl⟩ : ∃ t, n = δ :: t := by cases n <;> simp_all
      have h0 : (avg fun p => avg fun u : Vector C.Key (C.revealed δ).length => U E H (k (p, u.toList)) ψ fun o =>
          ind (pr.1 ∈ C.revealed δ) * f (tgt (h4 H) ⟨mu, δ, p, u.toList⟩ pr) o) ≤
          ind (pr.1 ∈ C.revealed δ) * PL H E K pr f (.query (.ask (.new mu δ)) k) ψ 0 := by
        by_cases e : pr.1 ∈ C.revealed δ
        · have := PL_zero (E := E) (pr := pr) hH hf mu δ k ψ
          rwa [← Rat.one_mul (PL ..), ← ind_true e] at this
        · simp only [U_mul]
          simp only [ind_false e, Rat.zero_mul, avg_zero, Rat.le_refl]
      rw [List.length_cons, H3.lsum_range_succ]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [lsum_congr fun j _ => congrArg (_ * ·) (PL_succ mu δ k ψ j)]
      simp only [runC, hSpr, expect_bind, expect_pure, expect_bits, (isUnif_bits _).vec _ _]
      refine Rat.le_trans (avg_mono fun p => avg_mono fun u => ih (p, u.toList) n (h2 _) _ ψ) ?_
      have e (g) : U E H (.query (.ask (.new mu δ)) k) ψ g =
          avg fun p => avg fun u : Vector C.Key (C.revealed δ).length => U E H (k (p, u.toList)) ψ g := by
        simp only [U, runC, hU, expect_bind, expect_pure, expect_bits, (isUnif_bits _).vec _ _]
      simp only [lsum, e, avg_add, avg_lsum, avg_mul_left]
      grind
    · exact ih _ n h l ψ
    · exact ih () n h l _
  | gate U hU k ih => intro n h l ψ; exact ih n h l _
  | measure b k ih =>
    intro n h l ψ
    have e : PL H E K pr f (.measure b k) ψ =
        fun j => PL H E K pr f (k true) (cut b true ψ) j + PL H E K pr f (k false) (cut b false ψ) j := by
      funext j; simp only [PL, runC, lsum_add, avg_add]
    have h1 := ih true n (h _) l (cut b true ψ)
    have h2 := ih false n (h _) l (cut b false ψ)
    simp only [runC, U, e, Rat.mul_add, lsum_add] at *
    grind
  | qquery x put hk k ih => intro n h l ψ; exact ih n h l _

theorem off_on (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) (hff : 1 ≤ cc C * ff (2 ^ 128) (nb C)) {p c : Nat} {δs}
    (hH : ¬FatK K (h4 H)) {B : C.QAdv C.SprSig d (Out C)} (hB : B.Calls p c) (hq : ∀ E, C.Follows (B.given E) δs)
    {η : Rat} (hη : 0 < η) (ha : 0 ≤ (1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p)) :
    icm (fun E => V H (B.given E) [] (qinit d) fun r χ =>
      lsum r.2 (act (h4 H) · fun x => ind (Off x E r.1.2.2)) * qnorm χ) ≤
      K * δs.length * (2 * C.P.L) * (cc C * ((1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p))) := by
  have e (E : C.Ciph) : V H (B.given E) [] (qinit d) (fun r χ =>
      lsum r.2 (act (h4 H) · fun x => ind (Off x E r.1.2.2)) * qnorm χ) = lsum (pairs C) fun pr =>
      runC H (hSpr H) (ans E) (ans E) B [] (qinit d) (fun o l χ =>
        lsum l (fun s => ind (pr.1 ∈ C.revealed s.δ) * ind (Off (tgt (h4 H) s pr) E o.2.2)) * qnorm χ) := by
    rw [V, run_sim, fix_spr, ← runC_lsum]
    congr 1; funext o l χ
    rw [lsum_mul_right, ← lsum_comm]; rfl
  simp only [e]
  unfold icm
  refine Rat.le_trans (expect_mono _ fun E => lsum_mono fun pr _ =>
    plant_on (pr := pr) hH (f := fun x o => ind (Off x E o.2.2)) (fun _ _ => ind_nonneg _) B δs (hq E) [] _) ?_
  simp only [lsum, Rat.zero_add, PL, expect_lsum, expect_mul_left, expect_avg_comm]
  have key (pr) (hpr : pr ∈ pairs C) (j v k i) := off_le_q (H := H) hP hm hff (x := ⟨v, k, pr.1, pr.2⟩)
    (good_pairs hP hpr) (hPlant H pr.1 v k i) hB (.inl j) (· = .inr true) hη
  unfold icm at key
  rw [lsum_comm]
  refine Rat.le_trans (lsum_le_length_mul fun j _ => pairs_le hP _
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (cc_nonneg hm) ha)) fun pr hpr => avg_le fun v => avg_le fun k =>
    lsum_le_length_mul fun i _ => key pr hpr j v k i) ?_
  simp only [List.length_range]
  grind

theorem spr_of (hP : ParamsOK C.P) (B : C.Ciph → QProg C.SprSig C.P.M d (Out C)) (K : Nat) {a : Rat} (ha : 0 ≤ a)
    (h : ∀ H, ¬FatK K (h4 H) → icm (fun E => V H (B E) [] (qinit d) (KW H E)) ≤ a) : C.qsprIdeal B ≤ C.deltaK K + a := by
  obtain ⟨N, hN⟩ := adv_eq B
  obtain ⟨L, -, hL⟩ := exists_covers (N + (128 + 2 * C.P.lam))
  rw [hN L (hL.mono (by omega))]
  refine Rat.le_trans (Es_mono (g := fun H => ind (FatK K (h4 H)) + a) fun H => ?_) ?_
  · by_cases hH : FatK K (h4 H)
    · have : icm (fun E => V H (B E) [] (qinit d) (KW H E)) ≤ 1 := expect_le _ fun E => V_one _ E
      rw [ind_true hH]; grind
    · rw [ind_false hH, Rat.zero_add]; exact h H hH
  · rw [Es_add]
    refine Levels.add ?_ (Es_le fun _ => Rat.le_refl)
    have := Es_enc (enc4_inj (C := C)) (L := L) (fun x => hL _ (by simp [enc4, zH4, toBits_length]))
      (fun G => ind (FatK K G)) fun _ => 0
    exact Rat.le_trans (Std.le_of_eq this) (avg_fatK hP K)

theorem all_on (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (hm : mm C < 2 ^ 128) {δs}
    (hH : ¬FatK K (h4 H)) {B : C.Ciph → QProg C.SprSig C.P.M d (Out C)} (hq : ∀ E, C.Follows (B E) δs) :
    icm (fun E => V H (B E) [] (qinit d) (KW H E)) ≤ K * δs.length * (2 * C.P.L) * (cc C * (2 ^ C.P.lam + C.D)) := by
  refine Rat.le_trans (expect_mono _ fun E => Rat.le_trans (V_win hP h2 _ E _) (runK_mono _ _ (fun r χ =>
    Rat.mul_le_mul_of_nonneg_right (lsum_mono fun s _ => lsum_mono fun pr _ =>
      Rat.mul_le_mul_of_nonneg_left (touch_full _ _ _) (ind_nonneg _)) (H3.qn_nonneg _)) _))
    (icm_on hP hH full_nonneg (Rat.mul_nonneg (cc_nonneg hm)
      (Rat.add_nonneg (Rat.pow_nonneg (by decide)) Rat.natCast_nonneg)) (fun x hx => ?_) hq)
  have a := lsum_le_length_mul (l := (Enum.elems : List C.Key)) fun k _ => off_le hP hm WF.nil hx (k' := k) (by simp)
  have b := on_le hP hm hx
  rw [show (Enum.elems : List C.Key).length = 2 ^ C.P.lam from card_bitVec _, Rat.natCast_pow] at a
  unfold Ideal.Spr.full
  rw [cexp_add, cexp_lsum]
  simp only [Rat.natCast_ofNat] at a
  grind

theorem counted_on (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (hm : mm C < 2 ^ 128)
    (hff : 1 ≤ cc C * ff (2 ^ 128) (nb C)) {p c : Nat} {δs} (hH : ¬FatK K (h4 H)) {B : C.QAdv C.SprSig d (Out C)}
    (hB : B.Calls p c) (hq : ∀ E, C.Follows (B.given E) δs) {η : Rat} (hη : 0 < η)
    (ha : 0 ≤ (1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p)) :
    icm (fun E => V H (B.given E) [] (qinit d) (KW H E)) ≤
      K * δs.length * (2 * C.P.L) * (cc C * ((1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p) + C.D)) := by
  have a := off_on hP hm hff hH hB hq hη ha
  have b := icm_on hP hH (F := fun x E => ind (On x E)) (fun _ _ => ind_nonneg _)
    (by first | exact Rat.mul_nonneg (cc_nonneg hm) Rat.natCast_nonneg | exact Rat.mul_nonneg Rat.natCast_nonneg (cc_nonneg hm))
    (fun x hx => on_le hP hm hx) hq
  refine Rat.le_trans (expect_mono _ fun E => ?_) (Rat.le_trans (Std.le_of_eq (expect_add _ _ _))
    (Rat.le_trans (Levels.add a b) (by grind)))
  refine Rat.le_trans (V_win hP h2 _ E _) ?_
  rw [V, V, V, ← runK_add]
  refine runK_mono _ _ (fun r χ => ?_) _
  rw [← Rat.add_mul, ← lsum_add]
  refine Rat.mul_le_mul_of_nonneg_right (lsum_mono fun s _ => ?_) (H3.qn_nonneg _)
  rw [act, act, act, ← lsum_add]
  refine lsum_mono fun pr _ => ?_
  rw [← Rat.mul_add]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
  have h2 : ind ((∀ e ∈ ([] : Tab C.P.lam 128), e.k ≠ r.1.2.2) ∧ Off (tgt (h4 H) s pr) E r.1.2.2) ≤ _ := ind_mono fun h => h.2
  unfold Ideal.Spr.touch wgt
  rw [ind_false (p := ∃ e ∈ _, _) (by simp)]
  grind

end Faest.QI.Spr

namespace Faest
open QI.Spr Ideal.Spr

theorem qIdealSPRFixed : QIdealSPRFixed := fun s T b d δs K => by
  obtain ⟨h2, hm, -⟩ := nums s T b
  obtain ⟨hff, -⟩ := qnums s T b
  have hP : Ctx.ParamsOK (faest s T b).P := s.paramsOK
  generalize faest s T b = C at *
  have e (x : Rat) : (K : Rat) * δs.length * (2 * C.P.L) * (cc C * (x + C.D)) = K * δs.length * (2 * C.P.L) * (x + C.D) /
      (2 ^ 128 - (C.D + 1) * (Ctx.nblk (2 * C.P.lam) : Nat)) ^ Ctx.nblk (2 * C.P.lam) := by
    simp only [cc, mm, nb, Rat.div_def, Rat.natCast_mul, Rat.natCast_add]
    grind
  have nn {x : Rat} (h : 0 ≤ x) : 0 ≤ (K : Rat) * δs.length * (2 * C.P.L) * (cc C * (x + C.D)) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) (Rat.mul_nonneg (cc_nonneg hm) (Rat.add_nonneg h Rat.natCast_nonneg))
  refine ⟨fun B p c η hη hB hq => ?_, fun B hq => ?_⟩ <;> dsimp only <;> rw [← e]
  · have ha : 0 ≤ (1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p) := by
      have := one_div_pos hη
      have a : (0 : Rat) ≤ c := Rat.natCast_nonneg
      have b1 := Rat.mul_nonneg (show 0 ≤ 1 + η by grind) (show (0 : Rat) ≤ c + 1 by grind)
      have b2 := Rat.mul_nonneg (show 0 ≤ 1 + 1 / η by grind) (sq_pos (p : Rat))
      grind
    exact spr_of hP _ K (nn ha) fun H hH => counted_on hP h2 hm hff hH hB hq hη ha
  · exact spr_of hP _ K (nn (Rat.pow_nonneg (by decide))) fun H hH => all_on hP h2 hm hH hq

theorem followsSane : FollowsSane := fun s T b => by
  refine ⟨fun d α B => ?_, fun d α mu δ δ' δs B => ?_, fun _ _ => trivial, ?_⟩
  · generalize faest s T b = C at *
    induction B with
    | pure a => exact fun _ _ => trivial
    | unif _ k ih => exact fun l h i => ih i l (h i)
    | gate _ _ k ih => exact ih
    | measure _ k ih => exact fun l h i => ih i l (h i)
    | qquery x put hk k ih =>
      intro l h
      simp only [QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false]
      exact ih l h
    | query q k ih =>
      intro l h
      cases q with
      | ro q => exact fun r => ih r l (h r)
      | new mu δ =>
        obtain ⟨h1, h⟩ := h
        obtain ⟨t, rfl⟩ : ∃ t, l = δ :: t := by cases l <;> simp_all
        exact ⟨Nat.le_add_left .., fun r => ih r t (h r)⟩
  · exact ⟨fun h => ⟨Option.some.inj h.1, h.2 (0, [])⟩, fun h => ⟨congrArg some h.1, fun _ => h.2⟩⟩
  · show let C := faest s (Levels.T0 _) false; let b := Ctx.nblk (2 * C.P.lam)
      let K : Nat := if C.P.lam = 128 then 98 else if C.P.lam = 192 then 126 else 153
      C.deltaK K + K * 2 ^ 64 * (2 * C.P.L) * (2 ^ C.P.lam + C.D) / (2 ^ 128 - (C.D + 1) * b) ^ b <
        1 / 2 ^ (if C.P.lam = 128 then 41 else if C.P.lam = 192 then 104 else 167)
    clear T; cases s <;> decide +kernel

end Faest
