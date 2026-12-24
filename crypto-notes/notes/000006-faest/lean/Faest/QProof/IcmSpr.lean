import Faest.QProof.IcmSprOff
import Faest.QProof.IcmSprPlant
/-! The theorem `QIdealSPR`. -/
namespace Faest.QI.Spr
open Prog hiding pure bind
open Ideal Ideal.Spr Ctx SimBad
variable {C : Ctx} {H : Fn C.P.M} {d : Nat}

noncomputable def V (H : Fn C.P.M) (X : QProg C.SprSig C.P.M d (Out C)) (l : List (SprCall C)) (ψ : QState d)
    (K : Out C × List (SprCall C) → QState d → Rat) : Rat := (X.simulate C.sprOracles (fun _ _ => none) l).runK H ψ K

theorem ev_new (mu δ) (l : List (SprCall C)) (F) : (C.sprOracles (.new mu δ) l).ev H F =
    avg fun p => avg fun v : Vector C.Key (C.revealed δ).length => F ((p, v.toList), ⟨mu, δ, p, v.toList⟩ :: l) := by
  simp only [sprOracles, sprAnswer, bind_eq, pure_eq, ev_bind, ev_bits, ev_vec_bits, ev_pure]

theorem qsim_conv {α} (E : C.Ciph) (X : QProg C.SprSig C.P.M d α) (l : List (SprCall C)) :
    (X.lift (C.sprAsk E)).simulate (C.withE E).sprOracles (fun _ _ => none) (l.map (conv E)) =
      (X.simulate C.sprOracles (fun _ _ => none) l).bind fun r => .pure (r.1, r.2.map (conv E)) := by
  induction X generalizing l with
  | pure a => rfl
  | unif n k ih => simp only [QProg.lift, QProg.simulate, QProg.bind, ih]
  | gate U h k ih => simp only [QProg.lift, QProg.simulate, QProg.bind, ih]
  | measure b k ih => simp only [QProg.lift, QProg.simulate, QProg.bind, ih]
  | qquery x put h k ih => simp only [QProg.lift, QProg.simulate, QProg.bind, ih]
  | query q k ih =>
    have e := sim_conv E (ask (S := C.SprSig) q) l
    simp only [QProg.lift, QProg.simulate_bind, QProg.simulate_ofProg, QProg.simulate, QProg.bind_assoc]
    have e1 : (ask (S := C.SprSig) q).lift (C.sprAsk E) = C.sprAsk E q := by
      simp [ask, lift]
    rw [e1, simulate_ask] at e
    rw [e, QProg.ofProg_bind, QProg.bind_assoc]
    simp only [QProg.ofProg, QProg.pure_bind, ih]

/-- The winning weight. -/
noncomputable def KW (H : Fn C.P.M) (E : C.Ciph) : Out C × List (SprCall C) → QState d → Rat :=
  fun r χ => ind (Win E ((h4 H (r.1.1.ivpre, r.1.1.mu)).setWidth 128) r.1 r.2) * qnorm χ

theorem icm_large {κ n m : Nat} (P : Cipher κ n → QProg (RO m) m d Bool) (g : Fn m → Cipher κ n → Rat)
    (h : ∀ H E, (P E).run H (qinit d) b2r = g H E) :
    ∃ N, ∀ L, Covers L N → icm (fun E => probQROM (P E)) = E0 L fun H => icm (g H) := by
  obtain ⟨N, hN⟩ := expect_large (idealCipher κ n) P
  exact ⟨N, fun L hL => (hN L hL).trans (by simp only [h]; rfl)⟩

theorem adv_eq (B : C.Ciph → QProg C.SprSig C.P.M d (Out C)) : ∃ N, ∀ L, Covers L N →
    C.qsprIdeal B = E0 L fun H => icm fun E => V H (B E) [] (qinit d) (KW H E) := by
  unfold qsprIdeal advQSPR
  refine icm_large (m := C.P.M) (d := d) _ _ fun H E => ?_
  have e := qsim_conv E (B E) []
  rw [List.map_nil] at e
  rw [run_bind, QProg.simulate_bind, e, runK_bind, runK_bind, V]
  congr 1; funext r χ
  simp only [QProg.simulate, QProg.runK_pure, run_ofProg, bind_eq, pure_eq, ev_bind, ev_pure, KW]
  congr 1
  have hb (x : Bool) : b2r x = ind (x = true) := by cases x <;> simp [b2r, ind_true, ind_false]
  refine ((C.withE E).ev_hash H _ _ _ _).trans ((hb _).trans (ind_congr ?_))
  simp only [Win, Bool.and_eq_true, List.contains_iff_mem, and_assoc]
  refine and_congr ?_ Iff.rfl
  refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
  obtain ⟨c, hc, q⟩ := List.mem_map.1 h
  obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := r
  cases q; exact hc

theorem V_one (X : QProg C.SprSig C.P.M d (Out C)) (E) : V H X [] (qinit d) (KW H E) ≤ 1 := by
  refine Rat.le_trans (runK_le_mul H _ (c := 1) (by decide) (fun a ψ => ?_) _) (by rw [Rat.one_mul]; exact qn_qinit)
  exact Rat.mul_le_mul_of_nonneg_right (ind_le_one _) (H3.qn_nonneg _)

theorem V_win (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (X : QProg C.SprSig C.P.M d (Out C)) (E ψ) :
    V H X [] ψ (KW H E) ≤ V H X [] ψ fun r χ => lsum r.2 (act (h4 H) · fun x => Ideal.Spr.touch [] r.1.2.2 x E) * qnorm χ := by
  refine runK_mono_on (QProg.allH_simulate (I := fun l : List (SprCall C) => ∀ c ∈ l, c.nodes.length = (C.revealed c.δ).length)
    (fun q s hs => ?_) X (by simp)) (fun r χ hr => ?_) ψ
  · refine All.allH ?_ H
    cases q with
    | ro q => exact fun _ => hs
    | new mu δ =>
      simp only [sprOracles, sprAnswer, bind_eq, pure_eq, bind_assoc', pure_bind']
      refine all_bind.2 (all_of_forall (fun p => all_bind.2 (all_of_forall (fun v c hc => ?_) _)) _)
      rcases List.mem_cons.1 hc with rfl | hc
      · simp
      · exact hs c hc
  · exact Rat.mul_le_mul_of_nonneg_right (win_le hP h2 hr [] r.1 E) (H3.qn_nonneg _)

/-- Each call adds at most `K` times the average weight. -/
theorem V_pot {K : Nat} (hH : ¬FatK K (h4 H)) {F : Tgt C → Rat} (hF : ∀ x, 0 ≤ F x) (X : QProg C.SprSig C.P.M d (Out C)) :
    ∀ (n : Nat) l ψ, X.AtMost C.isSprNew (fun _ => false) n →
    V H X l ψ (fun r χ => lsum r.2 (act (h4 H) · F) * qnorm χ) ≤ (lsum l (act (h4 H) · F) + n * (K * virt F)) * qnorm ψ := by
  have hv : 0 ≤ (K : Rat) * virt F := Rat.mul_nonneg Rat.natCast_nonneg (virt_nonneg hF)
  have nn (n : Nat) (l : List (SprCall C)) : 0 ≤ lsum l (act (h4 H) · F) + n * (K * virt F) :=
    Rat.add_nonneg (lsum_nonneg fun s _ => act_nonneg hF s) (Rat.mul_nonneg Rat.natCast_nonneg hv)
  unfold V
  induction X with
  | pure a =>
    intro n l ψ _
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hv) (H3.qn_nonneg ψ)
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
    simp only [QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h
    rw [runK_sim_qquery, ← H3.qn_put hk (ovr (fun _ => none) H) ψ]
    exact ih n l _ h
  | query q k ih =>
    intro n l ψ h
    rw [runK_sim_query]
    cases q with
    | ro q => exact ih _ n l ψ (h _)
    | new mu δ =>
      obtain ⟨h1, h⟩ : 1 ≤ n ∧ ∀ r, (k r).AtMost C.isSprNew (fun _ => false) (n - 1) := h
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [ev_new]
      refine Rat.le_trans (avg_mono fun p => avg_mono fun v => ih _ n _ ψ (h _)) ?_
      have a := Rat.mul_le_mul_of_nonneg_right (act_le hH mu δ hF) (H3.qn_nonneg ψ)
      simp only [lsum, avg_mul_right, avg_add, avg_const, Rat.natCast_add]
      simp; grind

theorem icm_virt (hP : ParamsOK C.P) {F : Tgt C → C.Ciph → Rat} {c : Rat}
    (h : ∀ x, Good C x.n → cexp [] (F x) ≤ c) : icm (fun E => virt fun x => F x E) ≤ (pairs C).length * c := by
  rw [← cexp_nil]
  simp only [virt, cexp_lsum, cexp_avg]
  exact lsum_le_length_mul fun pr hpr => avg_le fun v => avg_le fun k => h _ (good_pairs hP hpr)

theorem icm_pot (hP : ParamsOK C.P) {K qs : Nat} (hH : ¬FatK K (h4 H)) {F : Tgt C → C.Ciph → Rat} (hF : ∀ x E, 0 ≤ F x E)
    {c : Rat} (h : ∀ x, Good C x.n → cexp [] (F x) ≤ c) {B : C.Ciph → QProg C.SprSig C.P.M d (Out C)}
    (hq : ∀ E, (B E).AtMost C.isSprNew (fun _ => false) qs) :
    icm (fun E => V H (B E) [] (qinit d) fun r χ => lsum r.2 (act (h4 H) · (F · E)) * qnorm χ) ≤
      qs * K * (pairs C).length * c := by
  refine Rat.le_trans (expect_mono (g := fun E => qs * K * virt fun x => F x E) _ fun E => ?_) ?_
  · refine Rat.le_trans (V_pot hH (hF · E) _ qs [] _ (hq E)) ?_
    have := Rat.mul_le_mul_of_nonneg_left (qn_qinit (d := d)) (Rat.mul_nonneg (Rat.natCast_nonneg (a := qs))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (virt_nonneg (hF · E))))
    simp only [lsum]; grind
  · rw [expect_mul_left, Rat.mul_assoc _ _ c]
    exact Rat.mul_le_mul_of_nonneg_left (icm_virt hP h) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)

theorem fixed_all (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (hm : mm C < 2 ^ 128) {K qs : Nat}
    (hH : ¬FatK K (h4 H)) {B : C.Ciph → QProg C.SprSig C.P.M d (Out C)}
    (hq : ∀ E, (B E).AtMost C.isSprNew (fun _ => false) qs) :
    icm (fun E => V H (B E) [] (qinit d) (KW H E)) ≤ qs * K * (pairs C).length * (cc C * (2 ^ C.P.lam + C.D)) := by
  refine Rat.le_trans (expect_mono _ fun E => Rat.le_trans (V_win hP h2 _ E _) (runK_mono _ _ (fun r χ =>
    Rat.mul_le_mul_of_nonneg_right (lsum_mono fun s _ => lsum_mono fun pr _ =>
      Rat.mul_le_mul_of_nonneg_left (touch_full _ _ _) (ind_nonneg _)) (H3.qn_nonneg _)) _))
    (icm_pot hP hH full_nonneg (fun x hx => ?_) hq)
  have a := lsum_le_length_mul (l := (Enum.elems : List C.Key)) fun k _ => off_le hP hm WF.nil hx (k' := k) (by simp)
  have b := on_le hP hm hx
  rw [show (Enum.elems : List C.Key).length = 2 ^ C.P.lam from card_bitVec _, Rat.natCast_pow] at a
  unfold Ideal.Spr.full
  rw [cexp_add, cexp_lsum]
  simp only [Rat.natCast_ofNat] at a
  grind

theorem fix_spr : (fun q s => fixH H (C.sprOracles q s)) = hSpr H := by
  funext q s
  cases q with
  | ro q => rfl
  | new mu δ =>
    simp only [fixH, sprOracles, sprAnswer, hSpr, bind_eq, pure_eq, lift_bind, lift_bits, bind_assoc', pure_bind',
      lift_vec', lift_pure]

theorem runC_lsum {S : Sig} {σ α ι : Type} {κ n m : Nat} {H : Fn m} {h : Handler S Sig.empty σ} {Gc Gq : Orc σ κ n}
    (l : List ι) (K : ι → α → σ → QState d → Rat) (B : CP S κ n m d α) (s ψ) :
    runC H h Gc Gq B s ψ (fun a s χ => lsum l fun i => K i a s χ) = lsum l fun i => runC H h Gc Gq B s ψ (K i) := by
  induction l with
  | nil =>
    have := runC_mul_left (H := H) (h := h) (Gc := Gc) (Gq := Gq) 0 (fun _ _ _ => 0) B s ψ
    simpa [lsum] using this
  | cons a l ih => simp only [lsum, runC_add, ih]

theorem icm_off (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) (hff : 1 ≤ cc C * ff (2 ^ 128) (nb C)) {K qs p c : Nat}
    (hH : ¬FatK K (h4 H)) {B : C.QAdv C.SprSig d (Out C)} (hB : B.Calls p c) (hq : B.Asks C.isSprNew qs)
    {η : Rat} (hη : 0 < η) :
    icm (fun E => V H (B.given E) [] (qinit d) fun r χ =>
      lsum r.2 (act (h4 H) · fun x => ind (Off x E r.1.2.2)) * qnorm χ) ≤
      qs * K * (pairs C).length * (cc C * ((1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p))) := by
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
    plant_le hH pr (f := fun x o => ind (Off x E o.2.2)) (fun _ _ => ind_nonneg _) E hq _) ?_
  simp only [expect_lsum, expect_avg_comm]
  have key (pr) (hpr : pr ∈ pairs C) (j v k i) := off_le_q (H := H) hP hm hff (x := ⟨v, k, pr.1, pr.2⟩)
    (good_pairs hP hpr) (hPlant H pr.1 v k i) hB (.inl j) (· = .inr true) hη
  unfold icm at key
  refine Rat.le_trans (lsum_le_length_mul fun pr hpr => lsum_le_length_mul fun j _ => avg_le fun v => avg_le fun k =>
    lsum_le_length_mul fun i _ => key pr hpr j v k i) ?_
  simp only [List.length_range]
  grind

theorem given_asks {S : Sig} {κ n m : Nat} {α : Type} {P : S.Q → Bool} (E : Cipher κ n) (B : CP S κ n m d α) :
    ∀ j, B.Asks P j → (B.given E).AtMost P (fun _ => false) j := by
  unfold QProg.Asks
  induction B with
  | pure a => exact fun _ _ => trivial
  | unif _ k ih => exact fun j h i => ih i j (h i)
  | gate _ _ k ih => exact ih
  | measure _ k ih => exact fun j h i => ih i j (h i)
  | qquery x put hk k ih =>
    intro j h
    simp only [QProg.given, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h ⊢
    exact ih j h
  | query q k ih =>
    intro j h
    cases q with
    | call c => exact ih _ j (h _)
    | super u => exact ih _ j (h _)
    | ask q =>
      simp only [QProg.given, QProg.AtMost] at h ⊢
      split at h
      · rw [ite_eq_left ‹_›]; exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
      · rw [ite_eq_right ‹_›]; exact fun r => ih r _ (h r)

theorem fixed_le (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (hm : mm C < 2 ^ 128)
    (hff : 1 ≤ cc C * ff (2 ^ 128) (nb C)) {K qs p c : Nat} (hH : ¬FatK K (h4 H)) {B : C.QAdv C.SprSig d (Out C)}
    (hB : B.Calls p c) (hq : B.Asks C.isSprNew qs) {η : Rat} (hη : 0 < η) :
    icm (fun E => V H (B.given E) [] (qinit d) (KW H E)) ≤
      qs * K * (pairs C).length * (cc C * ((1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p) + C.D)) := by
  have a := icm_off hP hm hff hH hB hq hη
  have b := icm_pot hP hH (F := fun x E => ind (On x E)) (fun _ _ => ind_nonneg _) (fun x hx => on_le hP hm hx)
    fun E => given_asks E B qs hq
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

theorem spr_le (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) (B : C.Ciph → QProg C.SprSig C.P.M d (Out C)) (K qs : Nat)
    {a : Rat} (ha : 0 ≤ a) (h : ∀ H, ¬FatK K (h4 H) →
      icm (fun E => V H (B E) [] (qinit d) (KW H E)) ≤ qs * K * (pairs C).length * (cc C * a)) :
    C.qsprIdeal B ≤ C.deltaK K + K * qs * (2 * C.P.L * C.D) * (cc C * a) := by
  obtain ⟨N, hN⟩ := adv_eq B
  obtain ⟨L, -, hL⟩ := exists_covers (N + (128 + 2 * C.P.lam))
  have n1 := Rat.mul_nonneg (cc_nonneg hm) ha
  have n2 : (qs : Rat) * K * (pairs C).length * (cc C * a) ≤ K * qs * (2 * C.P.L * C.D) * (cc C * a) := by
    have := Levels.cast (Nat.mul_le_mul_left (qs * K) (pairs_length hP))
    refine Rat.mul_le_mul_of_nonneg_right ?_ n1
    simp only [Rat.natCast_mul, Rat.natCast_ofNat] at this
    grind
  have n3 : 0 ≤ (qs : Rat) * K * (pairs C).length * (cc C * a) := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg) n1
  rw [hN L (hL.mono (by omega))]
  refine Rat.le_trans (Es_mono (g := fun H => ind (FatK K (h4 H)) + K * qs * (2 * C.P.L * C.D) * (cc C * a)) fun H => ?_) ?_
  · by_cases hH : FatK K (h4 H)
    · have : icm (fun E => V H (B E) [] (qinit d) (KW H E)) ≤ 1 := expect_le _ fun E => V_one _ E
      rw [ind_true hH]; grind
    · rw [ind_false hH, Rat.zero_add]; exact Rat.le_trans (h H hH) n2
  · rw [Es_add]
    refine Levels.add ?_ (Es_le fun _ => Rat.le_refl)
    have := Es_enc (enc4_inj (C := C)) (L := L) (fun x => hL _ (by simp [enc4, zH4, toBits_length]))
      (fun G => ind (FatK K G)) fun _ => 0
    exact Rat.le_trans (Std.le_of_eq this) (avg_fatK hP K)

def QNums (C : Ctx) : Prop :=
  1 ≤ cc C * ff (2 ^ 128) (nb C) ∧ C.deltaK (C.P.lam - 1) ≤ 1 / 2 ^ C.P.lam ∧
    (C.P.lam - 1 : Nat) * (cc C * (2 ^ C.P.lam + C.D)) ≤ C.P.lam / 2 ^ C.P.lam

instance : Decidable (QNums C) := by unfold QNums; infer_instance

theorem qnums (s T b) : QNums (faest s T b) := by
  show QNums (faest s (Levels.T0 _) false)
  clear T; cases s <;> decide +kernel

end Faest.QI.Spr

namespace Faest
open QI.Spr Ideal.Spr

theorem qIdealSPR : QIdealSPR := fun s T b d qs K => by
  obtain ⟨h2, hm, -⟩ := nums s T b
  obtain ⟨hff, hd, hc⟩ := qnums s T b
  have hP : Ctx.ParamsOK (faest s T b).P := s.paramsOK
  generalize faest s T b = C at *
  have e (K : Nat) (x : Rat) : (K : Rat) * qs * (2 * C.P.L * C.D) * (cc C * (x + C.D)) = K * qs * (2 * C.P.L * C.D) * (x + C.D) /
      (2 ^ 128 - (C.D + 1) * (Ctx.nblk (2 * C.P.lam) : Nat)) ^ Ctx.nblk (2 * C.P.lam) := by
    simp only [cc, mm, nb, Rat.div_def, Rat.natCast_mul, Rat.natCast_add]
    grind
  have n2 : (0 : Rat) ≤ 2 ^ C.P.lam + C.D := Rat.add_nonneg (Rat.pow_nonneg (by decide)) Rat.natCast_nonneg
  refine ⟨fun B p c η hη hB hq => ?_, fun B hq => ⟨?_, ?_⟩⟩
  · dsimp only
    rw [← e]
    refine QI.Spr.spr_le hP hm _ K qs ?_ fun H hH => QI.Spr.fixed_le hP h2 hm hff hH hB hq hη
    have := one_div_pos hη
    have a : (0 : Rat) ≤ c := Rat.natCast_nonneg
    have a' : (0 : Rat) ≤ C.D := Rat.natCast_nonneg
    have b1 := Rat.mul_nonneg (show 0 ≤ 1 + η by grind) (show (0 : Rat) ≤ c + 1 by grind)
    have b2 := Rat.mul_nonneg (show 0 ≤ 1 + 1 / η by grind) (sq_pos (p : Rat))
    grind
  · dsimp only
    rw [← e]
    exact QI.Spr.spr_le hP hm _ K qs n2 fun H hH => QI.Spr.fixed_all hP h2 hm hH hq
  · refine Rat.le_trans (QI.Spr.spr_le hP hm _ (C.P.lam - 1) qs n2 fun H hH => QI.Spr.fixed_all hP h2 hm hH hq) ?_
    have := Rat.mul_le_mul_of_nonneg_left hc (Rat.natCast_nonneg (a := 2 * C.P.L * C.D * qs))
    simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat, Rat.div_def] at *
    grind

end Faest
