import Faest.Proof.IdealSprPot
import Faest.Proof.LevelsBase
/-! The theorem `IdealSPR`. -/
namespace Faest.Ideal.Spr
open Prog hiding pure bind
open Ctx SimBad
variable {C : Ctx} {H : D4 C → C.Ans} {K qs p : Nat}

abbrev Out (C : Ctx) := SprCall C × (Nat × Nat) × C.Key

def Win (E : C.Ciph) (iv : Block) (o : Out C) (l : List (SprCall C)) : Prop :=
  o.1 ∈ l ∧ o.2.1 ∈ C.tweaked ∧
    (C.withE E).secondPreimage iv o.1.δ ((C.withE E).openedKeys iv o.1.δ o.1.nodes) o.2.1 o.2.2 = true

theorem opened_desc (E : C.Ciph) (iv δ) {nodes : List C.Key}
    (hn : nodes.length = (C.revealed δ).length) {α} (hα : α ∈ C.revealed δ) (β : Nat) (hβ : β < 2 * C.P.L - 1)
    (h : isAnc α β = true) : ((C.withE E).openedKeys iv δ nodes).getD β 0 =
      (desc E iv α (nodes.getD ((C.revealed δ).idxOf α) 0) β).1 := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    rcases (isAnc_iff _ _).1 h with rfl | ⟨h1, h2⟩
    · have hi := List.idxOf_lt_length_of_mem hα
      have := openedKeys_revealed (C := C.withE E) iv δ nodes (t := (C.revealed δ).idxOf β) hi (by omega)
      rw [desc, ite_eq_left (Nat.le_refl _)]
      erw [List.getElem_idxOf] at this
      rw [this]; simp [hn, hi]
    · have hh : C.hidden δ ((β - 1) / 2) = false := by
        cases e : C.hidden δ ((β - 1) / 2)
        · rfl
        · have := hidden_of_isAnc h2 e
          rw [((mem_revealed δ α).1 hα).2.2.1] at this; cases this
      rw [openedKeys_child (C := C.withE E) iv δ nodes (by omega) hβ hh, ih _ (by omega) (by omega) h2, childKey, prg_eq]
      conv => rhs; rw [desc, ite_eq_right (by omega)]
      rfl

theorem win_le (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) {l : List (SprCall C)}
    (hl : ∀ c ∈ l, c.nodes.length = (C.revealed c.δ).length) (t) (o : Out C) (E : C.Ciph) :
    ind (Win E ((H (o.1.ivpre, o.1.mu)).setWidth 128) o l) ≤ lsum l (act H · fun x => touch t o.2.2 x E) := by
  have nn (x) : 0 ≤ touch t o.2.2 x E := Rat.add_nonneg (wgt_nonneg _ _ _) (ind_nonneg _)
  refine ind_le_of (lsum_nonneg fun s _ => act_nonneg nn s) ?_
  rintro ⟨h1, h3, h4⟩
  refine Rat.le_trans ?_ (le_lsum_of_mem (fun s _ => act_nonneg nn s) h1)
  simp only [secondPreimage, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at h4
  obtain ⟨⟨h4, h5⟩, h6⟩ := h4
  have hg := good_of_mem hP h3
  obtain ⟨α, hα, ha⟩ := exists_revealed_anc hP o.1.δ hg.2.1 h4
  have hm : (α, o.2.1) ∈ pairs C :=
    List.mem_flatMap.2 ⟨_, h3, List.mem_map.2 ⟨α, mem_ancs ((mem_revealed _ _).1 hα).1 ha, rfl⟩⟩
  refine Rat.le_trans ?_ (le_lsum_of_mem (fun s _ => Rat.mul_nonneg (ind_nonneg _) (nn _)) hm)
  rw [ind_true hα, Rat.one_mul]
  rw [opened_desc E _ _ (hl _ h1) hα _ hg.2.1 ha] at h5 h6
  rw [prg_eq, prg_eq] at h6
  have hs : Same (tgt H o.1 (α, o.2.1)) E o.2.2 := ⟨h5, join_inj' (b := nb C) (by simp [pts]) (by simp [pts]) (by
    rw [← h2]; exact h6)⟩
  by_cases hp : o.2.2 ∈ (desc E (tgt H o.1 (α, o.2.1)).iv α (tgt H o.1 (α, o.2.1)).k o.2.1.1).2
  · have := le_touch (t := t) (k := o.2.2) (x := tgt H o.1 (α, o.2.1)) (E := E) (P := False) False.elim
    rwa [ind_true (p := On _ _) ⟨_, hp, hs⟩, ind_false not_false, Rat.zero_add] at this
  · have := le_touch (t := t) (k := o.2.2) (x := tgt H o.1 (α, o.2.1)) (E := E) (P := True) fun _ => .inl ⟨hp, hs⟩
    have := ind_nonneg (On (tgt H o.1 (α, o.2.1)) E)
    rw [ind_true trivial] at *; grind

theorem final_le (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (hm : mm C < 2 ^ 128) (hK : 1 ≤ K) {s : St C} {n}
    (h : I qs s n) (o : Out C) :
    cexp s.2 (fun E => ind (Win E ((H (o.1.ivpre, o.1.mu)).setWidth 128) o s.1.1)) ≤
      Phi H K qs s + (qs * K * (pairs C).length : Nat) * cc C := by
  refine Rat.le_trans (cexp_mono fun E _ _ => win_le hP h2 h.2.2 s.2 o E) (Rat.le_trans ?_
    (Lam_add_le hP hK (by have := h.2.1; omega) (cc_nonneg hm) fun x hx => touch_le hP hm h.1 o.2.2 hx))
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := (qs - s.1.1.length) * K))
    (virt_nonneg (F := fun x => cexp s.2 (touch s.2 o.2.2 x)) fun x => cexp_nonneg fun E =>
      Rat.add_nonneg (wgt_nonneg _ _ _) (ind_nonneg _))
  simp only [Lam, act, cexp_lsum, cexp_mul_left]
  grind

theorem fixed_le (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (hm : mm C < 2 ^ 128) (hK : 1 ≤ K) (hH : ¬FatK K H)
    {B : C.Adv C.SprSig (Out C)} (hp : B.Calls p) (hq : B.Asks C.isSprNew qs) :
    icm (fun E => ((B.given E).simulate (hand H) ([], [])).expect fun r =>
      ind (Win E ((H (r.1.1.ivpre, r.1.1.mu)).setWidth 128) r.1 r.2.1)) ≤
      (qs * K * (pairs C).length : Nat) * cc C * (p + 1 + C.D) := by
  rw [← cexp_nil, lazy_eq (hand H) B _ WF.nil fun r E => ind (Win E ((H (r.1.1.ivpre, r.1.1.mu)).setWidth 128) r.1 r.2.1)]
  have hA : ∀ i, AtMost (cls C i) B (if i then p else qs) := fun i => by cases i; exact hq; exact hp
  have h0 : I qs ((([], []), []) : St C) fun i => if i then p else qs := ⟨WF.nil, by simp, by simp⟩
  have a := potential_simulate [true] (cls C) (fun _ => (qs * K * (pairs C).length : Nat) * cc C)
    (fun _ => Rat.mul_nonneg Rat.natCast_nonneg (cc_nonneg hm)) (I qs) (Phi H K qs) inv_step
    (phi_step hP hm hK hH) hA h0
  have b := expect_mono_on (budget_simulate (h := withLazy (hand H)) (cls C) (I qs) inv_step hA h0) fun r ⟨_, hr⟩ => final_le (H := H) hP h2 hm hK hr r.1
  have c := phi_init (H := H) (qs := qs) hP hm hK
  rw [expect_add, expect_const] at b
  simp only [lsum, ite_true] at a
  refine Rat.le_trans b ?_
  grind

theorem fixed_all (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (hm : mm C < 2 ^ 128) (hK : 1 ≤ K) (hH : ¬FatK K H)
    {B : C.Adv C.SprSig (Out C)} (hp : B.Calls p) (hq : B.Asks C.isSprNew qs) :
    icm (fun E => ((B.given E).simulate (hand H) ([], [])).expect fun r =>
      ind (Win E ((H (r.1.1.ivpre, r.1.1.mu)).setWidth 128) r.1 r.2.1)) ≤
      (qs * K * (pairs C).length : Nat) * cc C * ((2 ^ C.P.lam : Nat) + C.D) := by
  rw [← cexp_nil, lazy_eq (hand H) B _ WF.nil fun r E => ind (Win E ((H (r.1.1.ivpre, r.1.1.mu)).setWidth 128) r.1 r.2.1)]
  have hA : ∀ i, AtMost (cls C i) B (if i then p else qs) := fun i => by cases i; exact hq; exact hp
  have h0 : I qs ((([], []), []) : St C) fun i => if i then p else qs := ⟨WF.nil, by simp, by simp⟩
  have a := potential_simulate [] (cls C) (fun _ => 0) (fun _ => Rat.le_refl) (I qs) (Psi H K qs) inv_step
    (psi_step hH) hA h0
  have c := psi_init (H := H) (qs := qs) hP hm hK
  simp only [lsum] at a
  refine Rat.le_trans (expect_mono_on (g := fun r => Psi H K qs r.2)
    (budget_simulate (h := withLazy (hand H)) (cls C) (I qs) inv_step hA h0) fun r ⟨_, hr⟩ => ?_) (by grind)
  refine Rat.le_trans (cexp_mono (g := fun E => lsum r.2.1.1 (act H · fun x => full x E)) fun E _ _ =>
    Rat.le_trans (win_le hP h2 hr.2.2 [] r.1 E) (lsum_mono fun s _ => lsum_mono fun pr _ =>
      Rat.mul_le_mul_of_nonneg_left (touch_full _ _ _) (ind_nonneg _))) ?_
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := (qs - r.2.1.1.length) * K))
    (virt_nonneg (F := fun x => cexp r.2.2 (full x)) fun x => cexp_nonneg (full_nonneg x))
  simp only [Psi, Lam, act, cexp_lsum, cexp_mul_left]
  grind

def conv (E : C.Ciph) (c : SprCall C) : SprCall (C.withE E) := ⟨c.1, c.2, c.3, c.4⟩

theorem sim_conv {α} (E : C.Ciph) (X : Prog C.SprSig α) (l : List (SprCall C)) :
    (X.lift (C.sprAsk E)).simulate (C.withE E).sprOracles (l.map (conv E)) =
      (X.simulate C.sprOracles l).bind fun r => .pure (r.1, r.2.map (conv E)) := by
  induction X generalizing l with
  | pure a => rfl
  | unif n k ih => simp [ih]
  | query q k ih =>
    cases q
    · simp only [lift_query, sprAsk, simulate_bind, simulate_query, bind_assoc']
      erw [simulate_ask]
      simp only [sprOracles, bind_assoc', pure_bind', ih]
      rfl
    · simp only [lift_query, sprAsk, simulate_bind, simulate_query, bind_assoc']
      erw [simulate_ask]
      simp only [sprOracles, bind_assoc', pure_bind', ← ih]
      rfl

theorem wp_iv (ivpre mu) (c : Cache C.P.M) (f : Block → Rat) :
    wp (C.hash .H4 (C.zH4 ivpre mu) 128) c (fun r => f r.1) =
      avgFun (enc4 C) c fun H => f ((H (ivpre, mu)).setWidth 128) := by
  rw [Ctx.hash, wp_bind]
  cases h : c.lookup (enc4 C (ivpre, mu)) with
  | some a =>
    erw [wp_ask_hit h]
    rw [wp_pure, avgFun_congr (g := fun _ => f (a.setWidth 128)) fun H hH => by rw [hH _ _ h], avgFun_const]
  | none =>
    erw [wp_ask_miss h]
    rw [← avgFun_cons_enc enc4_inj h fun a _ => f (a.setWidth 128)]
    simp

theorem adv_eq (B : C.Adv C.SprSig (Out C)) : C.sprIdeal B = avg fun H : D4 C → C.Ans =>
    icm fun E => ((B.given E).simulate (hand H) ([], [])).expect fun r =>
      ind (Win E ((H (r.1.1.ivpre, r.1.1.mu)).setWidth 128) r.1 r.2.1) := by
  unfold icm
  rw [← expect_avg_comm, sprIdeal, icm]
  congr 1; funext E
  have e := sim_conv E (B.given E) []
  rw [List.map_nil] at e
  rw [advSPR, probROM_eq]
  simp only [bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind', e]
  have w := wp_avgFun enc4_inj ((B.given E).simulate C.sprOracles []) [] fun r H =>
    ind (Win E ((H (r.1.1.1.ivpre, r.1.1.1.mu)).setWidth 128) r.1.1 r.1.2)
  rw [avgFun_nil] at w
  simp only [simulate_simulate, expect_bind, expect_pure] at w
  refine Eq.trans ?_ w
  erw [wp_bind]
  congr 1; funext r
  rw [← wp_iv r.1.1.1.ivpre r.1.1.1.mu r.2 fun iv => ind (Win E iv r.1.1 r.1.2)]
  erw [wp_bind]
  congr 1; funext z
  rw [wp_pure]
  refine ind_congr ?_
  simp only [Win, Bool.and_eq_true, List.contains_iff_mem, and_assoc]
  refine and_congr ?_ Iff.rfl
  refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
  obtain ⟨c, hc, q⟩ := List.mem_map.1 h
  obtain ⟨⟨⟨⟨_, _, _, _⟩, _⟩, _⟩, _⟩ := r
  cases q; exact hc

theorem fixed_one (B : C.Adv C.SprSig (Out C)) :
    icm (fun E => ((B.given E).simulate (hand H) ([], [])).expect fun r =>
      ind (Win E ((H (r.1.1.ivpre, r.1.1.mu)).setWidth 128) r.1 r.2.1)) ≤ 1 :=
  expect_le _ fun _ => expect_le _ fun _ => ind_le_one _

theorem spr_le (hP : ParamsOK C.P) (h2 : 2 * C.P.lam = 128 * nb C) (hm : mm C < 2 ^ 128)
    {B : C.Adv C.SprSig (Out C)} (hp : B.Calls p) (hq : B.Asks C.isSprNew qs) (K : Nat) :
    C.sprIdeal B ≤ C.deltaK K + (qs * K * (2 * C.P.L * C.D) : Nat) * cc C * (min (p + 1) (2 ^ C.P.lam) + C.D : Nat) := by
  have n1 : (0 : Rat) ≤ (min (p + 1) (2 ^ C.P.lam) + C.D : Nat) := Levels.nn
  have n2 : 0 ≤ (qs * K * (2 * C.P.L * C.D) : Nat) * cc C * (min (p + 1) (2 ^ C.P.lam) + C.D : Nat) :=
    Rat.mul_nonneg (Rat.mul_nonneg Levels.nn (cc_nonneg hm)) n1
  rw [adv_eq]
  refine Rat.le_trans (avg_mono (g := fun H => ind (FatK K H) + _) fun H => ?_)
    (by rw [avg_add, avg_const]; exact Levels.add (avg_fatK hP K) Rat.le_refl)
  by_cases hH : FatK K H
  · have := fixed_one (H := H) B
    rw [ind_true hH]; grind
  · have hK : 1 ≤ K := Nat.pos_of_ne_zero fun e => hH ⟨0, (H (0, 0)).setWidth 128, by
      rw [e]; exact List.countP_pos_iff.2 ⟨0, Enum.complete _, by simp⟩⟩
    rw [ind_false hH, Rat.zero_add]
    refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (Levels.cast (Nat.mul_le_mul_left _ (pairs_length hP))) (cc_nonneg hm)) n1)
    rcases Nat.le_total (p + 1) (2 ^ C.P.lam) with e | e
    · rw [Nat.min_eq_left e, Rat.natCast_add, Rat.natCast_add]; exact fixed_le hP h2 hm hK hH hp hq
    · rw [Nat.min_eq_right e, Rat.natCast_add]; exact fixed_all hP h2 hm hK hH hp hq

def Nums (C : Ctx) : Prop :=
  2 * C.P.lam = 128 * nb C ∧ mm C < 2 ^ 128 ∧ C.deltaK C.P.lam ≤ 1 / 2 ^ C.P.lam ∧ C.D ≤ 2 * C.P.L ∧ 1 ≤ nb C ∧
    (2 ^ 64 * C.P.lam * (2 * C.P.L * C.D) : Nat) * cc C ≤ 1 / 2 ^ 36 / 2 ^ C.P.lam

instance : Decidable (Nums C) := by unfold Nums; infer_instance

theorem nums (s T b) : Nums (faest s T b) := by
  show Nums (faest s (Levels.T0 _) false)
  clear T; cases s <;> decide +kernel

theorem spr_num (hP : ParamsOK C.P) (h : Nums C) {B : C.Adv C.SprSig (Out C)} (hp : B.Calls p)
    (hq : B.Asks C.isSprNew qs) (h64 : qs ≤ 2 ^ 64) : C.sprIdeal B ≤ C.ideal.spr p qs := by
  obtain ⟨h2, hm, hd, hD, hb, hc⟩ := h
  refine Rat.le_trans (spr_le hP h2 hm hp hq C.P.lam) ?_
  have key : (qs * C.P.lam * (2 * C.P.L * C.D) : Nat) * cc C * (min (p + 1) (2 ^ C.P.lam) + C.D : Nat) ≤
      1 / 2 ^ 36 / 2 ^ C.P.lam * (p + (2 * C.P.L * qs + 1) * nb C : Nat) := by
    have n0 : (0 : Rat) ≤ 1 / 2 ^ 36 / 2 ^ C.P.lam :=
      Rat.le_trans (Rat.mul_nonneg Levels.nn (cc_nonneg hm)) hc
    rcases Nat.eq_zero_or_pos qs with rfl | hq
    · simpa using Rat.mul_nonneg n0 (@Levels.nn (p + nb C))
    · have a : (qs * C.P.lam * (2 * C.P.L * C.D) : Nat) * cc C ≤ _ := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
        (Levels.cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64))) (cc_nonneg hm)) hc
      have b : min (p + 1) (2 ^ C.P.lam) + C.D ≤ p + (2 * C.P.L * qs + 1) * nb C := by
        have := Nat.mul_le_mul_left (2 * C.P.L) hq
        have := Nat.mul_le_mul_left (2 * C.P.L * qs + 1) hb
        omega
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a Levels.nn) (Levels.mul n0 (Levels.cast b))
  refine Rat.le_trans (Levels.add hd key) ?_
  simp only [ideal, Rat.div_def, nb]
  grind

end Faest.Ideal.Spr

namespace Faest
open Ideal.Spr

theorem idealSPR : IdealSPR := fun s T b B p qs hp hq =>
  ⟨fun K => by
    have h := nums s T b
    refine Rat.le_trans (spr_le s.paramsOK h.1 h.2.1 hp hq K) ?_
    generalize min (p + 1) (2 ^ (faest s T b).P.lam) + (faest s T b).D = m
    simp only [cc, mm, nb, Rat.div_def, Rat.natCast_mul, Rat.natCast_add]
    grind, spr_num s.paramsOK (nums s T b) hp hq⟩

end Faest
