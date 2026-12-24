import Rime.Mldsa87.Masked.Proof.Box.ManyLawGame
import Rime.Mldsa87.Masked.Proof.Box.ManyLawPlan
import Rime.Mldsa87.Masked.Proof.Box.ManyLawStep
open Common.Hop Common.Hop.Moment
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.MaskedForm.Constants (Picked)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {φ : Figures} {l l' : Law} {a cw cf cp : ℝ}
variable (ρ W φ l l' a cw cf cp) in
structure Charges : Prop where
  order : 1 < a
  signs : 0 ≤ cw ∧ 0 ≤ cf ∧ most ρ W * cf ≤ cp
  w : ∀ A, φ.Good A → moment a (wLaw ρ l A) (wLaw ρ l' A) 1 ≤ ex cw
  flag : ∀ A N c w, φ.Good A → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N → Picked c →
    moment a (flag (ρ := ρ) l A c N w) (flag (ρ := ρ) l' A c N w) 1 ≤ ex cf
  plan : ∀ k : Start, φ.Good k.A → φ.Even k.g → ∀ key mu C (h : ℕ), 1 ≤ h → ρ.t - #W.C ≤ h → h ≤ most ρ W →
    ∀ (N : Fin h → Pair) w, (∀ j, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (N j)) →
    avg (unif _) (fun o => moment a (one ρ l k key mu C N w o) (one ρ l' k key mu C N w o) 1) ≤ ex cp
theorem avg_unif_prod {β : Type} [Fintype β] [Nonempty β] {K : ℕ} [Fintype (Fin K → β)] (f : Fin K → β → ℝ≥0∞) :
    avg (unif (Fin K → β)) (fun o => ∏ k, f k (o k)) = ∏ k, avg (unif β) (f k) := by
  obtain rfl : ‹Fintype (Fin K → β)› = Pi.instFintype := Subsingleton.elim _ _
  simp only [avg, tsum_fintype, prod_univ_sum, Fintype.piFinset_univ, PMF.uniformOfFintype_apply, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
theorem honest_le (c : Content ρ W) : #c.honest ≤ most ρ W := by
  refine le_min ((card_le_card sdiff_subset).trans c.S.2.le) ?_
  have := card_le_card (sdiff_subset_sdiff (subset_univ c.S.1) (subset_refl W.C))
  rwa [card_univ_sdiff, Fintype.card_fin] at this
theorem le_honest (c : Content ρ W) : ρ.t - #W.C ≤ #c.honest := by
  have := le_card_sdiff W.C c.S.1; rwa [c.S.2] at this
theorem charge_le (H : Charges ρ W φ l l' a cw cf cp) {c : Content ρ W} (ok : c.Ok) :
    c.charge cw cf cp ≤ ρ.K * (most ρ W * cw + cp) := by
  have h1 : (#c.bounds : ℝ) ≤ most ρ W := by
    exact_mod_cast (card_le_card fun i hi => ok.bound i (mem_filter.1 hi).2).trans (honest_le c)
  have h2 : (#c.signed : ℝ) ≤ most ρ W := by exact_mod_cast (card_le_card ok.signed).trans (honest_le c)
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1 H.signs.1) ?_) (Nat.cast_nonneg _)
  split_ifs
  exacts [le_rfl, (mul_le_mul_of_nonneg_right h2 H.signs.2.1).trans H.signs.2.2]
theorem total_le (H : Charges ρ W φ l l' a cw cf cp) {s : Held ρ W} (ok : s.Ok φ) :
    s.total cw cf cp ≤ W.qS * (ρ.K * (most ρ W * cw + cp)) := by
  refine (List.sum_le_card_nsmul _ (ρ.K * (most ρ W * cw + cp)) fun x hx => ?_).trans ?_
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact charge_le H (ok.each c hc)
  · have p : 0 ≤ cp := (mul_nonneg (Nat.cast_nonneg _) H.signs.2.1).trans H.signs.2.2
    rw [List.length_map, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ok.few) (by have := H.signs.1; positivity)
theorem each_pays {β : Type} (ha : 1 < a) {K : ℕ} {P Q : Fin K → PMF β} {x y : ℝ} (h : ∀ k, moment a (P k) (Q k) 1 ≤ ex x)
    {w : (Fin K → β) → ℝ≥0∞} (hw : ∀ v, w v ≤ ex (y - K * x)) : moment a (each K P) (each K Q) w ≤ ex y := by
  refine (moment_mono _ _ _ hw).trans ?_
  rw [moment_const]
  refine (mul_le_mul_left ((moment_each ha K P Q).trans (prod_le_prod' (g := fun _ => ex x) fun k _ => h k)) _).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin, ex_pow, ← ex_add]; congr 1; ring
theorem plans_pay {β γ δ : Type} [Fintype β] [Nonempty β] (ha : 1 < a) {K : ℕ} [Fintype (Fin K → β)] {P Q : Fin K → β → PMF γ}
    {x y : ℝ} (h : ∀ k, avg (unif β) (fun o => moment a (P k o) (Q k o) 1) ≤ ex x) {F F' : (Fin K → β) → (Fin K → γ) → PMF δ}
    {w : δ → ℝ≥0∞} (hw : ∀ o p, moment a (F o p) (F' o p) w ≤ ex (y - K * x)) :
    moment a ((unif (Fin K → β)).bind fun o => (each K fun k => P k (o k)).bind (F o))
      ((unif (Fin K → β)).bind fun o => (each K fun k => Q k (o k)).bind (F' o)) w ≤ ex y := by
  refine (moment_bind ha _ _ _ _ _).trans ?_
  rw [moment_self ha]
  refine (avg_mono_on (g := fun o => ex (y - K * x) * ∏ k, moment a (P k (o k)) (Q k (o k)) 1) fun o _ => ?_).trans ?_
  · refine (moment_bind ha _ _ _ _ _).trans ((moment_mono _ _ _ (hw o)).trans ?_)
    rw [moment_const, mul_comm]; exact mul_le_mul_right (moment_each ha _ _ _) _
  · rw [avg_mul', avg_unif_prod fun k o => moment a (P k o) (Q k o) 1]
    refine (mul_le_mul_right (prod_le_prod' (g := fun _ => ex x) fun k _ => h k) _).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin, ex_pow, ← ex_add]; congr 1; ring
variable {s : Held ρ W}
abbrev uni : (y : Bytes) → PMF Out := fun _ => unif Out
theorem same_le {β : Type} (ha : 1 < a) (p : P (β × Held ρ W)) (T) (h : Leaves (fun r => r.2.total cw cf cp = s.total cw cf cp) p) :
    moment a (lazyT uni p T) (lazyT uni p T) (fun r => ex (s.total cw cf cp - r.1.2.total cw cf cp)) ≤ 1 := by
  rw [moment_self ha]
  refine (avg_mono_on (g := fun _ => 1) fun r hr => ?_).trans (avg_const _ _).le
  rw [leaves_of_path h r hr, sub_self, ex_zero]
theorem bound_le (H : Charges ρ W φ l l' a cw cf cp) (ok : s.Ok φ) {m : ℕ} {c : Content ρ W} (hc : s.contents[m]? = some c)
    (hl : ¬ s.lost) {i : Fin ρ.n} (hi : i ∈ c.honest) (hw : c.w i = none) (key off w T) :
    moment a (lazyT uni (bound' l s key m (c.put i w) off w) T) (lazyT uni (bound' l' s key m (c.put i w) off w) T)
      (fun r => ex (s.total cw cf cp - r.1.2.total cw cf cp)) ≤ ex (0 - ρ.K * cw) := by
  have hm := List.mem_of_getElem? hc
  have okc := ok.each c hm
  unfold bound'
  split_ifs with h
  · have hp : c.plan = none := by
      by_contra n
      have := okc.whole (Option.isSome_iff_ne_none.2 n) i hi
      simp [hw] at this
    have tot (p t) : Held.total cw cf cp ((s.swap m ((c.put i w).done p)).write t) = s.total cw cf cp + ρ.K * cw + ρ.K * cp := by
      refine (total_swap cw cf cp hc _).trans ?_
      rw [charge_done cw cf cp (c := c.put i w) hp (okc.clean h.1 hp), charge_put cw cf cp hw]; ring
    refine plans_pay H.order (x := cp) (fun k => H.plan s.k (ok.live hl).1 (ok.live hl).2 _ _ _ _
      (card_pos.2 ⟨i, hi⟩) (le_honest c) (honest_le c) _ _ fun j => ?_) fun o p => ?_
    · have hj := mem_sdiff.1 (orderEmbOfFin_mem (c.put i w).honest rfl j)
      obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ok.loaded (List.ne_nil_of_mem hm) _ hj.2)
      have := ok.checked _ E hE _ hj.1
      rwa [show E = (s.shares ((c.put i w).member j)).getD 0 from by rw [Content.member, hE]; rfl] at this
    · rw [lazyT_ret, moment_self H.order, avg_pure, tot]; exact le_of_eq (by congr 1; ring)
  · rw [lazyT_ret, moment_self H.order, avg_pure, total_swap cw cf cp hc, charge_put cw cf cp hw]
    exact le_of_eq (by congr 1; ring)
theorem step_moment (H : Charges ρ W φ l l' a cw cf cp) (x : Sums.Call ρ W) (T) (ok : s.Ok φ) :
    moment a (lazyT uni (staged C' l x s) T) (lazyT uni (staged C' l' x s) T)
      (fun r => ex (s.total cw cf cp - Held.total cw cf cp r.1.2)) ≤ 1 := by
  cases x with
  | f y => exact same_le H.order ((·, s) <$> read s.k.g s.set y) T (leaves_map _ fun _ => rfl)
  | tries => exact same_le H.order _ T rfl
  | deal img =>
    refine same_le H.order _ T (show Held.total cw cf cp (deal C' img s).2 = _ from ?_)
    unfold deal; split_ifs <;> rfl
  | load i E =>
    refine same_le H.order _ T (show Held.total cw cf cp (load C' i E s).2 = _ from ?_)
    unfold load; split
    · dsimp only; split_ifs <;> rfl
    · rfl
  | start S mu =>
    refine same_le H.order _ T (show Held.total cw cf cp (start _ s).2 = _ from ?_)
    unfold start; split_ifs
    · simp [Held.total, Content.charge, Content.bounds]
    · rfl
  | bind m i off =>
    rcases staged_bind C' m i off s with e | ⟨c, key, hc, hl, hi, hw, e⟩ <;> rw [e, e]
    · exact same_le H.order _ T rfl
    · exact (moment_bind H.order _ _ _ _ _).trans ((each_pays H.order (fun _ => H.w _ (ok.live hl).1)
        fun w => bound_le H ok hc hl hi hw key off w T).trans ex_zero.le)
  | sign m i c₀ =>
    rcases staged_sign C' m i c₀ s with e | ⟨c, w, E, hc, hw, hE, hs, ⟨hp, r, e⟩ | ⟨hp, e⟩⟩ <;> rw [e, e]
    · exact same_le H.order _ T rfl
    · refine same_le H.order _ T (show Held.total cw cf cp (s.swap m (c.sign i)) = _ from ?_)
      rw [total_swap cw cf cp hc, charge_sign cw cf cp hs, if_pos hp]; ring
    · have hm := List.mem_of_getElem? hc
      refine (moment_bind H.order _ _ _ _ _).trans ((each_pays H.order (x := cf) (fun k => ?_) fun f => ?_).trans ex_zero.le)
      · rcases hk : steered c₀ k with _ | ch
        · exact (moment_same H.order _).le.trans (ex_zero.ge.trans (ex_mono H.signs.2.1))
        · obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hk
          obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h1
          exact H.flag _ _ _ _ (ok.used hm hw).1 (ok.checked i E hE _
            (mem_sdiff.1 ((ok.each c hm).bound i (by simp [hw]))).1) ⟨⟨o, rfl⟩, h2⟩
      · rw [lazyT_ret, moment_self H.order, avg_pure, total_swap cw cf cp hc, charge_sign cw cf cp hs, if_neg (by simp [hp])]
        exact le_of_eq (by congr 1; ring)
theorem compare (H : Charges ρ W φ l l' a cw cf cp) (weak : Bool) (B : Caller ρ W) : (images C' φ l weak).chance B ≤
    Real.exp (W.qS * (ρ.K * (most ρ W * cw + cp)) / a) * (images C' φ l' weak).chance B ^ (1 - 1 / a) := by
  refine renyi_on H.order _ _ _ _ _ (Held.total cw cf cp) (Held.Ok φ) _ (fun k => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl⟩)
    (fun x _ => keeps C' l' x) (fun x _ T => step_moment C' H x T) (fun _ => total_le H) B
  · by_cases g : φ.Good k.A ∧ φ.Even k.g
    exacts [.inl g, .inr ⟨by simpa using not_and_or.1 g, nofun⟩]
  exacts [nofun, Nat.zero_le _, fun h => (h rfl).elim, nofun]
end Rime.Mldsa87.MaskedForm.Core.Many
