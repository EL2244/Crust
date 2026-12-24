import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Proof.Math.Quantum.FreshDefs
import Sylvanite.Proof.Math.Nizk.RomZkGeneric
/-! Resampling. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Privacy (Pr_map Pr_le_one)
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β X : Type} {RX : X → Type}

theorem sim_reads (p : Comp Q R α) (L : Log Q R) :
    (inGame (M := M) (reads p)).sim co L = readK p L := by
  induction p generalizing L with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.bind (cread q L)) (funext fun o => ih o.1 o.2)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b L)

theorem wp_progK (μ : PMF (α × Log Q R)) (L : Log Q R) (f) (ψ : Vec (Bas R M)) :
    wp (progK μ L) f ψ = Ex μ fun o => f (o.1, o.2 ++ L) ψ := by rw [progK, wp_map, wp_coin]

theorem sub_progK (μ : PMF (α × Log Q R)) (L : Log Q R) : Sub (progK (M := M) μ L) :=
  .sample _ _ fun _ => .pure _

theorem sub_readK (p : Comp Q R α) (L : Log Q R) : Sub (readK (M := M) p L) :=
  Sub.sim (h := cread) (fun q L => co_sub (.inr (.ask q)) L) p L

theorem wp_progK_query (q : Q) (k : R q → Comp Q R α) (L f) (ψ : Vec (Bas R M)) :
    wp (progK (fresh (.query q k)) L) f ψ =
      Ex (unif R q) fun r => wp (progK (fresh (k r)) (⟨q, r⟩ :: L)) f ψ := by
  simp only [wp_progK, fresh, ex_bind, ex_map, List.append_assoc, List.singleton_append]

theorem wp_progK_sample {γ : Type} (p : PMF γ) (k : γ → Comp Q R α) (L f) (ψ : Vec (Bas R M)) :
    wp (progK (fresh (.sample p k)) L) f ψ = Ex p fun b => wp (progK (fresh (k b)) L) f ψ := by
  simp only [wp_progK, fresh, ex_bind]

/-- One fresh answer, programmed. -/
noncomputable def cfresh (q : Q) (L : Log Q R) : KProg (Bas R M) (R q × Log Q R) :=
  .sample (unif R q) fun r => .pure (r, ⟨q, r⟩ :: L)

theorem wp_sim_cfresh (p : Comp Q R α) (L : Log Q R) (f) (ψ : Vec (Bas R M)) :
    wp (p.sim cfresh L) f ψ = wp (progK (fresh p) L) f ψ := by
  induction p generalizing L with
  | pure a => simp [wp_progK, fresh, ex_pure, Comp.sim, wp]
  | query q k ih => rw [wp_progK_query]; simp only [← ih]; rfl
  | sample p k ih => rw [wp_progK_sample]; simp only [← ih]; rfl

theorem wp_reprog (p : Comp Q R α) (L : Log Q R) (f) (ψ : Vec (Bas R M)) :
    wp ((inGame (reprog p)).sim co L) f ψ = wp (progK (fresh p) L) f ψ := by
  rw [← wp_sim_cfresh]
  congr 1
  induction p generalizing L with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.sample _) (funext fun r => ih r _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b L)

/-- A read of an input that no basis state knows gives a fresh answer. -/
theorem wp_cread_empty {q : Q} {L : Log Q R} {ψ : Vec (Bas R M)}
    (h : ∀ b, view L b.2 q ≠ none → ψ b = 0) {f : R q × Log Q R → Vec (Bas R M) → ℝ≥0∞}
    (hf : ∀ a, Eff (f a)) : wp (cread q L) f ψ = wp (cfresh q L) f ψ := by
  show _ = Ex (unif R q) fun r => f (r, ⟨q, r⟩ :: L) ψ
  cases e : L.get q with
  | some r =>
    have : ψ = 0 := funext fun b => h b (by rw [view_of_get e]; simp)
    have h0 : ∀ a, f a 0 = 0 := fun a => le_antisymm ((hf a).le 0 |>.trans (by simp [nsq])) zero_le
    simp [cread, e, this, wp, h0, Ex]
  | none =>
    simp only [cread, e, wp_map]
    split_ifs with hq
    · rw [wp_measure, Ex, tsum_fintype]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [LinearMap.comp_apply, take_swap_empty (x := ⟨q, hq⟩)
        (fun b hb => h b (by rwa [view_of_none ⟨q, hq⟩ e])), (hf _).smul, enorm_neg, enorm_vec_some,
        PMF.uniformOfFintype_apply]
    · rw [wp_coin]

/-- Programs that agree on the part of `ψ` outside `p` are close. -/
theorem Dev.of_part {B : Type} [Fintype B] {m m' : KProg B α} (hm : Sub m) (hm' : Sub m')
    (p : B → Prop) (ψ : Vec B) (h : ∀ f : α → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) →
      wp m f (proj (fun b => ¬ p b) ψ) = wp m' f (proj (fun b => ¬ p b) ψ)) :
    Dev m m' ψ (2 * rt (nsq (proj p ψ))) := fun f hf => by
  classical
  have e₁ : proj (fun b => ¬ p b) ψ + proj p ψ = ψ := by
    funext b; by_cases hb : p b <;> simp [proj_apply, hb]
  have e₂ : ψ + -proj p ψ = proj (fun b => ¬ p b) ψ := by
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, e₁]
  have h₁ := (Eff.wp hm hf).lip (proj (fun b => ¬ p b) ψ) (proj p ψ)
  have h₂ := (Eff.wp hm' hf).lip ψ (-proj p ψ)
  rw [e₁, h f hf] at h₁
  rw [e₂, show nsq (-proj p ψ) = nsq (proj p ψ) by simp [nsq]] at h₂
  rw [two_mul, ← add_assoc]
  exact h₁.trans (by gcongr)

theorem wp_readK_empty {p : Comp Q R α} {S : Set Q} (h : Within p S) {L} {ψ : Vec (Bas R M)}
    (hψ : ∀ b, ∀ q ∈ S, view L b.2 q ≠ none → ψ b = 0) {f} (hf : ∀ a, Eff (f a)) :
    wp (readK p L) f ψ = wp (progK (fresh p) L) f ψ := by
  induction h generalizing L with
  | pure a S => rw [← wp_sim_cfresh]; rfl
  | query q k S hq _ ih =>
    rw [wp_progK_query]
    refine (wp_bind (cread q L) (fun o => readK (k o.1) o.2) f ψ).trans ?_
    rw [wp_cread_empty (fun b => hψ b q hq) fun o => Eff.wp (sub_readK _ _) hf]
    refine ex_congr _ fun r _ => ih r fun b q' hq' => ?_
    rw [view_cons_ne hq'.2]
    exact hψ b q' hq'.1
  | sample p k S _ ih =>
    rw [wp_progK_sample]
    exact ex_congr _ fun b hb => ih b hb hψ

/-- One layer: calls within a fixed set. -/
theorem dev_layer {p : Comp Q R α} {S : Set Q} (h : Within p S) (L) (ψ : Vec (Bas R M)) :
    Dev (readK p L) (progK (fresh p) L) ψ (2 * rt (known S L ψ)) ∧
    Dev (progK (fresh p) L) (readK p L) ψ (2 * rt (known S L ψ)) := by
  classical
  have e : ∀ f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞, (∀ a, Eff (f a)) → _ := fun f hf =>
    wp_readK_empty h (L := L) (ψ := proj (fun b => ¬ ∃ q ∈ S, view L b.2 q ≠ none) ψ)
      (fun b q hq hv => by rw [proj_apply, if_neg (not_not.2 ⟨q, hq, hv⟩)]) hf
  exact ⟨.of_part (sub_readK _ _) (sub_progK _ _) _ ψ e,
    .of_part (sub_progK _ _) (sub_readK _ _) _ ψ fun f hf => (e f hf).symm⟩

theorem exists_known (rel : Q → Prop) (L : Log Q R) (db : Db R M) : ∃ F : Finset Q,
    F.card ≤ size rel L db ∧ ∀ q, rel q → view L db q ≠ none → q ∈ F := by
  classical
  refine ⟨((L.filter fun e => rel e.1).map Sigma.fst).toFinset ∪
    (Finset.univ.filter fun x : M.D => rel x ∧ L.get x = none ∧ db x ≠ none).image Subtype.val,
    (Finset.card_union_le _ _).trans (add_le_add ((List.toFinset_card_le _).trans ?_)
      (Finset.card_image_le.trans (by convert le_rfl))), fun q hq hv => ?_⟩
  · rw [List.length_map]
  · by_cases e : L.get q = none
    · by_cases hD : q ∈ M.D
      · rw [view_of_none ⟨q, hD⟩ e] at hv
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨q, hD⟩, by simp [hq, e, hv], rfl⟩)
      · simp [view, e, hD] at hv
    · obtain ⟨x, hx, rfl⟩ := Log.get_ne_none.1 e
      exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2
        ⟨x, List.mem_filter.2 ⟨hx, by simpa using hq⟩, rfl⟩))

open Classical in
theorem known_eq (S : Set Q) (L) (ψ : Vec (Bas R M)) : known S L ψ =
    ∑ b, (if ∃ q ∈ S, view L b.2 q ≠ none then 1 else 0) * ‖ψ b‖ₑ ^ 2 := by
  rw [known, nsq_proj, wsq]

theorem known_le_nsq (S : Set Q) (L) (ψ : Vec (Bas R M)) : known S L ψ ≤ nsq ψ := by
  rw [known_eq]
  exact Finset.sum_le_sum fun b _ => by split_ifs <;> simp

theorem pot_le_of_supp {rel : Q → Prop} {s L} {ψ : Vec (Bas R M)} (h : Supp rel s L ψ) :
    pot rel L ψ ≤ s * nsq ψ := by
  rw [pot, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : ψ b = 0
  · simp [hb]
  · gcongr; exact h b hb

theorem rt_four_mul (x : ℝ≥0∞) : rt (4 * x) = 2 * rt x := by
  rw [rt_mul, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, rt_of_sq]

theorem ex_finset_sum {γ ι : Type} (μ : PMF γ) (s : Finset ι) (f : ι → γ → ℝ≥0∞) :
    (Ex μ fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, Ex μ (f i) := by
  simp only [Ex, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

theorem ex_known_le {γ : Type} (μ : PMF γ) {S : γ → Set Q} {rel : Q → Prop} {pr : ℝ≥0∞}
    (hr : ∀ c ∈ μ.support, ∀ q ∈ S c, rel q) (hp : ∀ q, Pr μ (fun c => q ∈ S c) ≤ pr) (L)
    (ψ : Vec (Bas R M)) : (Ex μ fun c => known (S c) L ψ) ≤ pr * pot rel L ψ := by
  classical
  simp only [known_eq, ex_finset_sum, pot, Finset.mul_sum, ex_mul_const, ← mul_assoc]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_left ?_ _
  obtain ⟨F, hF, hm⟩ := exists_known rel L b.2
  calc _ ≤ Ex μ fun c => ∑ q ∈ F, if q ∈ S c then 1 else 0 := ex_mono _ fun c hc => by
        split_ifs with h
        · obtain ⟨q, hq, hv⟩ := h
          exact le_trans (by simp [hq]) (Finset.single_le_sum (f := fun q => if q ∈ S c then
            (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (hm q (hr c hc q hq) hv))
        · exact zero_le
    _ ≤ ∑ _q ∈ F, pr := by
        rw [ex_finset_sum]
        exact Finset.sum_le_sum fun q _ => (pr_eq_ex μ _).ge.trans (hp q)
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; gcongr

/-- A random layer: the set is drawn first and holds each input with probability at most `pr`. -/
theorem dev_set {γ : Type} (μ : PMF γ) {p : γ → Comp Q R α} {S : γ → Set Q} {rel : Q → Prop}
    {pr : ℝ≥0∞} (h : ∀ c ∈ μ.support, Within (p c) (S c)) (hr : ∀ c ∈ μ.support, ∀ q ∈ S c, rel q)
    (hp : ∀ q, Pr μ (fun c => q ∈ S c) ≤ pr) (L) (ψ : Vec (Bas R M)) :
    Dev (readK (.sample μ p) L) (progK (fresh (.sample μ p)) L) ψ (2 * rt (pr * pot rel L ψ)) ∧
    Dev (progK (fresh (.sample μ p)) L) (readK (.sample μ p) L) ψ (2 * rt (pr * pot rel L ψ)) := by
  have e : rt (Ex μ fun c => 4 * known (S c) L ψ) ≤ 2 * rt (pr * pot rel L ψ) := by
    rw [← rt_four_mul]
    refine rt_mono ?_
    simp only [mul_comm (4 : ℝ≥0∞), ex_mul_const]
    gcongr
    exact ex_known_le μ hr hp L ψ
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩ <;> rw [wp_progK_sample] <;>
    refine (rt_Ex_le μ fun c hc => ?_).trans (add_le_add le_rfl e) <;> rw [rt_four_mul]
  · exact (dev_layer (h c hc) L ψ).1 f hf
  · exact (dev_layer (h c hc) L ψ).2 f hf

theorem wt_eq_tsum (a : Q → ℝ≥0∞) (p : Comp Q R α) : wt a p = ∑' x, hits p x * a x := by
  have e : ∀ {γ : Type} (μ : PMF γ) (g : γ → Q → ℝ≥0∞),
      (Ex μ fun b => ∑' x, g b x * a x) = ∑' x, (Ex μ fun b => g b x) * a x := fun μ g => by
    simp only [Ex, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
    exact ENNReal.tsum_comm
  induction p with
  | pure a => simp [wt, hits]
  | query q k ih =>
    simp only [wt, ih, e]
    simp only [hits, wt, add_mul, ENNReal.tsum_add]
    congr 1
    rw [tsum_eq_single q fun x hx => by simp [Ne.symm hx]]; simp
  | sample p k ih => simp only [wt, ih, e]; rfl

theorem wt_known_le {p : Comp Q R α} {rel : Q → Prop} {pr : ℝ≥0∞} (hp : ∀ x, hits p x ≤ pr)
    (hr : ∀ x, ¬ rel x → hits p x = 0) (L) (ψ : Vec (Bas R M)) :
    wt (fun q => known {q} L ψ) p ≤ pr * pot rel L ψ := by
  classical
  simp only [wt_eq_tsum, known_eq, Finset.mul_sum, pot, ← mul_assoc]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul_left ?_ _
  obtain ⟨F, hF, hm⟩ := exists_known rel L b.2
  rw [tsum_eq_sum (s := F) fun x hx => ?_]
  · calc _ ≤ ∑ _q ∈ F, pr := Finset.sum_le_sum fun q _ => by split_ifs <;> simp [hp q]
      _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; gcongr
  · by_cases h : rel x
    · rw [if_neg, mul_zero]
      rintro ⟨q, rfl, hv⟩
      exact hx (hm _ h hv)
    · rw [hr x h, zero_mul]

theorem tot_cfresh_le (p : Comp Q R α) {L L' : Log Q R} {A : Set Q}
    (h : ∀ q ∉ A, L'.get q = L.get q) (ψ : Vec (Bas R M)) :
    tot cfresh (fun q L ψ => 4 * known {q} L ψ) p L' ψ ≤
      4 * (wt (fun q => known {q} L ψ) p + reps p A * nsq ψ) := by
  classical
  induction p generalizing L' A with
  | pure a => exact zero_le
  | query q k ih =>
    have h₁ : known {q} L' ψ ≤ known {q} L ψ + (if q ∈ A then 1 else 0) * nsq ψ := by
      split_ifs with hq
      · rw [one_mul]; exact (known_le_nsq _ _ _).trans le_add_self
      · simp [known_eq, view, h q hq]
    have h₂ := ex_mono (unif R q) fun r _ => ih r (L' := ⟨q, r⟩ :: L') (A := insert q A)
      fun x hx => by
        rw [Set.mem_insert_iff, not_or] at hx
        rw [Log.get_cons_ne hx.1, h x hx.2]
    refine (add_le_add (mul_le_mul_right h₁ 4) h₂).trans (le_of_eq ?_)
    simp only [wt, reps, mul_comm (4 : ℝ≥0∞), ex_mul_const, ex_add]
    ring
  | sample p k ih =>
    refine (ex_mono p fun b _ => ih b h).trans (le_of_eq ?_)
    simp only [wt, reps, mul_comm (4 : ℝ≥0∞), ex_mul_const, ex_add]

theorem dev_cread (q : Q) (L) (ψ : Vec (Bas R M)) :
    Dev (cread q L) (cfresh q L) ψ (rt (4 * known {q} L ψ)) ∧
    Dev (cfresh q L) (cread q L) ψ (rt (4 * known {q} L ψ)) := by
  classical
  have e : ∀ f : R q × Log Q R → Vec (Bas R M) → ℝ≥0∞, (∀ a, Eff (f a)) → _ := fun f hf =>
    wp_cread_empty (L := L) (ψ := proj (fun b => ¬ ∃ x ∈ ({q} : Set Q), view L b.2 x ≠ none) ψ)
      (fun b hv => by rw [proj_apply, if_neg (not_not.2 ⟨q, rfl, hv⟩)]) hf
  have s₁ : Sub (cread (M := M) q L) := co_sub (.inr (.ask q)) L
  have s₂ : Sub (cfresh (M := M) q L) := .sample _ _ fun _ => .pure _
  rw [rt_four_mul]
  exact ⟨.of_part s₁ s₂ _ ψ e, .of_part s₂ s₁ _ ψ fun f hf => (e f hf).symm⟩

/-- Resampling, call by call. -/
theorem dev_resample {p : Comp Q R α} {n : ℕ} (hn : p.QBound n) {rel : Q → Prop} {pr ρ : ℝ≥0∞}
    (hp : ∀ x, hits p x ≤ pr) (hr : ∀ x, ¬ rel x → hits p x = 0) (hρ : reps p ∅ ≤ ρ)
    (L) (ψ : Vec (Bas R M)) :
    Dev (readK p L) (progK (fresh p) L) ψ (2 * rt (n * (pr * pot rel L ψ + ρ * nsq ψ))) ∧
    Dev (progK (fresh p) L) (readK p L) ψ (2 * rt (n * (pr * pot rel L ψ + ρ * nsq ψ))) := by
  have e : rt (n * tot cfresh (fun q L ψ => 4 * known {q} L ψ) p L ψ) ≤
      2 * rt (n * (pr * pot rel L ψ + ρ * nsq ψ)) := by
    rw [← rt_four_mul, mul_left_comm]
    refine rt_mono (mul_le_mul_right ((tot_cfresh_le p (A := ∅) (fun _ _ => rfl) ψ).trans ?_) _)
    gcongr
    exact wt_known_le hp hr L ψ
  have H := fun f hf => hybrid_tot (h := cread) (h' := cfresh) (f := f) (s := L) (ψ := ψ)
    (fun q L => co_sub (.inr (.ask q)) L) (fun _ _ => True) (fun _ => 1)
    (fun q L ψ => 4 * known {q} L ψ) (by simp) (fun _ _ _ _ _ _ => trivial) hn hf trivial
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩ <;> rw [← wp_sim_cfresh]
  · exact ((H f hf).1 fun q L ψ _ => (dev_cread q L ψ).1).trans (add_le_add le_rfl e)
  · exact ((H f hf).2 fun q L ψ _ => (dev_cread q L ψ).2).trans (add_le_add le_rfl e)

theorem Within.reps_eq_zero {p : Comp Q R α} {S A : Set Q} (h : Within p S) (hA : Disjoint S A) :
    reps p A = 0 := by
  induction h generalizing A with
  | pure => rfl
  | query q k S hq _ ih =>
    rw [reps, if_neg (Set.disjoint_left.1 hA hq), zero_add, ex_congr _ fun r _ => ih r ?_, ex_const]
    exact Set.disjoint_insert_right.2 ⟨by simp, hA.mono_left Set.sdiff_subset⟩
  | sample p k S _ ih => rw [reps, ex_congr _ fun b hb => ih b hb hA, ex_const]

theorem Within.mem_of_fresh {p : Comp Q R α} {S : Set Q} (h : Within p S) :
    ∀ o ∈ (fresh p).support, ∀ x, o.2.get x ≠ none → x ∈ S := by
  induction h with
  | pure => rintro o ho x hx; rw [fresh, PMF.mem_support_pure_iff] at ho; subst ho; exact absurd rfl hx
  | query q k S hq _ ih =>
    intro o ho x hx
    simp only [fresh, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
    obtain ⟨r, -, o', ho', rfl⟩ := ho
    obtain ⟨e, he, rfl⟩ := Log.get_ne_none.1 hx
    rcases List.mem_append.1 he with he | he
    · exact (ih r o' ho' _ (Log.get_ne_none.2 ⟨e, he, rfl⟩)).1
    · rw [List.mem_singleton.1 he]; exact hq
  | sample p k S _ ih =>
    intro o ho
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih b hb o ho

/-- For distinct calls, the expected number of calls at `x` is the probability of a call. -/
theorem Within.hits_eq {p : Comp Q R α} {S : Set Q} (h : Within p S) (x : Q) :
    hits p x = Pr (fresh p) fun o => o.2.get x ≠ none := by
  induction h with
  | pure => exact (pr_eq_zero fun o ho hx => by
      rw [fresh, PMF.mem_support_pure_iff] at ho; subst ho; exact hx rfl).symm
  | query q k S hq hk ih =>
    rw [fresh, pr_bind_ex]
    show (if q = x then 1 else 0) + Ex _ (fun r => hits (k r) x) = _
    simp only [ih, Pr_map]
    split_ifs with e
    · subst e
      rw [ex_congr _ (g := fun _ => 0) fun r _ => pr_eq_zero fun o ho hx =>
        ((hk r).mem_of_fresh o ho _ hx).2 rfl, ex_const, add_zero]
      refine ((ex_congr _ fun r _ => le_antisymm (Pr_le_one _ _)
        (Pr_eq_one_of_support fun o _ => ?_)).trans (ex_const _ 1)).symm
      exact Log.get_ne_none.2 ⟨⟨q, r⟩, by simp, rfl⟩
    · simp only [Log.get_ne_none, List.mem_append, List.mem_singleton, or_and_right, exists_or,
        exists_eq_left, e, or_false, zero_add]
  | sample p k S _ ih =>
    rw [fresh, pr_bind_ex]
    exact ex_congr _ fun b hb => ih b hb

theorem Within.mono {p : Comp Q R α} {S S' : Set Q} (h : Within p S) (hS : S ⊆ S') :
    Within p S' := by
  induction h generalizing S' with
  | pure => exact .pure _ _
  | query q k S hq _ ih => exact .query _ _ _ (hS hq) fun r => ih r (Set.sdiff_subset_sdiff_left hS)
  | sample p k S _ ih => exact .sample _ _ _ fun b hb => ih b hb hS

theorem within_of_slots {S : Type} {slot : Q → S} {p : Comp Q R α} {A : Set S}
    (h : Comp.Slots slot p A) : Within p (slot ⁻¹' A) := by
  induction h with
  | pure => exact .pure _ _
  | query q k A hq _ ih =>
    exact .query _ _ _ hq fun r => (ih r).mono fun x hx => ⟨hx.1, fun e => hx.2 (congrArg slot e)⟩

end Sylvanite.Quantum
