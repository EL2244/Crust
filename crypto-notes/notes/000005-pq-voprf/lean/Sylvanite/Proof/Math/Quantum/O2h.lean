import Sylvanite.Proof.Math.Quantum.O2hKit
/-! One-way to hiding. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β X : Type} {RX : X → Type}

variable {rel : Q → Prop} {μ : ∀ x, PMF (RX x × Log Q R)} {c : GameY R M β X RX α} {T : ℕ}
  {f : α → Vec (Bas R M) → ℝ≥0∞}

namespace O2h

/-- The run in which the hidden table answers, on the states of `hidK`. -/
noncomputable def realK (μ : ∀ x, PMF (RX x × Log Q R)) : ∀ x : SigX R M β ⊕ X,
    Log Q R × Log Q R → KProg (Bas R M) (SumR (SigXR R M β) RX x × (Log Q R × Log Q R))
  | .inl (.inl (.inl (.query q))), s => (·, s) <$> apply (cquery (s.1 ++ s.2) q)
  | .inl (.inl (.inr (.ask q))), s =>
    (s.1.get q).elim (hidK μ (.inl (.inl (.inr (.ask q)))) s) fun r => .pure (r, s)
  | x, s => hidK μ x s

theorem hidK_sub (x : SigX R M β ⊕ X) (s) : Sub (hidK μ x s) := by
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  iterate 3 exact sub_map (coX_sub _ _) _
  · exact .pure _
  · exact sub_map (coX_sub _ _) _
  · exact sub_map (sub_coin _) _

theorem realK_sub (x : SigX R M β ⊕ X) (s) : Sub (realK μ x s) := by
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  · exact hidK_sub (μ := μ) (.inl (.inl (.inl (.act I)))) s
  · exact sub_map (sub_apply fun ψ => (nsq_cquery ψ).le) _
  · simp only [realK]
    cases s.1.get q
    · exact hidK_sub (μ := μ) (.inl (.inl (.inr (.ask q)))) s
    · exact .pure _
  · exact .pure _
  · exact hidK_sub (μ := μ) (.inl (.inr g)) s
  · exact hidK_sub (μ := μ) (.inr x) s

theorem keys_append {L L' : Log Q R} {q} : q ∈ keys (L ++ L') ↔ q ∈ keys L ∨ q ∈ keys L' := by
  simp only [keys, Set.mem_ofPred_eq, get_append]
  cases L.get q <;> simp

theorem keys_filter {L : Log Q R} {x q} (h : q ∈ keys (L.filter (·.1 ≠ x))) : q ∈ keys L := by
  simp only [keys, Set.mem_ofPred_eq, get_filter] at h ⊢
  split_ifs at h <;> simp_all

theorem ideal_eq (c : GameY R M β X RX α) (f : α → Vec (Bas R M) → ℝ≥0∞) (Lh L ψ) :
    wp (c.sim (coY fun x => dropK (μ x)) L) (fun o => f o.1) ψ =
      wp (c.sim (hidK μ) (Lh, L)) (fun o => f o.1) ψ := by
  refine wp_sim_rel (fun L s => s.2 = L) (fun _ => 0) ?_ (Cost.zero c) f rfl ψ
  rintro x _ ⟨Lh, L⟩ - rfl F G ψ h
  have a : ∀ x : SigX R M β, ∀ F G, (∀ r s' t', t'.2 = s' → F (r, s') = G (r, t')) →
      wp (coX x L) F ψ = wp ((fun o => (o.1, Lh, o.2)) <$> coX x L) G ψ := fun x F G h => by
    rw [wp_map]; congr 1; funext o; exact h _ _ _ rfl
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  · exact a (.inl (.inl (.act I))) F G h
  · exact a (.inl (.inl (.query q))) F G h
  · exact a (.inl (.inr (.ask q))) F G h
  · exact congrFun (h () _ (Lh.filter (·.1 ≠ q), ⟨q, r⟩ :: L) rfl) ψ
  · exact a (.inr g) F G h
  · simp only [coY, dropK, hidK, wp_map, wp_coin]
    exact ex_congr _ fun o _ => congrFun (h _ _ (o.2 ++ Lh, L) rfl) ψ

theorem real_eq (hμ : ∀ x, ∀ o ∈ (μ x).support, ∀ q, o.2.get q ≠ none → rel q)
    (hl : c.Cost (wLook rel) 0) (f : α → Vec (Bas R M) → ℝ≥0∞) {Lh : Log Q R}
    (hh : ∀ q, Lh.get q ≠ none → rel q) (L ψ) :
    wp (c.sim (coY fun x => progK (μ x)) (Lh ++ L)) (fun o => f o.1) ψ =
      wp (c.sim (realK μ) (Lh, L)) (fun o => f o.1) ψ := by
  refine wp_sim_rel (fun (L₁ : Log Q R) (s : Log Q R × Log Q R) => (∀ q, L₁.get q = Log.get (s.1 ++ s.2) q) ∧ ∀ q ∈ keys s.1, rel q)
    (wLook rel) ?_ hl f (s := Lh ++ L) (t := (Lh, L)) ⟨fun _ => rfl, hh⟩ ψ
  rintro x L₁ ⟨Lh, L⟩ hb ⟨h₁, h₂⟩ F G ψ h
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  · exact Finset.sum_congr rfl fun j _ => congrFun (h _ _ _ ⟨h₁, h₂⟩) _
  · simp only [coY, coX, co, realK, wp_map, wp_apply]
    rw [cquery_of_agree fun c _ => h₁ c, h _ _ _ ⟨h₁, h₂⟩]
  · have e₁ := h₁ q
    rw [get_append] at e₁
    simp only [coY, coX, co, realK]
    cases e : Lh.get q with
    | some r =>
      simp only [e, Option.some_or] at e₁
      simp only [cread, e₁, Option.elim]
      exact congrFun (h _ _ _ ⟨h₁, h₂⟩) _
    | none =>
      simp only [e, Option.none_or] at e₁
      simp only [Option.elim, hidK, coX, co, wp_map]
      refine wp_cread_rel e₁ (fun r => h _ _ _ ⟨h₁, h₂⟩) (fun _ r => 
        h r (⟨q, r⟩ :: L₁) (Lh, ⟨q, r⟩ :: L) ⟨fun y => ?_, h₂⟩) ψ
      by_cases hy : y = q
      · subst hy; simp [get_append, e]
      · simp only [get_append, Log.get_cons_ne hy, h₁]
  · refine congrFun (h _ _ _ ⟨fun y => ?_, fun y hy => h₂ y (keys_filter hy)⟩) _
    by_cases hy : y = q
    · subst hy; rw [get_append, get_filter]; simp
    · rw [get_append, get_filter, if_neg hy, Log.get_cons_ne hy, Log.get_cons_ne hy, h₁, get_append]
  · have hg : Ignores rel g := by by_contra hg; simp [wLook, hg] at hb
    simp only [coY, coX, realK, hidK, wp_map]
    rw [cmeas_congr (L' := L) fun db => hg _ _ fun q hq => by
      have : Lh.get q = none := by by_contra e; exact hq (h₂ q e)
      simp [view, h₁, get_append, this]]
    congr 1; funext r; exact h _ _ _ ⟨h₁, h₂⟩
  · simp only [coY, progK, realK, hidK, wp_map, wp_coin]
    refine ex_congr _ fun o ho => congrFun (h _ _ _ ⟨fun y => ?_, fun y hy => ?_⟩) ψ
    · simp only [get_append, h₁, Option.or_assoc]
    · exact (keys_append.1 hy).elim (hμ x o ho y) (h₂ y)

theorem hidK_inv (hμ : ∀ x, ∀ o ∈ (μ x).support, ∀ q, o.2.get q ≠ none → rel q)
    (x : SigX R M β ⊕ X) (s : Log Q R × Log Q R) (ψ) (h : ∀ q ∈ keys s.1, rel q) :
    Always (hidK μ x s) (fun o _ => ∀ q ∈ keys o.2.1, rel q) ψ := by
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  iterate 3 exact always_map _ _ (fun _ _ => h) _
  · exact fun y hy => h y (keys_filter hy)
  · exact always_map _ _ (fun _ _ => h) _
  · exact fun o ho y hy => (keys_append.1 hy).elim (hμ x o ho y) (h y)

theorem dev_step (x : SigX R M β ⊕ X) (s : Log Q R × Log Q R) (ψ) :
    Dev (realK μ x s) (hidK μ x s) ψ (rt (4 * onSet (keys s.1) x ψ)) ∧
    Dev (hidK μ x s) (realK μ x s) ψ (rt (4 * onSet (keys s.1) x ψ)) := by
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  · exact ⟨dev_refl _ _ _, dev_refl _ _ _⟩
  · have h : ∀ c ∉ keys s.1, Log.get (s.1 ++ s.2) c = s.2.get c := fun c hc => by
      simp only [keys, Set.mem_ofPred_eq, not_not] at hc
      simp [get_append, hc]
    rw [rt_four]
    exact ⟨dev_cquery h (·, s) ψ, dev_cquery (fun c hc => (h c hc).symm) (·, s) ψ⟩
  · cases e : s.1.get q with
    | none => simp only [realK, e, Option.elim]; exact ⟨dev_refl _ _ _, dev_refl _ _ _⟩
    | some r =>
      have : rt (nsq ψ) ≤ rt (4 * onSet (X := X) (β := β) (keys s.1)
          (.inl (.inl (.inr (.ask q)))) ψ) := rt_mono (by
        simp only [onSet, keys, Set.mem_ofPred_eq, e, ne_eq, reduceCtorEq, not_false_eq_true, if_true]
        exact le_mul_of_one_le_left zero_le (by norm_num))
      exact ⟨dev_any (realK_sub _ _) _ _ this, dev_any (hidK_sub _ _) _ _ this⟩
  all_goals exact ⟨dev_refl _ _ _, dev_refl _ _ _⟩

/-- The weight that a call puts on each input, times `a`. -/
noncomputable def onWt (a : Q → ℝ≥0∞) : SigX R M β ⊕ X → Vec (Bas R M) → ℝ≥0∞
  | .inl (.inl (.inl (.query q))), ψ => wsq (fun b => (q.at' b.1).elim 0 a) ψ
  | .inl (.inl (.inr (.ask q))), ψ => a q * nsq ψ
  | _, _ => 0

open Classical in
noncomputable def ind (S : Set Q) (q : Q) : ℝ≥0∞ := if q ∈ S then 1 else 0

theorem onSet_eq (S : Set Q) (x : SigX R M β ⊕ X) (ψ) : onSet S x ψ = onWt (ind S) x ψ := by
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  · rfl
  · simp only [onSet, onWt, nsq_proj]
    congr 1; funext b
    cases q.at' b.1 with
    | none => simp
    | some y => by_cases h : y ∈ S <;> simp [ind, h]
  · simp [onSet, onWt, ind]
  all_goals rfl

theorem onWt_mono {a a' : Q → ℝ≥0∞} (h : ∀ q, a q ≤ a' q) (x : SigX R M β ⊕ X) (ψ) :
    onWt a x ψ ≤ onWt a' x ψ := by
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  · rfl
  · refine Finset.sum_le_sum fun b _ => mul_le_mul_left ?_ _
    beta_reduce
    cases q.at' b.1 <;> simp [h]
  · exact mul_le_mul_left (h q) _
  all_goals rfl

theorem onWt_tsum {ι : Type} (k : ι → ℝ≥0∞) (a : ι → Q → ℝ≥0∞) (x : SigX R M β ⊕ X) (ψ) :
    onWt (fun q => ∑' l, k l * a l q) x ψ = ∑' l, k l * onWt (a l) x ψ := by
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  · simp [onWt]
  · simp only [onWt, wsq, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases q.at' b.1 <;> simp [← mul_assoc, ENNReal.tsum_mul_right]
  · simp [onWt, ← mul_assoc, ENNReal.tsum_mul_right]
  all_goals simp [onWt]

theorem onWt_add (a a' : Q → ℝ≥0∞) (x : SigX R M β ⊕ X) (ψ) :
    onWt (fun q => a q + a' q) x ψ = onWt a x ψ + onWt a' x ψ := by
  simpa [tsum_fintype, add_comm] using
    onWt_tsum (fun _ : Bool => 1) (fun l => if l then a else a') x ψ

theorem onWt_rel (x : SigX R M β ⊕ X) (ψ) : onWt (ind {q | rel q}) x ψ ≤ wRead rel x * nsq ψ := by
  rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
  · simp [onWt]
  · simp only [onWt, wRead, Nat.cast_one, one_mul, ← wsq_one]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_left ?_ _
    beta_reduce
    cases q.at' b.1 with
    | none => exact zero_le
    | some y => by_cases h : rel y <;> simp [ind, h]
  · by_cases h : rel q <;> simp [onWt, wRead, ind, h]
  all_goals simp [onWt]

/-- The total of `onWt a` in the run that drops the tables. -/
noncomputable def tau (μ : ∀ x, PMF (RX x × Log Q R)) (a : Q → ℝ≥0∞) (c : GameY R M β X RX α)
    (L : Log Q R) (ψ : Vec (Bas R M)) : ℝ≥0∞ :=
  tot (coY fun x => dropK (μ x)) (fun x _ => onWt a x) c L ψ

theorem drop_sub (x : SigX R M β ⊕ X) (L) : Sub (coY (fun x => dropK (μ x)) x L) := by
  rcases x with x | x
  · exact coX_sub x L
  · exact sub_map (sub_coin _) _

theorem tau_mono {a a' : Q → ℝ≥0∞} (h : ∀ q, a q ≤ a' q) (L ψ) :
    tau μ a c L ψ ≤ tau μ a' c L ψ := O2h.tot_mono (fun x _ ψ => onWt_mono h x ψ) ..

theorem tau_tsum {ι : Type} (k : ι → ℝ≥0∞) (a : ι → Q → ℝ≥0∞) (L ψ) :
    tau μ (fun q => ∑' l, k l * a l q) c L ψ = ∑' l, k l * tau μ (a l) c L ψ := by
  simp only [tau]
  rw [← O2h.tot_tsum]
  congr 1; funext x _ φ; exact onWt_tsum ..

theorem tau_mul (k : ℝ≥0∞) (a : Q → ℝ≥0∞) (L ψ) :
    tau μ (fun q => k * a q) c L ψ = k * tau μ a c L ψ := by
  simpa using tau_tsum (μ := μ) (c := c) (fun _ : Unit => k) (fun _ => a) L ψ

theorem tau_add (a a' : Q → ℝ≥0∞) (L ψ) :
    tau μ (fun q => a q + a' q) c L ψ = tau μ a c L ψ + tau μ a' c L ψ := by
  simp only [tau]
  rw [← O2h.tot_add]
  congr 1; funext x _ φ; exact onWt_add ..

theorem tau_rel (hT : c.Cost (wRead rel) T) (L ψ) : tau μ (ind {q | rel q}) c L ψ ≤ T * nsq ψ := by
  have := tot_le (drop_sub (μ := μ)) (fun _ _ => True) (wRead rel) 1
    (fun x _ => onWt (ind {q | rel q}) x) (fun _ _ => 0) (fun x s ψ _ =>
      ⟨always_of_forall _ (fun _ _ => trivial) _, by
        have := wp_mul (coY (fun x => dropK (μ x)) x s) 0 (fun _ _ => 0) ψ
        simp only [zero_mul] at this
        simpa [this] using onWt_rel x ψ⟩) hT (s := L) (ψ := ψ) trivial
  simpa [tau] using this

/-- A table that is hidden given the record gets little weight. -/
theorem ex_tau {ρ : Type} {ν : PMF (ρ × Log Q R)} {p : ℝ≥0∞} (hp : Hidden ν p)
    (hν : ∀ o ∈ ν.support, ∀ q, o.2.get q ≠ none → rel q) {k : ρ → GameY R M β X RX α}
    (hT : ∀ r, (k r).Cost (wRead rel) T) (L : ρ → Log Q R) (ψ) :
    (Ex ν fun o => tau μ (ind (keys o.2)) (k o.1) (L o.1) ψ) ≤ p * T * nsq ψ := by
  classical
  rw [Ex, ENNReal.tsum_prod']
  have hr : ∀ r, ∑' l, ν (r, l) * tau μ (ind (keys l)) (k r) (L r) ψ ≤
      (∑' l, ν (r, l)) * (p * T * nsq ψ) := fun r => by
    have hs : ∀ (E : Log Q R → Prop), Pr ν (fun o => o.1 = r ∧ E o.2) =
        ∑' l, ν (r, l) * if E l then 1 else 0 := fun E => by
      rw [pr_eq_ex, Ex, ENNReal.tsum_prod', tsum_eq_single r fun r' hr' => by simp [hr']]
      simp
    have h₀ : Pr ν (fun o => o.1 = r) = ∑' l, ν (r, l) := by simpa using hs fun _ => True
    rw [← tau_tsum]
    refine (tau_mono (a' := fun q => ((∑' l, ν (r, l)) * p) * ind {q | rel q} q)
      (fun q => ?_) _ _).trans ?_
    · by_cases hq : rel q
      · have := hp q r
        rw [hs fun l => l.get q ≠ none, h₀, mul_comm] at this
        refine le_trans (le_of_eq (tsum_congr fun l => ?_)) (this.trans (by simp [ind, hq]))
        by_cases e : l.get q = none <;> simp [ind, keys, e]
      · refine (ENNReal.tsum_eq_zero.2 fun l => ?_).trans_le zero_le
        by_cases hl : (r, l) ∈ ν.support
        · rw [ind, if_neg fun e : q ∈ keys l => hq (hν _ hl q e), mul_zero]
        · simp [(PMF.apply_eq_zero_iff _ _).2 hl]
    · rw [tau_mul, mul_assoc, mul_assoc]
      gcongr
      exact tau_rel (hT r) _ _
  refine (ENNReal.tsum_le_tsum hr).trans ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.tsum_prod', ν.tsum_coe, one_mul]

theorem tot_le_tau {p : ℝ≥0∞} {w : X → ℕ} (hp : ∀ x, Hidden (μ x) (w x * p))
    (hμ : ∀ x, ∀ o ∈ (μ x).support, ∀ q, o.2.get q ≠ none → rel q)
    (hT : c.Cost (wRead rel) T) {n : ℕ} (hn : c.Cost (wX w) n) (Lh L ψ) :
    tot (hidK μ) (fun x s => onSet (keys s.1) x) c (Lh, L) ψ ≤
      tau μ (ind (keys Lh)) c L ψ + n * p * T * nsq ψ := by
  induction c generalizing n Lh L ψ with
  | pure a => simp [tot]
  | sample ν k ih =>
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right
      (ih b (hT.of_sample b) (hn.of_sample b) Lh L ψ) _).trans ?_
    simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
    exact le_rfl
  | query x k ih =>
    have hT' := fun r => (hT.of_query.2 r).mono (Nat.sub_le _ _)
    obtain ⟨hw, hn'⟩ := hn.of_query
    rw [tot, tau, tot, onSet_eq, add_assoc]
    gcongr
    have a : ∀ (x : SigX R M β) (k : SigXR R M β x → GameY R M β X RX α),
        (∀ r Lh L ψ, tot (hidK μ) (fun x s => onSet (keys s.1) x) (k r) (Lh, L) ψ ≤
          tau μ (ind (keys Lh)) (k r) L ψ + n * p * T * nsq ψ) →
        wp ((fun o => (o.1, Lh, o.2)) <$> coX x L)
          (fun o φ => tot (hidK μ) (fun x s => onSet (keys s.1) x) (k o.1) o.2 φ) ψ ≤
        wp (coX x L) (fun o φ => tau μ (ind (keys Lh)) (k o.1) o.2 φ) ψ + n * p * T * nsq ψ :=
      fun x k h => by
        rw [wp_map]
        refine (wp_le (coX x L) (fun o φ => h o.1 Lh o.2 φ) _).trans ?_
        rw [wp_add, wp_mul]
        gcongr
        exact wp_nsq_le (coX_sub x L) ψ
    rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x
    · exact a (.inl (.inl (.act I))) k fun r => ih r (hT' r) (hn' r)
    · exact a (.inl (.inl (.query q))) k fun r => ih r (hT' r) (hn' r)
    · exact a (.inl (.inr (.ask q))) k fun r => ih r (hT' r) (hn' r)
    · refine (ih _ (hT' ()) (hn' ()) _ _ _).trans (add_le_add (tau_mono (fun y => ?_) _ _) le_rfl)
      unfold ind
      split_ifs with h₁ h₂
      · rfl
      · exact absurd (keys_filter h₁) h₂
      all_goals exact zero_le
    · exact a (.inr g) k fun r => ih r (hT' r) (hn' r)
    · simp only [hidK, coY, dropK, wp_map, wp_coin]
      refine (ex_mono _ (g := fun o => tau μ (ind (keys Lh)) (k o.1) L ψ +
        tau μ (ind (keys o.2)) (k o.1) L ψ + (n - w x : ℕ) * p * T * nsq ψ) fun o _ =>
          (ih _ (hT' _) (hn' _) _ _ _).trans (add_le_add ?_ le_rfl)).trans ?_
      · rw [← tau_add]
        refine tau_mono (fun y => ?_) _ _
        unfold ind
        by_cases h₁ : y ∈ keys Lh <;> by_cases h₂ : y ∈ keys o.2 <;> simp [keys_append, h₁, h₂]
      · rw [ex_add, ex_add, ex_const, add_assoc]
        refine add_le_add le_rfl ?_
        refine (add_le_add (ex_tau (hp x) (hμ x) hT' (fun _ => L) ψ) le_rfl).trans (le_of_eq ?_)
        rw [← add_mul, ← add_mul, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (show w x ≤ n from hw)]

end O2h
open O2h

/-- Tables drawn during the game are programmed on one side and dropped on the other. `Lh` is
hidden from the start. -/
theorem hide_tot (hμ : ∀ x, ∀ o ∈ (μ x).support, ∀ q, o.2.get q ≠ none → rel q)
    (hT : c.Cost (wRead rel) T) (hl : c.Cost (wLook rel) 0) (hf : ∀ a, Eff (f a))
    {Lh : Log Q R} (hh : ∀ q, Lh.get q ≠ none → rel q) (L ψ) :
    let real := wp (c.sim (coY fun x => progK (μ x)) (Lh ++ L)) (fun o => f o.1) ψ
    let ideal := wp (c.sim (coY fun x => dropK (μ x)) L) (fun o => f o.1) ψ
    let d := 2 * rt (T * tot (hidK μ) (fun x s => onSet (keys s.1) x) c (Lh, L) ψ)
    rt real ≤ rt ideal + d ∧ rt ideal ≤ rt real + d := by
  intro real ideal d
  have hrel : ∀ (x : SigX R M β ⊕ X) (S : Set Q) ψ, wRead rel x = 0 →
      4 * onSet (S ∩ {q | rel q}) x ψ = 0 := fun x S ψ h => by
    rcases x with (((I | q) | (q | ⟨q, r⟩)) | g) | x <;> simp_all [onSet, wRead]
  have H := hybrid_tot (realK_sub (μ := μ)) (fun s _ => ∀ q ∈ keys s.1, rel q) (wRead rel)
    (fun x s ψ => 4 * onSet (keys s.1 ∩ {q | rel q}) x ψ) (fun x s ψ => hrel x _ ψ)
    (fun x s ψ => hidK_inv hμ x s ψ) hT (f := fun o => f o.1) (fun o => hf o.1)
    (s := (Lh, L)) (ψ := ψ) hh
  have hd : rt (T * tot (hidK μ) (fun x s ψ => 4 * onSet (keys s.1 ∩ {q | rel q}) x ψ) c
      (Lh, L) ψ) ≤ d := by
    rw [O2h.tot_mul, mul_left_comm, rt_four]
    refine mul_le_mul_right (rt_mono (mul_le_mul_right (O2h.tot_mono (fun x s ψ => ?_) ..) _)) _
    rw [onSet_eq, onSet_eq]
    refine onWt_mono (fun q => ?_) _ _
    by_cases h₁ : q ∈ keys s.1 <;> by_cases h₂ : rel q <;> simp [ind, h₁, h₂]
  have e : ∀ s : Log Q R × Log Q R, (∀ q ∈ keys s.1, rel q) → keys s.1 ∩ {q | rel q} = keys s.1 :=
    fun s h => Set.inter_eq_left.2 h
  simp only [real, ideal, real_eq hμ hl f hh, ideal_eq c f Lh]
  exact ⟨(H.1 fun x s ψ h => (e s h).symm ▸ (dev_step x s ψ).1).trans (add_le_add le_rfl hd),
    (H.2 fun x s ψ h => (e s h).symm ▸ (dev_step x s ψ).2).trans (add_le_add le_rfl hd)⟩

/-- The same weights on games without further calls. -/
noncomputable abbrev wReadX (rel : Q → Prop) (x : SigX R M β) : ℕ := wRead (X := Empty) rel (.inl x)
noncomputable abbrev wLookX (rel : Q → Prop) (x : SigX R M β) : ℕ := wLook (X := Empty) rel (.inl x)

/-- One table drawn with a record. -/
theorem hide_local {ρ : Type} {ν : PMF (ρ × Log Q R)} {p : ℝ≥0∞} (hp : Hidden ν p)
    (hν : ∀ o ∈ ν.support, ∀ q, o.2.get q ≠ none → rel q) {k : ρ → GameX R M β α}
    (hT : ∀ r, (k r).Cost (wReadX rel) T) (hl : ∀ r, (k r).Cost (wLookX rel) 0)
    {g : ρ → α → Vec (Bas R M) → ℝ≥0∞} (hg : ∀ r a, Eff (g r a)) (L : ρ → Log Q R) (ψ) :
    let real := Ex ν fun o => wp ((k o.1).sim coX (o.2 ++ L o.1)) (fun a => g o.1 a.1) ψ
    let ideal := Ex ν fun o => wp ((k o.1).sim coX (L o.1)) (fun a => g o.1 a.1) ψ
    let d := 2 * T * rt p * rt (nsq ψ)
    rt real ≤ rt ideal + d ∧ rt ideal ≤ rt real + d := by
  intro real ideal d
  let up : GameX R M β α → GameY R M β Empty Empty.elim α := fun c =>
    c.subst fun x => Comp.ask (Q := SigX R M β ⊕ Empty) (R := SumR (SigXR R M β) Empty.elim) (.inl x)
  let μ : ∀ x : Empty, PMF (Empty.elim x × Log Q R) := fun x => x.elim
  have hs : ∀ k' (c : GameX R M β α) L, (up c).sim (coY k') L = c.sim coX L := fun k' c L => by
    simp only [up, sim_subst, sim_ask]; rfl
  have hT' : ∀ r, (up (k r)).Cost (wRead rel) T := fun r => Cost.subst (fun x => Cost.ask _) (hT r)
  have hl' : ∀ r, (up (k r)).Cost (wLook rel) 0 := fun r => Cost.subst (fun x => Cost.ask _) (hl r)
  have h0 : ∀ r, (up (k r)).Cost (wX fun _ => 0) 0 := fun r =>
    (Cost.zero _).mono_weight fun x => by cases x <;> exact le_rfl
  let e : ρ × Log Q R → ℝ≥0∞ := fun o => 4 * (T * tau μ (ind (keys o.2)) (up (k o.1)) (L o.1) ψ)
  have H : ∀ o ∈ ν.support,
      rt (wp ((k o.1).sim coX (o.2 ++ L o.1)) (fun a => g o.1 a.1) ψ) ≤
        rt (wp ((k o.1).sim coX (L o.1)) (fun a => g o.1 a.1) ψ) + rt (e o) ∧
      rt (wp ((k o.1).sim coX (L o.1)) (fun a => g o.1 a.1) ψ) ≤
        rt (wp ((k o.1).sim coX (o.2 ++ L o.1)) (fun a => g o.1 a.1) ψ) + rt (e o) := fun o ho => by
    have H := hide_tot (μ := μ) (fun x => x.elim) (hT' o.1) (hl' o.1) (hg o.1) (hν o ho) (L o.1) ψ
    have ht := tot_le_tau (μ := μ) (p := 0) (fun x => x.elim) (fun x => x.elim) (hT' o.1) (h0 o.1)
      o.2 (L o.1) ψ
    simp only [mul_zero, zero_mul, add_zero] at ht
    simp only [hs] at H
    have hd := mul_le_mul_right (rt_mono (mul_le_mul_right ht (T : ℝ≥0∞))) 2
    rw [← rt_four (_ * tau ..)] at hd
    exact ⟨H.1.trans (add_le_add le_rfl hd), H.2.trans (add_le_add le_rfl hd)⟩
  have hd : rt (Ex ν e) ≤ d := by
    have : Ex ν e ≤ 4 * (T ^ 2 * (p * nsq ψ)) := by
      have := ex_tau (μ := μ) hp hν hT' L ψ
      calc Ex ν e = 4 * (T * Ex ν fun o => tau μ (ind (keys o.2)) (up (k o.1)) (L o.1) ψ) := by
            simp only [e, Ex, ← ENNReal.tsum_mul_left, mul_left_comm]
        _ ≤ 4 * (T * (p * T * nsq ψ)) := by gcongr
        _ = _ := by ring
    refine (rt_mono this).trans (le_of_eq ?_)
    rw [rt_four, rt_mul, rt_of_sq, rt_mul]
    simp only [d, mul_assoc]
  exact ⟨(rt_Ex_le ν fun o ho => (H o ho).1).trans (add_le_add le_rfl hd),
    (rt_Ex_le ν fun o ho => (H o ho).2).trans (add_le_add le_rfl hd)⟩

/-- The same on `co`. -/
theorem hide_local_co {ρ : Type} {ν : PMF (ρ × Log Q R)} {p : ℝ≥0∞} (hp : Hidden ν p)
    (hν : ∀ o ∈ ν.support, ∀ q, o.2.get q ≠ none → rel q) {k : ρ → Game R M α}
    (hT : ∀ r, (k r).Cost (wq rel) T) {g : ρ → α → ℝ≥0∞} (hg : ∀ r a, g r a ≤ 1)
    (L : ρ → Log Q R) (ψ : Vec (Bas R M)) :
    let real := Ex ν fun o => cval (k o.1) (g o.1) (o.2 ++ L o.1) ψ
    let ideal := Ex ν fun o => cval (k o.1) (g o.1) (L o.1) ψ
    let d := 2 * T * rt p * rt (nsq ψ)
    rt real ≤ rt ideal + d ∧ rt ideal ≤ rt real + d := by
  let up : Game R M α → GameX R M Unit α := fun c =>
    c.subst fun x => Comp.ask (Q := SigX R M Unit) (R := SigXR R M Unit) (.inl x)
  have hs : ∀ (c : Game R M α) L, (up c).sim coX L = c.sim co L := fun c L => by
    simp only [up, sim_subst, sim_ask]; rfl
  have H := hide_local hp hν (k := fun r => up (k r)) (T := T) (g := fun r => out (g r))
    (fun r => Cost.subst (fun x => (Cost.ask _).mono ?_) (hT r))
    (fun r => Cost.subst (w := fun _ => 0) (w' := wLookX rel) (fun x => Cost.ask _)
      (Cost.zero (k r)))
    (fun r => Eff.out (hg r)) L ψ
  · simp only [hs] at H
    exact H
  · rcases x with (I | q) | (q | ⟨q, r⟩) <;> simp [wRead, wq, weight]

end Sylvanite.Quantum
