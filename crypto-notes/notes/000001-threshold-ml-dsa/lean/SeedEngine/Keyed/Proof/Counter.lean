import SeedEngine.Keyed.Statement.Counter
import SeedEngine.Keyed.Proof.Parts
import Common.Tools.StatDistBind
/-! Counter mode. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical
open scoped ENNReal

section Switch
variable {Blk : Type} [Fintype Blk] [Nonempty Blk] {n : ℕ}

theorem repeats_le : mean (unif (Fin n → Blk)) (fun y => ind (¬ Injective y)) ≤ (n.choose 2 : ℕ) / Fintype.card Blk := by
  have one (i j : Fin n) (h : i ≠ j) : mean (unif (Fin n → Blk)) (fun y => ind (y i = y j)) = (Fintype.card Blk : ℝ≥0∞)⁻¹ := by
    let e : Equiv.Perm (Blk × (Fin n → Blk)) :=
      ⟨fun z => (z.2 i, update z.2 i z.1), fun z => (z.2 i, update z.2 i z.1), fun z => by simp, fun z => by simp⟩
    have k := mean_unif_equiv e fun z => ind (z.2 i = z.2 j)
    simp only [mean_unif_prod, mean_const, e, Equiv.coe_fn_mk, update_self, update_of_ne h.symm] at k
    refine k.symm.trans ((mean_comm _ _ _).trans ((mean_congr _ fun y _ => ?_).trans (mean_const _ _)))
    exact (mean_ind_eq _ _).trans (unif_apply _)
  let S : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2
  refine (mean_ind_mono (E' := fun y => ∃ p ∈ S, y p.1 = y p.2) _ fun y _ h => ?_).trans ((mean_ind_exists_le S _ _).trans ?_)
  · obtain ⟨i, j, e, ne⟩ := not_injective_iff.1 h
    rcases lt_or_gt_of_ne ne with l | l
    exacts [⟨(i, j), by simpa [S] using l, e⟩, ⟨(j, i), by simpa [S] using l, e.symm⟩]
  · rw [sum_congr rfl fun p hp => one p.1 p.2 (mem_filter.1 hp).2.ne, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    gcongr
    have := Fintype.card_product_filter_lt (α := Fin n)
    simp only [Fintype.card_fin] at this
    exact_mod_cast this.le

theorem switch (c : Fin n ↪ Blk) :
    statDist ((unif (Equiv.Perm Blk)).map fun π i => π (c i)) (unif (Fin n → Blk)) ≤ (n.choose 2 : ℕ) / Fintype.card Blk := by
  set p := (unif (Equiv.Perm Blk)).map fun π i => π (c i) with hp
  have mass (y : Fin n → Blk) : p y = mean (unif (Equiv.Perm Blk)) fun π => ind ((fun i => π (c i)) = y) := by
    rw [← mean_ind_eq, hp, mean_map]
  have same {y y' : Fin n → Blk} (h : Injective y) (h' : Injective y') : p y = p y' := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ h h'
    rw [mass, mass, ← mean_unif_equiv (Equiv.mulLeft σ) fun π => ind ((fun i => π (c i)) = y')]
    refine mean_congr _ fun π _ => ind_congr ⟨fun e => funext fun i => ?_, fun e => funext fun i => σ.injective ?_⟩
    · exact (congrArg σ (congrFun e i)).trans (hσ i)
    · exact (congrFun e i).trans (hσ i).symm
  have zero {y : Fin n → Blk} (h : ¬ Injective y) : p y = 0 := by
    rw [mass, mean_ind_eq_zero]
    rintro π - rfl
    exact h (π.injective.comp c.injective)
  have low {y : Fin n → Blk} (h : Injective y) : unif (Fin n → Blk) y ≤ p y := by
    rw [unif_apply, ENNReal.inv_le_iff_le_mul (fun _ => by simp) fun e => absurd e (ENNReal.natCast_ne_top _), ← p.tsum_coe,
      tsum_fintype, ← nsmul_eq_mul, ← card_univ]
    refine sum_le_card_nsmul _ _ _ fun y' _ => ?_
    by_cases h' : Injective y'
    exacts [(same h' h).le, (zero h').le.trans zero_le]
  rw [statDist_comm, statDist_le_iff (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  refine le_trans ?_ repeats_le
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases h : Injective y
  · rw [tsub_eq_zero_of_le (low h)]; exact zero_le
  · exact tsub_le_self.trans (le_of_eq (by simp only [ind_pos h, mul_one]))
end Switch

section Once
variable {O L κ α σ : Type} {RO : O → Type} {Y : L → Type} {long : L → Prop}

theorem kept_idle (ν : (l : L) → PMF (Y l)) (g : (l : L) → Y l) {p : Prog (O ⊕ L) (Two RO Y) α} (hp : p.Calls Sum.isRight 0)
    (T : (l : L) → Option (Y l)) : Prod.fst <$> p.serve (keeps ν) T = p.via (answering g) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample, fun b => ih b (hp b)]
  | hc x f ih =>
    rcases x with y | l
    · simp only [serve_seq, serve_call, keeps, bind_map_left, map_bind, via_bind, via_call, answering, fun r => ih r (hp.2 r)]
    · exact absurd hp.1 (by simp)

variable (h : (c : O) → σ → PMF (RO c × σ))

/-- The mean after the one call, by the answer. -/
theorem kept_once (ν : (l : L) → PMF (Y l)) (g : (l : L) → Y l) {l : L} {f : Y l → Prog (O ⊕ L) (Two RO Y) α}
    (hf : ∀ v, (f v).Calls Sum.isRight 0) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (aside ν (call (R := Two RO Y) (.inr l) >>= f)) s) φ =
      mean (ν l) fun v => mean (lawWith h ((f v).via (answering g)) s) φ := by
  simp only [aside, serve_seq, serve_call, keeps, bind_map_left, map_bind, mean_lawWith_sample_seq, fun v T => kept_idle ν g (hf v) T]

theorem once (ν : (l : L) → PMF (Y l)) (μ : PMF κ) (g : κ → (l : L) → Y l) (e : ∀ l, long l → ν l = μ.map (g · l))
    {B : Prog (O ⊕ L) (Two RO Y) α} (h₁ : B.Calls Sum.isRight 1) (h₀ : B.Calls (Sum.elim (fun _ => false) fun l => ¬ long l) 0)
    (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (aside ν B) s) φ = mean μ fun k => mean (lawWith h (B.via (answering (g k))) s) φ := by
  induction B using Prog.induction_do generalizing s with
  | hp a => simp only [aside, serve_pure, map_pure, via_pure, mean_const]
  | hs β l f ih =>
    have ih := fun b => ih b (h₁ b) (h₀ b)
    simp only [aside] at ih
    simp only [aside, serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample, mean_lawWith_sample_seq, ih]
    exact mean_comm _ _ _
  | hc x f ih =>
    rcases x with y | l
    · have ih := fun r => ih r (h₁.2 r) (h₀.2 r)
      simp only [aside] at ih
      simp only [aside, serve_seq, serve_call, keeps, bind_map_left, map_bind, via_bind, via_call, answering, mean_lawWith_call_seq, ih]
      exact mean_comm _ _ _
    · have k₀ := μ.support_nonempty.some
      rw [kept_once h ν (g k₀) (f := f) h₁.2, e l (by simpa using h₀.1), mean_map]
      refine mean_congr _ fun k _ => ?_
      rw [via_bind, via_call, ← kept_idle ν (g k₀) (p := f _) (h₁.2 _) fun _ => none, kept_idle ν (g k) (p := f _) (h₁.2 _)]
      rfl

theorem close [∀ l, Nonempty (Y l)] (ν ν' : (l : L) → PMF (Y l)) {δ : ℝ≥0∞} (e : ∀ l, long l → excess (ν l) (ν' l) ≤ δ)
    {B : Prog (O ⊕ L) (Two RO Y) α} (h₁ : B.Calls Sum.isRight 1) (h₀ : B.Calls (Sum.elim (fun _ => false) fun l => ¬ long l) 0)
    (s : σ) {φ : α × σ → ℝ≥0∞} (hφ : ∀ r, φ r ≤ 1) :
    mean (lawWith h (aside ν B) s) φ ≤ mean (lawWith h (aside ν' B) s) φ + δ := by
  induction B using Prog.induction_do generalizing s with
  | hp a => exact le_self_add
  | hs β l f ih =>
    have ih := fun b => ih b (h₁ b) (h₀ b) s
    simp only [aside] at ih
    simp only [aside, serve_seq, serve_sample, bind_map_left, map_bind, mean_lawWith_sample_seq]
    rw [← mean_add_const]
    exact mean_mono _ fun b _ => ih b
  | hc x f ih =>
    rcases x with y | l
    · have ih := fun r => ih r (h₁.2 r) (h₀.2 r)
      simp only [aside] at ih
      simp only [aside, serve_seq, serve_call, keeps, bind_map_left, map_bind, mean_lawWith_call_seq]
      rw [← mean_add_const]
      exact mean_mono _ fun r _ => ih r.1 r.2
    · rw [kept_once h ν (fun _ => Classical.arbitrary _) (f := f) h₁.2, kept_once h ν' (fun _ => Classical.arbitrary _) (f := f) h₁.2]
      exact (mean_le_add_excess _ _ fun v => mean_le_one _ hφ).trans (add_le_add le_rfl (e l (by simpa using h₀.1)))
end Once

theorem inCounterMode : InCounterMode := by
  intro O L Blk κ RO Y _ _ _ _ _ _ E enc long C Y₀ _ _ gen b hb hg B h₁ h₀
  let g (π : Equiv.Perm Blk) (l : L) : Y l := if h : long l then C.join ⟨l, h⟩ fun i => π (C.ctr ⟨l, h⟩ i) else Classical.arbitrary _
  have via (π : Equiv.Perm Blk) : (B.via C.atLong).via (answering π) = B.via (answering (g π)) := by
    rw [via_via]
    congr 1
    funext c
    rcases c with y | l
    · rfl
    · simp only [Counter.atLong, g, answering]
      split_ifs
      · simp only [Counter.asking, via_map, via_every, via_call, answering, every_pure, map_pure]
      · rfl
  have law {Z : Type} (μ : PMF Z) (f : Z → Equiv.Perm Blk) (ν : (l : L) → PMF (Y l)) (e : ∀ l, long l → ν l = μ.map fun z => g (f z) l) :
      E.Pr (do let z ← sample μ; (B.via C.atLong).via (answering (f z))) = E.Pr (aside ν B) := by
    simp only [Env.Pr, via, Env.law_true, mean_lawWith_sample_seq]
    exact congrArg _ (mean_congr _ fun s _ => (once E.answer ν μ (fun z => g (f z)) e h₁ h₀ s _).symm)
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · let ν (l : L) : PMF (Y l) := (unif (Equiv.Perm Blk)).map (g · l)
    have d (l : L) (h : long l) : statDist (ν l) (unif (Y l)) ≤ b * (b - 1) / 2 / Fintype.card Blk := by
      rw [← unif_map_equiv (C.join ⟨l, h⟩)]
      refine le_trans (le_of_eq_of_le ?_ (statDist_map _ _ (C.join ⟨l, h⟩))) ((switch (C.ctr ⟨l, h⟩)).trans ?_)
      · simp only [ν, g, dif_pos h, PMF.map_comp]; rfl
      · rw [← Nat.cast_choose_two]
        gcongr
        exact hb _
    have pos : (0 : ℝ) ≤ b * (b - 1) / 2 / Fintype.card Blk := by rw [← Nat.cast_choose_two]; positivity
    rw [prg, prp, law (unif κ) enc (expanded gen) fun l h => (hg ⟨l, h⟩).trans (by simp only [g, dif_pos h]; rfl),
      law (unif (Equiv.Perm Blk)) (fun π => π) ν fun _ _ => rfl, sub_sub_sub_cancel_left]
    have side {a a' : (l : L) → PMF (Y l)} (e : ∀ l, long l → statDist (a l) (a' l) ≤ b * (b - 1) / 2 / Fintype.card Blk) :
        E.Pr (aside a B) ≤ E.Pr (aside a' B) + b * (b - 1) / 2 / Fintype.card Blk := by
      refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) pos ?_
      simp only [Env.law_true]
      rw [← mean_add_const]
      exact mean_mono _ fun s _ => close E.answer a a' (fun l h => excess_le_ofReal (e l h)) h₁ h₀ s fun _ => ind_le_one _
    exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (side d), sub_le_iff_le_add'.2 (side fun l h => statDist_comm _ _ ▸ d l h)⟩
  · rw [← mul_one b]
    refine Prog.Calls.via (fun x => ?_) h₁
    rcases x with y | l
    · exact Prog.Calls.call_zero rfl _
    · simp only [Counter.atLong]
      split_ifs with h
      · exact ((calls_every _ fun i => Prog.Calls.call_one _).mono (by simpa using hb ⟨l, h⟩)).map
      · trivial
  · rw [← one_mul n]
    refine Prog.Calls.via (fun x => ?_) hn
    rcases x with y | l
    · exact Prog.Calls.call_one _
    · simp only [Counter.atLong]
      split_ifs with h
      · exact ((calls_every (a := 0) _ fun i => Prog.Calls.call_zero rfl _).mono (by simp)).map
      · trivial

theorem cipherTerms : CipherTerms := by
  intro G _ X K π Y₀ _ _ F₀ gen long c h₁ h₂ h₃ Blk κ _ _ _ _ enc C b hb hg S A n hn F
  rw [longParts G X K π Y₀ F₀ gen long c h₁ h₂ h₃ S A n hn, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((c * n : ℕ) * (b * (b - 1) / 2 / Fintype.card Blk : ℝ))
    fun U _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul]; push_cast; ring)))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun m _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, card_range])))
  have k := longCalls _ _ _ _ Y₀ gen long ((Setting.solver X S F ∅ (.inl U) A).via π.asking) m 0
  exact (inCounterMode _ _ _ _ _ _ G.oracle enc long C Y₀ gen b hb hg _ k.2.1 k.2.2.1).1

theorem cipherKey : CipherKey := by
  intro G _ X K π Y₀ _ _ F₀ gen long c h₁ h₂ h₃ Blk κ _ _ _ _ enc C b hb hg S T a A n hn F D
  rw [(inParts _ _ _ _ _ π G.oracle _ _).trans (longStreams _ _ _ _ _ _ G.oracle F₀ gen long _ _ h₃
      ((partCalls _ _ _ _ π _ c n).2.2 K.Seeded long h₁ h₂ ((queries G X K F S T a A).2.2.2 n hn))), add_sub_add_left_eq_sub,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun m _ => ?_).trans
    (le_of_eq (by rw [nsmul_eq_mul, card_range, Nat.cast_mul])))
  have k := longCalls _ _ _ _ Y₀ gen long D m 0
  exact (inCounterMode _ _ _ _ _ _ G.oracle enc long C Y₀ gen b hb hg _ k.2.1 k.2.2.1).1

end SeedEngine.Keyed.Proof
