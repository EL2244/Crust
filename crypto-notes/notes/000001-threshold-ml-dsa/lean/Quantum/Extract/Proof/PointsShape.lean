import Quantum.Extract.Proof.PointsRun
import Quantum.Extract.Proof.InductionGentle
/-! # Joint, Listed, Local and Single -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function Textbook Reset
open scoped ENNReal
variable {C T Q Y α β σ : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)

/-! ## Joint -/
theorem fst_logged (t : Player S C T Y R α) (E H L) (φ : (regs S C Y).Basis → ℂ) :
    Prod.fst <$> (compress mark (logged t E H) L).shadow φ = (compress mark t L).shadow φ := by
  induction t generalizing E H L φ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b E H L φ)
  | ask x k ih =>
    cases x with
    | other x => exact congrArg (Prog.ask x) (funext fun r => ih r E H L φ)
    | hash c => exact congrArg (Prog.draw _) (funext fun i => ih _ _ _ _ _)
    | extract τ => exact congrArg (Prog.draw _) (funext fun i => ih _ _ _ _ _)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun i => ih i E H L _)
  | layer l f k ih =>
    refine congrArg (Prog.draw _) (funext fun i => ?_)
    exact (Law.bind_assoc _ _ _).trans (congrArg (Prog.bind _) (funext fun v => ih E H L _))
theorem ends_leaves {P : α → Prop} {t : Player S C T Y R α} (h : Ends P t) (L) (φ : (regs S C Y).Basis → ℂ)
    (host : (x : Q) → σ → PMF (R x × σ)) (s) : ∀ r ∈ (lawWith host ((compress mark t L).shadow φ) s).support, P r.1 := by
  induction t generalizing L φ s with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw p k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) _ _ _ r hr
  | ask x k ih =>
    cases x <;> (intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih _ (h _) _ _ _ r hr)
  | act m op k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) _ _ _ r hr
  | layer l f k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    change r ∈ (lawWith host ((every _).bind _) s).support at hr
    rw [lawWith_bind] at hr
    obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih h _ _ _ r hr
theorem pr_le_of {p : PMF α} {E E' : α → Prop} (h : ∀ a ∈ p.support, E a → E' a) : pr p E ≤ pr p E' :=
  ENNReal.toReal_mono (by rw [measure_eq]; exact avg_ne_top _ _) (PMF.toOuterMeasure_mono p fun a ha => h a ha.2 ha.1)
theorem pr_or (p : PMF α) (E E' : α → Prop) : pr p (fun a => E a ∨ E' a) ≤ pr p E + pr p E' := by
  have top (E : α → Prop) : p.toOuterMeasure {y | E y} ≠ ⊤ := by rw [measure_eq]; exact avg_ne_top _ _
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, top _⟩)
    (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) {y | E y} {y | E' y})
  rwa [ENNReal.toReal_add (top _) (top _)] at this
theorem chance_map (host : (x : Q) → σ → PMF (R x × σ)) (s) (g : α → β) (p : Prog Q R α) (E : β × σ → Prop) :
    chance host s E (g <$> p) = chance host s (fun r => E (g r.1, r.2)) p := by
  rw [chance, chance, lawWith_map, pr, pr, PMF.toOuterMeasure_map_apply]; rfl
theorem joined_of (hG : Gentle) (hB : Binding) : Joint := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ host s G
  have e : Prod.fst <$> G = simulated mark t ψ := fst_logged mark t [] [] ∅ _
  refine ⟨e, fun bad V h => ?_, fun o j q d h l γ γ' E one fits rare apart still bl => ?_⟩
  · rw [← e, chance_map]
    exact pr_le_of fun r hr => ends_leaves mark h ∅ _ host s r hr
  · intro p x e' p'
    have g := hG C T Q Y α σ R S mark t ψ o j q d h l γ host s E one fits rare still bl
    have b := hB C T Q Y α σ R S mark t ψ o j q d h l γ γ' host s one fits rare apart still
    have k : chance host s E (simulated mark t ψ) ≤ p' + e' := by
      rw [← e, chance_map]
      refine (pr_le_of fun r _ hr => ?_).trans ((pr_or _ _ _).trans (add_le_add le_rfl b))
      by_cases m : Missed mark r.1.2.1 r.1.2.2
      exacts [.inr m, .inl ⟨hr, m⟩]
    refine ⟨by linarith [(abs_sub_le_iff.1 g.1).1], g.2.1.trans (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _)⟩

/-! ## Local -/
theorem thin_run {t : Player S C T Y R α} {ok q d h m n} (L) {φ : (regs S C Y).Basis → ℂ} (c : t.Caps (· matches .hash _) ok q d h)
    (u : Within m φ) (e : m + q + h ≤ n) : Thin n (compress mark t L) φ := by
  induction t generalizing q d h m L φ with
  | ret a => exact u.mono (by omega)
  | draw p k ih => exact fun b hb => ih b L (c b hb) u e
  | ask x k ih =>
    cases x with
    | other x => exact ⟨u.mono (by omega), fun r => ih r L (c.2 r) u e⟩
    | extract τ => exact ⟨u.mono (by omega), fun i => ih _ L (c.2 _) (u.part _) e⟩
    | hash x =>
      have : 1 ≤ h := c.1
      exact ⟨u.mono (by omega), fun i => ih _ _ (c.2 _) (u.look L x _) (by simp; omega)⟩
  | act m' op k ih => exact ⟨u.mono (by omega), fun i => ih i L (c.2 i) (((sparse C T Q Y R S φ m L).2 u).2.2.2.1 _) e⟩
  | layer l f k ih =>
    have := c.2.1
    have w := u.query L l f
    exact ⟨u.mono (by omega), fun _ => ⟨w.mono (by omega), fun v =>
      ih L c.2.2.2 (((sparse C T Q Y R S _ _ L).2 w).2.2.2.2 _ _) (by omega)⟩⟩
theorem slot_same {L L' : Finset C} (f : S.X → Code C T Y R S.V) (x : Fin S.K → S.X) (i : Fin S.K)
    (h : ∀ c k, f (x i) = .ask (.hash c) k → (c ∈ L ↔ c ∈ L')) (φ : (regs S C Y).Basis → ℂ) :
    query L {i} f *ᵥ at_ x φ = query L' {i} f *ᵥ at_ x φ := by
  have e (L : Finset C) : query L {i} f *ᵥ at_ x φ = query L {i} (fun _ => f (x i)) *ᵥ at_ x φ := by
    simp only [query_mulVec, ← at_onDB]; rw [adds_at]
  have idle (z : ∀ D : DB C Y, hashed (f (x i)) D = 0) (L : Finset C) :
      query L {i} (fun _ => f (x i)) *ᵥ at_ x φ = at_ x φ := by
    rw [query_mulVec, adds_mulVec]
    conv_rhs => rw [← Extract.turn_turn L (at_ x φ)]
    congr 1; funext w; congr 1
    exact Prod.ext rfl (Prod.ext (funext fun j => by simp [back, z]) rfl)
  rw [e, e]
  cases g : f (x i) with
  | ret a => rw [← g, idle (by simp [g, hashed]), idle (by simp [g, hashed])]
  | draw p k => rw [← g, idle (by simp [g, hashed]), idle (by simp [g, hashed])]
  | ask y k =>
    cases y with
    | hash c =>
      have r (D D' : DB C Y) (u : D c = D' c) : hashed (S := S) (.ask (.hash c) k) D = hashed (.ask (.hash c) k) D' := by
        simp only [hashed, u]
      rw [const_query L {i} _ c r, const_query L' {i} _ c r, G, G, gate, gate, if_congr (h c k g) rfl rfl]
    | extract τ => rw [← g, idle (by simp [g, hashed]), idle (by simp [g, hashed])]
    | other y => rw [← g, idle (by simp [g, hashed]), idle (by simp [g, hashed])]
theorem query_same {L L' : Finset C} (f : S.X → Code C T Y R S.V) (x : Fin S.K → S.X) (l : Finset (Fin S.K))
    (h : ∀ i ∈ l, ∀ c k, f (x i) = .ask (.hash c) k → (c ∈ L ↔ c ∈ L')) (φ : (regs S C Y).Basis → ℂ) :
    query L l f *ᵥ at_ x φ = query L' l f *ᵥ at_ x φ := by
  induction l using Finset.induction_on with
  | empty => rw [query_empty, query_empty]
  | insert i l hi ih =>
    rw [query_insert L l f _ hi, query_insert L' l f _ hi, ih fun j hj => h j (Finset.mem_insert_of_mem hj), ← at_query]
    exact slot_same f x i (h i (Finset.mem_insert_self _ _)) _
theorem «local» : Local := by
  intro C T Q Y α R S _ _ _ _
  refine ⟨fun L l f x φ hφ => ?_, fun L c v => ?_, fun mark t ψ ok q d h c =>
    thin_run mark ∅ c ((sparse C T Q Y R S 0 0 ∅).1 ψ) (by omega)⟩
  · have e : φ = at_ (S := S) x φ := funext fun z => by
      by_cases k : φ z = 0
      · simp [at_, k]
      · simp [at_, hφ z k]
    rw [e]
    refine query_same f x l (fun i hi c k g => ?_) φ
    rw [Finset.mem_union, Finset.mem_compl]
    exact ⟨.inl, fun u => u.resolve_right fun n => n (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, k, g⟩)⟩
  · rw [look_eq, look_eq, gate, gate]; simp

/-! ## Single -/
theorem single : Single := by
  intro C T Q Y α R S _ _ _ _ mark t o enc c q d n L ht
  induction t generalizing q d n L with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b _ _ _ L (ht b hb)
  | ask x k ih =>
    cases x with
    | hash x => exact caps_measuring ((look_keeps L x).trans (one_eq _ _)) fun v => ih _ _ _ _ _ (ht.2 _)
    | extract τ => exact caps_measuring ((find_keeps _).trans (one_eq _ _)) fun v => ih _ _ _ _ _ (ht.2 _)
    | other x => exact ⟨ht.1, fun r => ih r _ _ _ L (ht.2 r)⟩
  | act m op k ih => exact ⟨(onOwn_keeps ht.1).trans (one_eq _ _), fun i => ih i _ _ _ L (ht.2 i)⟩
  | layer l f k ih =>
    refine ⟨(Fin.sum_univ_one _).trans ((query_keeps l f L).trans (one_eq _ _)), fun _ => ⟨fun x => ?_, ht.2.1, ht.2.2.1, ih _ _ _ L ht.2.2.2⟩⟩
    rcases ht.1 x with ⟨c, e, g⟩ | ⟨g, hg, e⟩
    · exact .inr ⟨0, by simp only [g]; rfl⟩
    · simp only [e]; rwa [rest_lift (S := regs S C Y)]

/-! ## Listed -/
/-- The vector ψ beside one database. -/
def fixedAt (D : DB C Y) (ψ : S.Basis → ℂ) (z : (regs S C Y).Basis) : ℂ := if db z = D then ψ (own z) else 0
theorem mass_fixedAt (D : DB C Y) (ψ : S.Basis → ℂ) : mass (fixedAt D ψ) = mass ψ := by
  rw [mass_eq]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single D] <;> simp +contextual [fixedAt]
theorem onOwn_fixedAt (M) (D : DB C Y) (ψ : S.Basis → ℂ) : onOwn M *ᵥ fixedAt D ψ = fixedAt D (M *ᵥ ψ) := funext fun z => by
  rw [onOwn_mulVec]; unfold fixedAt; simp only [db_mk, own_mk]; split_ifs with h
  · exact Finset.sum_congr rfl fun b _ => congrArg _ (if_pos h)
  · exact Finset.sum_eq_zero fun b _ => (congrArg _ (if_neg h)).trans (mul_zero _)
theorem look_old {L : Finset C} {c : C} (hc : c ∈ L) {D : DB C Y} {y} (hy : D c = some y) (ψ : S.Basis → ℂ) (v : Y ⊕ Y) :
    look L c v *ᵥ fixedAt D ψ = if v = .inl y then fixedAt D ψ else 0 := funext fun z => by
  rw [look_eq, ← mulVec_mulVec, G_of_mem L _ hc]
  cases v with
  | inl u =>
    rw [J_inl]
    by_cases k : u = y
    · subst k; rw [if_pos rfl, fixedAt]
      split_ifs with a b b
      exacts [rfl, rfl, (a (b ▸ hy)).elim, rfl]
    · rw [if_neg (c := Sum.inl u = Sum.inl y) (by simpa using k), fixedAt]
      split_ifs with a b
      exacts [(k (Option.some_injective _ (a.symm.trans (b ▸ hy)))).elim, rfl, rfl]
  | inr u =>
    rw [J_inr, fixedAt, if_neg (c := db (put z c none) = D) fun e => by simpa [hy] using congrFun e c]; simp
theorem look_new {L : Finset C} {c : C} (hc : c ∉ L) {D : DB C Y} (hy : D c = none) (ψ : S.Basis → ℂ) (v : Y ⊕ Y) :
    look L c v *ᵥ fixedAt D ψ =
      v.elim (fun y => (1 / (√(Fintype.card Y) : ℝ) : ℂ) • fixedAt (update D c (some y)) ψ) fun _ => 0 := funext fun z => by
  have g (u : Option Y) : (G S Y L c *ᵥ fixedAt D ψ) (put z c u) = swap u none * fixedAt D ψ (put z c none) := by
    rw [G_put L _ hc, Finset.sum_eq_single none _ (by simp)]
    intro w _ hw
    rw [fixedAt, if_neg (c := db (put z c w) = D) fun e => hw (by simpa [hy] using congrFun e c), mul_zero]
  rw [look_eq, ← mulVec_mulVec]
  cases v with
  | inl y =>
    rw [J_inl, Sum.elim_inl, Pi.smul_apply, fixedAt]
    by_cases k : db z c = some y
    · have := g (db z c)
      rw [put_self] at this
      rw [if_pos k, this, k, fixedAt, db_put, own_put, smul_eq_mul]
      refine congrArg₂ _ rfl (if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl)
      · rw [← e, update_idem, ← k, update_eq_self]
      · rw [e, update_idem, ← hy, update_eq_self]
    · rw [if_neg k, if_neg fun e : db z = _ => k (by rw [e, update_self]), smul_zero]
  | inr y => rw [J_inr, g]; simp [swap]
theorem form_listed (host : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) (φ : α × σ → ℝ≥0∞)
    {t : Player S C T Y R α} {q d} (ht : t.Caps (fun _ => false) (fun f => ∃ g, f = lift g) q d 0) (L : Finset C) (D : DB C Y)
    (hL : ∀ c, c ∈ L ↔ D c ≠ none) (ψ : S.Basis → ℂ) (s : σ) :
    Tree.form (S := regs S C Y) host val φ (compress mark t L) (fixedAt D ψ) s = (listed mark t D).form host val φ ψ s := by
  induction t generalizing q d L D ψ s with
  | ret a => exact congrArg (fun m => φ (a, s) * .ofReal m) (mass_fixedAt D ψ)
  | draw p k ih =>
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ p.support
    · rw [ih b (ht b hb) L D hL]
    · rw [not_not.1 (mt (PMF.mem_support_iff p b).2 hb), zero_mul, zero_mul]
  | ask x k ih =>
    cases x with
    | other x => exact tsum_congr fun r => by rw [ih r.1 (ht.2 _) L D hL]
    | extract τ =>
      rw [compress, Extract.form_measuring, Finset.sum_eq_single (first mark τ D) (fun v _ hv => ?_) (by simp), listed,
        ← ih _ (ht.2 _) L D hL]
      · congr 1; funext z; rw [part_mulVec, fixedAt]; split_ifs with a b b <;> simp_all
      · rw [part_zero (P := (first mark τ · = v)) (φ := fixedAt D ψ) fun z hz => if_neg fun e => hv (by rw [← hz, e]), form_zero]
    | hash c =>
      have up (y : Y) (c') : c' ∈ insert c L ↔ update D c (some y) c' ≠ none := by
        by_cases e : c' = c <;> simp [e, update_of_ne, hL]
      rw [compress, Extract.form_measuring, listed, Tree.form]
      cases hD : D c with
      | some y =>
        have hc := (hL c).2 (by simp [hD])
        simp only [look_old hc hD, Option.elim, tsum_pure_mul']
        rw [Finset.sum_eq_single (.inl y) (fun v _ hv => by rw [if_neg hv, form_zero]) (by simp), if_pos rfl]
        have e : update D c (some y) = D := by rw [← hD, update_eq_self]
        have := ih y (ht.2 y) _ _ (up y) ψ s
        rwa [e] at this ⊢
      | none =>
        have hc : c ∉ L := fun h => (hL c).1 h hD
        simp only [look_new hc hD, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, id, Option.elim, form_smul, tsum_fintype]
        rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun y : Y => Tree.form _ _ _ _ (0 : (regs S C Y).Basis → ℂ) _) fun _ _ => form_zero ..,
          add_zero]
        refine Finset.sum_congr rfl fun y _ => congrArg₂ _ ?_ (ih y (ht.2 y) _ _ (up y) ψ s)
        have := norm_div_root (Y := Y) 1
        rw [this, norm_one, one_pow, one_div, ENNReal.ofReal_inv_of_pos card_pos', ENNReal.ofReal_natCast]
        exact (PMF.uniformOfFintype_apply y).symm
  | act m op k ih => exact Finset.sum_congr rfl fun i _ => by rw [onOwn_fixedAt, ih i (ht.2 i) L D hL]
  | layer l f k ih =>
    have e : query L l f *ᵥ fixedAt D ψ = fixedAt D ψ := by
      rw [query_mulVec, adds_mulVec]
      conv_rhs => rw [← Extract.turn_turn L (fixedAt D ψ)]
      congr 1; funext w; congr 1
      refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
      obtain ⟨g, hg⟩ := ht.1 (w.1 j)
      simp [back, hg, hashed_lift]
    have r (x) : rest (S := regs S C Y) (f x) = rest (S := S) (f x) := by
      obtain ⟨g, hg⟩ := ht.1 x
      rw [hg, rest_lift (S := regs S C Y), rest_lift]
    rw [Induct.form_layer, e, listed, Tree.form, ← ih ht.2.2.2 L D hL]
    simp only [r]; rfl
theorem caps_listed {t : Player S C T Y R α} {o j q d} (ht : t.Caps (fun _ => false) (fun f => ∃ g, Law.Plain o g j ∧ f = lift g) q d 0)
    (D : DB C Y) : (listed mark t D).Caps (fun _ => false) (Law.Plain o · j) q d 0 := by
  induction t generalizing q d D with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) D
  | ask x k ih =>
    cases x with
    | other x => exact ⟨ht.1, fun r => ih r (ht.2 r) D⟩
    | extract τ => exact ih _ (ht.2 _) D
    | hash c => exact fun y _ => ih y (ht.2 y) _
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) D⟩
  | layer l f k ih => exact ⟨fun x => plain_rest (.inr (ht.1 x)), ht.2.1, ht.2.2.1, ih ht.2.2.2 D⟩
theorem listed_skip {t : Player S C T Y R α} (h : Blind t) (D : DB C Y) : listed mark (skip t) D = listed mark t D := by
  induction t generalizing D with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b (h b) D)
  | ask x k ih =>
    cases x with
    | other x => exact congrArg (Tree.ask x) (funext fun r => ih r (h r) D)
    | extract τ => exact (ih none h.2 D).trans (by rw [listed, h.1 (first mark τ D)])
    | hash c => exact congrArg (Tree.draw _) (funext fun y => ih y (h y) _)
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun i => ih i (h i) D)
  | layer l f k ih => exact congrArg (Tree.layer l _) (ih h D)
theorem caps_weaker {c : Q → Bool} {ok ok' : Prog Q R S.V → Prop} (w : ∀ f, ok f → ok' f) {t : Tree S Q R α} {q d n}
    (h : t.Caps c ok q d n) : t.Caps c ok' q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨fun x => w _ (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem listed_holds : Listed := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d host s one ht still
  have main {t : Player S C T Y R α} (ht : t.Caps (fun _ => false) (fun f => ∃ g, Law.Plain o g j ∧ f = lift g) q d 0) :
      lawWith host (simulated mark t ψ) s = lawWith host ((listed mark t fun _ => none).shadow ψ) s := by
    let val : σ → Prog Q R S.V → S.V := value host
    have hv : ∀ f s, Law.Plain o f j → lawWith host f s = .pure (val s f, s) := fun f s u => Lifting.law_value still u s
    refine Lifting.eq_of_means fun φ => ?_
    have c' := caps_compress mark (c := fun _ => false) ∅ (t := t) (o := o) (j := j) (q := q) (d := d) (n := 0)
      (Induct.caps_unmark (fun x => by cases x <;> rfl) (caps_weaker (fun f h => .inr h) ht))
    exact (mean_eq_form (S := regs S C Y) host val φ c' hv ((mass_empty (C := C) (Y := Y) ψ).trans one) s).trans
      ((form_listed mark host val φ (caps_weaker (fun f ⟨g, _, e⟩ => ⟨g, e⟩) ht) ∅ _ (by simp) ψ s).trans
        (mean_eq_form host val φ (caps_listed mark ht _) hv one s).symm)
  refine ⟨main ht, fun bl => ?_⟩
  rw [main ht, exact C T Q Y α σ R S mark t ψ o j q d host s one (caps_weaker (fun f h => .inr h) ht) still,
    main (Extract.caps_skip ht), listed_skip mark bl]
end Quantum.Extract
