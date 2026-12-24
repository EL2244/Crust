import Quantum.Puncture.Proof.Lift
import Quantum.Lift.Proof.Mixture
/-! # Mixtures of tables, stops, reports, and the run with no find -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Matrix Reset MeasureTheory
open Textbook (M M_op M_shift M_measure measure measure_keeps pr ind Leaf part_eq)
open scoped ENNReal
variable {Q G Z α β γ σ ε : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs}

/-! ## Linear bounds pass to mixtures -/
/-- In each environment, f is the mean of one weight on the output of one program. -/
def IsMean (f : Env G RG → ℝ≥0∞) : Prop := ∃ (β : Type) (p : Prog G RG β) (φ : β → ℝ≥0∞), ∀ E, f E = avg (E.law p) φ
theorem law_draw (E : Env G RG) (p : PMF γ) (k : γ → Prog G RG β) : E.law (.draw p k) = p.bind fun b => E.law (k b) := by
  simp only [Env.law, lawWith, PMF.map_bind]; exact PMF.bind_comm _ _ _
theorem law_map (E : Env G RG) (f : α → β) (p : Prog G RG α) : E.law (f <$> p) = (E.law p).map f := by
  simp only [Env.law, lawWith_map, PMF.map_bind, PMF.map_comp]; rfl
theorem IsMean.mul {f : Env G RG → ℝ≥0∞} (h : IsMean f) (c : ℝ≥0∞) : IsMean fun E => c * f E := by
  obtain ⟨β, p, φ, e⟩ := h
  exact ⟨β, p, fun b => c * φ b, fun E => by simp only [e, avg, ← ENNReal.tsum_mul_left, mul_left_comm]⟩
theorem IsMean.add {f f' : Env G RG → ℝ≥0∞} (h : IsMean f) (h' : IsMean f') : IsMean fun E => f E + f' E := by
  obtain ⟨β, p, φ, e⟩ := h; obtain ⟨β', p', φ', e'⟩ := h'
  refine ⟨β ⊕ β', .draw (unif Bool) fun b => cond b (Sum.inl <$> p) (Sum.inr <$> p'), Sum.elim (2 * φ ·) (2 * φ' ·), fun E => ?_⟩
  have two (x : ℝ≥0∞) : 2⁻¹ * (2 * x) = x := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  have m {γ : Type} (u : PMF γ) (ψ : γ → ℝ≥0∞) : avg u (2 * ψ ·) = 2 * avg u ψ := by
    simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]
  rw [law_draw, avg_bind, tsum_fintype, Fintype.sum_bool]
  simp only [cond, law_map, Textbook.avg_map, Sum.elim_inl, Sum.elim_inr, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, m,
    two, e, e']
theorem IsMean.sum {ι : Type} (s : Finset ι) {f : ι → Env G RG → ℝ≥0∞} (h : ∀ j, IsMean (f j)) : IsMean fun E => ∑ j ∈ s, f j E := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, .ret (), fun _ => 0, fun E => by simp [avg]⟩
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih
theorem IsMean.mix {f : Env G RG → ℝ≥0∞} (h : IsMean f) {E : Env G RG} {a} (N : Mixture E a) : f E = ∫⁻ ω, f (N.part ω) ∂N.μ := by
  obtain ⟨β, p, φ, e⟩ := h
  simp only [e]; exact N.mean β p φ
theorem liftMix {E : Env G RG} {a : G → Bool} (hE : Tabled E a) (ν : (z : Z) → PMF (V z)) {ι : Type} (s : Finset ι) (t₀ : Term RG V)
    (t : ι → Term RG V) (c : ι → ℝ≥0∞) (c₀ c₁ : ℝ≥0∞) (h : ∀ E' : Env G RG, Still a E'.answer → ∀ g e,
      t₀.at E' g e + c₀ ≤ ∑ j ∈ s, c j * (t j).at E' g e + c₁) :
    t₀.val E ν + c₀ ≤ ∑ j ∈ s, c j * (t j).val E ν + c₁ := by
  obtain ⟨N⟩ := hE
  have one (u : Term RG V) : IsMean fun E => u.val E ν := ⟨_, _, u.φ, fun _ => rfl⟩
  have a (x : ℝ≥0∞) : x = ∫⁻ _, x ∂N.μ := by simp
  rw [(one t₀).mix N, (IsMean.sum s fun j => (one (t j)).mul (c j)).mix N, a c₀, a c₁, ← lintegral_add_right _ measurable_const,
    ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun ω => lift _ ν s t₀ t c c₀ c₁ (h _ (N.still ω))
theorem tabled_still {E : Env G RG} {a : G → Bool} (hs : Still a E.answer) : Tabled E a :=
  ⟨{ Ω := Unit, μ := Measure.dirac (), part := fun _ => E, still := fun _ => hs, mean := fun _ _ _ => by simp }⟩

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)
/-! ## Stops -/
theorem after_zero {P : γ → Prop} (p : Prog G RG γ) (hp : Leaves P p) (k : γ → Tree S G RG β) (φ ψ)
    (hk : ∀ r e, P r → fm E val (k r) φ ψ e = 0) (e) : fm E val (after p k) φ ψ e = 0 := by
  induction p generalizing e with
  | ret b => exact hk b e hp
  | draw p f ih => rw [after, fm_draw]; simp [fun b => ih b (hp b) e]
  | ask x f ih => exact ENNReal.tsum_eq_zero.2 fun r => mul_eq_zero_of_right _ (ih r.1 (hp r.1) r.2)
theorem dead_zero {mine rest : σ → Q → Prop} {dead : σ → Prop} (hd : ∀ s x, dead s → ¬ mine s x)
    (keep : ∀ x s, dead s → Leaves (fun r => dead r.2) (h x s)) (b) (t : Tree S Q R α) (ψ s e) (ds : dead s) :
    fm E val (watch h fin mine rest t s) (isFound b) ψ e = 0 := by
  induction t generalizing ψ s e with
  | ret a => simp [watch, fm_after, fm_ret]
  | draw p k ih => simp [watch, fm_draw, fun y => ih y ψ s e ds]
  | ask x k ih =>
    simp only [watch, hd s x ds, if_false]; split_ifs
    · simp [fm_ret]
    · exact after_zero E val _ (keep x s ds) _ _ _ (fun r e hr => ih r.1 ψ r.2 e hr) e
  | act m op k ih => simp only [watch, fm_act]; exact Finset.sum_eq_zero fun i _ => ih i _ s e ds
  | layer l f k ih =>
    rw [fm_watch_layer, ih _ s e ds, isFound_stopped]
    have : cut (Meets (mine s) l f) ψ = 0 := funext fun z => if_neg fun ⟨_, _, x, _, _, hx⟩ => hd s x ds hx
    simp [this, M, mass]
theorem stops_tree {mine rest stop : σ → Q → Prop} {dead : σ → Prop} (hd : ∀ s x, dead s → ¬ mine s x)
    (keep : ∀ x s, dead s ∨ stop s x → Leaves (fun r => dead r.2) (h x s)) {o c : Q → Bool} (ns : ∀ s x, stop s x → ¬ o x) (b)
    {t : Tree S Q R α} {q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    fm E val (watch h fin mine rest t s) (isFound b) ψ e =
      fm E val (watch h fin mine (fun s x => rest s x ∨ stop s x) t s) (isFound b) ψ e := by
  induction t generalizing q d n ψ s e with
  | ret a => rfl
  | draw p k ih =>
    simp only [watch, fm_draw]
    exact le_antisymm (wsum_le fun b hb => (ih b (ht b hb) ψ s e).le) (wsum_le fun b hb => (ih b (ht b hb) ψ s e).ge)
  | ask x k ih =>
    by_cases a : mine s x
    · simp only [watch, a, if_true]
    by_cases r : rest s x
    · simp only [watch, a, r, true_or, if_true, if_false]
    by_cases u : stop s x
    · simp only [watch, a, r, u, or_true, if_true, if_false]
      rw [after_zero E val _ (keep x s (.inr u)) _ _ _
        (fun r e hr => dead_zero E val h fin hd (fun x s ds => keep x s (.inl ds)) b _ ψ r.2 e hr) e]
      simp [fm_ret]
    · simp only [watch, a, r, u, or_self, if_false, fm_after]; exact tsum_congr fun r => by rw [ih _ (ht.2 _)]
  | act m op k ih => simp only [watch, fm_act]; exact Finset.sum_congr rfl fun i _ => ih i (ht.2 i) _ s e
  | layer l f k ih =>
    have same (z) : Meets (fun x => rest s x ∨ stop s x) l f z ↔ Meets (rest s) l f z := by
      rw [meets_or]; refine or_iff_left fun ⟨u, _, x, k', e', hx⟩ => ns s x hx ?_
      have := ht.1 (z.1 u); rw [e'] at this; exact this.1
    rw [fm_watch_layer, fm_watch_layer, ih ht.2.2.2]
    simp only [same]

/-! ## Reports -/
theorem caps_report (mine rest : σ → Q → Prop) {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s) : (report h mine rest t s).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    rw [report]; split_ifs
    · trivial
    · trivial
    · exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih =>
    refine ⟨test_keeps _ _, fun i => ?_⟩
    match i with
    | 0 => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
    | 1 => exact ⟨measure_keeps, fun _ => trivial⟩
    | 2 => trivial
theorem calls_report {mark : G → Bool} (mine rest : σ → Q → Prop) (t : Tree S Q R α) (s) {N}
    (c : Law.Calls mark ((t.skel.serve h s).bind fun r => fin r.1 r.2) N) : Law.Calls mark (report h mine rest t s).skel N := by
  induction t generalizing s N with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b s (c b hb)
  | ask x k ih =>
    rw [report]; split_ifs
    · trivial
    · trivial
    · rw [skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 ((Law.bind_assoc (h x s) _ _) ▸ c)).imp fun r _ u => ih r.1 r.2 u)
  | act m op k ih => exact fun o ho => ih o s (c o ho)
  | layer l f k ih =>
    intro o _
    match o with
    | 0 => exact ih s c
    | 1 => exact fun _ _ => trivial
    | 2 => trivial
theorem measure_met (mine : σ → Q → Prop) (l) (f : S.X → Prog Q R S.V) (s) (ψ : S.Basis → ℂ) :
    ∑ o, met mine (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s)) *
      M (measure S o *ᵥ cut (Meets (mine s) l f) ψ) = M (cut (Meets (mine s) l f) ψ) := by
  rw [← M_op measure_keeps (cut (Meets (mine s) l f) ψ)]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases a : ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (mine s) l f z
  · obtain ⟨z, e, u, hu, x, k', e', hx⟩ := a
    rw [met, ind, if_pos ⟨_, rfl, x, ⟨z, e, u, hu, x, k', e', rfl⟩, hx⟩, one_mul]
  · have : measure S o *ᵥ cut (Meets (mine s) l f) ψ = 0 := funext fun z => by
      rw [Textbook.measure, mulVec_diagonal, cut]; split_ifs with b c
      · exact (a ⟨z, b, c⟩).elim
      all_goals simp
    simp [this, M, mass]
theorem report_eq (mine rest : σ → Q → Prop) (t : Tree S Q R α) (ψ s e) :
    fm E val (report h mine rest t s) (met mine) ψ e = fm E val (watch h fin mine rest t s) anyFound ψ e := by
  have f0 (b) : anyFound (.found b : Verdict β) = 1 := by simp [anyFound, ind]
  have f2 : anyFound (.stopped : Verdict β) = 0 := by simp [anyFound, ind]
  induction t generalizing ψ s e with
  | ret a => simp [report, watch, fm_after, fm_ret, met_none, anyFound, ind]
  | draw p k ih => simp only [report, watch, fm_draw, ih]
  | ask x k ih =>
    simp only [report, watch]; split_ifs with a b
    · rw [fm_ret, fm_ret, f0, met, ind, if_pos ⟨_, rfl, x, rfl, a⟩]
    · rw [fm_ret, fm_ret, f2, met_none]
    · simp only [fm_after, ih]
  | act m op k ih => simp only [report, watch, fm_act, ih]
  | layer l f k ih =>
    rw [fm_watch_layer, f0, f2, one_mul, ← ih, ← measure_met mine l f s ψ, report, fm_act, Fin.sum_univ_three, test_zero, test_one, test_two]
    simp only [fm_ret, met_none]; rfl
theorem moves_report {G' τ : Type} {RG' : G' → Type} (g : (y : G) → τ → Prog G' RG' (RG y × τ)) (mine rest) (t : Tree S Q R α) (s u) :
    (report h mine rest t s).serve g (fun v u => .ret (v.map fun y => (y.1, y.2, u))) u =
      report (Law.nest h g) (fun z => mine z.1) (fun z => rest z.1) t (s, u) := by
  induction t generalizing s u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s u)
  | ask x k ih =>
    simp only [report]; split_ifs
    all_goals first | rfl | simp only [serve_after, Law.nest, after_map, ih]
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o s u)
  | layer l f k ih =>
    refine congrArg (Tree.act 2 _) (funext fun o => ?_)
    match o with
    | 0 => simp only [Tree.serve, ih, Law.serve_serve, serve_map, Functor.map_map]
    | 1 => rfl
    | 2 => rfl
theorem moves_extract {G' τ : Type} {RG' : G' → Type} (g : (y : G) → τ → Prog G' RG' (RG y × τ)) (rest c b) (t : Tree S Q R α) (s u i) :
    (extract h rest c b t s i).serve g (fun v u => .ret (v.map fun y => (y.1, y.2, u))) u =
      extract (Law.nest h g) (fun z => rest z.1) c b t (s, u) i := by
  induction t generalizing s u i with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s u i)
  | ask x k ih =>
    simp only [extract]; split_ifs
    all_goals first | rfl | simp only [serve_after, Law.nest, after_map, ih]
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o s u i)
  | layer l f k ih =>
    simp only [extract]; split_ifs
    · rfl
    all_goals
      refine congrArg (Tree.act 2 _) (funext fun o => ?_)
      match o with
      | 0 => simp only [Tree.serve, ih, Law.serve_serve, serve_map, Functor.map_map]
      | 1 => rfl
      | 2 => rfl
theorem moves : Moves := fun _ _ _ _ _ _ _ _ h fin mine rest t s =>
  ⟨(moves_watch h fin mine rest t s).1, fun G' τ RG' g u =>
    ⟨(moves_watch h fin mine rest t s).2 G' τ RG' g u, moves_report h g mine rest t s u, fun c b i => moves_extract h g rest c b t s u i⟩⟩

/-! ## The game against the run with no find -/
/-- The weight φ on runs that end as usual. -/
def onDone (φ : β → ℝ≥0∞) : Verdict β → ℝ≥0∞ | .done b => φ b | _ => 0
theorem far (u w : S.Basis → ℂ) {x : ℝ} (hx : 0 < x) (d : ℕ) (y) : M (u - w) ≤ .ofReal ((x + d) / x * mass (u - w)) + y :=
  le_add_right (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (mass_nonneg _)
    ((le_div_iff₀ hx).2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))))
theorem M_cut (P : S.Basis → Prop) (w) : M w = M (cut (¬ P ·) w) + M (cut P w) := by
  unfold M; rw [← ENNReal.ofReal_add (mass_nonneg _) (mass_nonneg _), add_comm, mass_cut_add]
theorem step_far (l : Finset (Fin S.K)) (v : S.X → S.V) (P : S.Basis → Prop) (u w) {x : ℝ} (hx : 0 < x) (d : ℕ) (y : ℝ≥0∞) :
    ENNReal.ofReal ((x + d) / (x + 1) * mass (shift l v u - shift l v (cut (¬ P ·) w))) + .ofReal (x + d) * y ≤
      .ofReal ((x + d) / x * mass (u - w)) + .ofReal (x + d) * (y + M (cut P w)) := by
  have s := step_found l v P u w hx (D := x + d) (by positivity)
  have p1 := mass_nonneg (u - w); have p3 := mass_nonneg (cut P w)
  rw [mul_add, add_comm (ENNReal.ofReal (x + d) * y), ← add_assoc, M, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add_left (ENNReal.ofReal_le_ofReal s) _
variable {K L a b a' b' : ℝ≥0∞} {hit : σ → Q → Prop} {φ : β → ℝ≥0∞}
/-- From the game to the punctured run. The part of w that a layer finds pays b. -/
theorem toward (leaf : Leaf S K L a b a' b') (hφ : ∀ y, φ y ≤ 1) {ok c} (t : Tree S Q R α) :
    ∀ {q d n : ℕ} (u w : S.Basis → ℂ) (s e) (x : ℝ), 0 < x → t.Caps c ok q d n →
    fm E val (t.serve h fin s) φ u e + (a * M u + b * M w) ≤
      K * (fm E val (watch h fin hit none' t s) (onDone φ) w e + fm E val (watch h fin hit none' t s) (isFound false) w e) +
      (a' * M u + b' * M w) + L * (.ofReal ((x + d) / x * mass (u - w)) +
        .ofReal (x + d) * fm E val (watch h fin hit none' t s) (isFound true) w e) +
      b * fm E val (watch h fin hit none' t s) (isFound true) w e := by
  induction t with
  | ret y =>
    intro q d n u w s e x hx _
    simp only [Tree.serve, watch, fm_after, fm_ret, isFound_done, zero_mul, mul_zero, tsum_zero, add_zero, onDone]
    rw [← psum_const (lawWith E (fin y s) e) (a * M u + b * M w), ← psum_const (lawWith E (fin y s) e) (a' * M u + b' * M w),
      ← psum_const (lawWith E (fin y s) e) (L * _)]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun r _ => (leaf.2 _ (hφ _) u w).trans (add_le_add_right (mul_le_mul_right (by simpa using far u w hx d 0) _) _)
  | draw p k ih =>
    intro q d n u w s e x hx c
    simp only [Tree.serve, watch, fm_draw]
    rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
      ← psum_const p (ENNReal.ofReal ((x + d) / x * mass (u - w)))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y u w s e x hx (c y hy)
  | ask y k ih =>
    intro q d n u w s e x hx c
    by_cases hy : hit s y
    · have top := fm_le E val (caps_serve (h := h) (ok' := fun _ => True) fin c (fun _ _ _ => trivial) s) hφ u e
      have one := leaf.2 1 le_rfl u w
      simp only [watch, hy, if_true, fm_ret, isFound_found, one_mul, onDone, zero_mul, zero_add] at one ⊢
      exact (add_le_add_left top _).trans (one.trans (le_add_right (add_le_add_right (mul_le_mul_right (far u w hx d _) _) _)))
    · simp only [Tree.serve, watch, hy, if_false, fm_after]
      set p := lawWith E (h y s) e
      rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
        ← psum_const p (ENNReal.ofReal ((x + d) / x * mass (u - w)))]
      simp only [← wsum_add, ← wsum_mul]
      exact wsum_le fun r _ => ih _ u w _ _ x hx (c.2 _)
  | act m op k ih =>
    intro q d n u w s e x hx c
    have p : 0 ≤ (x + d) / x := by positivity
    simp only [Tree.serve, watch, fm_act]
    rw [ofReal_op c.1 p u, ← M_op c.1 u, ← M_op c.1 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ s e x hx (c.2 i)
  | layer l f k ih =>
    intro q d n u w s e x hx c
    have same : cut (fun z => ¬ Meets (hit s) l f z ∧ ¬ Meets (none' s) l f z) w = cut (fun z => ¬ Meets (hit s) l f z) w :=
      cut_congr (fun z => and_iff_left (not_meets_none l f s z)) w
    have key := ih (shift l (adds val h f s e) u) (shift l (adds val h f s e) (cut (fun z => ¬ Meets (hit s) l f z) w)) s e (x + 1)
      (by linarith) c.2.2.2
    have hd : x + 1 + ((d - 1 : ℕ) : ℝ) = x + d := by rw [Nat.cast_sub c.2.2.1]; push_cast; ring
    rw [hd, M_shift, M_shift] at key
    have st := mul_le_mul_right (step_far l (adds val h f s e) (Meets (hit s) l f) u w hx d
      (fm E val (watch h fin hit none' k s) (isFound true) (shift l (adds val h f s e) (cut (fun z => ¬ Meets (hit s) l f z) w)) e)) L
    simp only [fm_watch_layer, same, isFound_found, isFound_stopped, zero_mul, add_zero, if_true, one_mul, Bool.true_eq_false, if_false,
      onDone]
    rw [M_cut (Meets (hit s) l f) w, mul_add b, mul_add b, ← add_assoc (a * M u), ← add_assoc (fm E val _ φ u e), ← add_assoc _ (b * _)]
    exact add_le_add_left (key.trans (add_le_add_left (add_le_add (add_le_add_right
      (add_le_add_right (mul_le_mul_right le_self_add _) _) _) st) _)) _
/-- From the punctured run to the game. -/
theorem back (leaf : Leaf S K L 0 b a' b') (hφ : ∀ y, φ y ≤ 1) {ok c} (t : Tree S Q R α) :
    ∀ {q d n : ℕ} (u w : S.Basis → ℂ) (s e) (x : ℝ), 0 < x → t.Caps c ok q d n →
    fm E val (watch h fin hit none' t s) (onDone φ) w e + b * M u ≤ K * fm E val (t.serve h fin s) φ u e + (a' * M w + b' * M u) +
      L * (.ofReal ((x + d) / x * mass (u - w)) + .ofReal (x + d) * fm E val (watch h fin hit none' t s) (isFound true) w e) := by
  have lf (y) (hy : y ≤ 1) (u w : S.Basis → ℂ) : y * M w + b * M u ≤ K * (y * M u) + (a' * M w + b' * M u) + L * M (u - w) := by
    have := leaf.2 y hy w u
    rwa [zero_mul, zero_add, M, M, M, mass_sub_comm] at this
  induction t with
  | ret y =>
    intro q d n u w s e x hx _
    simp only [Tree.serve, watch, fm_after, fm_ret, isFound_done, zero_mul, mul_zero, tsum_zero, add_zero, onDone]
    rw [← psum_const (lawWith E (fin y s) e) (b * M u), ← psum_const (lawWith E (fin y s) e) (a' * M w + b' * M u),
      ← psum_const (lawWith E (fin y s) e) (L * _)]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun r _ => (lf _ (hφ _) u w).trans (add_le_add_right (mul_le_mul_right (by simpa using far u w hx d 0) _) _)
  | draw p k ih =>
    intro q d n u w s e x hx c
    simp only [Tree.serve, watch, fm_draw]
    rw [← psum_const p (b * M u), ← psum_const p (a' * M w + b' * M u), ← psum_const p (ENNReal.ofReal ((x + d) / x * mass (u - w)))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y u w s e x hx (c y hy)
  | ask y k ih =>
    intro q d n u w s e x hx c
    by_cases hy : hit s y
    · have one := lf 0 zero_le_one u w
      simp only [watch, hy, if_true, fm_ret, onDone, zero_mul, mul_zero, zero_add] at one ⊢
      exact one.trans (add_le_add le_add_self (mul_le_mul_right (far u w hx d _) _))
    · simp only [Tree.serve, watch, hy, if_false, fm_after]
      set p := lawWith E (h y s) e
      rw [← psum_const p (b * M u), ← psum_const p (a' * M w + b' * M u), ← psum_const p (ENNReal.ofReal ((x + d) / x * mass (u - w)))]
      simp only [← wsum_add, ← wsum_mul]
      exact wsum_le fun r _ => ih _ u w _ _ x hx (c.2 _)
  | act m op k ih =>
    intro q d n u w s e x hx c
    have p : 0 ≤ (x + d) / x := by positivity
    simp only [Tree.serve, watch, fm_act]
    rw [ofReal_op c.1 p u, ← M_op c.1 u, ← M_op c.1 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ s e x hx (c.2 i)
  | layer l f k ih =>
    intro q d n u w s e x hx c
    have same : cut (fun z => ¬ Meets (hit s) l f z ∧ ¬ Meets (none' s) l f z) w = cut (fun z => ¬ Meets (hit s) l f z) w :=
      cut_congr (fun z => and_iff_left (not_meets_none l f s z)) w
    have key := ih (shift l (adds val h f s e) u) (shift l (adds val h f s e) (cut (fun z => ¬ Meets (hit s) l f z) w)) s e (x + 1)
      (by linarith) c.2.2.2
    have hd : x + 1 + ((d - 1 : ℕ) : ℝ) = x + d := by rw [Nat.cast_sub c.2.2.1]; push_cast; ring
    rw [hd, M_shift, M_shift] at key
    have st := mul_le_mul_right (step_far l (adds val h f s e) (Meets (hit s) l f) u w hx d
      (fm E val (watch h fin hit none' k s) (isFound true) (shift l (adds val h f s e) (cut (fun z => ¬ Meets (hit s) l f z) w)) e)) L
    simp only [fm_watch_layer, same, isFound_found, isFound_stopped, zero_mul, add_zero, if_true, one_mul, onDone]
    rw [M_cut (Meets (hit s) l f) w]
    exact key.trans (add_le_add (add_le_add_right (add_le_add_left (mul_le_mul_right le_self_add _) _) _) st)
end Quantum.Puncture
