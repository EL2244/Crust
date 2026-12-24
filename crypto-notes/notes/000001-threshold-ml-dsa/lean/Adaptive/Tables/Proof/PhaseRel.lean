import Adaptive.Tables.Proof.WeakRel
import Quantum.Phases.Proof.Served
/-! # Phased runs under related hosts, and the rule Never shown for phased runs -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset Quantum.Phases
open Textbook (M ind pr)
open scoped ENNReal
variable {Q G α β σ τ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)

theorem phased_rel {ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)} {ans' : ℕ → Bool → (x : Q) → τ → Prog G RG (R x × τ)}
    {halt : ℕ → σ → Q → Prop} {halt' : ℕ → τ → Q → Prop} {cut touch quit : Q → Prop} {P : ℕ} {o c : Q → Bool}
    {t : Tree S Q R α} {q d n : ℕ}
    (Rel : τ → σ → Prop) (hm : ∀ u s, Rel u s → ∀ m x, halt' m u x ↔ halt m s x)
    (hh : ∀ m b u s x, Rel u s → (o x ∨ (¬ quit x ∧ ¬ halt m s x)) → ∃ p : Prog G RG (R x × τ × σ), Leaves (fun y => Rel y.2.1 y.2.2) p ∧
      ans' m b x u = (fun y => (y.1, y.2.1)) <$> p ∧ ans m b x s = (fun y => (y.1, y.2.2)) <$> p)
    (hc : t.Caps c (Law.Plain o · 1) q d n) (φ : Bool → ℝ≥0∞) (ψ u s e) (rel : Rel u s) (m : ℕ) (fr : Bool) :
    fm (S := twin S) E val (phased ans' halt' cut touch quit P t u m fr) φ ψ e =
      fm (S := twin S) E val (phased ans halt cut touch quit P t s m fr) φ ψ e := by
  induction t generalizing q d n ψ u s e m fr with
  | ret a => rfl
  | draw p k ih =>
    exact le_antisymm (wsum_le fun y hy => (ih y (hc y hy) ψ u s e rel m fr).le) (wsum_le fun y hy => (ih y (hc y hy) ψ u s e rel m fr).ge)
  | ask x k ih =>
    rw [phased, phased]
    by_cases c1 : cut x ∧ fr = true ∧ m = P
    · rw [if_pos c1, if_pos c1]
    rw [if_neg c1, if_neg c1]
    by_cases c2 : quit x
    · rw [if_pos c2, if_pos c2]
    rw [if_neg c2, if_neg c2]
    by_cases c3 : halt m s x
    · rw [if_pos c3, if_pos ((hm u s rel m x).2 c3)]
    rw [if_neg c3, if_neg (fun w => c3 ((hm u s rel m x).1 w))]
    obtain ⟨p, lv, e₁, e₂⟩ := hh m false u s x rel (.inr ⟨c2, c3⟩)
    rw [e₁, e₂, after_map, after_map, fm_after, fm_after]
    have (y) (hy : lawWith E p e y ≠ 0) := ih y.1.1 (hc.2 _) ψ _ _ y.2 (of_leaves lv E e y hy)
    exact le_antisymm (wsum_le fun y hy => (this y hy _ _).le) (wsum_le fun y hy => (this y hy _ _).ge)
  | act k op f ih => rw [phased, phased, fm_act, fm_act]; exact Finset.sum_congr rfl fun i _ => ih i (hc.2 i) _ u s e rel m fr
  | layer l f k ih =>
    rw [phased, phased, fm_layer, fm_layer]
    have a : (fun xb : S.X × Bool => val e (Prod.fst <$> (f xb.1).serve (ans' m xb.2) u)) =
        (fun xb => val e (Prod.fst <$> (f xb.1).serve (ans m xb.2) s)) := funext fun xb => congrArg (val e) (by
      rcases plain_one (hc.1 xb.1) with ⟨b, e'⟩ | ⟨y, g, oy, e'⟩
      · rw [e']; rfl
      · obtain ⟨p, -, e₁, e₂⟩ := hh m xb.2 u s y rel (.inl oy)
        simp only [e', Prog.serve, e₁, e₂, Law.map_eq, Law.bind_assoc, Prog.bind])
    rw [a]
    exact ih hc.2.2.2 _ u s e rel m true

/-- Never shown. Each world w answers as world 0 does, except on calls in Bad w, and each call is bad in a share μ of the
worlds. Then the mean chance over the worlds lies within (sqrt (n μ) + 2 sqrt (d q μ))² of the chance in world 0. -/
theorem phased_shown {W : Type} [Fintype W] [Nonempty W] {ans₀ : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)} {halt₀ : ℕ → σ → Q → Prop}
    {ans : W → ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)} {halt : W → ℕ → σ → Q → Prop} {cut touch quit : Q → Prop} {P : ℕ}
    {o c : Q → Bool} {t : Tree S Q R α} {q d n : ℕ} (ht : t.Caps c (Law.Plain o · 1) q d n) (Bad : W → σ → Q → Prop) {μ : ℝ} (hμ : 0 ≤ μ)
    (few : ∀ s x, Telling.share (Bad · s x) ≤ μ) (marked : ∀ w s x, Bad w s x → c x = true)
    (agree : ∀ w m s x, ¬ Bad w s x → (∀ b, ans w m b x s = ans₀ m b x s) ∧ (halt w m s x ↔ halt₀ m s x))
    (one : ∀ m b x s e, c x = true → ∃ y, lawWith E (ans₀ m b x s) e = PMF.pure y) (s : σ) {ψ : S.Basis → ℂ} (hψ : mass ψ = 1) (e : ε) :
    let η := ENNReal.ofReal ((√(n * μ) + 2 * √(d * q * μ)) ^ 2)
    let X w := fm (S := twin S) E val (phased (ans w) (halt w) cut touch quit P t s 0 false) (Textbook.ind (· = true)) (pair ψ ψ) e
    let X₀ := fm (S := twin S) E val (phased ans₀ halt₀ cut touch quit P t s 0 false) (Textbook.ind (· = true)) (pair ψ ψ) e
    ∑ w, X w ≤ ∑ _ : W, X₀ + Fintype.card W * η ∧ ∑ _ : W, X₀ ≤ ∑ w, X w + Fintype.card W * η := by
  intro η X X₀
  have same (w) (y : Tagged Q) (s) (u : ¬ Bad w s y.2.2.2) : hostOf (ans w) (halt w) y s = hostOf ans₀ halt₀ y s := by
    simp only [hostOf, (agree w y.1 s _ u).1, (agree w y.1 s _ u).2]
  have card : (Fintype.card W : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have cpos : (Fintype.card W : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let Y (b : Bool) (a hl) := fm (S := twin S) E val (phased a hl cut touch quit P t s 0 false) (Textbook.ind (· = b)) (pair ψ ψ) e
  have tell (b : Bool) : Fintype.card W * Y b ans₀ halt₀ ≤ ∑ w, Y b (ans w) (halt w) + Fintype.card W * η := by
    have key := tellCore' (phasedH (S := S) cut touch quit P t 0 false) (fun y => c y.2.2.2) _ q d n (han E (hostOf ans₀ halt₀))
      (fun w => han E (hostOf (ans w) (halt w))) (valH val (hostOf ans₀ halt₀)) (fun w => valH val (hostOf (ans w) (halt w)))
      (fun b' _ => b' ≠ b) (fun _ _ => False) (fun _ => False) μ μ 0 √(n * μ) _ (pair ψ ψ) (fun _ => pair ψ ψ) (s, e)
      (caps_phasedH cut touch quit P ht 0 false) hμ hμ (Real.sqrt_nonneg _)
      (fun w y s hc => by simp only [han]; rw [same w y s.1 fun u => by simp [marked w _ _ u] at hc])
      (fun y s hc => by
        simp only [han, hostOf]; split_ifs
        · exact ⟨(none, s), by simp [lawWith, PMF.pure_map]⟩
        · obtain ⟨z, hz⟩ := one y.1 y.2.1 _ s.1 s.2 hc
          exact ⟨_, by rw [lawWith_map, hz, PMF.pure_map, PMF.pure_map]⟩)
      (fun y s => (Telling.share_mono fun w hw => by_contra fun u => hw (by simp only [han]; rw [same w y s.1 u])).trans (few s.1 y.2.2.2))
      (fun s f hf => by
        obtain ⟨m, b, f₀, rfl, hpl⟩ := hf
        rcases plain_one hpl with ⟨v, rfl⟩ | ⟨y, g, -, rfl⟩
        · rw [Telling.share_none fun w hw => hw rfl]; exact hμ
        · refine (Telling.share_mono fun w hw => by_contra fun u => hw ?_).trans (few s.1 y)
          unfold valH
          rw [tag_serve (S := twin S) (ans w) (halt w) m b, tag_serve (S := twin S) ans₀ halt₀ m b]
          simp only [Prog.serve, (agree w m s.1 y u).1])
      (fun s => by rw [Telling.share_none fun _ h => h])
      (by rw [Telling.share_none fun _ h => h, Real.sq_sqrt (by positivity)]; simp) le_rfl
    have f (a hl) (p : Bool × σ × ε → Prop) (hp : ∀ y, p y ↔ y.1 = b) : Tree.form (S := twin S) (han E (hostOf a hl)) (valH val (hostOf a hl))
        (fun y => Common.ind (p y)) (phasedH cut touch quit P t 0 false) (pair ψ ψ) (s, e) = Y b a hl := by
      rw [show (fun y => Common.ind (p y)) = fun y => Textbook.ind (· = b) y.1 from funext fun y => by
        simp [Common.ind, Textbook.ind, hp]]
      exact (form_served (S := twin S) E val _ _ _ _ _ _).trans (by rw [phasedH_serve])
    rw [Telling.slack_start (mass_pair ψ hψ), f ans₀ halt₀ (fun y => ¬ y.1 ≠ b) fun y => by simp,
      funext fun w => f (ans w) (halt w) (fun y => ¬ (y.1 ≠ b ∨ False)) fun y => by simp] at key
    refine (mul_le_mul' le_rfl key).trans_eq ?_
    simp only [Telling.alive, if_false, mul_add, ENNReal.mul_div_cancel cpos card, η]
  have total (a hl) : Y true a hl + Y false a hl = 1 := by
    simp only [Y]
    rw [← fm_add, show (fun b => Textbook.ind (· = true) b + Textbook.ind (· = false) b) = fun _ => (1 : ℝ≥0∞) from
      funext fun b => by cases b <;> simp [Textbook.ind], fm,
      form_const _ _ (caps_phased a hl cut touch quit P ht (ok' := fun _ => True) (fun _ _ _ _ _ => trivial) s 0 false), mass_pair ψ hψ]
    simp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨ENNReal.le_of_add_le_add_right (a := Fintype.card W * Y false ans₀ halt₀) (ENNReal.mul_ne_top card
    (ne_top_of_le_ne_top ENNReal.one_ne_top (total ans₀ halt₀ ▸ le_add_self))) ?_, tell true⟩
  calc ∑ w, X w + Fintype.card W * Y false ans₀ halt₀ ≤ ∑ w, X w + (∑ w, Y false (ans w) (halt w) + Fintype.card W * η) :=
        add_le_add le_rfl (tell false)
    _ = Fintype.card W * (Y true ans₀ halt₀ + Y false ans₀ halt₀) + Fintype.card W * η := by
        rw [← add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun w _ => total (ans w) (halt w), total]; simp
    _ = _ := by ring
end Adaptive.Tables
