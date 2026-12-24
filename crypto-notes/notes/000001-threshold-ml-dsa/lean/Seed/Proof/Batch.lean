import Seed.Proof.BatchAlg
import Adaptive.Proof.Views
/-! The simulator of a batch: for each list of acts, a bijection of coins that keeps all answers. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Batch
open Classical Finset Polynomial
variable {F P R K : Type} [Field F] [Fintype P] [Fintype R] [Fintype K] {p : Plan F P R K}

/-- The value of every form. -/
def full (a : Index p → F) : (Index p → F) → F := fun c => ∑ i, c i * a i

variable (g : Solver p)
theorem solve_spec (as : List (Act p)) (a : Index p → F) (c : Index p → F) (hc : .form c ∈ as) :
    ∑ i, c i * g.solve as (full a) i = full a c := g.meets as a c hc

theorem fake_congr (y : Place p → F) {v v' : (Index p → F) → F} (ω : Coins p) :
    ∀ as : List (Act p), (∀ c, .form c ∈ as → v c = v' c) → fake g y v ω as = fake g y v' ω as
  | [], _ => rfl
  | .corrupt _ :: as, h => by
    simp only [fake, fake_congr y ω as fun c hc => h c (List.mem_cons_of_mem _ hc)]
  | .squares _ :: as, h => by
    simp only [fake, fake_congr y ω as fun c hc => h c (List.mem_cons_of_mem _ hc),
      g.congr _ _ _ fun c hc => h c (List.mem_cons_of_mem _ hc)]
  | .form _ :: as, h => by
    simp only [fake, fake_congr y ω as fun c hc => h c (List.mem_cons_of_mem _ hc), g.congr _ _ _ h]
  | .secret :: as, h => by
    simp only [fake, fake_congr y ω as fun c hc => h c (List.mem_cons_of_mem _ hc)]

/-- The simulator's world for the values a. -/
def sim (a : Index p → F) (ω : Coins p) (as : List (Act p)) : World F P R K := fake g (squaresOf a) (full a) ω as

theorem told_sim (a : Index p → F) (ω : Coins p) (as : List (Act p)) :
    fake g (squaresOf a) (told as a) ω as = sim g a ω as :=
  fake_congr g _ ω as fun c hc => by simp [told, hc, full]

theorem fallen_sub (x : Act p) (as : List (Act p)) : fallen as ⊆ fallen (x :: as) := by
  cases x <;> simp [fallen]

theorem ordered_tail {x : Act p} {as : List (Act p)} (h : Ordered (x :: as)) : Ordered as := by
  cases x <;> first | exact h | exact h.2

theorem dealt_cons {x : Act p} {as : List (Act p)} (h : Ordered (x :: as)) (hd : dealt as ≠ none) :
    dealt (x :: as) = dealt as := by
  cases x <;> first | rfl | exact absurd h.1 hd

theorem no_form : ∀ {as : List (Act p)}, Ordered as → dealt as = none → ∀ c, .form c ∉ as
  | [], _, _, _ => by simp
  | .corrupt _ :: as, h, hd, c => by simpa using no_form (as := as) h hd c
  | .squares _ :: _, _, hd, _ => by simp [dealt] at hd
  | .form _ :: _, h, hd, _ => absurd hd h.1
  | .secret :: _, h, hd, _ => absurd hd h.1

/-- What holds of the simulator's world after the acts. -/
structure Inv (a : Index p → F) (as : List (Act p)) (w : World F P R K) : Prop where
  deg : Deg p w
  zero : ∀ j ∈ fallen as, ∀ r, (w.1 j r).2.eval 0 = 0
  sq : dealt as ≠ none → ∀ t : Place p, p.sq t → (square (shifts as) w t).eval 0 = squaresOf a t
  forms : ∀ c, .form c ∈ as → (form (shifts as) w c).eval 0 = full a c

/-- The second world shows all that the acts have shown of the first. -/
structure Keeps (as : List (Act p)) (w w' : World F P R K) : Prop where
  agree : Agree p (fallen as) w w'
  sq : dealt as ≠ none → ∀ t : Place p, p.sq t → square (shifts as) w t = square (shifts as) w' t
  forms : ∀ c, .form c ∈ as → form (shifts as) w c = form (shifts as) w' c

theorem form_move {D : Finset P} (hD : #D ≤ p.f) (E : Place p → Coef p) (b : Index p → F) (y : Place p → F)
    (w : World F P R K) (c : Index p → F) : form E (move D E b y w) c =
      form E w c + C (∑ i, c i * b i - (form E w c).eval 0) * vanish p D := by
  simp only [form, alpha_move E E b y w hD, mul_add, Finset.sum_add_distrib, eval_finsetSum, eval_mul, eval_C,
    ← Finset.sum_sub_distrib, map_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← C_mul, mul_sub]

/-- A move to values that meet the opened forms keeps what was shown. -/
theorem keeps_move {a : Index p → F} {as : List (Act p)} {w : World F P R K} (hw : Inv a as w)
    (hD : #(fallen as) ≤ p.f) (E : Place p → Coef p) (hE : dealt as ≠ none → E = shifts as) (ho : Ordered as)
    (b : Index p → F) (hb : ∀ c, .form c ∈ as → ∑ i, c i * b i = full a c) :
    Keeps as w (move (fallen as) E b (squaresOf a) w) := by
  refine ⟨agree_move E b _ w, fun hd t ht => ?_, fun c hc => ?_⟩
  · rw [hE hd, square_move _ b _ w hD ht, hw.sq hd t ht]; simp
  · have hd : dealt as ≠ none := fun h => no_form ho h c hc
    rw [hE hd, form_move hD, hw.forms c hc, hb c hc]; simp

theorem inv_move {a : Index p → F} {as as' : List (Act p)} {w : World F P R K} (hw : Inv a as w)
    (hD : #(fallen as) ≤ p.f) (hf : fallen as' = fallen as) (b : Index p → F)
    (hb : ∀ c, .form c ∈ as' → ∑ i, c i * b i = full a c) :
    Inv a as' (move (fallen as) (shifts as') b (squaresOf a) w) := by
  refine ⟨deg_move _ b _ w hD hw.deg, fun j hj r => ?_, fun _ t ht => ?_, fun c hc => ?_⟩
  · rw [hf] at hj
    rw [← (agree_move (shifts as') b (squaresOf a) w j hj).1]
    exact hw.zero j hj r
  · rw [square_move _ b _ w hD ht]; simp [vanish_zero]
  · rw [form_move hD]; simp [vanish_zero, hb c hc]

theorem step (a : Index p → F) (ω : Coins p) {x : Act p} {as : List (Act p)} (ho : Ordered (x :: as))
    (hD : #(fallen (x :: as)) ≤ p.f) (hw : Inv a as (sim g a ω as)) :
    Inv a (x :: as) (sim g a ω (x :: as)) ∧ Keeps as (sim g a ω as) (sim g a ω (x :: as)) := by
  have hD' := (Finset.card_le_card (fallen_sub x as)).trans hD
  cases x with
  | corrupt h =>
    have hs : ∀ E t, square E (clean p (fallen as) h (sim g a ω as)) t = square E (sim g a ω as) t := fun E t => by
      rw [square, square, alpha_clean, zeta_clean h E _ hD]
    have hf : ∀ (E : Place p → Coef p) c, form E (clean p (fallen as) h (sim g a ω as)) c = form E (sim g a ω as) c :=
        fun E c => by
      simp only [form, alpha_clean]
    refine ⟨⟨deg_clean h _ hD hw.deg, zero_clean h _ hw.zero, fun hd t ht => ?_, fun c hc => ?_⟩,
      agree_clean h _ hw.zero, fun _ t _ => (hs _ t).symm, fun c _ => (hf _ c).symm⟩
    · exact (congrArg (eval 0) (hs _ t)).trans (hw.sq hd t ht)
    · exact (congrArg (eval 0) (hf _ c)).trans (hw.forms c (by simpa using hc))
  | squares E =>
    exact ⟨inv_move (as' := .squares E :: as) hw hD' rfl _ fun c hc => solve_spec g as a c (by simpa using hc),
      keeps_move hw hD' E (fun h => absurd ho.1 h) ho.2 _ (solve_spec g as a)⟩
  | form c =>
    exact ⟨inv_move (as' := .form c :: as) hw hD' rfl _ (solve_spec g _ a),
      keeps_move hw hD' _ (fun _ => rfl) ho.2 _ fun c' hc' => solve_spec g _ a c' (List.mem_cons_of_mem _ hc')⟩
  | secret =>
    exact ⟨⟨hw.deg, hw.zero, hw.sq, fun c hc => hw.forms c (by simpa using hc)⟩,
      fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem inv (g : Solver p) (a : Index p → F) (ω : Coins p) :
    ∀ as : List (Act p), Ordered as → #(fallen as) ≤ p.f → Inv a as (sim g a ω as)
  | [], _, _ => ⟨world_deg ω, by simp [fallen], fun h => absurd rfl h, by simp⟩
  | x :: as, ho, hD =>
    (step g a ω ho hD (inv g a ω as (ordered_tail ho) ((Finset.card_le_card (fallen_sub x as)).trans hD))).1

theorem Keeps.tail {x : Act p} {as : List (Act p)} (ho : Ordered (x :: as)) {w w' w'' : World F P R K}
    (h : Keeps as w w') (h' : Keeps (x :: as) w' w'') : Keeps as w w'' := by
  refine ⟨h.agree.trans h'.agree (fallen_sub x as), fun hd t ht => ?_, fun c hc => ?_⟩
  · have e := dealt_cons ho hd
    have := h'.sq (e ▸ hd) t ht
    rw [shifts, e] at this
    exact (h.sq hd t ht).trans this
  · have e := dealt_cons ho fun hd => no_form (ordered_tail ho) hd c hc
    have := h'.forms c (List.mem_cons_of_mem _ hc)
    rw [shifts, e] at this
    exact (h.forms c hc).trans this

/-- Coins whose world keeps what the simulator has shown, and holds the values a, give the same answers. -/
theorem replay_eq (a a' : Index p → F) (ω ω' : Coins p) : ∀ as : List (Act p), Ordered as → #(fallen as) ≤ p.f →
    Keeps as (sim g a ω as) (world ω') → (dealt as ≠ none → ∀ i, (alpha (shifts as) (world ω') i).eval 0 = a i) →
    Adaptive.replay (ideal g) (a, ω) as = Adaptive.replay (fun as x z => real p as x z.2) (a', ω') as
  | [], _, _, _, _ => rfl
  | x :: as, ho, hD, hk, ha => by
    have hD' := (Finset.card_le_card (fallen_sub x as)).trans hD
    have hs := step g a ω ho hD (inv g a ω as (ordered_tail ho) hD')
    have tail := replay_eq a a' ω ω' as (ordered_tail ho) hD' (hs.2.tail ho hk) fun hd i => by
      have e := dealt_cons ho hd
      have := ha (e ▸ hd) i
      rwa [shifts, e] at this
    simp only [Adaptive.replay, tail, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    cases x with
    | corrupt h =>
      obtain ⟨h1, h2, h3⟩ := hk.agree h (by simp [fallen])
      simp only [ideal, real, answer, told_sim, h1, Out.state.injEq, true_and]
      exact ⟨funext fun j => funext fun r => Prod.ext (h2 j r).1 (h2 j r).2, funext h3⟩
    | squares E =>
      simp only [ideal, real, answer, told_sim, Out.squares.injEq]
      funext t
      split
      · next ht => exact hk.sq (by simp [dealt]) t ht
      · rfl
    | form c =>
      simp only [ideal, real, answer, told_sim, Out.form.injEq]
      exact hk.forms c List.mem_cons_self
    | secret =>
      simp only [ideal, real, answer, Out.secret.injEq]
      exact funext fun i => (ha ho.1 i).symm
end Seed.Batch
