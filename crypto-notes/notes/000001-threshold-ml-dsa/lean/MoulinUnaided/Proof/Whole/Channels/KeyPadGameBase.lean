import Common.Laws
import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Whole.Pairwise.Prf
open _root_.Common Common.Coin Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
open scoped ENNReal
variable {A A' B' C C' : Type}

def Couple (L : A' → Prop) (R : A → A' → Prop) (μ : PMF A) (μ' : PMF A') : Prop :=
  ∀ g : A → ℝ≥0∞, ∀ g' : A' → ℝ≥0∞, (∀ a, g a ≤ 1) → (∀ a' ∈ μ'.support, L a' → 1 ≤ g' a') →
    (∀ a ∈ μ.support, ∀ a' ∈ μ'.support, R a a' → g a ≤ g' a') → mean μ g ≤ mean μ' g'
variable {L : A' → Prop} {L₂ : C' → Prop} {R R' : A → A' → Prop} {μ : PMF A} {μ' : PMF A'}

theorem Couple.mono (h : Couple L R μ μ') (hR : ∀ a ∈ μ.support, ∀ a' ∈ μ'.support, R a a' → R' a a') :
    Couple L R' μ μ' := fun g g' h1 h2 h3 => h g g' h1 h2 fun a ha a' ha' hr => h3 a ha a' ha' (hR a ha a' ha' hr)
theorem Couple.lost (h : ∀ a' ∈ μ'.support, L a') : Couple L R μ μ' := fun _ _ h1 h2 _ =>
  (Moulin.Base.mean_le μ fun a _ => h1 a).trans (le_mean μ' fun a' ha' => h2 a' ha' (h a' ha'))
theorem Couple.pure {a : A} {a' : A'} (h : R a a') : Couple L R (PMF.pure a) (PMF.pure a') := fun g g' _ _ h3 => by
  simp only [mean_pure]; exact h3 a (PMF.mem_support_pure_iff _ _ |>.2 rfl) a' (PMF.mem_support_pure_iff _ _ |>.2 rfl) h
theorem Couple.bind {R₂ : C → C' → Prop} {k : A → PMF C} {k' : A' → PMF C'} (h : Couple L R μ μ')
    (hk : ∀ a ∈ μ.support, ∀ a' ∈ μ'.support, R a a' → ¬ L a' → Couple L₂ R₂ (k a) (k' a'))
    (hL : ∀ a' ∈ μ'.support, L a' → ∀ c' ∈ (k' a').support, L₂ c') : Couple L₂ R₂ (μ.bind k) (μ'.bind k') := by
  intro g g' h1 h2 h3
  rw [mean_bind, mean_bind]
  refine h (fun a => mean (k a) g) (fun a' => mean (k' a') g') (fun a => Moulin.Base.mean_le _ fun c _ => h1 c) (fun a' ha' hl => ?_) ?_
  · exact le_mean _ fun c' hc' => h2 c' (PMF.mem_support_bind_iff _ _ _ |>.2 ⟨a', ha', hc'⟩) (hL a' ha' hl c' hc')
  · intro a ha a' ha' hr
    by_cases hl : L a'
    · exact (Moulin.Base.mean_le _ fun c _ => h1 c).trans (le_mean _ fun c' hc' =>
        h2 c' (PMF.mem_support_bind_iff _ _ _ |>.2 ⟨a', ha', hc'⟩) (hL a' ha' hl c' hc'))
    · exact hk a ha a' ha' hr hl g g' h1 (fun c' hc' hl' => h2 c' (PMF.mem_support_bind_iff _ _ _ |>.2 ⟨a', ha', hc'⟩) hl')
        fun c hc c' hc' hr' => h3 c (PMF.mem_support_bind_iff _ _ _ |>.2 ⟨a, ha, hc⟩) c'
          (PMF.mem_support_bind_iff _ _ _ |>.2 ⟨a', ha', hc'⟩) hr'
theorem Couple.of_map (φ : A' → A) (h : μ = μ'.map φ) : Couple L (fun a a' => a = φ a') μ μ' := by
  intro g g' _ _ h3
  subst h
  rw [mean_map]
  exact mean_mono _ fun a' ha' => h3 _ ((PMF.mem_support_map_iff _ _ _).2 ⟨a', ha', rfl⟩) a' ha' rfl
theorem Couple.refl : Couple L (fun a a' => a = a') μ' μ' := Couple.of_map id (PMF.map_id μ').symm
theorem Couple.support {Q : A' → Prop} (h : Couple L R μ μ') (hQ : ∀ a' ∈ μ'.support, L a' ∨ Q a') :
    Couple L (fun a a' => R a a' ∧ Q a') μ μ' := by
  intro g g' h1 h2 h3
  classical
  let g'' : A' → ℝ≥0∞ := fun a' => if Q a' then g' a' else max (g' a') 1
  have e : mean μ' g'' = mean μ' g' := mean_congr _ fun a' ha' => by
    by_cases hq : Q a'
    · simp only [g'', if_pos hq]
    · simp only [g'', if_neg hq]
      exact max_eq_left (h2 a' ha' ((hQ a' ha').resolve_right hq))
  rw [← e]
  refine h g g'' h1 (fun a' ha' hl => ?_) fun a ha a' ha' hr => ?_
  · simp only [g'']; split_ifs
    · exact h2 a' ha' hl
    · exact le_max_right _ _
  · by_cases hq : Q a'
    · simp only [g'', if_pos hq]; exact h3 a ha a' ha' ⟨hr, hq⟩
    · simp only [g'', if_neg hq]; exact (h1 a).trans (le_max_right _ _)
theorem Couple.mean_le (h : Couple L R μ μ') {g : A → ℝ≥0∞} {g' : A' → ℝ≥0∞} (h1 : ∀ a, g a ≤ 1)
    (h2 : ∀ a' ∈ μ'.support, L a' → 1 ≤ g' a') (h3 : ∀ a a', R a a' → g a ≤ g' a') : mean μ g ≤ mean μ' g' :=
  h g g' h1 h2 fun a _ a' _ hr => h3 a a' hr

variable {Q : Type} {Rq : Q → Type} {σ σ' α β ι : Type} (H : Bytes → Out)
  (h : (x : Q) → σ → M (Rq x × σ)) (h' : (x : Q) → σ' → M (Rq x × σ')) (Ls : σ' → Prop)
def Stays : Prop := ∀ x s', Ls s' → ∀ r ∈ (distM H (h' x s')).support, Ls r.2
def Both (p p' : Coin.Prog Q Rq α) (s : σ) (s' : σ') (P : α → σ → σ' → Prop) : Prop :=
  Couple (fun r => Ls r.2) (fun r r' => r.1 = r'.1 ∧ P r'.1 r.2 r'.2) (distM H (p.serve h s)) (distM H (p'.serve h' s'))
variable {H h h' Ls} {p p' : Coin.Prog Q Rq α} {s : σ} {s' : σ'} {P P' : α → σ → σ' → Prop}
theorem Stays.serve (hL : Stays H h' Ls) (p : Coin.Prog Q Rq α) : ∀ s', Ls s' → ∀ r ∈ (distM H (p.serve h' s')).support, Ls r.2 := by
  induction p with
  | ret a => intro s' hs r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs
  | coin n k ih =>
    intro s' hs r hr
    obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih i s' hs r hi
  | ask x k ih =>
    intro s' hs r hr
    rw [Shared.Circuit.serve_ask, lawM_bind] at hr
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih o.1 o.2 (hL x s' hs o ho) r hr
theorem Both.lost (hL : Stays H h' Ls) (hs : Ls s') : Both H h h' Ls p p' s s' P := Couple.lost (hL.serve p' s' hs)
theorem Both.pure {a : α} (ha : P a s s') : Both H h h' Ls (Pure.pure a) (Pure.pure a) s s' P := Couple.pure ⟨rfl, ha⟩
theorem Both.mono (hp : Both H h h' Ls p p' s s' P) (hP : ∀ a t t', ¬ Ls t' → P a t t' → P' a t t') :
    Both H h h' Ls p p' s s' P' := by
  refine (Couple.support hp (Q := fun r => ¬ Ls r.2) fun r _ => Classical.em _).mono fun r _ r' _ hr => ⟨hr.1.1, hP _ _ _ hr.2 hr.1.2⟩
theorem Both.bind (hL : Stays H h' Ls) {f f' : α → Coin.Prog Q Rq β} {P₂ : β → σ → σ' → Prop} (hp : Both H h h' Ls p p' s s' P)
    (hf : ∀ a t t', ¬ Ls t' → P a t t' → Both H h h' Ls (f a) (f' a) t t' P₂) : Both H h h' Ls (p >>= f) (p' >>= f') s s' P₂ := by
  unfold Both
  rw [serve_bind, serve_bind, lawM_bind, lawM_bind]
  refine Couple.bind hp (fun r _ r' _ hr hl => ?_) fun r' _ hl => hL.serve _ _ hl
  rw [hr.1]; exact hf _ _ _ hl hr.2
theorem Both.map (hL : Stays H h' Ls) {f : α → β} {P₂ : β → σ → σ' → Prop} (hp : Both H h h' Ls p p' s s' P)
    (hf : ∀ a t t', ¬ Ls t' → P a t t' → P₂ (f a) t t') : Both H h h' Ls (f <$> p) (f <$> p') s s' P₂ :=
  hp.bind hL fun a t t' hl ha => Both.pure (hf a t t' hl ha)
theorem Both.support {Q' : α → σ' → Prop} (hp : Both H h h' Ls p p' s s' P)
    (hQ : ∀ r ∈ (distM H (p'.serve h' s')).support, Ls r.2 ∨ Q' r.1 r.2) :
    Both H h h' Ls p p' s s' fun a t t' => P a t t' ∧ Q' a t' :=
  (Couple.support hp hQ).mono fun _ _ _ _ hr => ⟨hr.1.1, hr.1.2, hr.2⟩
theorem Both.each (hL : Stays H h' Ls) {S : σ → σ' → Prop} {Up : σ' → σ' → Prop} (refl : ∀ t, Up t t)
    (trans : ∀ t t' t'', Up t t' → Up t' t'' → Up t t'') {n : ℕ} {q q' : Fin n → Coin.Prog Q Rq α} {Q' : Fin n → α → σ' → Prop}
    (hQ : ∀ i a t t', Q' i a t → Up t t' → Q' i a t') {s₀ : σ'}
    (hq : ∀ i t t', ¬ Ls t' → S t t' → Up s₀ t' → Both H h h' Ls (q i) (q' i) t t' fun a u u' => S u u' ∧ Up t' u' ∧ Q' i a u') :
    ∀ t t', S t t' → Up s₀ t' → Both H h h' Ls (Common.each n q) (Common.each n q') t t'
      fun a u u' => S u u' ∧ Up t' u' ∧ ∀ i, Q' i (a i) u' := by
  induction n with
  | zero => exact fun t t' hs _ => Both.pure ⟨hs, refl _, fun i => i.elim0⟩
  | succ n ih =>
    intro t t' hs hu
    by_cases hl : Ls t'
    · exact Both.lost hL hl
    refine (hq 0 t t' hl hs hu).bind hL fun a u u' _ ha => ?_
    refine (ih (Q' := fun i => Q' i.succ) (fun i => hQ i.succ) (fun i => hq i.succ) u u' ha.1 (trans _ _ _ hu ha.2.1)).bind hL
      fun v w w' _ hv => Both.pure ⟨hv.1, trans _ _ _ ha.2.1 hv.2.1, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hQ 0 a u' w' ha.2.2 hv.2.1
    · exact hv.2.2 i
theorem Both.family [Fintype ι] (hL : Stays H h' Ls) {S : σ → σ' → Prop} {Up : σ' → σ' → Prop} (refl : ∀ t, Up t t)
    (trans : ∀ t t' t'', Up t t' → Up t' t'' → Up t t'') {q q' : ι → Coin.Prog Q Rq α} {Q' : ι → α → σ' → Prop}
    (hQ : ∀ i a t t', Q' i a t → Up t t' → Q' i a t')
    (hq : ∀ i t t', ¬ Ls t' → S t t' → Up s' t' → Both H h h' Ls (q i) (q' i) t t' fun a u u' => S u u' ∧ Up t' u' ∧ Q' i a u')
    (hs : S s s') : Both H h h' Ls (Moulin.Engine.family q) (Moulin.Engine.family q') s s' fun a u u' => S u u' ∧ Up s' u' ∧ ∀ i, Q' i (a i) u' :=
  (Both.each hL refl trans (Q' := fun i => Q' ((Fintype.equivFin ι).symm i)) (fun _ => hQ _) (fun _ => hq _) s s' hs
    (refl _)).map hL fun a _ _ _ ha => ⟨ha.1, ha.2.1, fun i => by simpa using ha.2.2 (Fintype.equivFin ι i)⟩
theorem Both.allM (hL : Stays H h' Ls) {S : σ → σ' → Prop} {Up : σ' → σ' → Prop} (refl : ∀ t, Up t t)
    (trans : ∀ t t' t'', Up t t' → Up t' t'' → Up t t'') {q q' : ι → Coin.Prog Q Rq Bool} {Q' : ι → σ' → Prop}
    (hQ : ∀ i t t', Q' i t → Up t t' → Q' i t') {s₀ : σ'}
    (hq : ∀ i t t', ¬ Ls t' → S t t' → Up s₀ t' → Both H h h' Ls (q i) (q' i) t t' fun a u u' => S u u' ∧ Up t' u' ∧ (a → Q' i u'))
    (l : List ι) : ∀ t t', S t t' → Up s₀ t' → Both H h h' Ls (l.allM q) (l.allM q') t t'
      fun a u u' => S u u' ∧ Up t' u' ∧ (a → ∀ i ∈ l, Q' i u') := by
  induction l with
  | nil => exact fun t t' hs _ => Both.pure ⟨hs, refl _, fun _ _ hi => absurd hi List.not_mem_nil⟩
  | cons i l ih =>
    intro t t' hs hu
    by_cases hl : Ls t'
    · exact Both.lost hL hl
    refine (hq i t t' hl hs hu).bind hL fun a u u' _ ha => ?_
    cases a with
    | false => exact Both.pure ⟨ha.1, ha.2.1, fun h => absurd h Bool.false_ne_true⟩
    | true =>
      refine (ih u u' ha.1 (trans _ _ _ hu ha.2.1)).mono fun b w w' _ hb => ⟨hb.1, trans _ _ _ ha.2.1 hb.2.1, fun h j hj => ?_⟩
      obtain rfl | hj := List.mem_cons.1 hj
      · exact hQ _ _ _ (ha.2.2 rfl) hb.2.1
      · exact hb.2.2 h j hj
end MoulinUnaided.Whole.Pairwise
