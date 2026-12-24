import Nunatak.Engine.Keygen.Proof.Bind.Lock
/-! # One program leads another

Two programs end with related results, in distribution under every host, unless the first ends dead. -/
noncomputable section
namespace Nunatak.Whole.Late
open Classical Function Common Nunatak.Whole Nunatak.Engine.Keygen.Bind
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {Rel : α → β → Prop} {Dead : α → Prop}
  {p q : Prog Q R α} {p' q' : Prog Q R β}

/-- A payoff that is zero on dead results, and at most another on related results, has at most its mean. -/
def Led (Rel : α → β → Prop) (Dead : α → Prop) (p : Prog Q R α) (p' : Prog Q R β) : Prop :=
  ∀ (ω : Type) (h : (x : Q) → ω → PMF (R x × ω)) (u : ω) (φ : α × ω → ℝ≥0∞) (ψ : β × ω → ℝ≥0∞),
    (∀ a v, Dead a → φ (a, v) = 0) → (∀ a b v, Rel a b → φ (a, v) ≤ ψ (b, v)) → mean (lawWith h p u) φ ≤ mean (lawWith h p' u) ψ
theorem Led.of_lock (l : Lock Rel p p') : Led Rel Dead p p' := fun ω h u φ ψ _ le => by
  induction l generalizing u with
  | ret r => exact (mean_lawWith_pure ..).trans_le ((le _ _ _ r).trans_eq (mean_lawWith_pure ..).symm)
  | draw l _ ih =>
    exact (mean_lawWith_sample_seq ..).trans_le ((mean_mono _ fun x _ => ih x u).trans_eq (mean_lawWith_sample_seq ..).symm)
  | ask x _ ih =>
    exact (mean_lawWith_call_seq ..).trans_le ((mean_mono _ fun r _ => ih r.1 r.2).trans_eq (mean_lawWith_call_seq ..).symm)
theorem Led.of_dead (l : Leaves Dead p) : Led Rel Dead p p' := fun _ _ u _ _ z _ =>
  (mean_le _ fun r hr => (z r.1 r.2 (lawWith_leaves l u r hr)).le).trans zero_le
theorem Led.same (e : p.Same q) (e' : p'.Same q') (l : Led Rel Dead q q') : Led Rel Dead p p' := fun ω h u φ ψ z le => by
  rw [e, e']; exact l ω h u φ ψ z le
theorem Led.mono {Rel' : α → β → Prop} {Dead' : α → Prop} (l : Led Rel Dead p p') (r : ∀ a b, Rel a b → Rel' a b ∨ Dead' a)
    (d : ∀ a, Dead a → Dead' a) : Led Rel' Dead' p p' := fun ω h u φ ψ z le =>
  l ω h u φ ψ (fun a v x => z a v (d a x)) fun a b v x => (r a b x).elim (le a b v) fun y => (z a v y).trans_le zero_le
theorem Led.map {γ δ : Type} {f : γ → α} {g : δ → β} {p : Prog Q R γ} {p' : Prog Q R δ}
    (l : Led (fun a b => Rel (f a) (g b)) (fun a => Dead (f a)) p p') : Led Rel Dead (f <$> p) (g <$> p') := fun ω h u φ ψ z le => by
  rw [mean_lawWith_map, mean_lawWith_map]
  exact l ω h u _ _ (fun a v x => z _ v x) fun a b v x => le _ _ v x
theorem Led.and {P : α → Prop} {P' : β → Prop} (l : Led Rel Dead p p') (hp : Leaves P p) (hp' : Leaves P' p') :
    Led (fun a b => Rel a b ∧ P a ∧ P' b) (fun a => Dead a ∧ P a) p p' := fun ω h u φ ψ z le => by
  have a : mean (lawWith h p u) φ ≤ mean (lawWith h p u) fun r => if P r.1 then φ r else 0 :=
    mean_mono _ fun r hr => (if_pos (lawWith_leaves hp u r hr)).ge
  have b : (mean (lawWith h p' u) fun r => if P' r.1 then ψ r else ⊤) ≤ mean (lawWith h p' u) ψ :=
    mean_mono _ fun r hr => (if_pos (lawWith_leaves hp' u r hr)).le
  refine a.trans ((l ω h u _ _ (fun a v x => ?_) fun a b v x => ?_).trans b)
  · split
    exacts [z a v ⟨x, ‹_›⟩, rfl]
  · split_ifs with i i'
    exacts [le a b v ⟨x, i, i'⟩, le_top, zero_le, zero_le]
theorem Led.below (l : Led Rel Dead p p') {f : α → Prog Q R Prop} {g : β → Prog Q R Prop} (z : ∀ a, Dead a → Leaves Not (f a))
    (le : ∀ a b, Rel a b → (f a).Below (g b)) : (p >>= f).Below (p' >>= g) := fun ω h u => by
  rw [mean_lawWith_seq, mean_lawWith_seq]
  exact l ω h u _ _ (fun a v x => le_zero_iff.1 (mean_le _ fun r hr => (ind_neg (lawWith_leaves (z a x) v r hr)).le))
    fun a b v x => le a b x ω h v
theorem Led.serve (l : Led Rel Dead p p') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Led (fun y y' => Rel y.1 y'.1 ∧ y.2 = y'.2) (fun y => Dead y.1) (p.serve k s) (p'.serve k s) := fun ω h u φ ψ z le => by
  rw [mean_lawWith_serve, mean_lawWith_serve]
  exact l _ _ _ _ _ (fun a v x => z (a, v.1) v.2 x) fun a b v x => le (a, v.1) (b, v.1) v.2 ⟨x, rfl⟩
/-- Two hosts keep their invariants, and from related states they answer alike or the first is lost for good. -/
theorem until_led {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {I Lost : σ → Prop}
    {I' : τ → Prop} {Near : σ → τ → Prop} {o : Q → Bool}
    (inv : ∀ x s, I s → Leaves (fun y => I y.2 ∧ (Lost s → Lost y.2)) (h x s)) (inv' : ∀ x t, I' t → Leaves (fun y => I' y.2) (h' x t))
    (step : ∀ x s t, o x = false → I s → I' t → Near s t →
      Led (fun y y' => y.1 = y'.1 ∧ Near y.2 y'.2) (fun y => Lost y.2) (h x s) (h' x t))
    {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} {t : τ} (hs : I s) (ht : I' t) (n : Near s t) :
    Led (fun y y' => y.1 = y'.1 ∧ I y.2 ∧ I' y'.2 ∧ Near y.2 y'.2) (fun y => I y.2 ∧ Lost y.2) (p.serve h s) (p.serve h' t) := by
  intro ω g u φ ψ z le
  induction p using Prog.induction_do generalizing s t u with
  | hp a => exact (mean_lawWith_pure ..).trans_le ((le (a, s) (a, t) u ⟨rfl, hs, ht, n⟩).trans_eq (mean_lawWith_pure ..).symm)
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
    exact mean_mono _ fun b _ => ih b (hp b) hs ht n u
  | hc x k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    refine ((step x s t (by simpa using hp.1) hs ht n).and (inv x s hs) (inv' x t ht)) ω g u _ _ (fun y v i => ?_) ?_
    · exact le_zero_iff.1 (mean_le _ fun r hr => (z r.1 r.2 (lawWith_leaves (leaves_serve (Inv := fun s => I s ∧ Lost s)
        (fun x s hs => leaves_mono (inv x s hs.1) fun _ e => ⟨e.1, e.2 hs.2⟩) _ ⟨i.2.1, i.1⟩) v r hr)).le)
    · rintro ⟨r, s'⟩ ⟨r', t'⟩ v ⟨⟨rfl, n'⟩, i, i'⟩
      exact ih r ((hp.2 r).mono (Nat.sub_le _ _)) i.1 i' n' v
/-- Chances of events that exclude each other sum to at most the chance of a program that covers each. -/
theorem pr_merge (E : Env Q R) (p : Prog Q R α) (g : ℕ → α → Prog Q R Prop) (g' : α → Prog Q R Prop) (P : Finset ℕ)
    (h : ∀ a, ∃ k, (g k a).Below (g' a) ∧ ∀ k' ≠ k, g k' a = pure False) : ∑ k ∈ P, E.Pr (p >>= g k) ≤ E.Pr (p >>= g') := by
  simp only [Env.pr_eq_mean]
  rw [← ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)) ?_
  rw [← mean_sum]
  refine mean_mono _ fun u _ => ?_
  simp only [mean_lawWith_seq]
  rw [← mean_sum]
  refine mean_mono _ fun r _ => ?_
  obtain ⟨k, a, b⟩ := h r.1
  refine le_trans ?_ (a _ _ r.2)
  by_cases i : k ∈ P
  · exact (Finset.sum_eq_single_of_mem k i fun k' _ ne => by rw [b k' ne, mean_lawWith_pure, ind_false]).le
  · exact (Finset.sum_eq_zero fun k' hk => by rw [b k' fun x => i (x ▸ hk), mean_lawWith_pure, ind_false]).trans_le zero_le
end Nunatak.Whole.Late
