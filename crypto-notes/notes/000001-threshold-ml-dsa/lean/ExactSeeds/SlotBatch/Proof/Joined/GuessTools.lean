import ExactSeeds.SlotBatch.Proof.Joined.Plan
import Common.Tools.Calls
/-! # Tools for the guess of a coin: growth along counted calls, and events that are seldom under every host -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Guess
open Classical Function Common
open scoped ENNReal

variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A graded relation between states: it holds for equal states, and grades add. -/
structure Graded (Gr : ℕ → σ → σ → Prop) : Prop where
  refl : ∀ n s, Gr n s s
  trans : ∀ {a b s t u}, Gr a s t → Gr b t u → Gr (a + b) s u

theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_seq {P : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Leaves (fun a => Leaves P (k a)) p) :
    Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun r => ih r (h r)
theorem leaves_all {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l f ih => exact ih
  | ask x f ih => exact ih
theorem leaves_any {P : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) :=
  leaves_seq (leaves_all h p)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun r => ih r (h r)
theorem leaves_map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_seq (k := fun a => pure (f a)) h
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact leaves_any (p := g x) fun r => ih r (h r)

/-- A served program moves the state of its host by the grade of its marked calls. -/
theorem Graded.serve {Gr : ℕ → σ → σ → Prop} (g : Graded Gr) {o : Q → Bool} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hk : ∀ x s, Leaves (fun r => Gr (o x).toNat s r.2) (k x s)) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (s : σ) :
    Leaves (fun r => Gr n s r.2) (p.serve k s) := by
  induction p generalizing n s with
  | ret a => exact g.refl n s
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih =>
    refine leaves_seq (p := k x s) (leaves_mono (hk x s) fun r hr => leaves_mono (ih r.1 (hp.2 r.1) r.2) fun y hy => ?_)
    simpa [Nat.add_sub_cancel' hp.1] using g.trans hr hy
theorem Graded.run {Gr : ℕ → σ → σ → Prop} (g : Graded Gr) {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)}
    (hh : ∀ x s, ∀ r ∈ (h x s).support, Gr (o x).toNat s r.2) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, Gr n s r.2 := by
  induction p generalizing n s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact g.refl n s
  | draw l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) s r hb
  | ask x f ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    simpa [Nat.add_sub_cancel' hp.1] using g.trans (hh x s y hy) (ih y.1 (hp.2 y.1) y.2 r hb)

theorem law_leaves {P : α → Prop} {p : Prog Empty (fun _ => Unit) α} (h : Leaves P p) :
    ∀ a ∈ (LowerBounds.Exact.law p).support, P a := by
  intro a ha
  obtain ⟨s, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  exact lawWith_leaves h s r hr
theorem law_bind (p : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    LowerBounds.Exact.law (p >>= f) = (LowerBounds.Exact.law p).bind fun a => LowerBounds.Exact.law (f a) := by
  induction p with
  | ret a =>
    show _ = (Env.closed.law (pure a)).bind _
    rw [Env.law_pure, PMF.pure_bind]; rfl
  | draw l k ih =>
    show Env.closed.law (sample l >>= fun b => k b >>= f) = (Env.closed.law (sample l >>= k)).bind _
    rw [Env.law_sample_seq, Env.law_sample_seq, PMF.bind_bind]; exact congrArg l.bind (funext ih)
  | ask x => exact x.elim
theorem law_serve (k : (x : Q) → σ → Prog Empty (fun _ => Unit) (R x × σ)) (p : Prog Q R α) (s : σ) :
    LowerBounds.Exact.law (p.serve k s) = lawWith (fun x s => LowerBounds.Exact.law (k x s)) p s := by
  induction p generalizing s with
  | ret a => exact Env.law_pure _ _
  | draw l f ih =>
    show Env.closed.law (sample l >>= fun b => (f b).serve k s) = _
    rw [Env.law_sample_seq]; exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih =>
    show LowerBounds.Exact.law (k x s >>= fun r => (f r.1).serve k r.2) = _
    rw [law_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)

/-- Under every host the result meets `P` with chance at most `ε`. -/
def Seldom (P : α → Prop) (ε : ℝ≥0∞) (p : Prog Q R α) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ), mean (lawWith h p s) (fun r => ind (P r.1)) ≤ ε
theorem Seldom.mono {P : α → Prop} {ε ε' : ℝ≥0∞} {p : Prog Q R α} (hp : Seldom P ε p) (l : ε ≤ ε') : Seldom P ε' p :=
  fun σ h s => (hp σ h s).trans l
theorem Seldom.after {P : β → Prop} {ε : ℝ≥0∞} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Seldom P ε (f a)) :
    Seldom P ε (p >>= f) := fun σ h s => by
  rw [mean_lawWith_seq]; exact mean_le _ fun r _ => hf r.1 σ h r.2
theorem Seldom.before {P : α → Prop} {P' : β → Prop} {ε : ℝ≥0∞} {p : Prog Q R α} (hp : Seldom P ε p) {f : α → β}
    (i : ∀ a, P' (f a) → P a) : Seldom P' ε (p >>= fun a => pure (f a)) := fun σ h s => by
  rw [mean_lawWith_seq]
  exact (mean_mono _ fun r _ => (mean_lawWith_pure _ _ _ _).le.trans (ind_mono (i r.1))).trans (hp σ h s)
theorem Seldom.draw {P : β → Prop} {E : α → Prop} (l : PMF α) {f : α → Prog Q R β} (hf : ∀ a, Leaves (fun b => P b → E a) (f a)) :
    Seldom P (mean l fun a => ind (E a)) (sample l >>= f) := fun σ h s => by
  rw [mean_lawWith_sample_seq]
  exact mean_mono _ fun a _ => mean_le _ fun r hr => ind_mono (lawWith_leaves (hf a) s r hr)

/-- One entry of a uniform family falls in a set with chance at most its size over the size of the type. -/
theorem mean_entry {ι : Type} {V : ι → Type} [Fintype ι] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [Fintype ((i : ι) → V i)]
    (i : ι) (B : Set (V i)) :
    mean (unif ((i : ι) → V i)) (fun u => ind (u i ∈ B)) ≤ B.encard / Fintype.card (V i) := by
  have e := mean_unif_congr (Equiv.piSplitAt i V) fun y => ind (y.1 ∈ B)
  have e' : mean (unif ((i : ι) → V i)) (fun u => ind (u i ∈ B)) = mean (unif (V i)) fun a => ind (a ∈ B) := by
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    · rw [mean_unif_prod]; simp
  rw [e']
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (Set.toFinite B).encard_lt_top.ne
  rw [← hk]; exact mean_unif_set B k hk.ge
end ExactSeeds.SlotBatch.Joined.Proof.Guess
