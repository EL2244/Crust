import Common.Tools.OracleTable
/-! # Calls whose answers are dropped

A host answers some *marked* calls as a random oracle does: they commute with all calls (`Commutes`). A value of the state is
*even* if no marked call changes it in the mean. For even tests, a marked call whose answer is dropped may be left out. -/
noncomputable section
namespace Stateless.Steps.Ops.Cells
open Classical Function Common
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

section Defs
variable (h : (x : Q) → σ → PMF (R x × σ)) (o : Q → Prop)
/-- A marked call commutes with every call. -/
def Commutes : Prop := ∀ z, o z → ∀ x s (φ : R x × σ → ℝ≥0∞),
  mean (h z s) (fun r => mean (h x r.2) φ) = mean (h x s) fun r => mean (h z r.2) fun r' => φ (r.1, r'.2)
/-- No marked call changes the value in the mean. -/
def Even (Φ : σ → ℝ≥0∞) : Prop := ∀ z, o z → ∀ s, mean (h z s) (fun r => Φ r.2) = Φ s
/-- Two programs give each even test one mean. -/
def Skip (p p' : Prog Q R α) : Prop :=
  ∀ ψ : α × σ → ℝ≥0∞, (∀ a, Even h o fun s => ψ (a, s)) → ∀ s, mean (lawWith h p s) ψ = mean (lawWith h p' s) ψ
/-- The program drops the answer of each marked call. -/
def Blind : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Blind (k b)
  | .ask x k => (o x → ∀ r r', k r = k r') ∧ ∀ r, Blind (k r)
end Defs
variable {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Prop}

theorem Commutes.mono {o' : Q → Prop} (c : Commutes h o) (i : ∀ z, o' z → o z) : Commutes h o' := fun z hz => c z (i z hz)
theorem Even.mono {o' : Q → Prop} {Φ : σ → ℝ≥0∞} (c : Even h o Φ) (i : ∀ z, o' z → o z) : Even h o' Φ :=
  fun z hz => c z (i z hz)
theorem Even.const (c : ℝ≥0∞) : Even h o fun _ => c := fun _ _ _ => mean_const _ _
theorem Even.add {Φ Ψ : σ → ℝ≥0∞} (a : Even h o Φ) (b : Even h o Ψ) : Even h o fun s => Φ s + Ψ s :=
  fun z hz s => by rw [mean_add, a z hz, b z hz]
theorem Even.list {ι : Type} (l : List ι) {Φ : ι → σ → ℝ≥0∞} (a : ∀ i, Even h o (Φ i)) :
    Even h o fun s => (l.map fun i => Φ i s).sum := by
  induction l with
  | nil => exact Even.const 0
  | cons i l ih => exact (a i).add ih
theorem Even.tsum {ι : Type} {Φ : ι → σ → ℝ≥0∞} (a : ∀ i, Even h o (Φ i)) : Even h o fun s => ∑' i, Φ i s := fun z hz s => by
  simp only [← a _ z hz s, mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm
/-- The mean of an even test over the rest of a run is even. -/
theorem Even.run (c : Commutes h o) (p : Prog Q R α) {ψ : α × σ → ℝ≥0∞} (e : ∀ a, Even h o fun s => ψ (a, s)) :
    Even h o fun s => mean (lawWith h p s) ψ := by
  induction p with
  | ret a => simpa only [lawWith, mean_pure] using e a
  | draw l k ih =>
    intro z hz s
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b z hz s)
  | ask x k ih =>
    intro z hz s
    simp only [lawWith, mean_bind]
    rw [c z hz x s fun r => mean (lawWith h (k r.1) r.2) ψ]
    exact congrArg _ (funext fun r => ih r.1 z hz r.2)

namespace Skip
theorem refl (p : Prog Q R α) : Skip h o p p := fun _ _ _ => rfl
theorem trans {p p' p'' : Prog Q R α} (a : Skip h o p p') (b : Skip h o p' p'') : Skip h o p p'' :=
  fun ψ e s => (a ψ e s).trans (b ψ e s)
theorem bind (c : Commutes h o) {p p' : Prog Q R α} {f f' : α → Prog Q R β} (a : Skip h o p p')
    (b : ∀ x, Skip h o (f x) (f' x)) : Skip h o (p >>= f) (p' >>= f') := fun ψ e s => by
  rw [mean_lawWith_seq, mean_lawWith_seq, a _ (fun x => Even.run c (f x) e) s]
  exact congrArg _ (funext fun r => b r.1 ψ e r.2)
theorem map (c : Commutes h o) {p p' : Prog Q R α} (f : α → β) (a : Skip h o p p') : Skip h o (f <$> p) (f <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact a.bind c fun _ => refl _
/-- A marked call whose answer is dropped. -/
theorem touch (c : Commutes h o) {z : Q} (hz : o z) (p : Prog Q R α) : Skip h o (call z >>= fun _ => p) p := fun ψ e s => by
  rw [mean_lawWith_call_seq]; exact Even.run c p e z hz s
theorem foldlM (c : Commutes h o) {ι : Type} {f f' : α → ι → Prog Q R α} (a : ∀ x i, Skip h o (f x i) (f' x i)) (l : List ι)
    (x : α) : Skip h o (l.foldlM f x) (l.foldlM f' x) := by
  induction l generalizing x with
  | nil => exact refl _
  | cons i l ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (a x i).bind c ih
theorem serve (c : Commutes h o) {k k' : (x : Q') → τ → Prog Q R (R' x × τ)} (a : ∀ x t, Skip h o (k x t) (k' x t))
    (p : Prog Q' R' α) (t : τ) : Skip h o (p.serve k t) (p.serve k' t) := by
  induction p using Prog.induction_do generalizing t with
  | hp x => exact refl _
  | hs γ l f ih => simp only [serve_seq]; exact (refl _).bind c fun r => ih _ _
  | hc x f ih => simp only [serve_seq, serve_call]; exact (a x t).bind c fun r => ih _ _
end Skip

namespace Blind
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (a : Blind o p) (b : ∀ x, Blind o (f x)) : Blind o (p >>= f) := by
  induction p with
  | ret x => exact b x
  | draw l k ih => exact fun x => ih x (a x)
  | ask x k ih => exact ⟨fun hx r r' => congrArg (· >>= f) (a.1 hx r r'), fun r => ih r (a.2 r)⟩
theorem map {p : Prog Q R α} (f : α → β) (a : Blind o p) : Blind o (f <$> p) := by
  rw [← bind_pure_comp]; exact a.bind fun _ => trivial
theorem call {x : Q} (hx : ¬ o x) : Blind o (call x : Prog Q R (R x)) := ⟨fun e => (hx e).elim, fun _ => trivial⟩
theorem touch (x : Q) {p : Prog Q R α} (a : Blind o p) : Blind o (Common.call x >>= fun _ => p) := ⟨fun _ _ _ => rfl, fun _ => a⟩
theorem serve {k : (x : Q') → τ → Prog Q R (R' x × τ)} (a : ∀ x t, Blind o (k x t)) (p : Prog Q' R' α) (t : τ) :
    Blind o (p.serve k t) := by
  induction p generalizing t with
  | ret x => trivial
  | draw l f ih => exact fun b => ih b t
  | ask x f ih => exact (a x t).bind fun r => ih _ _
/-- **Cells that are never read.** Let `π` clear what marked calls write. Then an even test may be read on the cleared state. -/
theorem clear (c : Commutes h o) {π : σ → σ} (marked : ∀ z, o z → ∀ s, ∀ r ∈ (h z s).support, π r.2 = π s)
    (other : ∀ x, ¬ o x → ∀ s, π s = s → ∀ r ∈ (h x s).support, π r.2 = r.2) {p : Prog Q R α} (b : Blind o p)
    {ψ : α × σ → ℝ≥0∞} (e : ∀ a, Even h o fun s => ψ (a, s)) {s : σ} (hs : π s = s) :
    mean (lawWith h p s) ψ = mean (lawWith h p s) fun r => ψ (r.1, π r.2) := by
  have e' : ∀ a, Even h o fun s => ψ (a, π s) := fun a z hz s =>
    (mean_congr _ fun r hr => congrArg (fun u => ψ (a, u)) (marked z hz s r hr)).trans (mean_const _ _)
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure, hs]
  | draw l k ih => simp only [lawWith, mean_bind]; exact congrArg _ (funext fun x => ih x (b x) hs)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hx : o x
    · obtain ⟨r₀, -⟩ := (h x s).support_nonempty
      simp only [fun r => b.1 hx r r₀.1]
      exact ((Even.run c (k r₀.1) e x hx s).trans (ih _ (b.2 _) hs)).trans
        (Even.run c (k r₀.1) (ψ := fun r => ψ (r.1, π r.2)) e' x hx s).symm
    · exact mean_congr _ fun r hr => ih _ (b.2 _) (other x hx s hs r hr)
end Blind

/-- **A potential beside dropped calls.** Each answer of the host `k` bounds every even value that lies below the potential on
the states of an invariant, so it may leave out a marked call. -/
theorem serve_le (c : Commutes h o) {k : (x : Q') → τ → Prog Q R (R' x × τ)} {Inv : τ → σ → Prop} {Φ : τ → σ → ℝ≥0∞}
    (e : ∀ t, Even h o (Φ t))
    (step : ∀ x t s, Inv t s → ∀ V : (R' x × τ) × σ → ℝ≥0∞, (∀ a, Even h o fun s => V (a, s)) →
      (∀ r, Inv r.1.2 r.2 → V r ≤ Φ r.1.2 r.2) → mean (lawWith h (k x t) s) V ≤ Φ t s)
    (p : Prog Q' R' α) {t : τ} {s : σ} (hs : Inv t s) : mean (lawWith h (p.serve k t) s) (fun r => Φ r.1.2 r.2) ≤ Φ t s := by
  induction p using Prog.induction_do generalizing t s with
  | hp x => exact (mean_pure _ _).le
  | hs γ l f ih =>
    rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
    exact mean_le _ fun b _ => ih b hs
  | hc x f ih =>
    rw [serve_seq, serve_call, mean_lawWith_seq]
    exact step x t s hs _ (fun a => Even.run c ((f a.1).serve k a.2) (ψ := fun r => Φ r.1.2 r.2) fun r => e r.2)
      fun r hr => ih _ hr

/-! ## Random oracles -/
section Oracle
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem ro_comm (z x : Z) (T : Tab V) (φ : V x × Tab V → ℝ≥0∞) :
    mean (ro ν z T) (fun r => mean (ro ν x r.2) φ) = mean (ro ν x T) fun r => mean (ro ν z r.2) fun r' => φ (r.1, r'.2) := by
  by_cases e : x = z
  · subst e
    refine mean_congr _ fun r hr => ?_
    have : r.2 x = some r.1 := by rw [(mem_ro ν hr).1, update_self]
    rw [ro_some ν this, mean_pure, mean_pure]
  have e₁ (v) : update T z v x = T x := update_of_ne e _ _
  have e₂ (v) : update T x v z = T z := update_of_ne (Ne.symm e) _ _
  rcases hz : T z with _ | v <;> rcases hx : T x with _ | w
  · simp only [ro_none ν hz, ro_none ν hx, mean_map, fun v => ro_none ν ((e₁ v).trans hx), fun v => ro_none ν ((e₂ v).trans hz)]
    rw [mean_comm]; simp only [update_comm e]
  · simp only [ro_none ν hz, ro_some ν hx, mean_map, mean_pure, fun v => ro_some ν ((e₁ v).trans hx)]
  · simp only [ro_some ν hz, ro_none ν hx, mean_map, mean_pure, fun v => ro_some ν ((e₂ v).trans hz)]
  · simp only [ro_some ν hz, ro_some ν hx, mean_pure]
theorem ro_commutes : Commutes (ro ν) fun _ => True := fun z _ x => ro_comm ν z x
end Oracle
end Stateless.Steps.Ops.Cells
