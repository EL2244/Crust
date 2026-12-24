import Refine.MoulinMajority.Join.Eval
import Refine.MoulinMajority.Join.FedDist
/-! # Running a program under a chooser, layer by layer

runC gives each draw the value that a chooser picks for its number. Each result of a program at fixed answers is such a
run. A program that a host serves runs as the upper program, with the runs of the host as answers. -/
noncomputable section
namespace Refine.Moulin.Fed
open Classical Function Shared.Games Common
variable {Z Z' Q : Type} {V : Z → Type} {R : Q → Type} {α β σ : Type}

section
variable {Q' : Type} {R' : Q' → Type} {τ : Type} (ch : Pick)
theorem runC_bind (ans : (q : Q) → σ → Feed → R q × σ × Feed) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) (d : Feed) :
    runC ch ans (p.bind f) s d = let r := runC ch ans p s d; runC ch ans (f r.1) r.2.1 r.2.2 := by
  induction p generalizing s d with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, runC, ih]
  | draw p k ih => simp only [Prog.bind, runC, ih]
theorem runC_map (ans : (q : Q) → σ → Feed → R q × σ × Feed) (g : α → β) (p : Prog Q R α) (s : σ) (d : Feed) :
    runC ch ans (g <$> p) s d = let r := runC ch ans p s d; (g r.1, r.2) := by
  show runC ch ans (p.bind fun a => Prog.ret (g a)) s d = _
  rw [runC_bind]; rfl
/-- A program run through via is runC of it, each call answered by runC of the program put in its place. -/
theorem runC_via (ans : (q : Q') → σ → Feed → R' q × σ × Feed) (φ : (q : Q) → Prog Q' R' (R q)) (p : Prog Q R α)
    (s : σ) (d : Feed) : runC ch ans (p.via φ) s d = runC ch (fun q s f => runC ch ans (φ q) s f) p s d := by
  induction p generalizing s d with
  | ret a => rfl
  | ask q k ih => simp only [Prog.via, runC_bind, runC, ih]
  | draw p k ih => simp only [Prog.via, runC, ih]
/-- A served program is runC of it, each call answered by runC of the host's program, with the host's state beside. -/
theorem runC_serve (ans : (q : Q') → σ → Feed → R' q × σ × Feed) (H : (q : Q) → τ → Prog Q' R' (R q × τ))
    (p : Prog Q R α) (t0 : τ) (s : σ) (d : Feed) :
    runC ch ans (p.serve H t0) s d =
      let y := runC ch (fun q (st : τ × σ) f => let r := runC ch ans (H q st.1) st.2 f; (r.1.1, (r.1.2, r.2.1), r.2.2)) p (t0, s) d
      ((y.1, y.2.1.1), y.2.1.2, y.2.2) := by
  induction p generalizing t0 s d with
  | ret a => rfl
  | ask q k ih => simp only [Prog.serve, runC_bind, runC, ih]
  | draw p k ih => simp only [Prog.serve, runC, ih]
end
/-- Fixed answers as runC's answers, keeping no state. -/
def ptAnsOf (ans : (z : Z) → V z) : (z : Z) → Unit → Feed → V z × Unit × Feed := fun z _ f => (ans z, (), f)
/-- A run from the number i on reads the chooser only at numbers from i on. -/
theorem runC_congr (ans : (z : Z) → V z) (ch ch' : Pick) (p : Prog Z V α) (u : List Sixty') (i : ℕ)
    (h : ∀ j, i ≤ j → ∀ (γ : Type) (q : PMF γ), ch j q = ch' j q) :
    runC ch (ptAnsOf ans) p () ⟨u, i⟩ = runC ch' (ptAnsOf ans) p () ⟨u, i⟩ := by
  induction p generalizing i with
  | ret a => rfl
  | ask z k ih => exact ih _ i h
  | draw p k ih =>
    simp only [runC]
    rw [h i le_rfl]
    exact ih _ (i + 1) fun j hj => h j (by omega)
/-- Each result of a program at fixed answers is its run under some chooser. -/
theorem fixed_support (ans : (z : Z) → V z) (p : Prog Z V α) (u : List Sixty') :
    ∀ i, ∀ a ∈ (fixed ans p).support, ∃ ch : Pick, (runC ch (ptAnsOf ans) p () ⟨u, i⟩).1 = a := by
  induction p with
  | ret a =>
    intro i b hb
    exact ⟨fun _ _ q => q.support_nonempty.some, ((PMF.mem_support_pure_iff _ _).1 hb).symm⟩
  | ask z k ih => exact fun i a ha => ih (ans z) i a ha
  | @draw γ p k ih =>
    intro i a ha
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    obtain ⟨ch, e⟩ := ih b (i + 1) a hb
    refine ⟨fun j γ' q => if h : j = i ∧ γ' = γ then cast h.2.symm b else ch j q, ?_⟩
    simp only [runC, and_self, dite_true, cast_eq]
    rw [← e]
    exact congrArg Prod.fst (runC_congr ans _ ch (k b) u (i + 1) fun j hj γ' q => dif_neg fun h => by omega)

/-- Answers for Lift.right's calls: a call below goes on as it is, and a side call of the lower layer to its place. -/
def reRight {G' Z₀ : Type} {RG : G' → Type} {V₀ : Z₀ → Type} (ans : (y : G' ⊕ Z₀ ⊕ Z) → σ → Feed → Two RG (Two V₀ V) y × σ × Feed) :
    (y : G' ⊕ Z) → σ → Feed → Two RG V y × σ × Feed
  | .inl g, s, f => ans (.inl g) s f
  | .inr z, s, f => ans (.inr (.inr z)) s f
/-- Lift.right, under runC, is the program with its calls read back at their places. -/
theorem runC_right {G' Z₀ : Type} {RG : G' → Type} {V₀ : Z₀ → Type} (ch : Pick)
    (ans : (y : G' ⊕ Z₀ ⊕ Z) → σ → Feed → Two RG (Two V₀ V) y × σ × Feed) (p : Prog (G' ⊕ Z) (Two RG V) α) (s : σ) (d : Feed) :
    runC ch ans (right (V₀ := V₀) p) s d = runC ch (reRight ans) p s d := by
  induction p generalizing s d with
  | ret a => rfl
  | draw p k ih => exact ih _ _ _
  | ask y k ih => rcases y with g | z <;> exact ih _ _ _
/-- Two runs of one program agree where their answers agree through a map of states and a map of feeds. -/
theorem runC_sim {σ' : Type} (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) (ans' : (q : Q) → σ' → Feed → R q × σ' × Feed)
    (F : σ → Feed → σ' × Feed)
    (hA : ∀ q s f, let r := ans q s f; let r' := ans' q (F s f).1 (F s f).2; r.1 = r'.1 ∧ F r.2.1 r.2.2 = r'.2)
    (hi : ∀ s f, (F s f).2.i = f.i) (hu : ∀ s f n, F s ⟨f.u, n⟩ = ((F s f).1, ⟨(F s f).2.u, n⟩))
    (p : Prog Q R α) (s : σ) (d : Feed) :
    let y := runC ch ans p s d; let y' := runC ch ans' p (F s d).1 (F s d).2
    y.1 = y'.1 ∧ F y.2.1 y.2.2 = y'.2 := by
  induction p generalizing s d with
  | ret a => exact ⟨rfl, rfl⟩
  | ask q k ih =>
    obtain ⟨e1, e2⟩ := hA q s d
    simp only [runC]
    rw [← e1, ← e2]
    exact ih _ _ _
  | draw p k ih =>
    simp only [runC]
    rw [hi s d]
    have := ih (ch d.i p) s ⟨d.u, d.i + 1⟩
    rw [hu s d (d.i + 1)] at this
    exact this

/-- Each draw of 64 bytes in p, on every path, is uniform. -/
def SixtyUniform : Prog Q R α → Prop
  | .ret _ => True
  | .ask _ k => ∀ r, SixtyUniform (k r)
  | .draw (β := γ) p k => (∀ _h : γ = Sixty', HEq p (PMF.uniformOfFintype Sixty')) ∧ ∀ b, SixtyUniform (k b)
/-- Where each draw of 64 bytes is uniform, popFeed under runC is runP: the list feeds those draws, and the chooser the rest. -/
theorem runC_popFeed (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed)
    (hans : ∀ q s (u' : List Sixty') n, ans q s ⟨u', n⟩ = ((ans q s ⟨[], n⟩).1, (ans q s ⟨[], n⟩).2.1, ⟨u', (ans q s ⟨[], n⟩).2.2.i⟩))
    (p : Prog Q R α) (hp : SixtyUniform p) (l : List Sixty') (s : σ) (u : List Sixty') (i : ℕ) :
    let y := runC ch ans (popFeed Sixty' p l) s ⟨u, i⟩; let y' := runP ch ans p s ⟨l, i⟩
    y.1.1 = y'.1 ∧ y.1.2 = y'.2.2.u ∧ y.2.1 = y'.2.1 ∧ y.2.2.i = y'.2.2.i ∧ y.2.2.u = u := by
  induction p generalizing l s u i with
  | ret a => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ask q k ih =>
    simp only [popFeed, runC, runP]
    rw [hans q s u i, hans q s l i]
    exact ih _ (hp _) _ _ _ _
  | @draw γ p k ih =>
    obtain ⟨hu, hk⟩ := hp
    by_cases hγ : γ = Sixty'
    · subst hγ
      have hc : ∃ _ : True, HEq p (PMF.uniformOfFintype Sixty') := ⟨trivial, hu rfl⟩
      cases l with
      | cons x l' =>
        simp only [popFeed, runP]
        rw [dif_pos hc, dif_pos trivial]
        exact ih _ (hk _) _ _ _ _
      | nil =>
        simp only [popFeed, runP]
        rw [dif_pos hc, dif_pos trivial]
        exact ih _ (hk _) _ _ _ _
    · have hc : ¬ ∃ _ : γ = Sixty', HEq p (PMF.uniformOfFintype Sixty') := fun ⟨e, _⟩ => hγ e
      simp only [popFeed, dif_neg hc, runC, runP, dif_neg hγ]
      exact ih _ (hk _) _ _ _ _

/-- The answers of a host under runC, with the host's state beside the lower one: runC_serve's answers. -/
def serveAns {Q' : Type} {R' : Q' → Type} {τ : Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (H : (q : Q) → τ → Prog Q' R' (R q × τ)) : (q : Q) → τ × σ → Feed → R q × (τ × σ) × Feed :=
  fun q st f => let r := runC ch ans (H q st.1) st.2 f; (r.1.1, (r.1.2, r.2.1), r.2.2)
theorem runC_serve' {Q' : Type} {R' : Q' → Type} {τ : Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (H : (q : Q) → τ → Prog Q' R' (R q × τ)) (p : Prog Q R α) (t0 : τ) (s : σ) (d : Feed) :
    runC ch ans (p.serve H t0) s d =
      let y := runC ch (serveAns ch ans H) p (t0, s) d; ((y.1, y.2.1.1), y.2.1.2, y.2.2) := runC_serve ch ans H p t0 s d
/-- The run of one call: its answer. -/
theorem runC_call (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) (q : Q) (s : σ) (d : Feed) :
    runC ch ans (Prog.ask q Prog.ret) s d = ans q s d := rfl

/-- Two runs of runP on one program agree where their answers agree through a map of states, with the same feeds. -/
theorem runP_sim' {σ' : Type} (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) (ans' : (q : Q) → σ' → Feed → R q × σ' × Feed)
    (F : σ → σ') (hA : ∀ q s f, let r := ans q s f; let r' := ans' q (F s) f; r.1 = r'.1 ∧ F r.2.1 = r'.2.1 ∧ r.2.2 = r'.2.2)
    (p : Prog Q R α) (s : σ) (d : Feed) :
    let y := runP ch ans p s d; let y' := runP ch ans' p (F s) d
    y.1 = y'.1 ∧ F y.2.1 = y'.2.1 ∧ y.2.2 = y'.2.2 := by
  induction p generalizing s d with
  | ret a => exact ⟨rfl, rfl, rfl⟩
  | ask q k ih =>
    obtain ⟨e1, e2, e3⟩ := hA q s d
    simp only [runP]
    rw [← e1, ← e2, ← e3]
    exact ih _ _ _
  | @draw γ p k ih =>
    simp only [runP]
    split_ifs with h
    · split
      · exact ih _ _ _
      · exact ih _ _ _
    · exact ih _ _ _
/-- The same for runC. -/
theorem runC_sim' {σ' : Type} (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) (ans' : (q : Q) → σ' → Feed → R q × σ' × Feed)
    (F : σ → σ') (hA : ∀ q s f, let r := ans q s f; let r' := ans' q (F s) f; r.1 = r'.1 ∧ F r.2.1 = r'.2.1 ∧ r.2.2 = r'.2.2)
    (p : Prog Q R α) (s : σ) (d : Feed) :
    let y := runC ch ans p s d; let y' := runC ch ans' p (F s) d
    y.1 = y'.1 ∧ F y.2.1 = y'.2.1 ∧ y.2.2 = y'.2.2 := by
  induction p generalizing s d with
  | ret a => exact ⟨rfl, rfl, rfl⟩
  | ask q k ih =>
    obtain ⟨e1, e2, e3⟩ := hA q s d
    simp only [runC]
    rw [← e1, ← e2, ← e3]
    exact ih _ _ _
  | draw p k ih => exact ih _ _ _

/-- Answers that neither read nor change the feed's list. -/
def KeepsU (ans : (q : Q) → σ → Feed → R q × σ × Feed) : Prop :=
  ∀ q s (u : List Sixty') n, ans q s ⟨u, n⟩ = ((ans q s ⟨[], n⟩).1, (ans q s ⟨[], n⟩).2.1, ⟨u, (ans q s ⟨[], n⟩).2.2.i⟩)
/-- runC neither reads nor changes the list where its answers do not. -/
theorem runC_keepsU (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) (hans : KeepsU ans) (p : Prog Q R α) (s : σ)
    (u : List Sixty') (n : ℕ) :
    runC ch ans p s ⟨u, n⟩ = ((runC ch ans p s ⟨[], n⟩).1, (runC ch ans p s ⟨[], n⟩).2.1, ⟨u, (runC ch ans p s ⟨[], n⟩).2.2.i⟩) := by
  induction p generalizing s n with
  | ret a => rfl
  | ask q k ih =>
    have h0 := hans q s [] n
    have h1 := hans q s u n
    simp only [runC]
    rw [h1]
    generalize ans q s ⟨[], n⟩ = r at h0 ⊢
    obtain ⟨a, s1, fu, fi⟩ := r
    simp only [Prod.mk.injEq, Feed.mk.injEq] at h0
    obtain ⟨-, -, rfl, -⟩ := h0
    exact ih a s1 fi
  | draw p k ih => simp only [runC]; exact ih _ _ _
theorem keepsU_runC {Q' : Type} {R' : Q' → Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed) (hans : KeepsU ans)
    (φ : (q : Q) → σ → Prog Q' R' (R q × σ)) :
    KeepsU (fun q s f => let r := runC ch ans (φ q s) s f; (r.1.1, r.1.2, r.2.2)) := by
  intro q s u n
  simp only
  rw [runC_keepsU ch ans hans]
theorem serveAns_keepsU {Q' : Type} {R' : Q' → Type} {τ : Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (hans : KeepsU ans) (H : (q : Q) → τ → Prog Q' R' (R q × τ)) : KeepsU (serveAns ch ans H) := by
  intro q st u n
  simp only [serveAns]
  rw [runC_keepsU ch ans hans]
/-- The answers of a program run through via, under runC. -/
def viaAns {Q' : Type} {R' : Q' → Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (φ : (q : Q) → Prog Q' R' (R q)) : (q : Q) → σ → Feed → R q × σ × Feed := fun q s f => runC ch ans (φ q) s f
theorem runC_via' {Q' : Type} {R' : Q' → Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (φ : (q : Q) → Prog Q' R' (R q)) (p : Prog Q R α) (s : σ) (d : Feed) :
    runC ch ans (p.via φ) s d = runC ch (viaAns ch ans φ) p s d := runC_via ch ans φ p s d
/-- A game's program, as a layer's, under runC: its side calls read at their places. -/
theorem runC_lower {Z : Type} {V : Z → Type} {σ₁ α : Type} (ch : Pick)
    (a : (q : Empty ⊕ Z) → σ₁ → Feed → Two Nothing V q × σ₁ × Feed) (p : Prog Z V α) (s : σ₁) (f : Feed) :
    runC ch a (Hop.lower p) s f = runC ch (fun z s f => a (.inr z) s f) p s f := by
  induction p generalizing s f with
  | ret a => rfl
  | draw p k ih => exact ih _ _ _
  | ask z k ih => exact ih _ _ _

theorem keepsU_reRight {G' Z₀ Z σ : Type} {RG : G' → Type} {V₀ : Z₀ → Type} {V : Z → Type}
    (ans : (y : G' ⊕ Z₀ ⊕ Z) → σ → Feed → Two RG (Two V₀ V) y × σ × Feed) (h : KeepsU ans) : KeepsU (reRight ans) := by
  rintro (g | z) s u n
  · exact h _ _ _ _
  · exact h _ _ _ _
end Refine.Moulin.Fed
