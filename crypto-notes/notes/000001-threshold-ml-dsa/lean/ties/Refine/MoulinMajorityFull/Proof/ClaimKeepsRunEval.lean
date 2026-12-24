import Refine.MoulinMajorityFull.Proof.ClaimFedOn
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StartEval
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open Common.Hop
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {Z Z' Q : Type} {V : Z → Type} {R : Q → Type} {α β σ : Type}

def runI (ans : (z : Z) → V z) (ch : Chooser) : Prog Z V α → ℕ → α × ℕ × List Z
  | .ret a, i => (a, i, [])
  | .ask z k, i => let r := runI ans ch (k (ans z)) i; (r.1, r.2.1, z :: r.2.2)
  | .draw p k, i => runI ans ch (k (ch i p)) (i + 1)

theorem fedBy_nil_runI (T : Type) (ans : (z : Z) → V z) (ch : Chooser) (p : Prog Z V α) (i : ℕ) :
    fedBy T ans ch p [] i = ((runI ans ch p i).1, [], (runI ans ch p i).2.2) := by
  induction p generalizing i with
  | ret a => rfl
  | ask z k ih => simp only [fedBy, runI, ih]
  | draw p k ih =>
    simp only [fedBy, runI]
    split_ifs <;> exact ih _ _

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
theorem runC_via (ans : (q : Q') → σ → Feed → R' q × σ × Feed) (φ : (q : Q) → Prog Q' R' (R q)) (p : Prog Q R α)
    (s : σ) (d : Feed) : runC ch ans (p.via φ) s d = runC ch (fun q s f => runC ch ans (φ q) s f) p s d := by
  induction p generalizing s d with
  | ret a => rfl
  | ask q k ih => simp only [Prog.via, runC_bind, runC, ih]
  | draw p k ih => simp only [Prog.via, runC, ih]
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
abbrev Packed (ch : Chooser) : Pick := fun n _ p => ch n p
def ptAnsOf (ans : (z : Z) → V z) : (z : Z) → Unit → Feed → V z × Unit × Feed := fun z _ f => (ans z, (), f)
theorem runI_runC (ans : (z : Z) → V z) (ch : Chooser) (p : Prog Z V α) (u : List Sixty') (i : ℕ) :
    let y := runC (Packed ch) (ptAnsOf ans) p () ⟨u, i⟩
    (runI ans ch p i).1 = y.1 ∧ (runI ans ch p i).2.1 = y.2.2.i ∧ y.2.2.u = u := by
  induction p generalizing i with
  | ret a => exact ⟨rfl, rfl, rfl⟩
  | ask z k ih => simp only [runI, runC]; exact ih _ _
  | draw p k ih => simp only [runI, runC]; exact ih _ _

def reRight {G' Z₀ : Type} {RG : G' → Type} {V₀ : Z₀ → Type} (ans : (y : G' ⊕ Z₀ ⊕ Z) → σ → Feed → Two RG (Two V₀ V) y × σ × Feed) :
    (y : G' ⊕ Z) → σ → Feed → Two RG V y × σ × Feed
  | .inl g, s, f => ans (.inl g) s f
  | .inr z, s, f => ans (.inr (.inr z)) s f
theorem runC_right {G' Z₀ : Type} {RG : G' → Type} {V₀ : Z₀ → Type} (ch : Pick)
    (ans : (y : G' ⊕ Z₀ ⊕ Z) → σ → Feed → Two RG (Two V₀ V) y × σ × Feed) (p : Prog (G' ⊕ Z) (Two RG V) α) (s : σ) (d : Feed) :
    runC ch ans (right (V₀ := V₀) p) s d = runC ch (reRight ans) p s d := by
  induction p generalizing s d with
  | ret a => rfl
  | draw p k ih => exact ih _ _ _
  | ask y k ih => rcases y with g | z <;> exact ih _ _ _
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

def SixtyUniform : Prog Q R α → Prop
  | .ret _ => True
  | .ask _ k => ∀ r, SixtyUniform (k r)
  | .draw (β := γ) p k => (∀ _h : γ = Sixty', HEq p (PMF.uniformOfFintype Sixty')) ∧ ∀ b, SixtyUniform (k b)
theorem runC_popFeed (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed)
    (hans : ∀ q s (u' : List Sixty') n, ans q s ⟨u', n⟩ = ((ans q s ⟨[], n⟩).1, (ans q s ⟨[], n⟩).2.1, ⟨u', (ans q s ⟨[], n⟩).2.2.i⟩))
    (p : Prog Q R α) (hp : SixtyUniform p) (l : List Sixty) (s : σ) (u : List Sixty') (i : ℕ) :
    let y := runC ch ans (popFeed Sixty p l) s ⟨u, i⟩; let y' := runP ch ans p s ⟨l, i⟩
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
      have hc : ∃ _ : True, HEq p (PMF.uniformOfFintype Sixty) := ⟨trivial, hu rfl⟩
      cases l with
      | cons x l' =>
        simp only [popFeed, runP]
        rw [dif_pos hc, dif_pos trivial]
        exact ih _ (hk _) _ _ _ _
      | nil =>
        simp only [popFeed, runP]
        rw [dif_pos hc, dif_pos trivial]
        exact ih _ (hk _) _ _ _ _
    · have hc : ¬ ∃ _ : γ = Sixty, HEq p (PMF.uniformOfFintype Sixty) := fun ⟨e, _⟩ => hγ e
      simp only [popFeed, dif_neg hc, runC, runP, dif_neg hγ]
      exact ih _ (hk _) _ _ _ _

def serveAns {Q' : Type} {R' : Q' → Type} {τ : Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (H : (q : Q) → τ → Prog Q' R' (R q × τ)) : (q : Q) → τ × σ → Feed → R q × (τ × σ) × Feed :=
  fun q st f => let r := runC ch ans (H q st.1) st.2 f; (r.1.1, (r.1.2, r.2.1), r.2.2)
theorem runC_serve' {Q' : Type} {R' : Q' → Type} {τ : Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (H : (q : Q) → τ → Prog Q' R' (R q × τ)) (p : Prog Q R α) (t0 : τ) (s : σ) (d : Feed) :
    runC ch ans (p.serve H t0) s d =
      let y := runC ch (serveAns ch ans H) p (t0, s) d; ((y.1, y.2.1.1), y.2.1.2, y.2.2) := runC_serve ch ans H p t0 s d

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

def KeepsU (ans : (q : Q) → σ → Feed → R q × σ × Feed) : Prop :=
  ∀ q s (u : List Sixty') n, ans q s ⟨u, n⟩ = ((ans q s ⟨[], n⟩).1, (ans q s ⟨[], n⟩).2.1, ⟨u, (ans q s ⟨[], n⟩).2.2.i⟩)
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
theorem serveAns_keepsU {Q' : Type} {R' : Q' → Type} {τ : Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (hans : KeepsU ans) (H : (q : Q) → τ → Prog Q' R' (R q × τ)) : KeepsU (serveAns ch ans H) := by
  intro q st u n
  simp only [serveAns]
  rw [runC_keepsU ch ans hans]
def viaAns {Q' : Type} {R' : Q' → Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (φ : (q : Q) → Prog Q' R' (R q)) : (q : Q) → σ → Feed → R q × σ × Feed := fun q s f => runC ch ans (φ q) s f
theorem runC_via' {Q' : Type} {R' : Q' → Type} (ch : Pick) (ans : (q : Q') → σ → Feed → R' q × σ × Feed)
    (φ : (q : Q) → Prog Q' R' (R q)) (p : Prog Q R α) (s : σ) (d : Feed) :
    runC ch ans (p.via φ) s d = runC ch (viaAns ch ans φ) p s d := runC_via ch ans φ p s d
def raiseFn : (y : Empty ⊕ Z) → Prog Z V (Two Nothing V y)
  | .inl e => e.elim
  | .inr z => call z
theorem raise_via (p : Prog (Empty ⊕ Z) (Two Nothing V) α) : raise p = p.via raiseFn := by
  unfold raise
  refine congrArg (fun φ => p.via φ) (funext fun y => ?_)
  rcases y with e | z
  · exact e.elim
  · rfl
end Refine.MoulinMajorityFull
