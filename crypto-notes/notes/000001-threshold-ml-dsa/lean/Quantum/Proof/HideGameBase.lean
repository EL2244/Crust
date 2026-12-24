import Quantum.Proof.HidePlan
import Common.OracleGames.Proof.WholeTop
import Common.Prog
import Common.Oracle
/-! # The game Hide at fixed tables

At fixed tables g, the host of world b answers each call by a law, and a routine of asks has one value. pick names the
point that opens the routine's stem number i, so some pick names a point of the set whenever the two worlds give the
routine two values. gameAt writes a chance of the game at fixed tables as a mean over the host's first states. -/
noncomputable section
namespace Quantum.Hiding.Game
open Classical Common
open scoped ENNReal
variable {Q X Z β : Type} {R : Q → Type} {Y : X → Type} {V : Z → Type}

/-- The value of a program with no draw on the fixed tables g. -/
def ev (g : (z : Z) → V z) : (p : Prog Z V β) → NoDraw p → β
  | .ret a, _ => a
  | .draw _ _, h => False.elim h
  | .ask z k, h => ev g (k (g z)) (h (g z))
theorem fixed_ev (g : (z : Z) → V z) (p : Prog Z V β) (h : NoDraw p) : fixed g p = .pure (ev g p h) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact False.elim h
  | ask z k ih => exact ih _ (h _)
theorem fixed_map' (g : (z : Z) → V z) {γ : Type} (f : β → γ) (p : Prog Z V β) : fixed g (f <$> p) = (fixed g p).map f := by
  show fixed g (p.bind fun a => .ret (f a)) = _
  rw [fixed_bind']; rfl
theorem pure_inj {a b : β} (h : (PMF.pure a : PMF β) = PMF.pure b) : a = b := by
  have := congrArg PMF.support h
  simpa [PMF.support_pure] using this

variable (C : Hide.Host R Y V) (g : (z : Z) → V z)
/-- The classical host of world b at the fixed tables g. -/
def H (b : Bool) (x : Hide.Call Q X) (s : C.σ) : PMF (x.Reply R Y × C.σ) := fixed g (C.answer b x s)
variable (ok : C.Ok)
/-- The value that world b reads at p. -/
def rd (b : Bool) (s : C.σ) (p : X) : Y p := ev g (C.read b s p) (ok.1 b s p)
theorem H_ask (b : Bool) (s : C.σ) (p : X) : H C g b (.ask p) s = .pure (rd C g ok b s p, s) := by
  simp only [H, Hide.Host.answer, fixed_map', fixed_ev g _ (ok.1 b s p), PMF.pure_map, rd]
theorem rd_eq (s : C.σ) (p : X) (h : fixed g (C.hit s p) = .pure false) : rd C g ok true s p = rd C g ok false s p := by
  have e := ok.2.2 g s p h
  rw [fixed_ev g _ (ok.1 true s p), fixed_ev g _ (ok.1 false s p)] at e
  exact pure_inj e
/-- The value of a routine of asks in world b, and d where the routine does something else. -/
def rv (b : Bool) (s : C.σ) (d : β) : Hide.Player R Y β → β
  | .ret a => a
  | .ask (.ask p) k => rv b s d (k (rd C g ok b s p))
  | _ => d
include ok in
theorem hit_bool (s : C.σ) (p : X) : fixed g (C.hit s p) = .pure true ∨ fixed g (C.hit s p) = .pure false := by
  rw [fixed_ev g _ (ok.2.1 s p)]
  cases ev g (C.hit s p) (ok.2.1 s p) <;> simp

/-- The mean of a program of asks is that of the program that reads world b's values. -/
theorem lawWith_ask (b : Bool) {γ : Type} (p : X) (k : Y p → Hide.Player R Y γ) (s : C.σ) :
    lawWith (H C g b) (.ask (.ask p) k) s = lawWith (H C g b) (k (rd C g ok b s p)) s := by
  simp only [lawWith, H_ask C g ok, PMF.pure_bind]
theorem lawWith_ret (b : Bool) {γ : Type} (a : γ) (s : C.σ) : lawWith (H C g b) (.ret a) s = .pure (a, s) := rfl
theorem mean_ask (b : Bool) {γ : Type} (p : X) (k : Y p → Hide.Player R Y γ) (s : C.σ) (φ : γ × C.σ → ℝ≥0∞) :
    mean (H C g b) (.ask (.ask p) k) s φ = mean (H C g b) (k (rd C g ok b s p)) s φ := by
  simp only [mean, lawWith_ask C g ok]
theorem mean_ret (b : Bool) {γ : Type} (a : γ) (s : C.σ) (φ : γ × C.σ → ℝ≥0∞) : mean (H C g b) (.ret a) s φ = φ (a, s) := by
  simp only [mean, lawWith_ret]
  rw [tsum_eq_single (a, s) fun y hy => by simp [PMF.pure_apply, hy]]
  simp

/-- A routine of asks has one value in each world. -/
theorem lawWith_few (stem : X → X) (b : Bool) (d : β) :
    ∀ (f : Hide.Player R Y β) (l : List X) (j : ℕ) (s : C.σ), Few stem f l j → lawWith (H C g b) f s = .pure (rv C g ok b s d f, s) := by
  intro f
  induction f with
  | ret a => intro l j s _; rfl
  | draw p k ih => intro l j s h; exact False.elim h
  | ask x k ih =>
    intro l j s h
    cases x with
    | send y => exact False.elim h
    | look p => exact False.elim h
    | ask p =>
      rw [lawWith_ask C g ok]
      simp only [Few] at h
      split_ifs at h with hs
      · exact ih _ l j s (h _)
      · exact ih _ _ _ s (h.2 _)

/-- Names the point that opens the routine's stem number i. -/
def pick (stem : X → X) : Hide.Player R Y β → List X → ℕ → Hide.Player R Y (Option X)
  | .ask (.ask p) k, l, i => if stem p ∈ l then .ask (.ask p) fun r => pick stem (k r) l i
      else if i = 0 then .ret (some p) else .ask (.ask p) fun r => pick stem (k r) (stem p :: l) (i - 1)
  | _, _, _ => .ret none
/-- The score of a name: whether the point lies in the set. -/
def score (r : Option X × C.σ) : ℝ≥0∞ := fixed g (r.1.elim (pure false) (C.hit r.2)) true

/-- If the two worlds give a routine two values, then some pick names a point of the set. -/
theorem pick_hits (stem : X → X) (hstem : ∀ s p, C.hit s (stem p) = C.hit s p) (d : β) :
    ∀ (f : Hide.Player R Y β) (l : List X) (j : ℕ) (s : C.σ), Few stem f l j →
      (∀ p ∈ l, fixed g (C.hit s p) = .pure false) → rv C g ok true s d f ≠ rv C g ok false s d f →
      ∃ i < j, 1 ≤ mean (H C g false) (pick stem f l i) s (score C g) := by
  intro f
  induction f with
  | ret a => intro l j s _ _ h; exact absurd rfl h
  | draw p k ih => intro l j s h; exact False.elim h
  | ask x k ih =>
    intro l j s h hl hv
    cases x with
    | send y => exact False.elim h
    | look p => exact False.elim h
    | ask p =>
      simp only [Few] at h
      simp only [rv] at hv
      split_ifs at h with hs
      · have hp : fixed g (C.hit s p) = .pure false := by rw [← hstem]; exact hl _ hs
        rw [rd_eq C g ok s p hp] at hv
        obtain ⟨i, hi, hm⟩ := ih _ l j s (h _) hl hv
        refine ⟨i, hi, ?_⟩
        simp only [pick, if_pos hs, mean_ask C g ok]
        exact hm
      · rcases hit_bool C g ok s p with hp | hp
        · refine ⟨0, h.1, ?_⟩
          simp only [pick, if_neg hs, if_true, mean_ret, score, Option.elim, hp, PMF.pure_apply, if_true]
          exact le_rfl
        · rw [rd_eq C g ok s p hp] at hv
          have hl' : ∀ p' ∈ stem p :: l, fixed g (C.hit s p') = .pure false := by
            intro p' hp'
            rcases List.mem_cons.1 hp' with e | e
            · rw [e, hstem]; exact hp
            · exact hl _ e
          obtain ⟨i, hi, hm⟩ := ih _ _ _ s (h.2 _) hl' hv
          refine ⟨i + 1, by omega, ?_⟩
          simp only [pick, if_neg hs, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, mean_ask C g ok]
          exact hm
end Quantum.Hiding.Game
