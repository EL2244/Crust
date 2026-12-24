import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftPlan
import Ml87.Glaze.JointTest.Proof.NearTools
import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Ml87.Glaze.Common.KeyOnly.Proof.Swap
import Ml87.Glaze.Common.Ladder.Proof.ForgerySpec
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Tools.Ring
import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Glaze.Common.Regularity.Proof.Plan
import Ml87.Glaze.Common.Regularity.Proof.Ring
import Ml87.Glaze.Common.Regularity.Proof.MeanIdeal
import Ml87.Glaze.Common.Regularity.Proof.CellsBall
import Ml87.Glaze.Common.Tools.Verify
import Ml87.Glaze.Common.KeyOnly.Proof.Stages
import Ml87.Glaze.Common.KeyOnly.Proof.UnguardedSpec
import Ml87.Glaze.Common.KeyOnly.Proof.Top
import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Common.Hops.Proof.PassMeets
import Ml87.Glaze.Common.Ladder.Proof.Each
import Ml87.Glaze.Common.LowBits.Proof.Prog
import Ml87.Glaze.Common.Tools.Encoding
import Ml87.Glaze.Common.Regularity.Proof.CellsRound
import Ml87.Glaze.Common.KeyOnly.Proof.Unguarded
import Ml87.Glaze.Common.Ladder.Proof.Forgery
import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Common.KeyOnly.Proof.Halves
import Ml87.Glaze.Common.Ladder.Proof.Law
import Ml87.Glaze.Common.KeyOnly.Proof.Wrap
import Ml87.Glaze.Common.KeyOnly.Proof.Varying
import Ml87.Glaze.Common.KeyOnly.Proof.HalvesSpec
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftCorePhase` at the constants of ML-DSA-87.
/-! # A run in two phases: before the shift is named, and after it -/
noncomputable section
namespace Glaze.Game.Generated.Phases
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest JointTest.Proof
open scoped ENNReal
variable {T : JointTest.Test} {Q α β σ Y : Type} {R : Q → Type}

variable (T) in
/-- An adversary of a key that is fixed. -/
abbrev After := Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply)
/-- Once the shift is named, a further shift is refused. -/
def drop : (x : Bytes ⊕ CoreCall T) → After T (Two (fun _ => Out) (CoreReply T) x)
  | .inl x => call (R := Two (fun _ => Out) T.Reply) (.inl x)
  | .inr (.inl c) => call (R := Two (fun _ => Out) T.Reply) (.inr c)
  | .inr (.inr _) => pure none
/-- Runs the adversary until it names a shift, and hands the rest of it to `go`. -/
def phase (rd : Bytes → Prog Q R Out) (pub : Pair → Public) (idle : Prog Q R β) (go : Pair → After T α → Prog Q R β) :
    OnLate T α → Prog Q R β
  | .ret _ => idle
  | .draw p k => .draw p fun b => phase rd pub idle go (k b)
  | .ask (.inl x) k => rd x >>= fun r => phase rd pub idle go (k r)
  | .ask (.inr (.inl c)) k => phase rd pub idle go (k (refusal T c))
  | .ask (.inr (.inr w)) k => go w ((k (some (pub w))).via drop)

/-- A host that waits for the shift runs the two phases. -/
theorem serve_phase {rd : Bytes → Prog Q R Out} {pub : Pair → Public} {idle : Prog Q R β}
    (H : (x : Bytes ⊕ CoreCall T) → Option Y × σ → Prog Q R (Two (fun _ => Out) (CoreReply T) x × Option Y × σ)) (s₀ : σ)
    (name : Pair → Y) (G : Pair → (x : Bytes ⊕ T.Call) → σ → Prog Q R (Two (fun _ => Out) T.Reply x × σ))
    (h1 : ∀ x, H (.inl x) (none, s₀) = (·, none, s₀) <$> rd x)
    (h2 : ∀ c, H (.inr (.inl c)) (none, s₀) = pure (refusal T c, none, s₀))
    (h3 : ∀ w, H (.inr (.inr w)) (none, s₀) = pure (some (pub w), some (name w), s₀))
    (h4 : ∀ w x s, H x (some (name w), s) = (fun r => (r.1, some (name w), r.2)) <$> (drop x).serve (G w) s)
    (v : α × Option Y × σ → Prog Q R β) (hv : ∀ a, v (a, none, s₀) = idle) (A : OnLate T α) :
    A.serve H (none, s₀) >>= v =
      phase rd pub idle (fun w B => B.serve (G w) s₀ >>= fun r => v (r.1, some (name w), r.2)) A := by
  have late (w) (B : OnLate T α) (s) : B.serve H (some (name w), s) =
      (fun r => (r.1, some (name w), r.2)) <$> (B.via drop).serve (G w) s := by
    rw [serve_via]
    exact (serve_abs (fun s => (some (name w), s)) (fun x s => (h4 w x s).symm) B s).symm
  induction A with
  | ret a => exact hv a
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc]
    rcases x with x | c | w
    · rw [h1, bind_map_left]; exact congrArg _ (funext ih)
    · rw [h2, pure_bind]; exact ih _
    · rw [h3, pure_bind, late, bind_map_left]; rfl

variable {pub : Pair → Public}
/-- A linear bound under a fixed function passes through the first phase. -/
theorem fixed_phase (g : Bytes → Out) {go go₁ go₂ : Pair → After T α → P Prop} {c D : ℝ≥0∞}
    (h : ∀ w B, fixed (V := fun _ => Out) g (go w B) True ≤
      c * (fixed (V := fun _ => Out) g (go₁ w B) True + fixed (V := fun _ => Out) g (go₂ w B) True) + D) (A : OnLate T α) :
    fixed (V := fun _ => Out) g (phase call pub (pure False) go A) True ≤
      c * (fixed (V := fun _ => Out) g (phase call pub (pure False) go₁ A) True +
        fixed (V := fun _ => Out) g (phase call pub (pure False) go₂ A) True) + D := by
  induction A with
  | ret a => exact (fixed_false g).le.trans zero_le
  | draw p k ih =>
    refine (mean_mono p fun b _ => ih b).trans (le_of_eq ?_)
    rw [mean_add_const, mean_mul, mean_add]; rfl
  | ask x k ih =>
    rcases x with x | c | w
    · exact ih _
    · exact ih _
    · exact h w _
theorem law_phase {go go₁ go₂ : Pair → After T α → P Prop} {c D : ℝ≥0∞}
    (h : ∀ g w B, fixed (V := fun _ => Out) g (go w B) True ≤
      c * (fixed (V := fun _ => Out) g (go₁ w B) True + fixed (V := fun _ => Out) g (go₂ w B) True) + D) (A : OnLate T α) :
    law (phase call pub (pure False) go A) (fun _ => none) True ≤
      c * (law (phase call pub (pure False) go₁ A) (fun _ => none) True +
        law (phase call pub (pure False) go₂ A) (fun _ => none) True) + D := by
  have := Whole.lift (fun _ : Bytes => Common.unif Out) (phase call pub (pure False) go A) (phase call pub (pure False) go₁ A)
    (phase call pub (pure False) go₂ A) (pure False) c D fun g => by rw [fixed_false, add_zero]; exact fixed_phase g (h g) A
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero] at this
  simpa only [← Ladder.law_eq_lazy] using this
theorem law_phase_const {go : Pair → After T α → P Prop} {D : ℝ≥0∞} (h : ∀ g w B, fixed (V := fun _ => Out) g (go w B) True ≤ D)
    (A : OnLate T α) : law (phase call pub (pure False) go A) (fun _ => none) True ≤ D := by
  simpa only [zero_mul, zero_add] using law_phase (go₁ := go) (go₂ := go) (c := 0) (D := D) (by simpa only [zero_mul, zero_add] using h) A
theorem law_phase_le {go go' : Pair → After T α → P Prop}
    (h : ∀ g w B, fixed (V := fun _ => Out) g (go w B) True ≤ fixed (V := fun _ => Out) g (go' w B) True) (A : OnLate T α) :
    law (phase call pub (pure False) go A) (fun _ => none) True ≤ law (phase call pub (pure False) go' A) (fun _ => none) True := by
  have z := law_phase_const (pub := pub) (go := fun _ (_ : After T α) => pure False) (D := 0) (fun g _ _ => (fixed_false g).le) A
  have := law_phase (pub := pub) (go₂ := fun _ (_ : After T α) => pure False) (c := 1) (D := 0)
    (fun g w B => by rw [one_mul, add_zero]; exact (h g w B).trans le_self_add) A
  rwa [nonpos_iff_eq_zero.1 z, one_mul, add_zero, add_zero] at this
theorem within_fixed {δ : ℝ} {X X' : P Prop} (h : Within δ X X') (g : Bytes → Out) :
    fixed (V := fun _ => Out) g X True ≤ fixed (V := fun _ => Out) g X' True + .ofReal δ ∧
    fixed (V := fun _ => Out) g X' True ≤ fixed (V := fun _ => Out) g X True + .ofReal δ := by
  have d : |(fixed (V := fun _ => Out) g X True).toReal - (fixed (V := fun _ => Out) g X' True).toReal| ≤ δ := by
    rw [fixed_eq_lawWith, fixed_eq_lawWith]
    exact (abs_apply_sub_le _ _ _).trans ((statDist_map _ _ _).trans (h _ _ _))
  have key {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (l : a.toReal ≤ b.toReal + δ) : a ≤ b + .ofReal δ := by
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ((abs_nonneg _).trans d)]
    exact ENNReal.ofReal_le_ofReal l
  exact ⟨key (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (by linarith [(abs_le.1 d).2]),
    key (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (by linarith [(abs_le.1 d).1])⟩

/-! ## Counts -/
theorem calls_drop {A : OnLate T α} {q m : ℕ} (hq : Law.Calls Sum.isLeft A q) (hm : Law.Calls Sum.isRight A m) :
    Law.Calls Sum.isLeft (A.via drop) q ∧ Law.Calls Sum.isRight (A.via drop) m := by
  induction A generalizing q m with
  | ret a => exact ⟨trivial, trivial⟩
  | draw p k ih => exact ⟨fun b hb => (ih b (hq b hb) (hm b hb)).1, fun b hb => (ih b (hq b hb) (hm b hb)).2⟩
  | ask x k ih =>
    rcases x with x | c | w
    · exact ⟨⟨hq.1, fun r => (ih r (hq.2 r) (hm.2 r)).1⟩, hm.1, fun r => (ih r (hq.2 r) (hm.2 r)).2⟩
    · exact ⟨⟨hq.1, fun r => (ih r (hq.2 r) (hm.2 r)).1⟩, hm.1, fun r => (ih r (hq.2 r) (hm.2 r)).2⟩
    · exact ⟨(ih none (hq.2 _) (hm.2 _)).1, Law.calls_mono (ih none (hq.2 _) (hm.2 _)).2 (Nat.sub_le ..)⟩
theorem calls_phase {c : Q → Bool} {rd : Bytes → Prog Q R Out} {idle : β} {go : Pair → After T α → Prog Q R β} {j e : ℕ}
    (hr : ∀ x, (rd x).Calls c 1)
    (hg : ∀ w B q m, Law.Calls Sum.isLeft B q → Law.Calls Sum.isRight B m → Law.Calls c (go w B) (q + m * j + e))
    {A : OnLate T α} {q m : ℕ} (hq : Law.Calls Sum.isLeft A q) (hm : Law.Calls Sum.isRight A m) :
    Law.Calls c (phase rd pub (pure idle) go A) (q + m * j + e) := by
  induction A generalizing q m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hq b hb) (hm b hb)
  | ask x k ih =>
    rcases x with x | c | w
    · have : 1 ≤ q := hq.1
      refine Law.calls_mono (law_calls_bind (spends_true (hr x)) fun r => ih r (hq.2 r) (hm.2 r)) ?_
      show 1 + (q - 1 + m * j + e) ≤ _
      omega
    · exact ih _ (hq.2 _) (Law.calls_mono (hm.2 _) (Nat.sub_le ..))
    · have := calls_drop (hq.2 (some (pub w))) (Law.calls_mono (hm.2 (some (pub w))) (Nat.sub_le ..))
      exact hg w _ _ _ this.1 this.2
/-- A host that pays one call for a call of the hash and `j` for another, with a debt on its state. -/
theorem spends_two {C : Type} {V : C → Type} {c : Q → Bool} {h : (x : Bytes ⊕ C) → σ → Prog Q R (Two (fun _ => Out) V x × σ)}
    {Φ : σ → ℕ} {j : ℕ} (left : ∀ x s n, Law.Spends c (h (.inl x) s) (1 + Φ s + n) fun r l => Φ r.2 + n ≤ l)
    (right : ∀ x s n, Law.Spends c (h (.inr x) s) (j + Φ s + n) fun r l => Φ r.2 + n ≤ l)
    {B : Prog (Bytes ⊕ C) (Two (fun _ => Out) V) α} {q m : ℕ} (hq : Law.Calls Sum.isLeft B q) (hm : Law.Calls Sum.isRight B m)
    (s : σ) (n : ℕ) : Law.Spends c (B.serve h s) (q + m * j + Φ s + n) fun r l => Φ r.2 + n ≤ l := by
  induction B generalizing q m s with
  | ret a => show Φ s + n ≤ _; omega
  | draw p k ih => exact fun b hb => ih b (hq b hb) (hm b hb) s
  | ask x k ih =>
    rcases x with x | x
    · obtain ⟨q, rfl⟩ : ∃ v, q = v + 1 := ⟨q - 1, by have : 1 ≤ q := hq.1; omega⟩
      refine spends_bind (spends_mono (left x s (q + m * j + n)) (by omega) fun r a b e y => ?_)
      exact spends_mono (ih (q := q) (m := m) r.1 (hq.2 r.1) (hm.2 r.1) r.2) (by omega) fun _ _ _ e y => y.trans e
    · obtain ⟨m, rfl⟩ : ∃ v, m = v + 1 := ⟨m - 1, by have : 1 ≤ m := hm.1; omega⟩
      refine spends_bind (spends_mono (right x s (q + m * j + n)) (le_of_eq (by ring)) fun r a b e y => ?_)
      exact spends_mono (ih (q := q) (m := m) r.1 (hq.2 r.1) (hm.2 r.1) r.2) (by omega) fun _ _ _ e y => y.trans e
end Glaze.Game.Generated.Phases
