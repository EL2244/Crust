import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Sworn.Counts

/-! # Weights of calls on all paths -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open MoulinCores (Costs)
namespace Counting
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c c₁ c₂ : Q → ℕ} {c' : Q' → ℕ}
/-- On each path, whatever is drawn, the weights of the calls sum to at most n. -/
def Pays (c : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Pays c (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Pays c (k r) (n - c x)
theorem pays_iff {o : Q → Bool} {x : Prog Q R α} {n : ℕ} : Pays (fun z => (o z).toNat) x n ↔ x.Calls o n := by
  induction x generalizing n with
  | ret a => exact Iff.rfl
  | draw l k ih => exact forall_congr' fun b => ih b
  | ask z k ih => exact and_congr Iff.rfl (forall_congr' fun r => ih r)
namespace Pays
theorem costs {x : Prog Q R α} {n : ℕ} (h : Pays c x n) : Costs c x n := by
  induction x generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem mono {x : Prog Q R α} {a b : ℕ} (h : Pays c₂ x a) (hc : ∀ z, c₁ z ≤ c₂ z) (l : a ≤ b) : Pays c₁ x b := by
  induction x generalizing a b with
  | ret y => trivial
  | draw u k ih => exact fun y => ih y (h y) l
  | ask z k ih =>
    have := h.1; have := hc z
    exact ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩
theorem le {x : Prog Q R α} {a b : ℕ} (h : Pays c x a) (l : a ≤ b) : Pays c x b := h.mono (fun _ => le_rfl) l
theorem pure (a : α) (n : ℕ) : Pays c (Pure.pure a : Prog Q R α) n := trivial
theorem bind {x : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hx : Pays c x a) (hf : ∀ y, Pays c (f y) b) (l : a + b ≤ n) : Pays c (x >>= f) n := by
  induction x generalizing a n with
  | ret y => exact (hf y).le (by omega)
  | draw u k ih => exact fun y => ih y (hx y) l
  | ask z k ih =>
    have := hx.1
    exact ⟨by omega, fun r => ih r (hx.2 r) (by omega)⟩
theorem map {x : Prog Q R α} {f : α → β} {a : ℕ} (hx : Pays c x a) : Pays c (f <$> x) a :=
  hx.bind (f := fun y => Pure.pure (f y)) (fun y => pure (f y) 0) le_rfl
theorem call {z : Q} {n : ℕ} (h : c z ≤ n) : Pays c (Common.call z : Prog Q R (R z)) n := ⟨h, fun _ => trivial⟩
theorem sample (l : PMF α) (n : ℕ) : Pays c (Common.sample l : Prog Q R α) n := fun _ => trivial
theorem ite {P : Prop} {_ : Decidable P} {x x' : Prog Q R α} {n : ℕ} (h : Pays c x n) (h' : Pays c x' n) : Pays c (if P then x else x') n := by
  split <;> assumption
theorem zero (x : Prog Q R α) (n : ℕ) : Pays (fun _ => 0) x n := by
  induction x with
  | ret y => trivial
  | draw u k ih => exact ih
  | ask z k ih => exact ⟨Nat.zero_le _, ih⟩
theorem add {x : Prog Q R α} {a b : ℕ} (h₁ : Pays c₁ x a) (h₂ : Pays c₂ x b) : Pays (fun z => c₁ z + c₂ z) x (a + b) := by
  induction x generalizing a b with
  | ret y => trivial
  | draw u k ih => exact fun y => ih y (h₁ y) (h₂ y)
  | ask z k ih =>
    have := h₁.1; have := h₂.1
    exact ⟨by show c₁ z + c₂ z ≤ _; omega, fun r => (ih r (h₁.2 r) (h₂.2 r)).le (by show _ ≤ _ - (c₁ z + c₂ z); omega)⟩
theorem times (j : ℕ) {x : Prog Q R α} {a : ℕ} (h : Pays c x a) : Pays (fun z => j * c z) x (j * a) := by
  induction x generalizing a with
  | ret y => trivial
  | draw u k ih => exact fun y => ih y (h y)
  | ask z k ih => exact ⟨Nat.mul_le_mul_left j h.1, fun r => (ih r (h.2 r)).le (by rw [Nat.mul_sub])⟩
theorem serve {h : (z : Q) → σ → Prog Q' R' (R z × σ)} (hh : ∀ z s, Pays c' (h z s) (c z)) {x : Prog Q R α} {n : ℕ} (hx : Pays c x n) (s : σ) :
    Pays c' (x.serve h s) n := by
  induction x generalizing n s with
  | ret a => trivial
  | draw u k ih => exact fun b => ih b (hx b) s
  | ask z k ih => exact bind (hh z s) (fun r => ih r.1 (hx.2 r.1) r.2) (by have := hx.1; omega)
theorem via {g : (z : Q) → Prog Q' R' (R z)} (hg : ∀ z, Pays c' (g z) (c z)) {x : Prog Q R α} {n : ℕ} (hx : Pays c x n) : Pays c' (x.via g) n := by
  induction x generalizing n with
  | ret a => trivial
  | draw u k ih => exact fun b => ih b (hx b)
  | ask z k ih => exact bind (hg z) (fun r => ih r (hx.2 r)) (by have := hx.1; omega)
theorem foldlM {f : β → α → Prog Q R β} {a : ℕ} (hf : ∀ x y, Pays c (f x y) a) (l : List α) (x : β) : Pays c (l.foldlM f x) (l.length * a) := by
  induction l generalizing x with
  | nil => trivial
  | cons y l ih =>
    rw [List.foldlM_cons]
    exact (hf x y).bind ih (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem mapM {f : α → Prog Q R β} {a : ℕ} (hf : ∀ y, Pays c (f y) a) (l : List α) : Pays c (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons y l ih =>
    rw [List.mapM_cons]
    exact (hf y).bind (fun _ => ih.bind (b := 0) (fun _ => trivial) le_rfl) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem lift {Z : Type} {V : Z → Type} {d : Z → ℕ} {x : Prog Q R α} {n} (h : Pays c x n) : Pays (Sum.elim c d) (RobustTables.lift (V := V) x) n :=
  via (fun _ => call le_rfl) h
theorem beside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {x : Prog (Q ⊕ Z) (Two R V) α} {n} (h : Pays (Sum.elim c fun _ => 0) x n) :
    Pays c (aside ν x) n := by
  refine map (serve ?_ h _)
  rintro (z | z) T
  · exact (call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (sample _ _).map
/-- The chain of an account costs nothing if its steps cost nothing. -/
theorem talk {G : Checks} {Dg : Type} (S : G.Statement) {hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)} (h : ∀ r g e, Pays c (hash r g e) 0)
    {next : G.Talk → Prog Q R G.Part} (hn : ∀ t, Pays c (next t) 0) (n g t) : Pays c (Checks.talk S hash next n g t) 0 := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact (hn t).bind (b := 0) (fun _ => (h _ _ _).bind (b := 0) (fun _ => ite trivial (ih _ _)) le_rfl) le_rfl
end Pays
end Counting

end RobustTables.Whole.Knit.Hop
