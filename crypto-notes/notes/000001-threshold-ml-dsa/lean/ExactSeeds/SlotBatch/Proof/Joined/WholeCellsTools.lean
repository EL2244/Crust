import ExactSeeds.SlotBatch.Proof.Joined.WholeGround
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsGame
import ExactSeeds.SlotBatch.Proof.Joined.GuessTools
import SeedEngine.Setup.Proof.Goals
/-! # The whole protocol: tables that are drawn late, and the engine after the streams are named -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Cells
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash User user front frontBy simulatorBy acts simulator adversary)
open SeedEngine.Setup.Proof (fill_update mean_update)
open Guess (leaves_map leaves_any leaves_all leaves_via leaves_seq)
open scoped ENNReal

section Late
variable {Q Z σ τ α γ : Type} {R : Q → Type} {V : Z → Type} [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
  (μ : PMF γ) (h : γ → ((z : Z) → V z) → (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ)) (mk : σ → Tab V → τ)
  (Fixed : σ → Prop)
/-- A call reads neither value, or one entry of the table, or the value `g`, which no later call reads. -/
def Kind (x : Q) : Prop :=
  (∃ f : σ → PMF (R x × σ), (∀ g t s, h g t x s = f s) ∧ ∀ s T, h' x (mk s T) = (f s).map fun r => (r.1, mk r.2 T)) ∨
  (∃ (z : Z) (κ : V z → R x), (∀ g t s, h g t x s = .pure (κ (t z), s)) ∧
    ∀ s T, h' x (mk s T) = (ro (fun z => unif (V z)) z T).map fun r => (κ r.1, mk s r.2)) ∨
  ∃ f : γ → σ → PMF (R x × σ), (∀ g t s, h g t x s = f g s) ∧
    (∀ s T, h' x (mk s T) = μ.bind fun g => (f g s).map fun r => (r.1, mk r.2 T)) ∧ ∀ g s, ∀ r ∈ (f g s).support, Fixed r.2
variable {μ h h' mk Fixed}
theorem eager_lazy {o : Q → Bool} (kind : ∀ x, o x = false → Kind μ h h' mk Fixed x)
    (still : ∀ g g' t x s, Fixed s → h g t x s = h g' t x s) (keeps : ∀ g t x s, Fixed s → ∀ r ∈ (h g t x s).support, Fixed r.2)
    (φ : α → ℝ≥0∞) {p : Prog Q R α} (hp : p.Calls o 0) (s : σ) (T : Tab V) :
    mean μ (fun g => mean (unif ((z : Z) → V z)) fun t => mean (lawWith (h g (SeedEngine.Setup.Proof.fill T t)) p s) fun r => φ r.1) =
      mean (lawWith h' p (mk s T)) fun r => φ r.1 := by
  induction p generalizing s T with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_congr μ fun g _ => mean_comm _ _ _, mean_comm]
    exact congrArg _ (funext fun b => ih b (hp b) s T)
  | ask x k ih =>
    have e : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    have hk (r) : (k r).Calls o 0 := by simpa using hp.2 r
    simp only [lawWith, mean_bind]
    rcases kind x e with ⟨f, a, b⟩ | ⟨z, κ, a, b⟩ | ⟨f, a, b, c⟩
    · simp only [a, b, mean_map]
      rw [mean_congr μ fun g _ => mean_comm _ _ _, mean_comm]
      exact congrArg _ (funext fun r => ih r.1 (hk _) r.2 T)
    · simp only [a, b, mean_map, mean_pure]
      cases d : T z with
      | some v =>
        rw [ro_some _ d, mean_pure, ← ih (κ v) (hk _) s T]
        simp only [SeedEngine.Setup.Proof.fill, d, Option.getD_some]
      | none =>
        rw [ro_none _ d, mean_map, mean_congr μ fun g _ => mean_update z _, mean_comm]
        refine congrArg _ (funext fun v => Eq.trans ?_ (ih (κ v) (hk _) s _))
        refine congrArg _ (funext fun g => congrArg _ (funext fun u => ?_))
        rw [fill_update d]; simp [SeedEngine.Setup.Proof.fill, d]
    · simp only [a, b, mean_bind, mean_map]
      refine congrArg _ (funext fun g => ?_)
      rw [mean_comm]
      refine mean_congr _ fun r hr => Eq.trans ?_ (ih r.1 (hk _) r.2 T)
      refine (mean_const μ _).symm.trans (congrArg _ (funext fun g' => congrArg _ (funext fun t => ?_)))
      rw [lawWith_congr (Inv := Fixed) (still g g' _) (keeps g _) (k r.1) (c g s r hr)]
end Late

section Split
variable {L L' : Type} {V : L → Type} {V' : L' → Type}
/-- A table on two families of labels, from the first part of `g` and from `t`. -/
def joined (g : (l : L ⊕ L') → Two V V' l) (t : (l : L') → V' l) : (l : L ⊕ L') → Two V V' l
  | .inl l => g (.inl l)
  | .inr l => t l
theorem mean_joined [Fintype ((l : L ⊕ L') → Two V V' l)] [Nonempty ((l : L ⊕ L') → Two V V' l)] [Fintype ((l : L') → V' l)]
    [Nonempty ((l : L') → V' l)] (φ : ((l : L ⊕ L') → Two V V' l) → ℝ≥0∞) :
    mean (unif _) φ = mean (unif _) fun g => mean (unif ((l : L') → V' l)) fun t => φ (joined g t) := by
  have back (g : (l : L ⊕ L') → Two V V' l) (t) : joined (joined g t) (fun l => g (.inr l)) = g := by
    funext l; cases l <;> rfl
  let e : Equiv.Perm (((l : L ⊕ L') → Two V V' l) × ((l : L') → V' l)) :=
    ⟨fun z => (joined z.1 z.2, fun l => z.1 (.inr l)), fun z => (joined z.1 z.2, fun l => z.1 (.inr l)),
      fun z => Prod.ext (back z.1 z.2) rfl, fun z => Prod.ext (back z.1 z.2) rfl⟩
  have h := mean_unif_equiv e fun z => φ z.1
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm
end Split

/-! ## The mark that streams are named -/

section Named
variable {E : SeedEngine.Setting} [E.Chosen] {X : E.Profile} {M : E.Program → E.Matching}
theorem sends_known (N j n L T) (s : E.Sim) : Leaves (fun r => r.2.known = s.known) (SeedEngine.Setting.sends X N s j n L T) := by
  unfold SeedEngine.Setting.sends
  dsimp only
  split_ifs
  · exact leaves_any fun _ => rfl
  · exact rfl
  all_goals exact leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => rfl
theorem simulator_known (c : E.Bare) (s : E.Sim) (h : s.known ≠ none) : Leaves (fun r => r.2.known ≠ none) (simulator X M c s) := by
  have fail {β : Type} (b : β) (i n) : Leaves (fun r => r.2.known ≠ none) ((b, ·) <$> SeedEngine.Setting.fails s i n) :=
    leaves_map (leaves_map (leaves_all (fun _ => h) _))
  have send (N j n L T) : Leaves (fun r => r.2.known ≠ none) (SeedEngine.Setting.sends X N s j n L T) :=
    Guess.leaves_mono (sends_known N j n L T s) fun _ e => e ▸ h
  cases c <;> simp only [simulator]
  case fix => exact leaves_map (leaves_all (fun _ => by simp) _)
  case started => split; exacts [h, leaves_any fun _ => h]
  case join =>
    split
    · split
      · split_ifs
        exacts [leaves_any fun _ => send _ _ _ _ _, fail _ _ _]
      · exact h
    · exact h
  case reply =>
    split
    · split
      · split_ifs
        · exact leaves_any fun o => by cases o; exacts [fail _ _ _, leaves_any fun _ => send _ _ _ _ _]
        · exact leaves_any fun o => by cases o; exacts [fail _ _ _, send _ _ _ _ _]
        · exact fail _ _ _
      · exact h
    · exact h
  case aside =>
    split
    · split_ifs
      exacts [h, fail _ _ _]
    · exact h
  case verdict =>
    split
    · split
      · refine leaves_any fun _ => ?_
        split_ifs
        exacts [leaves_any fun _ => h, fail _ _ _]
      · exact h
    · exact h
theorem front_known (c : E.Call) (s : E.Sim) (h : s.known ≠ none) : Leaves (fun r => r.2.known ≠ none) (front X M c s) := by
  have act (b) : Leaves (fun r => r.2.known ≠ none) (acts (simulator X M b s)) := leaves_via (simulator_known b s h) _
  cases c <;> simp only [front]
  case start => exact leaves_any fun a => by rcases a with _ | ⟨_, _⟩; exacts [h, leaves_map (act (.started ..))]
  case join => exact leaves_any fun _ => act (.join ..)
  case reply => exact leaves_any fun _ => act (.reply ..)
  case fix => exact act (.fix _)
  case aside => exact act (.aside ..)
  case verdict => exact act (.verdict ..)
  all_goals exact leaves_map (leaves_all (fun _ => h) _)
theorem frontBy_known (D : E.Draw) (c : E.Call) (s : E.Sim) (h : s.known ≠ none) :
    Leaves (fun r => r.2.known ≠ none) (frontBy X M D c s) := by
  cases c
  case reply i n e entry =>
    have fail (j n o) : Leaves (fun r => r.2.known ≠ none) ((o, ·) <$> SeedEngine.Setting.fails s j n : E.Acts (E.Sent × E.Sim)) :=
      leaves_map (leaves_map (leaves_all (fun _ => h) _))
    have send (N j n L T) : Leaves (fun r => r.2.known ≠ none) (SeedEngine.Setting.sends X N s j n L T) :=
      Guess.leaves_mono (sends_known N j n L T s) fun _ e => e ▸ h
    refine leaves_any fun _ => leaves_via ?_ _
    simp only [simulatorBy]
    split
    · split
      · split_ifs
        · exact leaves_any fun o => by cases o; exacts [fail _ _ _, leaves_any fun _ => send _ _ _ _ _]
        · exact leaves_any fun o => by cases o; exacts [fail _ _ _, send _ _ _ _ _]
        · exact fail _ _ _
      · exact h
    · exact h
  all_goals simp only [frontBy]; exact front_known _ s h
theorem user_known (c : E.User) (s : E.Func) : Leaves (fun r => r.2.known = s.known) (user X c s) := by
  cases c <;> simp only [user]
  case draw => split_ifs; exacts [leaves_map (leaves_all (fun _ => rfl) _), rfl]
  case start =>
    split
    · exact rfl
    · split_ifs
      · exact leaves_any fun _ => Guess.leaves_pure (by split_ifs <;> rfl)
      · exact rfl
  all_goals exact rfl
theorem generating_known (L : Prep.Key.Reading E) (A) (c : Prep.Key.Ask E) (s : Prep.Key.State E) (h : s.1.known ≠ none) :
    Leaves (fun r => r.2.1.known ≠ none) (Prep.Key.generating M L A c s) := by
  obtain ⟨s, v⟩ := s
  cases c <;> simp only [Prep.Key.generating, adversary]
  case hash => exact leaves_map (leaves_all (fun _ => h) _)
  case fix => exact Option.some_ne_none _
  case draw => split_ifs; exacts [leaves_any fun _ => h, h]
  case spoil =>
    split
    · split_ifs; exacts [leaves_any fun _ => h, h]
    · exact h
  case points => exact h
  case look => exact h
  all_goals
    refine Guess.leaves_pure ?_
    dsimp only
    repeat' split
    all_goals exact h
end Named
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Cells
