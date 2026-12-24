import Ogive.Proof.Core.Base
import AllLive.Proof.Box.Whole
import AllLive.Proof.Tools.Leaves
import Common.Tools.Given
import Common.Tools.Prog
/-! # The table is drawn whole, the piece is a draw that does not fail, and a bad matrix or table loses -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
open AllLive.Proof (leaves_bind' leaves_map' leaves_ret' leaves_then leaves_lazyT)
open Rime.Constants (Good)
open RimeCapped (sure)
variable {ρ : Row} {M : Model ρ} (Λ : Laws M)

/-- The last step of the core. -/
def ending (hash : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) (o : Bytes × Sig) (σ : State M) : P Bool := match s, σ.key with
  | some s, some r => (· && decide (M.check r s)) <$> forged hash (.of a (vector a.2 s r)) σ.placed o
  | _, _ => pure false
/-- The run of the core, with the hash read by h. -/
def plain (h : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) : Prog (Call M) Call.Reply (Bytes × Sig) → State M → P Bool
  | .ret o, σ => ending h a s o σ
  | .draw q k, σ => .draw q fun b => plain h a s (k b) σ
  | .ask c k, σ => (answer Λ a.2 (s.getD 0) c σ).via h >>= fun y => plain h a s (k y.1) y.2
theorem via_forged (h : Bytes → P Out) (pk : PK) (l : List Bytes) (o : Bytes × Sig) : (forged call pk l o).via h = forged h pk l o := by
  simp only [forged, accepts, verify, recompute, digest, Common.via_bind, Common.via_pure, Common.via_map, Common.via_call]
theorem via_ending (h : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) (o : Bytes × Sig) (σ : State M) :
    (ending call a s o σ).via h = ending h a s o σ := by
  unfold ending
  rcases s with _ | s <;> rcases σ.key with _ | r <;> simp only [Common.via_pure, Common.via_map, via_forged]
theorem serve_plain (h : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) (p : Prog (Call M) Call.Reply (Bytes × Sig)) (σ : State M) :
    (p.serve (fun c (x : (Rho × Mat) × Option Pair × State M) => (fun r => (r.1, x.1, x.2.1, r.2)) <$> answer Λ x.1.2 (x.2.1.getD 0) c x.2.2)
      (a, s, σ) >>= fun r => ending call r.2.1 r.2.2.1 r.1 r.2.2.2).via h = plain Λ h a s p σ := by
  induction p generalizing σ with
  | ret o => exact via_ending h a s o σ
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b σ)
  | ask c k ih =>
    refine (congrArg (Prog.via h) ((Law.bind_assoc ..).trans
      (bind_map_left (fun r : c.Reply × State M => (r.1, a, s, r.2)) (answer Λ a.2 (s.getD 0) c σ) _))).trans ((Common.via_bind ..).trans ?_)
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem game_mean (B : Caller M) : ENNReal.ofReal ((game Λ).chance B) = mean (unif (Rho × Mat)) fun a => mean Λ.piece fun s =>
    mean (unif Table) fun g => lazy ro (plain Λ (base g) a s (B a) ⟨none, [], []⟩) (fun _ => none) true := by
  rw [game, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (bind_true _ _).trans (congrArg _ (funext fun a => (bind_true _ _).trans (congrArg _ (funext fun s => ?_))))
  refine (congrArg (· true) (AllLive.Proof.Steps.whole _)).trans ((bind_true _ _).trans (congrArg _ (funext fun g => ?_)))
  exact congrArg (fun p => lazy ro p (fun _ => none) true) (serve_plain Λ (base g) a s (B a) _)

theorem key_stays (A : Mat) (s : Pair) (c : Call M) (σ : State M) (h : σ.key.isSome) : Leaves (·.2.key = σ.key) (answer Λ A s c σ) := by
  cases c with
  | hash y => exact leaves_map' _ fun _ => rfl
  | deal r => simp only [answer, h, if_true]; exact leaves_ret' rfl
  | toss k => simp only [answer]; split_ifs; exacts [leaves_map' _ fun _ => rfl, leaves_ret' rfl]
  | complete j off => simp only [answer]; split; exacts [leaves_bind' fun _ => leaves_ret' rfl, leaves_ret' rfl]
  | place j mu =>
    simp only [answer]; split
    · split_ifs; exacts [leaves_bind' fun _ => leaves_bind' fun _ => leaves_bind' fun _ => leaves_ret' rfl, leaves_ret' rfl]
    · exact leaves_ret' rfl
  | release j => exact leaves_ret' rfl
theorem leaves_via {α : Type} {E : α → Prop} {p : P α} (h : Leaves E p) (f : Bytes → P Out) : Leaves E (p.via f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind' fun r => ih r (h r)
theorem lazy_and (c : Bool) (p : P Bool) (T : Tab fun _ : Bytes => Out) : lazy ro ((· && c) <$> p) T true = if c then lazy ro p T true else 0 := by
  rw [lazy_map]
  cases c
  · rw [map_true]; simp [indB, avg]
  · simp only [Bool.and_true, if_true]; exact congrArg (· true) (PMF.map_id _)
/-- The draw of the piece failed, or the pieces fail a check. -/
def Dead (s : Option Pair) (σ : State M) : Prop := s = none ∨ ∃ r x, s = some x ∧ σ.key = some r ∧ ¬ M.check r x
theorem dead_zero (h : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) (p : Prog (Call M) Call.Reply (Bytes × Sig)) (σ : State M)
    (T : Tab fun _ : Bytes => Out) (d : Dead s σ) : lazy ro (plain Λ h a s p σ) T true = 0 := by
  induction p generalizing σ T with
  | ret o =>
    rcases d with rfl | ⟨r, x, rfl, e, n⟩
    · show (PMF.pure false) true = 0; simp
    · simp only [plain, ending, e, lazy_and, decide_eq_false n]; rfl
  | draw q k ih => exact (bind_true _ _).trans (nonpos_iff_eq_zero.1 (mean_le _ fun b _ => (ih b σ T d).le))
  | ask c k ih =>
    rw [plain, lazy_bind, bind_true]
    refine nonpos_iff_eq_zero.1 (mean_le _ fun y hy => (ih _ _ _ ?_).le)
    rcases d with e | ⟨r, x, e, e', n⟩
    · exact .inl e
    · exact .inr ⟨r, x, e, (leaves_lazyT ro (leaves_via (key_stays Λ _ _ c σ (by simp [e'])) h) T y hy).trans e', n⟩
theorem plain_le (Even : Table → Prop) (w : Start) (good : Good w.a.2) (even : Even w.g) (p : Prog (Call M) Call.Reply (Bytes × Sig))
    (σ : State M) (T : Tab fun _ : Bytes => Out) : lazy ro (plain Λ (base w.g) w.a (some w.s) p σ) T true ≤
      lazy ro (run Even true (·.key.isSome) (fun w c σ => (answer Λ w.a.2 w.s c σ).via (base w.g))
        (fun w o σ => σ.key.elim (pure false) fun r => forged (base w.g) (.of w.a (vector w.a.2 w.s r)) σ.placed o) w p σ) T true := by
  induction p generalizing σ T with
  | ret o =>
    simp only [plain, ending, run]
    rcases σ.key with _ | r
    · exact le_rfl
    · simp only [lazy_and, Option.elim]; split_ifs; exacts [le_rfl, zero_le]
  | draw q k ih => exact (bind_true _ _).trans_le ((mean_mono _ fun b _ => ih b σ T).trans_eq (bind_true _ _).symm)
  | ask c k ih =>
    by_cases f : true → Fair Even w σ.key.isSome c
    · rw [plain, run, if_pos f, lazy_bind, lazy_bind, bind_true, bind_true]
      exact mean_mono _ fun y _ => ih _ _ _
    · cases c with
      | deal r =>
        have n : ¬ (σ.key.isSome ∨ Good w.a.2 ∧ Even w.g ∧ M.check r w.s) := fun u => f fun _ => u
        have e : answer Λ w.a.2 w.s (.deal r) σ = pure (some (image w.a.2 w.s), { σ with key := some r }) := by
          simp only [answer, if_neg fun u => n (.inl u)]
        refine (le_of_eq ?_).trans zero_le
        rw [plain, Option.getD_some, e]
        exact dead_zero Λ _ _ _ _ _ T (.inr ⟨r, w.s, rfl, rfl, fun u => n (.inr ⟨good, even, u⟩)⟩)
      | _ => exact absurd (fun _ => trivial) f
theorem mean_sure {β : Type} [Inhabited β] (p : PMF (Option β)) (F : Option β → ℝ≥0∞) (z : F none = 0) :
    mean p F ≤ mean (sure p) fun x => F (some x) := by
  rw [sure, mean_map']
  refine le_trans (le_trans (mean_mono _ fun o _ => ?_) (mul_mean_given p (·.isSome) _).ge) (mul_le_of_le_one_left' (event_le_one _ _))
  cases o <;> simp [z]

theorem start_mean (χ : PMF Pair) (F : Start → ℝ≥0∞) :
    avg (start χ) F = mean (unif (Rho × Mat)) fun a => mean (unif Table) fun g => mean χ fun s => F ⟨a, g, s⟩ := by
  rw [Common.Hop.avg_eq_mean, start]; simp only [mean_bind', mean_pure']
theorem split_bad {α β γ : Type} (p : PMF α) (q : PMF β) (r : PMF γ) (E : α → Prop) (E' : β → Prop) {F F' : α → β → γ → ℝ≥0∞}
    (one : ∀ a b c, F a b c ≤ 1) (h : ∀ a b c, E a → E' b → F a b c ≤ F' a b c) :
    (mean p fun a => mean q fun b => mean r (F a b)) ≤
      mean p (fun a => ind (¬ E a)) + mean q (fun b => ind (¬ E' b)) + mean p fun a => mean q fun b => mean r (F' a b) := by
  refine (mean_le_add_bad _ (B := fun a => ¬ E a) (fun a => mean_le_one _ fun b => mean_le_one _ (one a b))
    fun a _ e => mean_le_add_bad _ (B := fun b => ¬ E' b) (fun b => mean_le_one _ (one a b))
      fun b _ e' => mean_mono _ fun c _ => h a b c (not_not.1 e) (not_not.1 e')).trans_eq ?_
  rw [mean_add_const]; ring
theorem mean_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (F : β → ℝ≥0∞) :
    mean (unif (α × β)) (fun a => F a.2) = mean (unif β) F := (mean_unif_prod _).trans (mean_const _ (mean (unif β) F))
theorem event_le {β : Type} {p : PMF β} {E : β → Prop} {d : ℝ} (h : chance p E ≤ d) : mean p (fun x => ind (E x)) ≤ .ofReal d := by
  rw [mean_ind]; exact (ENNReal.ofReal_toReal (event_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal h)

theorem starts : Starts := by
  intro ρ M Λ Even dA dE B _ hA hE
  have a0 : 0 ≤ dA := le_trans ENNReal.toReal_nonneg hA
  have e0 : 0 ≤ dE := le_trans ENNReal.toReal_nonneg hE
  have n := chance_nonneg (strict Even (sure Λ.piece) Λ) B
  have lA : mean (unif (Rho × Mat)) (fun a => ind (¬ Good a.2)) ≤ .ofReal dA :=
    (mean_snd fun A => ind (¬ Good A)).trans_le (event_le hA)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) n, ENNReal.ofReal_add a0 e0, game_mean, strict,
    onTable_mean, start_mean]
  refine le_trans (mean_mono _ fun a _ => (mean_sure _ _ ?_).trans_eq (mean_comm ..)) ?_
  · exact nonpos_iff_eq_zero.1 (mean_le _ fun g _ => (dead_zero Λ _ _ _ _ _ _ (.inl rfl)).le)
  exact (split_bad _ _ _ (fun a : Rho × Mat => Good a.2) Even (fun _ _ _ => PMF.coe_le_one _ _)
    fun a g s good even => plain_le Λ Even ⟨a, g, s⟩ good even (B a) _ _).trans (add_le_add_left (add_le_add lA (event_le hE)) _)
end Ogive.Core
