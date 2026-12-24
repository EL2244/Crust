import Glaze.Committees.Proof.Core.Plan
/-! # Game 5: the table is drawn whole, the piece is a draw that does not fail, and a bad matrix or table loses -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Common.Hop Ogive
open scoped ENNReal
open Ogive.Core hiding Call Caller Laws answer game run Fair strict planned Plan plain serve_plain game_mean key_stays dead_zero plain_le starts ending via_ending realPlan idealPlan nonces
open AllLive.Proof (leaves_bind' leaves_map' leaves_ret' leaves_then leaves_lazyT Balanced)
open Rime.Constants (Good)
open RimeCapped (sure)
variable {Γ : Setting} (τ : Test) (Λ : Laws)

/-- The last step of the core. -/
def ending (hash : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) (o : Bytes × Sig) (σ : State (model Γ τ)) : P Bool := match s, σ.key with
  | some s, some r => (· && decide ((model Γ τ).check r s)) <$> forged hash (.of a (vector (M := model Γ τ) a.2 s r)) σ.placed o
  | _, _ => pure false
theorem via_ending (h : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) (o : Bytes × Sig) (σ : State (model Γ τ)) :
    (ending τ call a s o σ).via h = ending τ h a s o σ := by
  unfold ending
  rcases s with _ | s <;> rcases σ.key with _ | r <;> simp only [Common.via_pure, Common.via_map, via_forged]
/-- The run of the core, with the hash read by h. -/
def plain (h : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) : Prog (Call Γ) Call.Reply (Bytes × Sig) → State (model Γ τ) → P Bool
  | .ret o, σ => ending τ h a s o σ
  | .draw q k, σ => .draw q fun b => plain h a s (k b) σ
  | .ask c k, σ => (answer τ Λ a.2 (s.getD 0) c σ).via h >>= fun y => plain h a s (k y.1) y.2
theorem serve_plain (h : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) (p : Prog (Call Γ) Call.Reply (Bytes × Sig)) (σ : State (model Γ τ)) :
    (p.serve (fun c (x : (Rho × Mat) × Option Pair × State (model Γ τ)) => (fun r => (r.1, x.1, x.2.1, r.2)) <$> answer τ Λ x.1.2 (x.2.1.getD 0) c x.2.2)
      (a, s, σ) >>= fun r => ending τ call r.2.1 r.2.2.1 r.1 r.2.2.2).via h = plain τ Λ h a s p σ := by
  induction p generalizing σ with
  | ret o => exact via_ending τ h a s o σ
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b σ)
  | ask c k ih =>
    refine (congrArg (Prog.via h) ((Law.bind_assoc ..).trans
      (bind_map_left (fun r : c.Reply × State (model Γ τ) => (r.1, a, s, r.2)) (answer τ Λ a.2 (s.getD 0) c σ) _))).trans ((Common.via_bind ..).trans ?_)
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem game_mean (B : Caller Γ) : ENNReal.ofReal ((game τ Λ).chance B) = mean (unif (Rho × Mat)) fun a => mean Λ.piece fun s =>
    mean (unif Table) fun g => lazy ro (plain τ Λ (base g) a s (B a) ⟨none, [], []⟩) (fun _ => none) true := by
  rw [game, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (bind_true _ _).trans (congrArg _ (funext fun a => (bind_true _ _).trans (congrArg _ (funext fun s => ?_))))
  refine (congrArg (· true) (AllLive.Proof.Steps.whole _)).trans ((bind_true _ _).trans (congrArg _ (funext fun g => ?_)))
  exact congrArg (fun p => lazy ro p (fun _ => none) true) (serve_plain τ Λ (base g) a s (B a) _)

theorem key_stays (A : Mat) (s : Pair) (c : Call Γ) (σ : State (model Γ τ)) (h : σ.key.isSome) : Leaves (·.2.key = σ.key) (answer τ Λ A s c σ) := by
  cases c with
  | hash y => exact leaves_map' _ fun _ => rfl
  | deal r => simp only [answer, h, if_true]; exact leaves_ret' rfl
  | toss k => simp only [answer]; split_ifs; exacts [leaves_map' _ fun _ => rfl, leaves_ret' rfl]
  | complete j off mu =>
    simp only [answer]; split
    · split_ifs; exacts [leaves_bind' fun _ => leaves_bind' fun _ => leaves_bind' fun _ => leaves_ret' rfl, leaves_ret' rfl]
    · exact leaves_ret' rfl
  | release j => exact leaves_ret' rfl
theorem dead_zero (h : Bytes → P Out) (a : Rho × Mat) (s : Option Pair) (p : Prog (Call Γ) Call.Reply (Bytes × Sig)) (σ : State (model Γ τ))
    (T : Tab fun _ : Bytes => Out) (d : Dead s σ) : lazy ro (plain τ Λ h a s p σ) T true = 0 := by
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
    · exact .inr ⟨r, x, e, (leaves_lazyT ro (leaves_via (key_stays τ Λ _ _ c σ (by simp [e'])) h) T y hy).trans e', n⟩
theorem plain_le (w : Start) (good : Good w.a.2) (even : Balanced w.g) (p : Prog (Call Γ) Call.Reply (Bytes × Sig))
    (σ : State (model Γ τ)) (T : Tab fun _ : Bytes => Out) :
    lazy ro (plain τ Λ (base w.g) w.a (some w.s) p σ) T true ≤ lazy ro (strictRun τ Λ w p σ) T true := by
  induction p generalizing σ T with
  | ret o =>
    simp only [plain, ending, run, Core.Exact.last]
    rcases σ.key with _ | r
    · exact le_rfl
    · simp only [lazy_and, Option.elim]; split_ifs; exacts [le_rfl, zero_le]
  | draw q k ih => exact (bind_true _ _).trans_le ((mean_mono _ fun b _ => ih b σ T).trans_eq (bind_true _ _).symm)
  | ask c k ih =>
    by_cases f : Fair w σ.key.isSome c
    · rw [plain, strictRun, run, if_pos f, lazy_bind, lazy_bind, bind_true, bind_true]
      exact mean_mono _ fun y _ => ih _ _ _
    · cases c with
      | deal r =>
        have e : answer τ Λ w.a.2 w.s (.deal r) σ = pure (some (image w.a.2 w.s), { σ with key := some r }) := by
          simp only [answer, if_neg fun u => f (.inl u)]
        refine (le_of_eq ?_).trans zero_le
        rw [plain, Option.getD_some, e]
        exact dead_zero τ Λ _ _ _ _ _ T (.inr ⟨r, w.s, rfl, rfl, fun u => f (.inr ⟨good, even, u⟩)⟩)
      | _ => exact absurd trivial f
theorem starts (B : Caller Γ) : ENNReal.ofReal ((game τ Λ).chance B) ≤ .ofReal Three.εA + strict τ Λ (sure Λ.piece) B := by
  have lA : mean (unif (Rho × Mat)) (fun a => ind (¬ Good a.2)) ≤ .ofReal (1 / 2 ^ 219) :=
    (mean_snd fun A => ind (¬ Good A)).trans_le (event_le fewBad.1)
  rw [Three.εA, ENNReal.ofReal_add (by positivity) (by positivity), game_mean, strict, ← Hop.avg_eq_mean (start _), start_mean]
  refine le_trans (mean_mono _ fun a _ => (mean_sure _ _ ?_).trans_eq (mean_comm ..)) ?_
  · exact nonpos_iff_eq_zero.1 (mean_le _ fun g _ => (dead_zero τ Λ _ _ _ _ _ _ (.inl rfl)).le)
  exact (split_bad _ _ _ (fun a : Rho × Mat => Good a.2) Balanced (fun _ _ _ => PMF.coe_le_one _ _)
    fun a g s good even => plain_le τ Λ ⟨a, g, s⟩ good even (B a) _ _).trans (add_le_add_left (add_le_add lA (event_le fewBad.2.1)) _)
end Glaze.Committees
