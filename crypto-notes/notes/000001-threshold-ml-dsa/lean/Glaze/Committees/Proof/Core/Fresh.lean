import Glaze.Committees.Proof.Core.Plan
/-! # Game 8: the values at the inputs of a completion are new, unless an input is old -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Common.Hop Ogive
open scoped ENNReal
open Ogive.Three (Kind Known hiddenSet)
open Ogive.Core (State Stage Start start base ro Cover look vector forged valuesOf)
open Ogive.Core.Fresh
open Rime.Constants (Good)
variable {Γ : Setting} {τ : Test} (Λ : Laws) (w : Start) {C T T' : Cover} {D : Finset Bytes} {e e' μ : ℝ≥0∞}

def stage : Stage → Core.Sim.Stage (model Γ τ) | .tossed => .tossed | .passed z => .placed (some z) | _ => .placed none
/-- The state of the core with the written values C, as a state of the game on plans. -/
def lift (σ : State (model Γ τ)) (C : Cover) : Core.Sim.State (model Γ τ) :=
  ⟨σ.key.map (·, image w.a.2 w.s), σ.attempts.map fun a => (a.1, a.2.1, stage a.2.2), σ.placed, C, false⟩
/-- Given high bits are rarely among the candidates. -/
def Rare (Λ : Laws) (A : Mat) (μ : ℝ≥0∞) : Prop := ∀ (k : Kind Γ) x off w1, mean (nonces Λ A k) (fun y => ind (∃ j,
  (Core.Sim.cellsAt (ρ := Γ.ρ) A ((model Γ τ).sum A k x off (valuesOf (M := model Γ τ) A k y)) 0).w1 j = w1)) ≤ μ
theorem old_le' {A : Mat} (h : Rare (Γ := Γ) (τ := τ) Λ A μ) (k : Kind Γ) (x off) (mu : Bytes) : mean (nonces Λ A k) (fun y => ind (∃ j,
    inputs mu (Core.Sim.cellsAt (ρ := Γ.ρ) A ((model Γ τ).sum A k x off (valuesOf (M := model Γ τ) A k y)) 0) j ∈ D)) ≤ D.card * μ := by
  refine (mean_ind_mono _ (E' := fun y => ∃ z ∈ D, ∃ j, inputs mu (Core.Sim.cellsAt (ρ := Γ.ρ) A
    ((model Γ τ).sum A k x off (valuesOf (M := model Γ τ) A k y)) 0) j = z) fun v _ ⟨j, hj⟩ => ⟨_, hj, j, rfl⟩).trans ((mean_ind_exists_le ..).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : ∃ w1, mu ++ w1Encode w1 = z
  · obtain ⟨w1, rfl⟩ := hz
    exact le_trans (mean_ind_mono _ fun v _ ⟨j, hj⟩ => ⟨j, (commitment_inj hj).2⟩) (h k x off w1)
  · exact ((mean_ind_eq_zero ..).2 fun v _ ⟨j, hj⟩ => hz ⟨_, hj⟩).trans_le zero_le
variable (σ : State (model Γ τ))
/-- A completion reads new points, but for the chance that an input is old. -/
theorem complete_le (hμ : σ.key.isSome → Rare (Γ := Γ) (τ := τ) Λ w.a.2 μ) (hC : Long C) (hD : Held D (atop C T)) (inv : σ.attempts.length ≤ Γ.Qa) (j off) (mu : Bytes)
    {K : (Call.complete j off mu : Call Γ).Reply × State (model Γ τ) → P Bool} {K' : (Call.complete j off mu : Call Γ).Reply × Core.Sim.State (model Γ τ) → P Bool}
    (same : worth (K (none, σ)) (atop C T) ≤ worth (K' (none, lift w σ C)) T + e)
    (H : ∀ r σ' C' D', σ'.key = σ.key → σ'.attempts.length ≤ Γ.Qa → spent σ' = spent σ + 1 → spent σ' ≤ Γ.Qa → Long C' → Held D' (atop C' T) →
      D'.card ≤ D.card + 8 → worth (K (r, σ')) (atop C' T) ≤ worth (K' (r, lift w σ' C')) T + e')
    (he : spent σ < Γ.Qa → e' + D.card * μ ≤ e) :
    worth (host τ Λ w (.complete j off mu) σ >>= K) (atop C T) ≤
      worth (planAnswer w (realPlan τ Λ w.a.2 w.g w.s) (.complete j off mu) (lift w σ C) >>= K') T + e := by
  have at' : (lift w σ C).attempts[j]? = σ.attempts[j]?.map fun a => (a.1, a.2.1, stage a.2.2) := List.getElem?_map
  have key : (lift w σ C).key = σ.key.map (·, image w.a.2 w.s) := rfl
  simp only [host, answer, planAnswer, at', key]
  rcases hr : σ.key with _ | r
  · exact same
  rcases ha : σ.attempts[j]? with _ | ⟨k, x, _ | ⟨y, v⟩ | z | _⟩
  · exact same
  rotate_left
  · exact same
  · exact same
  · exact same
  simp only [Option.map_some, stage]
  split_ifs with hmu
  swap
  · exact same
  have grow (s : Stage) (hs : closed (M := model Γ τ) (k, x, s) = true) :
      (σ.attempts.set j (k, x, s)).countP (closed (M := model Γ τ)) = spent σ + 1 := by rw [countP_set' ha rfl, hs]; rfl
  have len (s : Stage) : (σ.attempts.set j (k, x, s)).length ≤ Γ.Qa := by simpa only [List.length_set] using inv
  have room : spent σ < Γ.Qa := (grow .done rfl).ge.trans (List.countP_le_length.trans (len _))
  simp only [Common.via_bind, Common.via_sample, Common.via_pure, LawfulMonad.bind_assoc, pure_bind, bind_map_left, steer_via]
  rw [worth_sample, worth_sample, realPlan, mean_bind']
  refine (mean_le_add_bad _ (B := fun y => ∃ i, inputs mu (Core.Sim.cellsAt (ρ := Γ.ρ) w.a.2
      ((model Γ τ).sum w.a.2 k x off (valuesOf (M := model Γ τ) w.a.2 k y)) 0) i ∈ D) (fun _ => worth_le_one _ _)
    fun y _ good => ?_).trans ((add_le_add (mean_add_const _ _ e').le (old_le' Λ (hμ (by simp [hr])) k x off mu)).trans
      ((add_assoc ..).trans_le (add_le_add_right (he room) _)))
  dsimp only
  rw [show (fun g => if g ∈ hiddenSet k.1 then Γ.ρ.value (image w.a.2 (y g)) else 0) = valuesOf (M := model Γ τ) w.a.2 k y from rfl]
  generalize hX : Core.Sim.cellsAt (ρ := Γ.ρ) w.a.2 ((model Γ τ).sum w.a.2 k x off (valuesOf (M := model Γ τ) w.a.2 k y)) 0 = X at good ⊢
  have new (i) : atop C T (inputs mu X i) = none := by
    by_contra h; exact good ⟨i, hD _ h⟩
  refine (worth_each 8 (inputs mu X) _ _ (hX ▸ inputs_injective mu _ _ 0) (length_inputs hmu _) new).trans_le ?_
  rw [← unif_pi, mean_bind', ← mean_add_const]
  refine mean_mono _ fun o _ => ?_
  rw [atop_writes, worth_sample, mean_bind', ← mean_add_const]
  refine mean_mono _ fun n _ => ?_
  rw [mean_pure']
  generalize Core.pickAt (ρ := Γ.ρ) .three w.g (vector (M := model Γ τ) w.a.2 w.s r) X o = p
  have next : closed (M := model Γ τ) (k, x, if ∃ u ∈ n, τ.Passes u then p.elim .done fun p => .passed ((∑ g, y g).1 + scale p.c w.s.1) else .done) = true := by
    split_ifs <;> cases p <;> rfl
  refine le_of_le_of_eq (H _ _ _ (D ∪ Finset.univ.image (inputs mu X)) hr.symm (len _) (grow _ next) ((grow _ next).trans_le room)
    (fun z hz => ?_) (fun z hz => ?_) ?_) ?_
  · exact (writes_off C o fun ⟨i, e⟩ => length_inputs hmu _ i (e ▸ hz)).trans (hC z hz)
  · by_cases h : ∃ i, inputs mu X i = z
    · exact Finset.mem_union_right _ (by simpa using h)
    · rw [← atop_writes, writes_off _ _ h] at hz; exact Finset.mem_union_left _ (hD z hz)
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _)
  · subst hX
    simp only [lift, settled, List.map_set, hr, reply]
    congr 7
    split_ifs <;> cases p <;> rfl
theorem fresh_run (N : ℕ) (hμ : Good w.a.2 → Rare (Γ := Γ) (τ := τ) Λ w.a.2 μ) (p : Prog (Call Γ) Call.Reply (Bytes × Sig)) :
    ∀ (n : ℕ) (σ : State (model Γ τ)) (C T : Cover) (D : Finset Bytes), Law.Calls Call.isHash p n → (σ.key.isSome → Good w.a.2) →
      σ.attempts.length ≤ Γ.Qa → Long C → Held D (atop C T) → D.card + n + 8 * (Γ.Qa - spent σ) ≤ N →
      worth (strictRun τ Λ w p σ) (atop C T) ≤ worth (planRun w (realPlan τ Λ w.a.2 w.g w.s) p (lift w σ C)) T + (Γ.Qa - spent σ : ℕ) * (N * μ) := by
  induction p with
  | ret o =>
    intro n σ C T D _ _ _ hC hD _
    simp only [run, Core.Exact.last, Core.Sim.last, lift]
    cases σ.key with
    | none => exact le_self_add
    | some r =>
      simp only [Option.elim, Option.map_some, Bool.not_false, Bool.and_true, id_map']
      rw [← forged_via (base w.g), ← forged_via (Core.Sim.read _ _)]; exact via_le hC _ hD
  | draw q k ih =>
    intro n σ C T D calls good inv hC hD room
    refine (worth_sample q _ _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (worth_sample q _ _).symm))
    rw [← mean_add_const]; exact mean_mono _ fun b hb => ih b n σ C T D (calls b hb) good inv hC hD room
  | ask c k ih =>
    intro n σ C T D calls good inv hC hD room
    have dealt : (lift w σ C).key.isSome = σ.key.isSome := Option.isSome_map ..
    simp only [run, dealt]
    split_ifs with fair
    swap
    · exact le_self_add
    cases c with
    | hash y =>
      simp only [host, answer, planAnswer, Common.via_map, Common.via_call, bind_map_left]
      have one : 1 ≤ n := calls.1
      exact read_le hC hD y fun v T' h => ih v (n - 1) σ C T' _ (calls.2 v) good inv hC h (by have := Finset.card_insert_le y D; omega)
    | complete j off mu =>
      refine complete_le Λ w σ (e' := (Γ.Qa - (spent σ + 1) : ℕ) * (N * μ)) (fun s => hμ (good s)) hC hD inv j off mu
        (ih none n σ C T D (calls.2 _) good inv hC hD room) (fun r σ' C' D' ke l s top hC' hD' card => ?_) fun lt => ?_
      · exact s ▸ ih r n σ' C' T D' (calls.2 _) (ke ▸ good) l hC' hD' (by omega)
      · rw [show Γ.Qa - spent σ = Γ.Qa - (spent σ + 1) + 1 by omega, Nat.cast_add_one, add_mul, one_mul]
        gcongr; omega
    | deal r =>
      simp only [host, answer, planAnswer, dealt, Common.via_pure, pure_bind]
      split_ifs with h
      · exact ih _ n σ C T D (calls.2 _) good inv hC hD room
      · exact ih _ n { σ with key := some r } C T D (calls.2 _) (fun _ => (fair.resolve_left h).1) inv hC hD room
    | toss x =>
      have len : (lift w σ C).attempts.length = σ.attempts.length := List.length_map _
      simp only [host, answer, planAnswer, dealt, len]
      split_ifs with h
      · simp only [Common.via_map, bind_map_left]
        refine sample_le _ fun y => ?_
        have s : spent { σ with attempts := σ.attempts ++ [(x, y, .tossed)] } = spent σ := by simp [spent, closed]
        have := ih (some y) n { σ with attempts := σ.attempts ++ [(x, y, .tossed)] } C T D (calls.2 _) good
          (by simp only [List.length_append, List.length_singleton]; omega) hC hD (s ▸ room)
        simpa only [s, lift, List.map_append, List.map_singleton, stage] using this
      · exact ih _ n σ C T D (calls.2 _) good inv hC hD room
    | release j =>
      have at' : (lift w σ C).attempts[j]? = σ.attempts[j]?.map fun a => (a.1, a.2.1, stage a.2.2) := List.getElem?_map
      simp only [host, answer, planAnswer, at', Common.via_pure, pure_bind]
      rcases σ.attempts[j]? with _ | ⟨_, _, _ | _ | _ | _⟩ <;> exact ih _ n σ C T D (calls.2 _) good inv hC hD room
theorem freshens (χ : PMF Pair) (hμ : ∀ A, Good A → Rare (Γ := Γ) (τ := τ) Λ A μ) (B : Caller Γ) (n : ℕ) (calls : ∀ a, Law.Calls Call.isHash (B a) n) :
    strict τ Λ χ B ≤ planned χ B (fun w => realPlan τ Λ w.a.2 w.g w.s) + Γ.Qa * ((n + 8 * Γ.Qa : ℕ) * μ) := by
  rw [strict, planned, ← mean_add_const]
  exact mean_mono _ fun w _ => fresh_run Λ w (n + 8 * Γ.Qa) (hμ _) (B w.a) n ⟨none, [], []⟩ (fun _ => none) (fun _ => none) ∅ (calls _)
    (fun h => by cases h) (Nat.zero_le _) (fun _ _ => rfl) (fun _ h => absurd rfl h) (by simp [spent])
end Glaze.Committees
