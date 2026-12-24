import Graupel.Keygen.Links.Proof.Prints
/-! # The proof for commitments of honest parties

While a commitment is unopened, the real state is the ideal one with G set at a uniform point. The commitments become ideal one by
one, as they are made. -/
noncomputable section
namespace Graupel.Keygen.Links.Vows
open Classical Function Common Common.Channels
open MoulinUnaided.EngineWire (value value_some_r value_none_r)
open scoped ENNReal
variable {Cx Id Rnd Fp W : Type} [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]

theorem value_update {X Y : Type} [DecidableEq X] (μ : PMF Y) (T : X → Option Y) {x z : X} (e : z ≠ x) (v : Option Y) :
    value μ (update T x v) z = (value μ T z).map fun r => (r.1, update r.2 x v) := by
  rw [value, value, update_of_ne e, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
  simp only [Function.comp]
  convert update_comm e.symm v (some y) T
section
variable (c : Cx) (i : Id) (y : Fp × W) (x : W)
/-- The state in which r opens the commitment y of party i to the value x. -/
def opened (s : State Cx Id Rnd Fp W) (r : Rnd) : State Cx Id Rnd Fp W :=
  (update s.1 (c, i, r) (some (y.1, y.2 - x)), update s.2 i (some (c, y, some x, some r)))
variable {c i y x}
/-- A call that neither meets the point nor opens the commitment commutes with fixing the opening. -/
theorem host_opened {s : State Cx Id Rnd Fp W} (hs : s.2 i = some (c, y, some x, none)) (r : Rnd) (q : Call Cx Id Rnd W)
    (h1 : q ≠ .G (c, i, r)) (h2 : ∀ x', q ≠ .reveal i x') :
    host true q (opened c i y x s r) = (host true q s).map fun u => (u.1, opened c i y x u.2 r) := by
  cases q with
  | G z => simp only [host, opened]; rw [value_update _ _ fun e => h1 (by rw [e]), PMF.map_comp, PMF.map_comp]; rfl
  | vow c' j x' =>
    by_cases e : j = i
    · subst e; simp only [host, opened, update_self, hs, PMF.pure_map]
    have ne (r' : Rnd) : (c', j, r') ≠ (c, i, r) := fun b => e (congrArg (·.2.1) b)
    simp only [host, opened, update_of_ne e]
    rcases s.2 j with _ | o
    · cases x' with
      | none => simp only [PMF.map_comp, Function.comp_def, update_comm e]
      | some x' => simp only [PMF.map_bind, value_update _ _ (ne _), PMF.map_comp, Function.comp_def, update_comm e]
    · simp only [PMF.pure_map]
  | reveal j x' =>
    have e : j ≠ i := fun b => h2 x' (by rw [b])
    have ne (c') (r' : Rnd) : (c', j, r') ≠ (c, i, r) := fun b => e (congrArg (·.2.1) b)
    simp only [host, opened, update_of_ne e]
    rcases s.2 j with _ | ⟨c', y', x'', _ | r'⟩
    · simp only [PMF.pure_map]
    · simp only [PMF.map_comp, Function.comp_def, update_comm e, update_comm (ne _ _)]
    · simp only [PMF.pure_map]
theorem host_keeps {s : State Cx Id Rnd Fp W} {o} (hs : s.2 i = some o) (q : Call Cx Id Rnd W) (h2 : ∀ x', q ≠ .reveal i x') :
    ∀ u ∈ (host true q s).support, u.2.2 i = some o := by
  intro u hu
  cases q with
  | G z => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact hs
  | vow c' j x' =>
    simp only [host] at hu
    rcases hj : s.2 j with _ | o' <;> rw [hj] at hu
    · have e : i ≠ j := fun b => by rw [← b, hs] at hj; cases hj
      cases x' with
      | none => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact (update_of_ne e ..).trans hs
      | some x' =>
        obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hu
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact (update_of_ne e ..).trans hs
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu; exact hs
  | reveal j x' =>
    have e : i ≠ j := fun b => h2 x' (by rw [b])
    simp only [host] at hu
    rcases hj : s.2 j with _ | ⟨c', y', x'', _ | r'⟩ <;> rw [hj] at hu
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu; exact hs
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact (update_of_ne e ..).trans hs
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu; exact hs
/-- The opening of one commitment may be drawn when it is shown. -/
theorem late (A : Prog (Call Cx Id Rnd W) (Call.Ans Fp) Prop) {n : ℕ} (hA : A.Calls (fun _ => true) n)
    {s : State Cx Id Rnd Fp W} (hs : s.2 i = some (c, y, some x, none)) :
    mean (unif Rnd) (fun r => win (host true) A (opened c i y x s r)) ≤ win (host true) A s + n * (Fintype.card Rnd : ℝ≥0∞)⁻¹ := by
  induction A generalizing s n with
  | ret a => simp only [win_ret, mean_const]; exact le_self_add
  | draw p k ih => simp only [win_draw]; rw [mean_comm, ← mean_add_const]; exact mean_mono _ fun b _ => ih b (hA b) hs
  | ask q k ih =>
    simp only [win_ask]
    by_cases h2 : ∃ x', q = .reveal i x'
    · obtain ⟨x', rfl⟩ := h2
      simp only [host, opened, update_self, hs, mean_pure, mean_map, Option.getD_some]
      exact le_self_add
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hA.1)
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine (mean_le_add_bad _ (B := fun r => q = .G (c, i, r))
      (g' := fun r => mean (host true q s) fun u => win (host true) (k u.1) (opened c i y x u.2 r))
      (fun _ => mean_le_one _ fun _ => win_le_one ..) fun r _ h1 => ?_).trans (add_le_add ?_ ?_)
    · rw [host_opened hs r q h1 (not_exists.1 h2), mean_map]
    · rw [mean_comm, ← mean_add_const]
      exact mean_mono _ fun u hu => ih u.1 (hA.2 _) (host_keeps hs q (not_exists.1 h2) u hu)
    · refine (mean_unif_set {r | q = .G (c, i, r)} 1 (Set.encard_le_one_iff.2 fun a b ha hb => ?_)).trans (by simp)
      simpa using (show q = _ from ha).symm.trans hb
end
theorem encard_update {Z Y : Type} [DecidableEq Z] (T : Z → Option Y) (x y) :
    {z | update T x (some y) z ≠ none}.encard ≤ {z | T z ≠ none}.encard + 1 := by convert Prints.encard_update T x y
theorem ideal_size (q : Call Cx Id Rnd W) (s : State Cx Id Rnd Fp W) :
    ∀ u ∈ (host false q s).support, {z | u.2.1 z ≠ none}.encard ≤ {z | s.1 z ≠ none}.encard + 1 := by
  intro u hu
  cases q with
  | G z =>
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    exact Prints.encard_update ..
  | vow c j x =>
    simp only [host] at hu
    rcases hj : s.2 j with _ | o' <;> rw [hj] at hu
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact le_self_add
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu; exact le_self_add
  | reveal j x =>
    simp only [host] at hu
    rcases hj : s.2 j with _ | ⟨c', y', x'', _ | r'⟩ <;> rw [hj] at hu
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu; exact le_self_add
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact encard_update ..
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu; exact le_self_add
/-- One commitment becomes ideal. -/
theorem vow_le {c : Cx} {i : Id} {x : W} {s : State Cx Id Rnd Fp W} (hs : s.2 i = none) {T : ℕ} (hT : {z | s.1 z ≠ none}.encard ≤ T)
    (k : Fp × W → Prog (Call Cx Id Rnd W) (Call.Ans Fp) Prop) (hk : ∀ y, (k y).Calls (fun _ => true) T) :
    mean (host true (.vow c i (some x)) s) (fun u => win (host true) (k u.1) u.2) ≤
      mean (host false (.vow c i (some x)) s) (fun u => win (host true) (k u.1) u.2) + 2 * T / Fintype.card Rnd := by
  simp only [host, hs, mean_bind, mean_map]
  rw [two_mul, ENNReal.add_div, ← add_assoc]
  refine (mean_le_add_bad _ (B := fun r => s.1 (c, i, r) ≠ none) (g' := fun r => mean (unif (Fp × W)) fun y =>
      win (host true) (k y) (opened c i y x (s.1, update s.2 i (some (c, y, some x, none))) r))
    (fun _ => mean_le_one _ fun _ => win_le_one ..) fun r _ e => ?_).trans (add_le_add ?_ ?_)
  · rw [value_none_r _ (not_not.1 e), mean_map]
    refine le_of_eq (.trans ?_ (mean_unif_equiv ((Equiv.refl Fp).prodCongr (Equiv.addRight x)) _))
    refine mean_congr _ fun y _ => ?_
    simp only [opened, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id, Equiv.coe_addRight, add_sub_cancel_right, update_idem]
    congr!
  · rw [mean_comm, ← mean_add_const, div_eq_mul_inv]
    exact mean_mono _ fun y _ => late _ (hk y) (by simp only [update_self])
  · exact mean_unif_set {r | s.1 (c, i, r) ≠ none} T (le_trans (Set.encard_le_encard_of_injOn (f := fun r => (c, i, r))
      (fun _ h => h) fun _ _ _ _ e => congrArg (·.2.2) e) hT)
theorem win_le (T : ℕ) (A : Prog (Call Cx Id Rnd W) (Call.Ans Fp) Prop) {n : ℕ} (hA : A.Calls (fun _ => true) n)
    {s : State Cx Id Rnd Fp W} (hT : {z | s.1 z ≠ none}.encard + n ≤ T) :
    win (host true) A s ≤ win (host false) A s + n * (2 * T / Fintype.card Rnd) := by
  induction A generalizing s n with
  | ret a => simp only [win_ret]; exact le_self_add
  | draw p k ih => simp only [win_draw]; rw [← mean_add_const]; exact mean_mono _ fun b _ => ih b (hA b) hT
  | ask q k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hA.1)
    rw [win_ask, win_ask, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← mean_add_const]
    refine le_trans (b := mean (host false q s) (fun u => win (host true) (k u.1) u.2) + 2 * T / Fintype.card Rnd) ?_
      (add_le_add_left (mean_mono _ fun u hu => ih u.1 (n := n) (hA.2 _) (le_trans ?_ hT)) _)
    swap
    · push_cast; rw [add_comm (n : ℕ∞), ← add_assoc]; exact add_le_add_left (ideal_size q s u hu) _
    cases q with
    | vow c i x =>
      rcases hs : s.2 i with _ | o
      · cases x with
        | none => simp only [host, hs]; exact le_self_add
        | some x =>
          refine vow_le hs (le_self_add.trans hT) k fun y => Prog.Calls.mono (hA.2 y) ?_
          have : ((n + 1 : ℕ) : ℕ∞) ≤ T := le_add_self.trans hT
          exact (Nat.sub_le _ _).trans (by exact_mod_cast this)
      · simp only [host, hs]; exact le_self_add
    | _ => exact le_self_add
theorem claim : Claim := fun Cx Id Rnd Fp W _ _ _ _ _ _ A t hA => by
  have := win_le t A hA (s := (fun _ => none, fun _ => none)) (by simp)
  rwa [← mul_div_assoc, mul_left_comm, ← sq] at this
end Graupel.Keygen.Links.Vows
