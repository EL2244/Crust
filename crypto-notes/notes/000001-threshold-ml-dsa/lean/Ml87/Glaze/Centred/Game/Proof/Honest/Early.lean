import Ml87.Glaze.Centred.Game.Proof.Honest.Steps
import Ml87.Glaze.Centred.Game.Proof.Honest.Relay
-- A copy of `Glaze.Centred.Game.Proof.Honest.Early` at the constants of ML-DSA-87.
/-! # The honest run: twists and shares may be drawn before they are read -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A random change of state that commutes with each call commutes with each program. -/
theorem lawWith_early {h : (x : Q) → σ → PMF (R x × σ)} {I : σ → Prop} {φ : σ → PMF σ}
    (keep : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2)
    (comm : ∀ x s, I s → (h x s).bind (fun r => (φ r.2).map (r.1, ·)) = (φ s).bind (h x)) (p : Prog Q R α) {s} (hs : I s) :
    (lawWith h p s).bind (fun r => (φ r.2).map (r.1, ·)) = (φ s).bind (lawWith h p) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_bind ..
  | draw l k ih =>
    simp only [lawWith, PMF.bind_bind, ih _ hs]
    exact PMF.bind_comm ..
  | ask x k ih =>
    simp only [lawWith, PMF.bind_bind]
    rw [bind_congr_support _ _ _ fun r hr => ih r.1 (keep x s hs r hr), ← PMF.bind_bind, ← comm x s hs]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-! ## Cells -/
section Cells
variable {ι : Type} (t : ι → Option α) (n : ι) (l : PMF α)
def cellLaw : PMF (α × (ι → Option α)) := (t n).elim (l.map fun a => (a, update t n (some a))) fun a => .pure (a, t)
theorem fixed_cell {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : fixed g (cell t n (sample l)) = cellLaw t n l := by
  unfold cell cellLaw
  cases t n with
  | none => simp only [Option.elim_none, fixed_map]; exact congrArg _ (PMF.bind_pure _)
  | some a => rfl
end Cells
/-- Puts the values `a` into the empty cells. -/
def filled {M : ℕ} (t : ℕ → Option α) (a : Fin M → α) (n : ℕ) : Option α := (t n).or (numbered a n)
theorem cell_early {M : ℕ} (t : ℕ → Option α) (m : ℕ) (l : PMF α) {G : α × (ℕ → Option α) → (Fin M → α) → ℝ≥0∞}
    {F : α × (ℕ → Option α) → ℝ≥0∞} (h : ∀ r a, G r a = F (r.1, filled r.2 a)) :
    mean (cellLaw t m l) (fun r => mean (each M fun _ => l) (G r)) = mean (each M fun _ => l) fun a => mean (cellLaw (filled t a) m l) F := by
  obtain rfl : G = fun r a => F (r.1, filled r.2 a) := funext₂ h
  unfold cellLaw
  cases e : t m with
  | some b => simp [filled, e]
  | none =>
    by_cases lt : m < M
    · simp only [filled, e, numbered, dif_pos lt, Option.elim_none, mean_map, Option.none_or, Option.elim_some, mean_pure]
      conv_rhs => rw [mean_each_update _ ⟨m, lt⟩]
      refine congrArg _ (funext fun b => congrArg _ (funext fun a => ?_))
      rw [update_self]
      refine congrArg (fun x => F (b, x)) (funext fun n => ?_)
      by_cases i : n = m
      · subst i; simp [filled, numbered, e, lt]
      · simp [filled, numbered, i, update_apply, Fin.ext_iff]
    · simp only [filled, e, numbered, dif_neg lt, Option.elim_none, mean_map, Option.none_or]
      rw [mean_comm]
      refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg (fun x => F (b, x)) (funext fun n => ?_)))
      by_cases i : n = m
      · subst i; simp [filled]
      · simp [filled, i]


abbrev Pools (Γ : Setting) := B32 → Option (Pool Γ)
variable (g : Table Γ)
/-- One call on a pool. -/
def served (p : Pool Γ) (c : Option (Party Γ.ρ)) (x : Ask Γ) : PMF (x.Ans × Pool Γ) :=
  fixed g (p.serve (sample (Common.unif _)) (fun _ _ => sample (tossed Γ.ρ Γ.R)) (fun p => sample (sharing p.set p.order.row)) c x)
theorem fixed_check (c x z) : fixed g (check c x z) =
    (poolFor z x).elim (.pure (x.refuse, z)) fun p => (served g p c x).map fun r => (r.1, update z x.pool (some r.2)) := by
  unfold check
  cases poolFor z x with
  | none => rfl
  | some p => exact fixed_map ..
def withTwist {M : ℕ} (ω : Fin M → Party Γ.ρ → Twist Γ.R) (p : Pool Γ) : Pool Γ := { p with twists := filled p.twists ω }
def withShares {M : ℕ} (u : Fin M → Party Γ.ρ → Score) (p : Pool Γ) : Pool Γ := { p with shares := filled p.shares u }
theorem served_set (p : Pool Γ) (c x) : ∀ r ∈ (served g p c x).support, (r.2.set, r.2.order) = (p.set, p.order) := by
  cases c <;> cases x <;> simp only [served, Pool.serve] <;> (try split_ifs) <;>
    simp only [fixed_map, fixed_bind, Pg.pure_eq, fixed_ret, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] <;>
    first | (rintro _ rfl; rfl) | (rintro _ ⟨_, -, rfl⟩; rfl) | (rintro _ ⟨_, -, _, -, rfl⟩; rfl)
theorem twist_early (M : ℕ) (p : Pool Γ) (c x) :
    (served g p c x).bind (fun r => (each M fun _ => tossed Γ.ρ Γ.R).map fun ω => (r.1, withTwist ω r.2)) =
    (each M fun _ => tossed Γ.ρ Γ.R).bind fun ω => served g (withTwist ω p) c x := by
  refine ext_mean fun F => ?_
  cases c <;> cases x <;> simp only [served, Pool.serve, withTwist] <;> (try split_ifs with h) <;>
    (try simp only [eq_true h, if_true]) <;> (try simp only [eq_false h, if_false]) <;> simp only [fixed_map, fixed_bind, fixed_cell, Pg.pure_eq, fixed_ret, mean_bind, mean_map, mean_pure]
  all_goals first | rfl | exact mean_comm .. | skip
  iterate 2 exact cell_early _ _ _ fun _ _ => rfl
  dsimp +instances only [withTwist]
  refine (congrArg _ (funext fun _ => mean_comm ..)).trans (cell_early _ _ _ ?_)
  exact fun _ _ => rfl
theorem shares_early (M : ℕ) (p : Pool Γ) (c x) :
    (served g p c x).bind (fun r => (each M fun _ => sharing p.set p.order.row).map fun u => (r.1, withShares u r.2)) =
    (each M fun _ => sharing p.set p.order.row).bind fun u => served g (withShares u p) c x := by
  refine ext_mean fun F => ?_
  cases c <;> cases x <;> simp only [served, Pool.serve, withShares] <;> (try split_ifs with h) <;>
    (try simp only [eq_true h, if_true]) <;> (try simp only [eq_false h, if_false]) <;> simp only [fixed_map, fixed_bind, fixed_cell, Pg.pure_eq, fixed_ret, mean_bind, mean_map, mean_pure]
  all_goals first | rfl | exact mean_comm .. | skip
  · exact cell_early _ _ _ fun _ _ => rfl
  · dsimp +instances only [withShares]
    rw [mean_comm (each M fun _ => sharing p.set p.order.row)]
    refine congrArg _ (funext fun _ => cell_early _ _ _ ?_)
    exact fun _ _ => rfl

/-- The check, with its caller. -/
def checking (x : Option (Party Γ.ρ) × Ask Γ) (z : Pools Γ) : PMF (x.2.Ans × Pools Γ) := fixed g (check x.1 x.2 z)
theorem poolFor_some {z : Pools Γ} {x : Ask Γ} {p} (h : z x.pool = some p) : poolFor z x = some p := by
  cases x <;> simp_all [poolFor, Ask.pool]
theorem poolFor_congr {z z' : Pools Γ} {x : Ask Γ} (h : z' x.pool = z x.pool) : poolFor z' x = poolFor z x := by
  cases x <;> simp_all [poolFor, Ask.pool]
variable {id : B32} {S : Finset (Party Γ.ρ) × Order Γ}
theorem checking_set (x z) (h : (z id).map (fun p => (p.set, p.order)) = some S) : ∀ r ∈ (checking g x z).support, (r.2 id).map (fun p => (p.set, p.order)) = some S := by
  intro r hr
  rw [checking, fixed_check] at hr
  cases e : poolFor z x.2 with
  | none => rw [e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | some p =>
    rw [e] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    by_cases i : id = x.2.pool
    · subst i
      obtain ⟨p', hp, e'⟩ := Option.map_eq_some_iff.1 h
      cases (poolFor_some hp).symm.trans e
      simp [served_set g p _ _ y hy, e']
    · simpa [update_of_ne i] using h
/-- A random change of one pool that commutes with its calls commutes with the check. -/
theorem checking_early (l : PMF β) (f : β → Pool Γ → Pool Γ) (comm : ∀ p c x, (p.set, p.order) = S →
      (served g p c x).bind (fun r => l.map fun a => (r.1, f a r.2)) = l.bind fun a => served g (f a p) c x)
    (x z) (h : (z id).map (fun p => (p.set, p.order)) = some S) :
    (checking g x z).bind (fun r => (l.map fun a => update r.2 id ((r.2 id).map (f a))).map (r.1, ·)) =
      (l.map fun a => update z id ((z id).map (f a))).bind (checking g x) := by
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
  refine ext_mean fun F => ?_
  simp only [checking, fixed_check, mean_bind, mean_map, hp, Option.map_some]
  by_cases i : x.2.pool = id
  · subst i
    have := congrArg (mean · fun r => F (r.1, update z x.2.pool (some r.2))) (comm p x.1 x.2 e)
    simp only [poolFor_some hp, poolFor_some (update_self ..), Option.elim_some, mean_map, update_self, update_idem, Option.map_some]
    simpa only [mean_bind, mean_map] using this
  · simp only [poolFor_congr (update_of_ne i ..)]
    cases poolFor z x.2 with
    | none => simp [hp]
    | some q =>
      simp only [Option.elim_some, mean_map, update_of_ne (Ne.symm i), hp, Option.map_some]
      rw [mean_comm]; simp only [update_comm i]
theorem each_eq_lawWith {n : ℕ} (m : Fin n → StateT σ PMF β) (s : σ) : each n m s = lawWith (R := fun _ => β) m (each n call) s := by
  suffices h : ∀ {k} (f : Fin k → Fin n) s, each k (fun i => m (f i)) s = lawWith (R := fun _ => β) m (each k fun i => call (f i)) s from h _root_.id s
  intro k f s
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [each_succ_state, each_succ, lawWith_call_seq]
    exact congrArg _ (funext fun r => by rw [ih, lawWith_seq]; rfl)
/-- The same for a direct run of a coordinator. -/
theorem direct_early (l : PMF β) (f : β → Pool Γ → Pool Γ) (comm : ∀ p c x, (p.set, p.order) = S →
      (served g p c x).bind (fun r => l.map fun a => (r.1, f a r.2)) = l.bind fun a => served g (f a p) c x)
    (bad code S') (p : Prog (Act (scheme Γ)) Act.Ans α) (w : Whole (scheme Γ)) (h : (w.2 id).map (fun p => (p.set, p.order)) = some S) :
    (lawWith (direct g bad code S') p w).map (·.1) =
      l.bind fun a => (lawWith (direct g bad code S') p (w.1, update w.2 id ((w.2 id).map (f a)))).map (·.1) := by
  let φ (z : Pools Γ) := l.map fun a => update z id ((z id).map (f a))
  have keep (i) (y) (z) (h : (z id).map (fun p => (p.set, p.order)) = some S) : ∀ r ∈ (desk (𝒮 := scheme Γ) g bad i y z).support, (r.2 id).map (fun p => (p.set, p.order)) = some S := by
    cases y with
    | inl y => rintro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | inr y => exact checking_set g (some i, y) z h
  have desk (i) (y) (z) (h : (z id).map (fun p => (p.set, p.order)) = some S) :
      (desk (𝒮 := scheme Γ) g bad i y z).bind (fun r => (φ r.2).map (r.1, ·)) = (φ z).bind (desk (𝒮 := scheme Γ) g bad i y) := by
    cases y with
    | inl y => exact PMF.pure_bind ..
    | inr y => exact checking_early g l f comm (some i, y) z h
  have round (x i) (w : Whole (scheme Γ)) (h : (w.2 id).map (fun p => (p.set, p.order)) = some S) :
      (∀ r ∈ (turnAt g bad code S' x i w).support, (r.2.2 id).map (fun p => (p.set, p.order)) = some S) ∧
      (turnAt g bad code S' x i w).bind (fun r => ((φ r.2.2).map (r.2.1, ·)).map (r.1, ·)) =
        ((φ w.2).map (w.1, ·)).bind (turnAt g bad code S' x i) := by
    unfold turnAt turn
    split_ifs
    · refine ⟨fun r hr => ?_, ext_mean fun F => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨_, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        exact lawWith_inv (keep i) _ h y hy
      · have := congrArg (mean · fun r => F (some r.1.1.1, update w.1 i r.1.2, r.2)) (lawWith_early (keep i) (desk i) (code i x () (w.1 i)) h)
        simpa only [mean_bind, mean_map, mean_pure'] using this
    · exact ⟨fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact h, ext_mean fun F => by simp⟩
  have := lawWith_early (h := direct g bad code S') (I := fun w => (w.2 id).map (fun p => (p.set, p.order)) = some S) (φ := fun w => (φ w.2).map (w.1, ·))
    (fun x w h => ?_) (fun x w h => ?_) p h
  · refine ext_mean fun F => ?_
    simpa only [φ, mean_bind, mean_map, mean_const] using congrArg (mean · fun r => F r.1) this
  · cases x with
    | oracle y => rintro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | net y => intro r hr; obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact checking_set g (none, _) _ h y hy
    | round x => rw [direct, each_eq_lawWith]; exact lawWith_inv (fun i w h => (round x i w h).1) _ h
  · cases x with
    | oracle y => exact ext_mean fun F => by simp [direct]
    | net y =>
      refine ext_mean fun F => ?_
      simpa only [φ, direct, checking, mean_bind, mean_map] using
        congrArg (mean · fun r => F ((), w.1, r.2)) (checking_early g l f comm (none, y) w.2 h)
    | round x =>
      have := lawWith_early (R := fun _ => Option (Said Γ)) (h := turnAt g bad code S' x) (I := fun w => (w.2 id).map (fun p => (p.set, p.order)) = some S)
        (φ := fun w => (φ w.2).map (w.1, ·)) (fun i w h => (round x i w h).1) (fun i w h => (round x i w h).2) (each _ call) h
      rwa [← funext (each_eq_lawWith (turnAt g bad code S' x))] at this

end Glaze.Game.Run
