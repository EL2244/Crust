import Ml87.Glaze.Centred.Game.Proof.Honest.Early
import Ml87.Glaze.Groups.Proof.Honest.Steps
import Ml87.Glaze.Groups.Proof.Honest.Relay
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Early` for keys on small groups.
/-! # The honest run of the joined form: tosses and shares may be drawn before they are read -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

abbrev Pools (Γ : Setting) := Sid → Option (Pool Γ)
variable (g : Table Γ)
/-- One call on a pool. -/
def served (p : Pool Γ) (c : Option (Party Γ.ρ)) (x : Ask Γ) : PMF (x.Ans × Pool Γ) :=
  fixed g (p.serve sample (fun p _ => sample (spun _ Γ.R p.order.K)) (fun p τ n => sample (p.sharing τ n)) c x)
theorem fixed_check (c x z) : fixed g (check c x z) =
    (poolFor z x).elim (.pure (x.refuse, z)) fun p => (served g p c x).map fun r => (r.1, update z x.pool (some r.2)) := by
  unfold check
  cases poolFor z x with
  | none => rfl
  | some p => exact fixed_map ..
def withSpins {M : ℕ} (ω : Fin M → Party Γ.ρ → Spin Γ.R) (p : Pool Γ) : Pool Γ := { p with spins := filled p.spins ω }
def withShares {M : ℕ} (u : Fin M → Party Γ.ρ → Score) (p : Pool Γ) : Pool Γ := { p with shares := filled p.shares u }
/-- All members of `S` have joined the pool on the order `B`, and the toss is made with nothing due. -/
def Made (S : Finset (Party Γ.ρ)) (B : Order Γ) (p : Pool Γ) : Prop := p.set = S ∧ p.order = B ∧ p.joined = S ∧ ∃ t lam, p.tossed = some ⟨t, lam, 0, 0⟩
/-- Uniform shares of a coin. -/
def sharing (S : Finset (Party Γ.ρ)) (B : Order Γ) : PMF (Party Γ.ρ → Score) := B.line.coin.bind fun E => given (Common.unif _) fun u => ∑ l ∈ S, u l = E.1
variable {id : Sid} {S : Finset (Party Γ.ρ)} {B : Order Γ}
theorem served_made (p : Pool Γ) (c x) (m : Made S B p) : ∀ r ∈ (served g p c x).support, Made S B r.2 := by
  obtain ⟨_, _, _, _, _, _⟩ := p
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, t, lam, ⟨⟩⟩ := m
  cases c <;> cases x <;> simp only [served, Pool.serve, Option.elim_some, reduceCtorEq, false_and, if_false] <;> (try split_ifs with h) <;>
    simp only [fixed_map, fixed_bind, Pg.pure_eq, fixed_ret, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] <;>
    first | (rintro _ rfl; exact ⟨rfl, rfl, rfl, t, lam, rfl⟩) | (rintro _ ⟨_, -, rfl⟩; exact ⟨rfl, rfl, rfl, t, lam, rfl⟩) |
      (rintro _ ⟨_, -, _, -, rfl⟩; exact ⟨rfl, rfl, rfl, t, lam, rfl⟩) | exact (h.2.2.2.1 (h.1 ▸ h.2.2.1)).elim
theorem spins_early (M : ℕ) (p : Pool Γ) (c x) (m : Made S B p) :
    (served g p c x).bind (fun r => (each M fun _ => spun _ Γ.R B.K).map fun ω => (r.1, withSpins ω r.2)) =
    (each M fun _ => spun _ Γ.R B.K).bind fun ω => served g (withSpins ω p) c x := by
  obtain ⟨_, _, _, _, _, _⟩ := p
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, t, lam, ⟨⟩⟩ := m
  refine ext_mean fun F => ?_
  cases c <;> cases x <;> simp only [served, Pool.serve, withSpins, Option.elim_some, reduceCtorEq, false_and, if_false] <;> (try split) <;> rename_i h <;>
    (try simp only [eq_true h, if_true]) <;> (try simp only [eq_false h, if_false]) <;> simp only [fixed_map, fixed_bind, fixed_cell, Pg.pure_eq, fixed_ret, mean_bind, mean_map, mean_pure]
  all_goals first | rfl | exact mean_comm .. | skip
  iterate 2 exact cell_early _ _ _ fun _ _ => rfl
  dsimp +instances only [withSpins, Pool.sharing]
  refine (congrArg _ (funext fun _ => mean_comm ..)).trans (cell_early _ _ _ ?_)
  exact fun _ _ => rfl
theorem shares_early (M : ℕ) (p : Pool Γ) (c x) (m : Made S B p) :
    (served g p c x).bind (fun r => (each M fun _ => sharing S B).map fun u => (r.1, withShares u r.2)) =
    (each M fun _ => sharing S B).bind fun u => served g (withShares u p) c x := by
  obtain ⟨_, _, _, _, _, _⟩ := p
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, t, lam, ⟨⟩⟩ := m
  have law (q : Pool Γ) (n) : q.sharing ⟨t, lam, 0, 0⟩ n = sharing q.joined q.order := by simp only [Pool.sharing, Pi.zero_apply, sub_zero]; rfl
  refine ext_mean fun F => ?_
  cases c <;> cases x <;> simp only [served, Pool.serve, withShares, Option.elim_some, law, reduceCtorEq, false_and, if_false] <;> (try split) <;> rename_i h <;>
    (try simp only [eq_true h, if_true]) <;> (try simp only [eq_false h, if_false]) <;> simp only [fixed_map, fixed_bind, fixed_cell, Pg.pure_eq, fixed_ret, mean_bind, mean_map, mean_pure]
  all_goals first | rfl | exact mean_comm .. | skip
  · exact cell_early _ _ _ fun _ _ => rfl
  · dsimp +instances only [withShares]
    rw [mean_comm (each M _)]
    refine congrArg _ (funext fun _ => cell_early _ _ _ ?_)
    exact fun _ _ => rfl

/-- The check, with its caller. -/
def checking (x : Option (Party Γ.ρ) × Ask Γ) (z : Pools Γ) : PMF (x.2.Ans × Pools Γ) := fixed g (check x.1 x.2 z)
theorem poolFor_some {z : Pools Γ} {x : Ask Γ} {p} (h : z x.pool = some p) : poolFor z x = some p := by
  cases x <;> simp_all [poolFor, Ask.pool]
theorem poolFor_congr {z z' : Pools Γ} {x : Ask Γ} (h : z' x.pool = z x.pool) : poolFor z' x = poolFor z x := by
  cases x <;> simp_all [poolFor, Ask.pool]
theorem checking_set (x z) (h : ∃ p ∈ z id, Made S B p) : ∀ r ∈ (checking g x z).support, ∃ p ∈ r.2 id, Made S B p := by
  intro r hr
  rw [checking, fixed_check] at hr
  cases e : poolFor z x.2 with
  | none => rw [e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | some p =>
    rw [e] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    by_cases i : id = x.2.pool
    · subst i
      obtain ⟨p', hp, e'⟩ := h
      cases (poolFor_some hp).symm.trans e
      exact ⟨_, update_self .., served_made g p _ _ e' y hy⟩
    · simpa only [update_of_ne i] using h
/-- A random change of one pool that commutes with its calls commutes with the check. -/
theorem checking_early (l : PMF β) (f : β → Pool Γ → Pool Γ) (comm : ∀ p c x, Made S B p →
      (served g p c x).bind (fun r => l.map fun a => (r.1, f a r.2)) = l.bind fun a => served g (f a p) c x)
    (x z) (h : ∃ p ∈ z id, Made S B p) :
    (checking g x z).bind (fun r => (l.map fun a => update r.2 id ((r.2 id).map (f a))).map (r.1, ·)) =
      (l.map fun a => update z id ((z id).map (f a))).bind (checking g x) := by
  obtain ⟨p, hp, e⟩ := h
  replace hp : z id = some p := hp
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
/-- The same for a direct run of a coordinator. -/
theorem direct_early (l : PMF β) (f : β → Pool Γ → Pool Γ) (comm : ∀ p c x, Made S B p →
      (served g p c x).bind (fun r => l.map fun a => (r.1, f a r.2)) = l.bind fun a => served g (f a p) c x)
    (bad code S') (p : Prog (Act (scheme Γ)) Act.Ans α) (w : Whole (scheme Γ)) (h : ∃ p ∈ w.2 id, Made S B p) :
    (lawWith (direct g bad code S') p w).map (·.1) =
      l.bind fun a => (lawWith (direct g bad code S') p (w.1, update w.2 id ((w.2 id).map (f a)))).map (·.1) := by
  let φ (z : Pools Γ) := l.map fun a => update z id ((z id).map (f a))
  have keep (i) (y) (z) (h : ∃ p ∈ z id, Made S B p) : ∀ r ∈ (desk (𝒮 := scheme Γ) g bad i y z).support, ∃ p ∈ r.2 id, Made S B p := by
    cases y with
    | inl y => rintro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | inr y => exact checking_set g (some i, y) z h
  have desk (i) (y) (z) (h : ∃ p ∈ z id, Made S B p) :
      (desk (𝒮 := scheme Γ) g bad i y z).bind (fun r => (φ r.2).map (r.1, ·)) = (φ z).bind (desk (𝒮 := scheme Γ) g bad i y) := by
    cases y with
    | inl y => exact PMF.pure_bind ..
    | inr y => exact checking_early g l f comm (some i, y) z h
  have round (x i) (w : Whole (scheme Γ)) (h : ∃ p ∈ w.2 id, Made S B p) :
      (∀ r ∈ (turnAt g bad code S' x i w).support, ∃ p ∈ r.2.2 id, Made S B p) ∧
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
  have := lawWith_early (h := direct g bad code S') (I := fun w => ∃ p ∈ w.2 id, Made S B p) (φ := fun w => (φ w.2).map (w.1, ·))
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
      have := lawWith_early (R := fun _ => Option (Said Γ)) (h := turnAt g bad code S' x) (I := fun w => ∃ p ∈ w.2 id, Made S B p)
        (φ := fun w => (φ w.2).map (w.1, ·)) (fun i w h => (round x i w h).1) (fun i w h => (round x i w h).2) (each _ call) h
      rwa [← funext (each_eq_lawWith (turnAt g bad code S' x))] at this

end Glaze.Game.Joined.Run
