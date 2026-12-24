import RimeEarned.Keygen.Statement
import RimeCapped.Keygen.Join.Seat
/-! # The game with an ideal key as a game on one family of oracles -/
noncomputable section
namespace RimeEarned.Keys.Seat
open Classical Function Common Common.Hop RimeCapped RimeCapped.Counts
open RimeCapped.Keygen (Mix.pr_aside)
open RimeCapped.Keygen.Seat (answer_keeps lazy_false law)
open scoped ENNReal
variable {ρ : Row} (pr : Price) (D : Draws ρ) (i : Fin ρ.T)

theorem gives_keep {x : Pair} {f ready} : ∀ (js : List (Fin ρ.K)) (s : State ρ),
    Yields (fun r => r.2.key = s.key ∧ r.2.gid = s.gid) ((js.mapM (give D x f ready)).run s)
  | [], _ => yields_pure ⟨rfl, rfl⟩
  | j :: js, s => by
    simp only [List.mapM_cons, StateT.run_bind]
    refine yields_bind (yields_mono (P := fun r => r.2.key = s.key ∧ r.2.gid = s.gid) (yields_any _ fun _ => yields_pure ⟨rfl, rfl⟩) fun r hr => ?_)
    exact yields_bind (yields_mono (gives_keep js r.2) fun _ h => yields_pure ⟨h.1.trans hr.1, h.2.trans hr.2⟩)
/-- A step keeps the key and the identifier once they are set. -/
theorem party_keeps (a : Rho × Mat) (x : Pair) (m : Request ρ Bytes) (v : State ρ × Purse ρ.K Bytes) (hk : v.1.key.isSome) (hg : v.1.gid.isSome) :
    Leaves (fun r => r.2.1.key = v.1.key ∧ r.2.1.gid = v.1.gid) (party pr D i a x m v) := by
  obtain ⟨s, p⟩ := v
  have take {β : Type} (h : ℕ) {step : Session ρ → RimeCapped.Step D (β × State ρ)}
      (ok : ∀ u, Yields (fun r => r.2.key = s.key ∧ r.2.gid = s.gid) (step u)) :
      Leaves (fun r => r.2.key = s.key ∧ r.2.gid = s.gid) (s.take D h step) :=
    Counts.leaves_map (leaves_mono (ok _) fun | none, _ => ⟨rfl, rfl⟩ | some r, a => a r rfl)
  cases m with
  | base u m =>
    rw [party]
    cases turned D p u m with
    | some no => exact ⟨rfl, rfl⟩
    | none =>
      refine Counts.leaves_map ?_
      cases m with
      | «open» h list S =>
        rw [step]
        refine take _ fun u => ?_
        cases u <;> first | exact yields_failure | exact yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨rfl, rfl⟩
      | _ => exact answer_keeps D i a x _ s hk hg
  | respond u h js =>
    rw [party]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · refine Counts.leaves_map (leaves_mono (take h fun u => ?_) fun r hr => ?_)
      · cases u <;> first | exact yields_failure | exact yields_any _ fun _ => gives_keep D js s
      · rcases r with ⟨_ | z, s'⟩ <;> exact hr
    · exact ⟨rfl, rfl⟩
  | copy u v => exact ⟨rfl, rfl⟩

/-- The matrix, the piece if the search found one, and the state. -/
abbrev Chair (ρ : Row) := (Rho × Mat) × Option Pair × State ρ × Purse ρ.K Bytes
def start (a : Rho × Mat) (r : Option (Pair × List ρ.Samples)) : Chair ρ := (a, r.map (·.1), RimeEarned.start)
def first : Code D (((Rho × Mat) × List ρ.Samples) × Chair ρ) :=
  .draw (unif (Rho × Mat)) fun a => .draw (D.search 64) fun r => .ret ((a, (r.map (·.2)).getD []), start a r)
def host (m : Request ρ Bytes) (s : Chair ρ) : Code D (m.Reply D × Chair ρ) :=
  (fun r => (r.1, s.1, s.2.1, r.2)) <$> party pr D i s.1 (s.2.1.getD 0) m s.2.2
def ends (cp : ℕ) (w : Win) (a : Rho × Mat) (o : Forgery) (v : State ρ × Purse ρ.K Bytes) : Code D Prop :=
  v.1.key.elim (pure False) fun t => (Kept cp v ∧ ·) <$> forged (Code.hash D) (.of a t) o fun _ input =>
    if w = .approval then o.1 ∉ v.1.approved else input ∉ v.1.flagged
def last (cp : ℕ) (w : Win) (o : Forgery) (s : Chair ρ) : Code D Bool := if s.2.1 = none then pure false else (decide ·) <$> ends D cp w s.1 o s.2.2
theorem serve_host {α : Type} (p : Prog (Request ρ Bytes) (Request.Reply D) α) (a x s) :
    p.serve (host pr D i) (a, some x, s) = (fun r => (r.1, a, some x, r.2)) <$> p.serve (party pr D i a x) s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask m k ih =>
    show (host pr D i m (a, some x, s) >>= fun r => (k r.1).serve (host pr D i) r.2) = _ <$> (party pr D i a x m s >>= fun r => (k r.1).serve _ r.2)
    rw [host, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem serve_none {α : Type} (p : Prog (Request ρ Bytes) (Request.Reply D) α) (s : Chair ρ) (h : s.2.1 = none) :
    Leaves (fun r => r.2.2.1 = none) (p.serve (host pr D i) s) :=
  leaves_serve (I := fun s : Chair ρ => s.2.1 = none) (fun _ _ h => Counts.leaves_map (leaves_all (fun _ => h) _)) p h
theorem on_le (cp : ℕ) (w : Win) (𝒜 : Attacker D Bytes) :
    (Game.on (law D) (first D) (host pr D i) (last D cp w)).chance 𝒜 ≤ chance pr D i cp w 𝒜 := by
  rw [chance_on, chance, Mix.pr_aside]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (bind_true _ _).trans_le (le_trans (avg_le_avg fun a _ => ?_) (PMF.bind_apply ..).ge)
  refine (bind_true _ _).trans_le (le_trans (avg_le_avg fun r _ => ?_) (PMF.bind_apply ..).ge)
  rcases r with _ | ⟨x, l⟩
  · exact (lazy_false _ (leaves_mono (serve_none pr D i _ _ rfl) fun r h => if_pos h) _).trans_le zero_le
  · refine le_of_eq ?_
    show lazy _ ((𝒜 (a, l)).serve (host pr D i) (a, some x, _) >>= fun r => last D cp w r.1 r.2) _ true =
      lazy _ ((𝒜 (a, l)).serve (party pr D i a x) _ >>= fun r => ends D cp w a r.1 r.2) _ True
    rw [serve_host, bind_map_left]
    simp only [last, reduceCtorEq, if_false]
    rw [← _root_.map_bind, lazy_map, PMF.map_apply, tsum_eq_single True fun b h => by simp [show ¬ b from fun x => h (eq_true x)], if_pos (by simp)]
    rfl
end RimeEarned.Keys.Seat
