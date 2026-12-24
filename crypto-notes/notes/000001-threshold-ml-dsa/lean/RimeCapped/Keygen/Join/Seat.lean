import RimeCapped.Keygen.Join.Mix
import RimeCapped.Proof.Counts.Game
/-! # The game with an ideal key as a game on one family of oracles -/
noncomputable section
namespace RimeCapped.Keygen.Seat
open Classical Function Common Common.Hop Counts
open scoped ENNReal
variable {ρ : Row} (D : Draws ρ) (i : Fin ρ.T)

/-- A step keeps the key and the identifier once they are set. -/
theorem answer_keeps (a : Rho × Mat) (x : Pair) (m : Move ρ) (s : State ρ) (hk : s.key.isSome) (hg : s.gid.isSome) :
    Leaves (fun r => r.2.key = s.key ∧ r.2.gid = s.gid) (answer D i a x m s) := by
  have take {β : Type} (h : ℕ) {step : Session ρ → RimeCapped.Step D (β × State ρ)}
      (ok : ∀ u, Yields (fun r => r.2.key = s.key ∧ r.2.gid = s.gid) (step u)) :
      Leaves (fun r => r.2.key = s.key ∧ r.2.gid = s.gid) (s.take D h step) :=
    Counts.leaves_map (leaves_mono (ok _) fun | none, _ => ⟨rfl, rfl⟩ | some r, a => a r rfl)
  cases m with
  | hash y => exact Counts.leaves_map (leaves_all (fun _ => ⟨rfl, rfl⟩) _)
  | ask c => exact Counts.leaves_map (leaves_all (fun _ => ⟨rfl, rfl⟩) _)
  | deal rest => simp only [answer, hk, if_true]; exact ⟨rfl, rfl⟩
  | name gid => rw [answer, if_neg fun h => by simp [h.2] at hg]; exact ⟨rfl, rfl⟩
  | commit =>
    obtain ⟨gid, e⟩ := Option.isSome_iff_exists.1 hg
    simp only [answer, e, Option.elim_some]
    exact Counts.leaves_map (leaves_all (fun _ => ⟨rfl, rfl⟩) _)
  | expire h => exact Counts.leaves_map (take h fun _ => yields_failure)
  | _ =>
    rw [answer]
    refine take _ fun u => ?_
    cases u <;> first | exact yields_failure | exact yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨rfl, rfl⟩

abbrev Ans : Bytes ⊕ Cell ρ ⊕ Dig → Type := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)
abbrev law : (z : Bytes ⊕ Cell ρ ⊕ Dig) → PMF (Ans D z) :=
  laws (fun _ => unif Out) (V := Two (Cell.Ans D) fun _ => Dig) fun | .inl c => c.law D | .inr _ => unif Dig
/-- The matrix, the piece if the search found one, and the state. -/
abbrev Seat (ρ : Row) := (Rho × Mat) × Option Pair × State ρ
def start (a : Rho × Mat) (r : Option (Pair × List ρ.Samples)) : Seat ρ := (a, r.map (·.1), ⟨none, none, [], .empty, [], []⟩)
def first : Code D (((Rho × Mat) × List ρ.Samples) × Seat ρ) :=
  .draw (unif (Rho × Mat)) fun a => .draw (D.search 64) fun r => .ret ((a, (r.map (·.2)).getD []), start a r)
def host (m : Move ρ) (s : Seat ρ) : Code D (m.Reply D × Seat ρ) := (fun r => (r.1, s.1, s.2.1, r.2)) <$> answer D i s.1 (s.2.1.getD 0) m s.2.2
def ends (w : Win) (a : Rho × Mat) (o : Forgery) (s : State ρ) : Code D Prop :=
  s.key.elim (pure False) fun t => forged (Code.hash D) (.of a t) o fun _ input => if w = .approval then o.1 ∉ s.approved else input ∉ s.flagged
def last (w : Win) (o : Forgery) (s : Seat ρ) : Code D Bool := if s.2.1 = none then pure false else (decide ·) <$> ends D w s.1 o s.2.2
theorem serve_host {α : Type} (p : Prog (Move ρ) (Move.Reply D) α) (a x s) :
    p.serve (host D i) (a, some x, s) = (fun r => (r.1, a, some x, r.2)) <$> p.serve (answer D i a x) s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask m k ih =>
    show (host D i m (a, some x, s) >>= fun r => (k r.1).serve (host D i) r.2) = _ <$> (answer D i a x m s >>= fun r => (k r.1).serve _ r.2)
    rw [host, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem serve_none {α : Type} (p : Prog (Move ρ) (Move.Reply D) α) (s : Seat ρ) (h : s.2.1 = none) :
    Leaves (fun r => r.2.2.1 = none) (p.serve (host D i) s) :=
  leaves_serve (I := fun s : Seat ρ => s.2.1 = none) (fun _ _ h => Counts.leaves_map (leaves_all (fun _ => h) _)) p h
theorem lazy_false {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} {f : α → Prog Z V Bool}
    (h : Leaves (fun a => f a = pure false) p) (T) : lazy ν (p >>= f) T true = 0 := by
  induction p generalizing T with
  | ret a => show lazy ν (f a) T true = 0; rw [h]; simp [lazy_pure]
  | draw q k ih => exact (bind_true _ _).trans (le_antisymm ((avg_le_avg fun b _ => (ih b (h b) T).le).trans (avg_const ..).le) zero_le)
  | ask z k ih =>
    show lazy ν (.ask z fun v => k v >>= f) T true = 0
    cases e : T z with
    | some v => rw [lazy_ask_some _ e]; exact ih v (h v) T
    | none =>
      rw [lazy_ask_none _ e]
      exact (bind_true _ _).trans (le_antisymm ((avg_le_avg fun b _ => (ih b (h b) _).le).trans (avg_const ..).le) zero_le)
theorem on_le (w : Win) (𝒜 : Adversary D) : (Game.on (law D) (first D) (host D i) (last D w)).chance 𝒜 ≤ chance D i w 𝒜 := by
  rw [chance_on, chance, Mix.pr_aside]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (bind_true _ _).trans_le (le_trans (avg_le_avg fun a _ => ?_) (PMF.bind_apply ..).ge)
  refine (bind_true _ _).trans_le (le_trans (avg_le_avg fun r _ => ?_) (PMF.bind_apply ..).ge)
  rcases r with _ | ⟨x, l⟩
  · exact (lazy_false _ (leaves_mono (serve_none D i _ _ rfl) fun r h => if_pos h) _).trans_le zero_le
  · refine le_of_eq ?_
    show lazy _ ((𝒜 (a, l)).serve (host D i) (a, some x, _) >>= fun r => last D w r.1 r.2) _ true =
      lazy _ ((𝒜 (a, l)).serve (answer D i a x) _ >>= fun r => ends D w a r.1 r.2) _ True
    rw [serve_host, bind_map_left]
    simp only [last, reduceCtorEq, if_false]
    rw [← _root_.map_bind, lazy_map, PMF.map_apply, tsum_eq_single True fun b h => by simp [show ¬ b from fun x => h (eq_true x)], if_pos (by simp)]
    rfl
end RimeCapped.Keygen.Seat
