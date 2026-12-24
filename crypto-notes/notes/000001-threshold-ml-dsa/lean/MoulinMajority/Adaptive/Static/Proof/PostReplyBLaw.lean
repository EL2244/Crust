-- Counterpart under static corruption: `MoulinMajority.Proof.PostReplyBLaw`.
import MoulinMajority.Adaptive.Static.Proof.PostReplyBase
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k : ℕ} {w : World G} {β γ : Type}

theorem pick_bind' (p : PMF β) (g : β → Laws U γ) (s : U.σ) : (U.pick p >>= g) s = p.bind fun b => g b s := by
  show (p.map (·, s)).bind _ = _
  rw [PMF.bind_map]; rfl
theorem pure_pick' (b : β) : (pure b : Laws U β) = U.pick (.pure b) := funext fun s => (PMF.pure_map (·, s) b).symm
theorem map_pick (f : β → γ) (p : PMF β) : (f <$> U.pick p : Laws U γ) = U.pick (p.map f) := by
  funext s
  show ((p.map (·, s)).map fun y => (f y.1, y.2)) = (p.map f).map (·, s)
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem map_fun_const (p : PMF β) (x : γ) : p.map (fun _ => x) = PMF.pure x := PMF.map_const p x
theorem drawn_eq (f : First U) (ω : Draw G) {d : Transcript G} {I : SessionId G} (hI : d.sid = some I) :
    (w.put k ω).drawn ((withFirst ρ f).given k ω) d =
      U.pick ((unif (Table G)).map fun T => (w.put k ω).drawnAt I (w.tableFor k I ω T)) := by
  unfold World.drawn; rw [hI]; dsimp only
  by_cases hl : (w.tables.lookup I).isSome
  · have hl' := (put_lookup_isSome (k := k) ω I).2 hl
    simp only [World.drawnAt, hl', if_true, pure_pick', map_fun_const]
  · have hl' : ¬ ((w.put k ω).tables.lookup I).isSome := fun t => hl ((put_lookup_isSome ω I).1 t)
    simp only [World.drawnAt, hl', World.tableFor, hl, Mode.given, withFirst, mode', put_tables_length]
    by_cases hk : w.tables.length = k
    · simp only [hk, if_true, true_and, pure_pick', map_pick, PMF.pure_map, Bool.false_eq_true, ite_false, map_fun_const]
    · simp only [hk, and_false, map_pick, Bool.false_eq_true, ite_false]
theorem map_fun_id (p : PMF β) : p.map (fun x => x) = p := PMF.map_id p
def nuOf (t : Task G) : PMF (ℕ → Pair) := nth <$> each 64 fun _ => dither t.roundingRow
variable (w k) in
def World.dithFor (a : PrepRun G) (L : Prop) (ω : Draw G) (δ : ℕ → Pair) : ℕ → Pair :=
  if Draws a then (if L then ω.dith a.party else δ) else (w.putRun k ω a).own.2
theorem dith_eq (f : First U) (ω : Draw G) {a : PrepRun G} (r : Broadcast G) {w₁ : World G} {L : Prop}
    (hL : w₁.index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k ↔ L) :
    (if Draws (w.putRun k ω a) then ((withFirst ρ f).given k ω).dither w₁ (took (w.putRun k ω a) r)
      else pure (w.putRun k ω a).own.2) = U.pick ((nuOf a.transcript.task).map (w.dithFor k a L ω)) := by
  have hD' : Draws (w.putRun k ω a) ↔ Draws a := by simp only [Draws, putRun_dg, putRun_seat]
  by_cases hD : Draws a
  · rw [if_pos (hD'.2 hD)]
    have et : (took (w.putRun k ω a) r).transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ := by simp [took]
    have es : (took (w.putRun k ω a) r).party = a.party := by simp [took]
    show (if w₁.index (took (w.putRun k ω a) r).transcript = some k then pure (ω.dith (took (w.putRun k ω a) r).party)
      else U.pick (nuOf (took (w.putRun k ω a) r).transcript.task)) = _
    rw [et, es]
    by_cases hl : L
    · have e : w.dithFor k a L ω = fun _ => ω.dith a.party := funext fun δ => by simp only [World.dithFor, if_pos hD, if_pos hl]
      rw [if_pos (hL.2 hl), e, pure_pick', map_fun_const]
    · have e : w.dithFor k a L ω = fun δ => δ := funext fun δ => by simp only [World.dithFor, if_pos hD, if_neg hl]
      rw [if_neg fun t => hl (hL.1 t), e, map_fun_id]
  · have e : w.dithFor k a L ω = fun _ => (w.putRun k ω a).own.2 := funext fun δ => by simp only [World.dithFor, if_neg hD]
    rw [if_neg fun t => hD (hD'.1 t), e, pure_pick', map_fun_const]
end MoulinMajority.Adaptive
