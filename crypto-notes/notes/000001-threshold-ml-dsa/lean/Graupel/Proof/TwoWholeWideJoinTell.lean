import Graupel.Proof.TwoWholeWideJoinSend
import Graupel.Proof.UpJoinTell
open Common.Hop
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Closed Ls Moment Pick Seeds Told cells fine maskOf multOf spread val_close val_tell val_yields yields_mask yields_mult)
export Graupel (encodeString)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields raised)
open Graupel (Streams)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Ground (drawnAt)
open scoped ENNReal
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {w : World C S} {a : At S} {W : Content S} {ρ : Seeds} {o : Pick}
  {ls : Ls} {l' : Fin P4}

def told (G : Ground C S) (k : Up.Kept (Value S)) : Told := G.summed k.y.2.1 k.x .value (S.ofL k.x.set k.y.2.2 (k.ctL (G.R.at k.y.2.1) G.T)) 0
theorem sim_tell (he : w.e = G.e) (d : w.Due G.R (a.onL G.T W ρ o) a.party) (last : w.Last G.R (a.onL G.T W ρ o) a.party → ∃ k,
      w.t.stage (W.rid G.N, a.i) = .picked k ∧ (0, G.told k, 0) + w.rest G.R (a.onL G.T W ρ o) a.party =
        w.last G.R (a.onL G.T W ρ o) a.party (G.onL a W o (w.share W.task a.party))) :
    G.Sim w (op (.tell a W ρ o)) fun _ w' => ∃ v, let s := w.send (a.onL G.T W ρ o) a v (G.onL a W o (w.share W.task a.party))
      (¬ w.Last G.R (a.onL G.T W ρ o) a.party ∧ w' = s) ∨ w.Last G.R (a.onL G.T W ρ o) a.party ∧ ∃ k,
        w.t.stage (W.rid G.N, a.i) = .picked k ∧
        w' = { s with t := w.t.set (W.rid G.N, a.i) (.told k), read := cells (G.R.at k.y.2.1) k.x (.noise .value 1) ++ w.read } := fun F F' le _ => by
  rw [left_op, right_op, waiting, imitating, he]
  simp only [At.told, val_bind, val_map, val_noise]
  refine (val_padded d ..).trans_le ?_
  split_ifs with l
  · obtain ⟨k, e, v⟩ := last l
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((G.sum_op (.tell _) nofun ..).trans ((val_tell _ e _).trans ((val_map ..).trans (val_total ..))))).symm
    erw [avg_pure, ← v]
    exact le _ _ ⟨_, .inr ⟨l, k, e, rfl⟩⟩
  · rw [val_sample]; exact avg_le_avg fun v _ => le _ _ ⟨v, .inl ⟨l, rfl⟩⟩

def seeds (G : Ground C S) (r : ℕ) (x : Moment) (b : Fin #(x.set \ G.R.bad r)) : Key :=
  G.draws (x.who ((G.R.at r).hon x.set b), x.τ.2, .sd)
def closed (G : Ground C S) (k : Up.Kept (Value S)) (l' : Fin P4) : Up.Closed := let r := k.y.2.1
  (fun π => spread (G.summed r k.x .lock (k.lock (G.R.at r) G.T k.y.2.2 (multOf G.top k.x.τ k.name l') l') ·) π +
    ∑ b, encodeString k.x.set ((G.R.at r).hon k.x.set b) (G.seeds r k.x b) π,
  raised k.y.1 + fine (G.summed r k.x .response (S.ofZ k.x.set k.y.2.2 (S.ctZ G.T k.c))) +
    ∑ b, maskOf G.top k.x.τ ((G.R.at r).hon k.x.set b) (G.seeds r k.x b))
theorem val_closed (k : Up.Kept (Value S)) (U F l) :
    Hop.val G.PH F ((G.code w U).closed k l') l = F (G.closed k l') (drawnAt (G.R.at k.y.2.1) k.x ++ l) := by
  simp only [code, box, Held.keeping, real, val_bind, val_pure]
  refine (val_yields (yields_mult (G.reads_PH.yields _ _) _ _ _)).trans ?_
  refine (val_each (v := G.seeds k.y.2.1 k.x) (c := fun b => (k.x.who ((G.R.at k.y.2.1).hon k.x.set b), k.x.τ.2, .sd))
    (fun b F l => G.val_draw_PH (k.x.who ((G.R.at k.y.2.1).hon k.x.set b), k.x.τ.2, .sd) F l) ..).trans ?_
  rw [val_total, val_total, drawnAt, List.append_assoc, List.append_assoc]
  exact val_yields (Yields.each fun _ => yields_mask (G.reads_PH.yields _ _) _ _ _)
theorem val_lock (P f m c F s) : Hop.val G.PL F (a.noise Middle.draw .lock (S.ofLock P f m c)) s =
    F (G.noise a .lock (S.ofLock P (fun _ => f a.party) m c)) s := (val_noise ..).trans (congrArg (fun v => F (S.noisy .lock v _) s)
  (rfl : S.ofLock P f m c a.party = S.ofLock P (fun _ => f a.party) m c a.party))
theorem lock_ne_z : a.onZ G.T W ρ o ls ≠ a.onLock G.T W ρ o ls l' := nofun
theorem sim_close (he : w.e = G.e) (d : w.Due G.R (a.onLock G.T W ρ o ls l') a.party) (d' : w.Due G.R (a.onZ G.T W ρ o ls) a.party)
    (same : w.Last G.R (a.onLock G.T W ρ o ls l') a.party → w.Last G.R (a.onZ G.T W ρ o ls) a.party)
    (last : w.Last G.R (a.onZ G.T W ρ o ls) a.party → ∃ k,
      (w.t.stage (W.rid G.N, a.i) = .picked k ∨ w.t.stage (W.rid G.N, a.i) = .told k) ∧
      (w.Last G.R (a.onLock G.T W ρ o ls l') a.party →
        (0, 0, (G.closed k l').1, 0) + w.rest G.R (a.onLock G.T W ρ o ls l') a.party =
        w.last G.R (a.onLock G.T W ρ o ls l') a.party (G.onLock a W o l' (w.share W.task a.party))) ∧
      (0, 0, 0, (G.closed k l').2) + w.rest G.R (a.onZ G.T W ρ o ls) a.party =
        w.last G.R (a.onZ G.T W ρ o ls) a.party (G.onZ a W o (w.share W.task a.party))) :
    G.Sim w (op (.close a W ρ o ls l')) fun _ w' => ∃ v v',
      let s := (w.send (a.onLock G.T W ρ o ls l') a v (G.onLock a W o l' (w.share W.task a.party))).send
        (a.onZ G.T W ρ o ls) a v' (G.onZ a W o (w.share W.task a.party))
      (¬ w.Last G.R (a.onZ G.T W ρ o ls) a.party ∧ w' = s) ∨ w.Last G.R (a.onZ G.T W ρ o ls) a.party ∧ ∃ k,
        (w.t.stage (W.rid G.N, a.i) = .picked k ∨ w.t.stage (W.rid G.N, a.i) = .told k) ∧
        w' = { s with t := w.t.set (W.rid G.N, a.i) .over, read := drawnAt (G.R.at k.y.2.1) k.x ++ w.read } := fun F F' le _ => by
  rw [left_op, right_op, waiting, imitating, he]
  simp only [At.closed, val_bind, val_map, val_lock, val_noise .response, val_dither, val_pure]
  refine ((val_yields (yields_mult (G.reads_PL.yields _ _) _ _ _)).trans ((val_yields (yields_draw _ _ _)).trans
    ((val_yields (yields_mask (G.reads_PL.yields _ _) _ _ _)).trans (val_padded d ..)))).trans_le ?_
  have next (v) : let s := w.send (a.onLock G.T W ρ o ls l') a v (G.onLock a W o l' (w.share W.task a.party))
      s.Due G.R (a.onZ G.T W ρ o ls) a.party ∧
      (s.Last G.R (a.onZ G.T W ρ o ls) a.party ↔ w.Last G.R (a.onZ G.T W ρ o ls) a.party) ∧
      ∀ y, s.last G.R (a.onZ G.T W ρ o ls) a.party y = w.last G.R (a.onZ G.T W ρ o ls) a.party y := by
    simp only [World.Due, World.send, Late.note, Late.Last, World.last, update_of_ne lock_ne_z]
    exact ⟨d', trivial, fun _ => trivial⟩
  refine (congrArg (avg _) (funext fun v => val_padded (next v).1 ..)).trans_le ?_
  simp only [(next _).2.1, (next _).2.2]
  by_cases l : w.Last G.R (a.onZ G.T W ρ o ls) a.party
  · obtain ⟨k, e, v, v'⟩ := last l
    simp only [if_pos l]
    refine le_of_le_of_eq ?_ ((val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun u => (val_map ..).trans
      ((G.sum_op (.close ..) nofun ..).trans ((val_close _ _ e _).trans (val_closed ..))))))).symm
    by_cases l₁ : w.Last G.R (a.onLock G.T W ρ o ls l') a.party
    · simp only [if_pos l₁]
      refine le_of_le_of_eq ?_ (avg_const ..).symm
      erw [avg_pure, avg_pure, ← v l₁, ← v']
      exact le _ _ ⟨_, _, .inr ⟨l, k, e, rfl⟩⟩
    · simp only [if_neg l₁]
      refine avg_le_avg fun u _ => ?_
      erw [avg_pure, ← v']
      exact le _ _ ⟨_, _, .inr ⟨l, k, e, rfl⟩⟩
  · simp only [if_neg l, if_neg (mt same l), val_bind, val_sample, val_pure]
    exact avg_le_avg fun v _ => avg_le_avg fun v' _ => le _ _ ⟨v, v', .inl ⟨l, rfl⟩⟩
end Graupel.Proof.Two.Whole.Wide.Ground
