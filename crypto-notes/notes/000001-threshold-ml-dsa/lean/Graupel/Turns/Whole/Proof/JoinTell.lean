import Graupel.Turns.Whole.Proof.JoinSend
/-! Graupel with tokens, from ideal pads to stored shares: the steps for v, the lock and z. -/
open Common.Hop
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel (Streams)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Turns (Accepted lockLength)
open Graupel.Turns.Whole (guard weight)
open scoped ENNReal
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {w : World C S} {a : At S} {W : Content S} {ρ : Seeds} {o : Pick}
  {ls : Ls} {l' : Fin P4}

def told (G : Ground C S) (k : Up.Tokens.Kept (Value S)) : Told := G.summed k.y.2.1 k.x (2 ^ 8 * P4) .value (S.ofL k.x.set k.y.2.2 (k.ctL (G.R.at k.y.2.1) G.T)) 0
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

def closed (G : Ground C S) (k : Up.Tokens.Kept (Value S)) (l' : Fin P4) : LockShare := let r := k.y.2.1
  spread (G.summed r k.x (2 ^ 11) .lock (lockOf (G.R.at r) G.T k k.y.2.2 (multOf G.top k.x.τ k.name l') l') ·) +
    ∑ j ∈ k.x.set \ G.R.bad r, carried k.x.set j (k.tk j)
theorem val_closed (k : Up.Tokens.Kept (Value S)) (U F l) : Hop.val G.PH F ((G.code w U).closed k l') l =
    F (G.closed k l') (cells (G.R.at k.y.2.1) k.x (.noise .lock (lockLength #k.x.set)) ++ l) := by
  simp only [code, box, Held.keeping, real, val_bind, val_pure]
  exact (val_yields (yields_mult (G.reads_PH.yields _ _) _ _ _)).trans (val_total ..)
theorem val_lock (P f m c F s) : Hop.val G.PL F (a.noise Middle.draw (2 ^ 11) .lock (ofLock S P f m c)) s =
    F (G.noise a (2 ^ 11) .lock (ofLock S P (fun _ => f a.party) m c)) s := (val_noise ..).trans
  (congrArg (fun v => F (noisy S (2 ^ 11) .lock v _) s) (rfl : ofLock S P f m c a.party = ofLock S P (fun _ => f a.party) m c a.party))
theorem sim_close (he : w.e = G.e) (d : w.Due G.R (a.onLock G.T W ρ o ls l') a.party)
    (last : w.Last G.R (a.onLock G.T W ρ o ls l') a.party → ∃ k, w.t.stage (W.rid G.N, a.i) = .told k ∧
      (0, 0, G.closed k l', 0) + w.rest G.R (a.onLock G.T W ρ o ls l') a.party =
        w.last G.R (a.onLock G.T W ρ o ls l') a.party (G.onLock a W o l' (w.share W.task a.party))) :
    G.Sim w (op (.close a W ρ o ls l')) fun _ w' => ∃ v,
      let s := w.send (a.onLock G.T W ρ o ls l') a v (G.onLock a W o l' (w.share W.task a.party))
      (¬ w.Last G.R (a.onLock G.T W ρ o ls l') a.party ∧ w' = s) ∨ w.Last G.R (a.onLock G.T W ρ o ls l') a.party ∧ ∃ k,
        w.t.stage (W.rid G.N, a.i) = .told k ∧ w' = { s with
          t := w.t.set (W.rid G.N, a.i) (.locked k)
          read := cells (G.R.at k.y.2.1) k.x (.noise .lock (lockLength #k.x.set)) ++ w.read } := fun F F' le _ => by
  rw [left_op, right_op, waiting, imitating, he]
  simp only [At.closed, val_bind, val_map, val_lock]
  refine ((val_yields (yields_mult (G.reads_PL.yields _ _) _ _ _)).trans ((val_yields (yields_draw _ _ _)).trans
    (val_padded d ..))).trans_le ?_
  split_ifs with l
  · obtain ⟨k, e, v⟩ := last l
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((G.sum_op (.close ..) nofun ..).trans ((val_close _ _ e _).trans (val_closed ..)))).symm
    erw [avg_pure, ← v]
    exact le _ _ ⟨_, .inr ⟨l, k, e, rfl⟩⟩
  · rw [val_sample]; exact avg_le_avg fun v _ => le _ _ ⟨v, .inl ⟨l, rfl⟩⟩

def responded (G : Ground C S) (k : Up.Tokens.Kept (Value S)) : Responses := let r := k.y.2.1
  if k.x.exact then raisedAt 0 (k.y.1 + scale k.c ((∑ j ∈ k.x.set \ G.R.bad r, weight k.x.set j * away (G.R.bad r) j) • G.s1))
  else raisedAt k.x.g k.y.1 + fineAt k.x.g (G.summed r k.x (q * 2 ^ k.x.g.val) .response (S.ofZ k.x.set k.y.2.2 (S.ctZ G.T k.c)))
def lastCells (G : Ground C S) (k : Up.Tokens.Kept (Value S)) : List Draws :=
  if k.x.exact then [] else cells (G.R.at k.y.2.1) k.x (.noise .response (5 * 256))
theorem val_responds (k : Up.Tokens.Kept (Value S)) (U z F l) :
    Hop.val G.PH F ((G.code w U).responds k z) l = F (G.responded k) (G.lastCells k ++ l) := by
  simp only [code, box, Held.keeping, real, responded, lastCells]
  split_ifs
  exacts [val_pure .., (val_map ..).trans (val_total ..)]
/-- The reply y passes the test of the member's token. -/
abbrev Passes (G : Ground C S) (a : At S) (W : Content S) (y : ℕ → ZMod 128) : Prop :=
  Accepted #W.task.set (fun i => y i) (G.token a.run a.i #W.task.set)
/-- The state below and the draws read after the test of a reply. -/
def tried (G : Ground C S) (w : World C S) (a : At S) (W : Content S) (y : ℕ → ZMod 128) : Up.Tokens.Tries (Value S) × List Draws :=
  if G.Full w W a.i then (if IsLeast (W.hon G.R : Set Graupel.Party) a.party then
    w.t.clear (W.rid G.N, a.i) a.party (if G.Passes a W y then some 0 else none) else w.t.mark (W.rid G.N, a.i) a.party, w.read)
  else (w.t, (a.run, a.i, .token #W.task.set) :: w.read)
theorem least_min {P : Finset Graupel.Party} {j} (l : IsLeast (P : Set Graupel.Party) j) : P.min.getD 0 = j := by
  have : P.min = (j : WithTop Graupel.Party) :=
    le_antisymm (min_le l.1) (Finset.le_min fun k hk => WithTop.coe_le_coe.2 (l.2 hk))
  rw [this]; rfl
theorem val_tried {y} (h : G.Full w W a.i → ∃ tk, w.t.Tests (W.rid G.N, a.i) a.party ⟨W.task.set, W.hon G.R, tk⟩ ∧
      tk a.party = G.token a.run a.i #W.task.set) (F) :
    Hop.val G.PR F (if ∀ k ∈ W.task.hon G.R, w.content W.toFixed a.i k = some W then
      Tokens.summed W.task (.verdict (W.rid G.N, a.i) a.party y) else
      (fun tk => some (decide (Accepted #W.task.set (fun i => y i) tk))) <$>
        call (Sum.inl (Held.Ask.token a.run a.i #W.task.set))) ((G.κ, G.store w w.t), w.read) =
    F (some (decide (G.Passes a W y))) ((G.κ, G.store w (G.tried w a W y).1), (G.tried w a W y).2) := by
  by_cases f : G.Full w W a.i
  swap; · rw [tried, if_neg f]; exact (congrArg (Hop.val _ _ · _) (if_neg f)).trans ((val_map ..).trans (G.token_op ..))
  obtain ⟨tk, t, e⟩ := h f
  rw [tried, if_pos f]
  refine (congrArg (Hop.val _ _ · _) (if_pos f)).trans ((G.sum_op (.verdict ..) nofun ..).trans ?_)
  by_cases l : IsLeast (W.hon G.R : Set Graupel.Party) a.party
  · rw [serve_least y t l, if_pos l, val_map]
    refine (val_pure ..).trans ?_
    simp only [least_min l, e]
    split_ifs with p <;> simp [p]
  · rw [serve_other y t l, if_neg l, val_pure]; simp only [e]
theorem sim_respond {y} (he : w.e = G.e) (d : w.Due G.R (a.onZ G.T W ρ o ls) a.party)
    (h : G.Full w W a.i → ∃ tk, w.t.Tests (W.rid G.N, a.i) a.party ⟨W.task.set, W.hon G.R, tk⟩ ∧
      tk a.party = G.token a.run a.i #W.task.set)
    (last : G.Passes a W y → w.Last G.R (a.onZ G.T W ρ o ls) a.party → ∃ k z, (G.tried w a W y).1.Responds (W.rid G.N, a.i) k z ∧
      (0, 0, 0, G.responded k) + w.rest G.R (a.onZ G.T W ρ o ls) a.party =
        w.last G.R (a.onZ G.T W ρ o ls) a.party (G.onZ a W o (w.share W.task a.party))) :
    G.Sim w (op (.respond a W ρ o ls y)) fun _ w' => let r := G.tried w a W y
      (¬ G.Passes a W y ∧ w' = { w with t := r.1, read := r.2 }) ∨ G.Passes a W y ∧ ∃ v,
      let s := w.send (a.onZ G.T W ρ o ls) a v (G.onZ a W o (w.share W.task a.party))
      (¬ w.Last G.R (a.onZ G.T W ρ o ls) a.party ∧ w' = { s with t := r.1, read := r.2 }) ∨
        w.Last G.R (a.onZ G.T W ρ o ls) a.party ∧ ∃ k z, r.1.Responds (W.rid G.N, a.i) k z ∧
          w' = { s with t := r.1.set (W.rid G.N, a.i) .over, read := G.lastCells k ++ r.2 } := fun F F' le _ => by
  rw [left_op, right_op, waiting, imitating, he]
  simp only [val_bind]
  refine le_of_le_of_eq ?_ (val_tried h _).symm
  refine ((val_map ..).trans (val_yields (yields_draw _ _ _))).trans_le ?_
  by_cases p : G.Passes a W y
  swap
  · erw [if_neg fun u => p (of_decide_eq_true u), if_neg (by simpa using p), val_pure, val_pure]
    exact le _ _ (.inl ⟨p, rfl⟩)
  erw [if_pos (decide_eq_true p), if_pos (by simpa using p), val_map, val_map]
  have left (F) : Hop.val G.PL F (a.responded G.R G.N G.T G.s1 w.share Middle.draw Middle.pad W ρ o ls) (w.asked, w.memo) =
      Hop.val G.PL (fun u => F u.2.2.2) (a.padded G.N Middle.pad (a.onZ G.T W ρ o ls) (G.onZ a W o (w.share W.task a.party)))
        (w.asked, w.memo) := by
    simp only [At.responded, val_bind, val_dither, onZ]
    split_ifs
    exacts [(val_bind ..).trans ((val_pure ..).trans (val_map ..)),
      (val_bind ..).trans ((val_map ..).trans ((val_noise ..).trans (val_map ..)))]
  refine ((left _).trans (val_padded d ..)).trans_le ?_
  split_ifs with l
  · obtain ⟨k, z, e, v⟩ := last p l
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((G.sum_op (.respond _) nofun ..).trans ((val_respond _ e _).trans (val_responds ..)))).symm
    erw [avg_pure, ← v]
    exact le _ _ (.inr ⟨p, _, .inr ⟨l, k, z, e, rfl⟩⟩)
  · rw [val_sample]; exact avg_le_avg fun v _ => le _ _ (.inr ⟨p, v, .inl ⟨l, rfl⟩⟩)
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
