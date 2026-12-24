import Common.Hops.Proof.LawVia
import MoulinUnaided.Proof.Whole.Flat.BookBase
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Common)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell)
open MoulinUnaided.Engine.Shared.Sides (heads act retask pass Wider Audits)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open MoulinUnaided.Whole.Parts (rules)
variable {G : Box.Setup} (l : Places) (g : Table G) (nb : ℕ)

theorem step_up (strict : Bool) (y : Call G) (h : Outer y) (z : St G) : step l g nb strict (up y h) z =
    (later g.ora y h z.2.2).map fun r => ((some r.1, []), z.1, z.2.1, r.2) := by
  have e : act (F := Lower G) (rules G nb) noStr (.base (.up ⟨y, h⟩, none)) z.2.1 =
    (fun r => (some r, z.2.1)) <$> Coin.call (Top.base (F := Lower G) (.up ⟨y, h⟩, none)) := if_pos ⟨_, rfl⟩
  refine (congrArg (PMF.map _) ((law_map ..).trans (congrArg (PMF.map _) ((law_call ..).trans (cell_mid ..))))).trans ?_
  rw [e]
  erw [PMF.map_comp, PMF.map_comp]
  refine (congrArg (PMF.map _) (Hop.fixed_map g.ora (fun r => ((some r.1, z.2.1), r.2)) ((post G).answer (.up ⟨y, h⟩, none) z.2.2))).trans ?_
  exact PMF.map_comp ..
variable {l g nb} {x : Fin 128} {idle : Box.Party G × Moulin.Engine.Task (eng G)}
theorem keeps_free {y : Ask G} (o : Reply y) (e : ∀ strict z, step l g nb strict y z = .pure (o, z))
    (r : ∀ m, route l idle x y m = (·, m) <$> send true y) : Stays l x g nb idle y := fun z ⟨m, t⟩ h => by
  rw [both_send l g nb x idle _ (r m), e, e, PMF.pure_map, update_eq_self]
  exact .pure ⟨rfl, h⟩
theorem law_view (L : Looks) (s : Bool) (t : Bool → St G) : lawWith (sides l g nb) (view s) t = .pure ((seven (t s).2.2).look, t) := by
  refine (law_map ..).trans ?_
  rw [law_send, step_up l g nb false .look trivial, L.1, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  exact congrArg (fun v => PMF.pure (_, v)) (update_eq_self s t)
theorem law_after (L : Looks) (m : Marks G) (s r relay y h) (t : Bool → St G) : lawWith (sides l g nb) (after m s r relay (up y h)) t =
    (later g.ora y h (t s).2.2).map fun o => (((some o.1, []), m.logged s r relay (seven o.2).tags), update t s ((t s).1, (t s).2.1, o.2)) := by
  refine (law_bind ..).trans ?_
  rw [law_send, step_up, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun o => (law_bind ..).trans ?_)
  rw [law_view L, PMF.pure_bind, law_pure]
  simp only [comp, update_self]; rfl
theorem Rel.post {z : St G} {m m' : Marks G} {t} (h : Rel l x z (m, t)) (s : Bool) {p p'} (hg : m'.gates = m.gates) (hr : m'.runs = m.runs)
    (hp : Later x m' p (update (fun s => (t s).2.2) s p')) : Rel l x (z.1, z.2.1, p) (m', update t s ((t s).1, (t s).2.1, p')) :=
  h.under s (w := (z.2.1, p)) (v := ((t s).2.1, p')) hg hr hp (by rw [update_eq_self]; exact h.world) rfl
theorem route_wave (idle : Box.Party G × Moulin.Engine.Task (eng G)) (r j y h) (m : Marks G) : route l idle x (up (.net r j y) h) m =
    if ∃ n ∈ m.gs.tries r j y, G.N < m.met + n then pure ((some ((none, none), []), []), m) else
      (fun o => (o.1, if o.1.1.any (·.1.1.isSome) then (m.gs.tries r j y).elim o.2 fun n =>
        { o.2 with waves := o.2.waves ++ [(m.gs.side r, r)], met := o.2.met + n } else o.2)) <$>
        after m (m.gs.side r) r false (up (.net (m.gs.rank r) j y) h) := by cases y <;> rfl
theorem keeps_net (nets : Nets) (L : Looks) (r j y) : Stays l x g nb idle (up (.net r j y) trivial) := fun z ⟨m, t⟩ R => by
  obtain ⟨full, go⟩ := nets G g.ora x m _ _ R.later r j y
  rw [both_eq, route_wave idle r j y trivial m, step_up l g nb true (.net r j y) trivial]
  split_ifs with c
  · rw [full c, law_pure, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, R⟩
  · rw [law_map, law_after L m _ r false (.net (m.gs.rank r) j y) trivial t, PMF.map_comp, PMF.map_comp]
    refine (go c).map fun o o' ⟨e, k⟩ => ⟨congrArg (fun v => (some v, [])) e, ?_⟩
    refine R.post _ ?_ ?_ (by rw [e] at k; exact k) <;>
      (dsimp only [comp]; split_ifs <;> [cases m.gs.tries r j y <;> rfl; rfl])
theorem keeps_relay (relays : Relays) (L : Looks) (r j y) : Stays l x g nb idle (up (.relay r j y) trivial) := fun z ⟨m, t⟩ R => by
  have e : route l idle x (up (.relay r j y) trivial) m = after m (m.gs.side r) r true (up (.relay (m.gs.rank r) j y) trivial) := rfl
  rw [both_eq, e, step_up l g nb true (.relay r j y) trivial, law_after L m _ r true (.relay (m.gs.rank r) j y) trivial t, PMF.map_comp]
  exact (relays G g.ora x m _ _ R.later r j y).map fun o o' ⟨e, k⟩ => ⟨congrArg (fun v => (some v, [])) e, R.post _ rfl rfl k⟩
theorem keeps_turn (turns : Turns) (L : Looks) (c y) : Stays l x g nb idle (up (.turn c y) trivial) := fun z ⟨m, t⟩ R => by
  have e : route l idle x (up (.turn c y) trivial) m = after m (m.waves.getD c (false, 0)).1 (m.waves.getD c (false, 0)).2 false
    (up (.turn (rank (m.waves.map (·.1)) c) y) trivial) := rfl
  rw [both_eq, e, step_up l g nb true (.turn c y) trivial, law_after L m _ _ false (.turn (rank (m.waves.map (·.1)) c) y) trivial t, PMF.map_comp]
  exact (turns G g.ora x m _ _ R.later c y).map fun o o' ⟨e, k⟩ => ⟨congrArg (fun v => (some v, [])) e, R.post _ rfl rfl k⟩
theorem keeps_look (L : Looks) : Stays l x g nb idle (up .look trivial) := fun z ⟨m, t⟩ R => by
  rw [both_eq, step_up l g nb true .look trivial, L.1, PMF.pure_map]
  have e : lawWith (sides l g nb) (route l idle x (up .look trivial) m) t = .pure (((some (((seven z.2.2).look, none), []), []), m), t) := by
    refine (law_bind ..).trans ?_
    rw [law_view L, PMF.pure_bind]
    refine (law_bind ..).trans ?_
    rw [law_view L, PMF.pure_bind, law_pure, L.2 G g.ora x m _ _ R.later]
    have e (s) : (if s = true then (seven (t true).2.2).look else (seven (t false).2.2).look) = (seven (t s).2.2).look := by cases s <;> rfl
    simp only [e]; rfl
  rw [e, PMF.pure_map]
  exact .pure ⟨rfl, R⟩
theorem step_inner {y : Join.Ask G} (n : ¬ ∃ y', y = .up y') (strict z) :
    step l g nb strict (.move (.base (.inl y))) z = .pure ((none, []), z) := by
  refine (congrArg (PMF.map _) ((law_map ..).trans (congrArg (PMF.map _) ((law_call ..).trans
    (cell_move g nb (y := .base (y, none)) (a := (none, z.2.1)) (if_neg n)))))).trans ?_
  rw [PMF.pure_map, PMF.pure_map]
theorem simBase (nets : Nets) (relays : Relays) (turns : Turns) (L : Looks) : SimBase := fun G l x g nb idle _ => by
  refine ⟨fun y => ?_, fun e d => keeps_free (none, []) (fun _ _ => PMF.pure_map ..) fun _ => rfl,
    fun p => keeps_free (g (.inr (.inl p))) (fun _ _ => (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)) fun _ => rfl⟩
  rcases y with (⟨y, h⟩ | _ | _) | s
  case inl.coin => exact keeps_free (none, []) (step_inner nofun) fun _ => rfl
  case inl.gate => exact keeps_free (none, []) (step_inner nofun) fun _ => rfl
  case inr =>
    exact keeps_free (some (g (.inr (.inr s))), []) (fun _ _ => (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)) fun _ => rfl
  cases y with
  | ora o => exact keeps_free (some ((g.ora o, none), []), []) (fun _ _ => (step_up ..).trans (PMF.pure_map ..)) fun _ => rfl
  | unpad c => exact keeps_free (some ((none, none), []), []) (fun _ _ => (step_up ..).trans (PMF.pure_map ..)) fun _ => rfl
  | net r j y => exact keeps_net nets L r j y
  | relay r j y => exact keeps_relay relays L r j y
  | turn c y => exact keeps_turn turns L c y
  | look => exact keeps_look L
  | _ => exact h.elim
end MoulinUnaided.Whole.Marking.Spot
