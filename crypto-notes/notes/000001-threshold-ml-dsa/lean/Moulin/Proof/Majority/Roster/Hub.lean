import Moulin.Proof.Majority.Roster.HubMarks
import Moulin.Proof.Majority.String.AfterLaw
import MoulinUnaided.Whole.Commit.Relaxed
open Moulin.Engine MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (M draws Fair)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open Moulin.Engine.Maj (cleaned Relaxed)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.CheckLayer (Low Log Notes padded Only)
open MoulinUnaided.Whole.PadLayer (Tb setCoins)
open MoulinUnaided.Whole.CheckKeys.Marks (setF)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α γ ι Y : Type} {K : ℕ → ComKeys (eng G)}

def wipe (z : PadLayer.State G) : PadLayer.State G := { z with w := (setF [] z.w.1, []) }
theorem answer_wipe (x : {x : Call G // Outer x}) (z : PadLayer.State G) :
    PadLayer.answer (.up x) (wipe z) = (fun o => (o.1, wipe o.2)) <$> PadLayer.answer (.up x) z := by
  have st (x : Call G) (r : Option Msg × Box.State G) : (wipe z).stepped x (r.1, setF [] r.2, []) =
      (fun o => (o.1, wipe o.2)) <$> z.stepped x (r.1, r.2, z.w.2) := by
    unfold State.stepped
    dsimp only
    rw [show trip x r.1 (setF [] r.2) = trip x r.1 r.2 from rfl]
    cases trip x r.1 r.2 <;> rfl
  obtain ⟨x, h⟩ := x
  have e : Box.answer x (wipe z).w.1 = _ := Marks.blind_outer [] z.w.1 x h
  cases x
  case net | turn => simp only [PadLayer.answer, Join.answer, e, bind_map_left, _root_.map_bind]; exact bind_congr fun r => st _ r
  case unpad => rfl
  all_goals simp only [PadLayer.answer, Join.answer, e, Functor.map_map]; rfl
theorem gated_wipe (z : PadLayer.State G) (t) (r : Firsts G × Box.State G) (c) :
    (fun o => (o.1, wipe o.2)) <$> z.final false t (r.1, r.2, c) = z.final false t (r.1, setF [] r.2, []) := by
  unfold State.final
  rcases r.1 with _ | f <;> rfl
theorem enter_wipe (v e) (z : PadLayer.State G) :
    (fun o => (o.1, wipe o.2)) <$> PadLayer.enter false v e (wipe z) = (fun o => (o.1, wipe o.2)) <$> PadLayer.enter false v e z := by
  have one (y : PadLayer.State G) : (fun o => (o.1, wipe o.2)) <$> PadLayer.enter false v e y =
      (fun o => (o.1, setF [] o.2)) <$> Join.enter v e y.w.1 >>= fun r => y.final false e.t (r.1, r.2, []) := by
    simp only [PadLayer.enter, _root_.map_bind, bind_map_left]; exact bind_congr fun r => gated_wipe y e.t r _
  rw [one, one]
  exact congrArg (· >>= _) (Marks.enter_marks [] z.w.1 v e)
theorem gate_wipe (v a u out) (z : PadLayer.State G) (c) : (fun o => (o.1, wipe o.2)) <$> PadLayer.answer (.gate v a u out) z =
    (fun o => (o.1, wipe o.2)) <$> PadLayer.answer (.gate v a u out) (setCoins z c) := by
  have one (y : PadLayer.State G) : (fun o => (o.1, wipe o.2)) <$> PadLayer.answer (.gate v a u out) y =
      (fun o => (o.1, setF [] o.2.1)) <$> Join.answer (.gate v a u out) y.w >>= fun r => y.final false a.t (r.1, r.2, []) := by
    simp only [PadLayer.answer, _root_.map_bind, bind_map_left]; exact bind_congr fun r => gated_wipe y a.t (r.1, r.2.1) _
  rw [one, one]
  exact congrArg (· >>= _) (Marks.gate_marks z.w.1 v a u out _ _)
theorem law_wipe {β : Type} {p p' : X (β × PadLayer.State G)} (h : (fun o => (o.1, wipe o.2)) <$> p = (fun o => (o.1, wipe o.2)) <$> p') (T)
    {δ : Type} (f : β × PadLayer.State G × Tb → δ) :
    (PadLayer.law p T).map (fun r => f (r.1, wipe r.2.1, r.2.2)) = (PadLayer.law p' T).map fun r => f (r.1, wipe r.2.1, r.2.2) := by
  have one (q : X (β × PadLayer.State G)) : (PadLayer.law q T).map (fun r => f (r.1, wipe r.2.1, r.2.2)) =
      (PadLayer.law ((fun o => (o.1, wipe o.2)) <$> q) T).map f := by
    rw [PadLayer.law, PadLayer.law, lazyT_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  rw [one, one, h]

theorem serve_wipe (p : Prog (CheckLayer.Low G) Low.Reply γ) (hp : Only (fun | .pass x => ∃ y, x = .up y | _ => True) p) (n : Notes G)
    (z : PadLayer.State G) : p.serve (commits K true CheckLayer.padded) (n, wipe z) =
      (fun o => (o.1, o.2.1, wipe o.2.2)) <$> p.serve (commits K true CheckLayer.padded) (n, z) := by
  induction p generalizing n z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b) n z)
  | ask x k ih =>
    have e : commits K true CheckLayer.padded x (n, wipe z) = (fun o => (o.1, o.2.1, wipe o.2.2)) <$> commits K true CheckLayer.padded x (n, z) := by
      cases x with
      | pass y =>
        obtain ⟨y, rfl⟩ := hp.1
        show _ <$> PadLayer.answer (.up y) (wipe z) = _ <$> _ <$> PadLayer.answer (.up y) z
        rw [answer_wipe, Functor.map_map, Functor.map_map]
      | waive r j l =>
        have : waived (setF [] z.w.1) r j l = setF [] (waived z.w.1 r j l) := by unfold waived; dsimp only; split <;> rfl
        exact congrArg (fun s => pure ((), n, ({ z with w := (s, []) } : PadLayer.State G))) this
      | _ => rfl
    show commits K true CheckLayer.padded x _ >>= _ = _ <$> (commits K true CheckLayer.padded x _ >>= _)
    rw [e, bind_map_left, _root_.map_bind]
    exact bind_congr fun o => ih o.1 (hp.2 _) o.2.1 o.2.2
theorem host_wipe (K) (y) (z : CheckLayer.Log G × Notes G × PadLayer.State G) : host 0 K true CheckLayer.padded (.up y) (z.1, z.2.1, wipe z.2.2) =
    (fun r => (r.1, r.2.1, r.2.2.1, wipe r.2.2.2)) <$> host 0 K true CheckLayer.padded (.up y) z := by
  rw [host, host, serve_wipe _ (only_layer 0 y z.1), Functor.map_map, Functor.map_map]

variable (last : α → Box.State G → X Bool) (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)
theorem relaxed (hG : G.Ok) (hl : Unmarked last) (hP : ∀ t, t.Ok → (placing (kindOf (G := eng G) t)).Ok (kindOf t)) :
    Relaxed (pulled (bound false last) ring k) (layoutOf placing G.cls) False := by
  let S := Y × Post G
  let V := pulled (bound false last) ring k
  let grow (w : S × Tb) (P : Finset (Box.Party G)) (i : ι) (r : Option (Box.Party G → Option Long)) :=
    if r.isSome then w.1.2.1 ++ [(P, only P (ring w.1.1 i).1)] else w.1.2.1
  let out {β : Type} (w : S × Tb) (φ : β → Rings G (ComKeys (eng G))) (r : β × PadLayer.State G × Tb) : β × S × Tb :=
    (r.1, (w.1.1, φ r.1, w.1.2.2.1, w.1.2.2.2.1, r.2.1), r.2.2)
  let clean (z : S) : S := (z.1, z.2.1, z.2.2.1, z.2.2.2.1, wipe z.2.2.2.2)
  have st {β : Type} (p : X (β × S)) (T) : distM 0 (V.step p T) = (lazyT Ora.law p T).map fun r => (r.1.1, r.1.2, r.2) :=
    Bridge.lawM_ofLaw _ _
  have ent (v e) (w : S × Tb) : distM 0 (V.upper.enter v e w) =
      (PadLayer.law (PadLayer.enter false v.1 e w.1.2.2.2.2) w.2).map (out w (grow w e.t.old v.2)) :=
    (st _ _).trans (by
      rw [PadLayer.law, PMF.map_comp]
      exact (congrArg (fun p => PMF.map _ (lazyT _ p _)) (Functor.map_map ..)).trans
        ((congrArg _ (lazyT_map ..)).trans (PMF.map_comp ..)))
  have ent' (v e) (w : S × Tb) : cleaned 0 (fun w : S × Tb => (clean w.1, w.2)) (V.upper.enter v e w) =
      (PadLayer.law (PadLayer.enter false v.1 e w.1.2.2.2.2) w.2).map fun r => out w (grow w e.t.old v.2) (r.1, wipe r.2.1, r.2.2) :=
    (congrArg (PMF.map _) (ent v e w)).trans (PMF.map_comp ..)
  have gate (v : Dig × ι) (a u o) (w : S × Tb) : cleaned 0 (fun w : S × Tb => (clean w.1, w.2))
      ((Coin.Prog.ask (Ask.gate v.1 a u o, some v.2) (.ret ·.1)).serve V.upper.answer w) =
      (PadLayer.law (PadLayer.answer (.gate v.1 a u o) w.1.2.2.2.2) w.2).map fun r => out w (grow w a.t.old v.2) (r.1, wipe r.2.1, r.2.2) := by
    have e : V.answer (.gate v.1 a u o, some v.2) w.1 = (fun r => ((r.1, []), w.1.1, grow w a.t.old v.2 r.1, w.1.2.2.1,
      w.1.2.2.2.1, r.2)) <$> PadLayer.answer (.gate v.1 a u o) w.1.2.2.2.2 := maps (host_box _ (.gate v.1 a u o) nofun w.1.2.2) fun _ => rfl
    refine (congrArg (PMF.map _) ((lawM_bind _ _ _).trans ((congrArg (PMF.bind · _) ((st _ _).trans
      ((congrArg (fun p => PMF.map _ (lazyT _ p _)) e).trans ((congrArg _ (lazyT_map ..)).trans (PMF.map_comp ..))))).trans
      (PMF.bind_map ..)))).trans ?_
    rw [PadLayer.law, PMF.map_comp, PMF.map_bind]
    exact congrArg _ (funext fun _ => PMF.pure_map ..)
  refine ⟨clean, fun t z => Takes t z.2.2.2.2.w.1, ⟨fun w => ⟨rfl, fun t => ?_⟩, ?_, fun v e w => ?_, fun v e w => ⟨fun h => ?_, fun h r hr => ?_⟩,
    fun v a u o w h1 h2 h3 h4 h5 => (gate v a u o w).trans ?_, fun v a u o w h => (gate v a u o w).trans ?_,
    fun v w e e' h1 h2 h3 h4 => ?_⟩, fun a w => hl a w.2.2.2.2.w.1 _ [], False.elim⟩
  · exact Iff.rfl
  · rintro ⟨_, i⟩ w ⟨y, rfl⟩
    have e : V.answer (.up y, i) (clean w.1) = (fun r => (r.1, clean r.2)) <$> V.answer (.up y, i) w.1 :=
      (maps (host_wipe _ y w.1.2.2) fun _ => rfl).trans
        (Eq.symm (maps (p := _ <$> host 0 _ true CheckLayer.padded (.up y) w.1.2.2) rfl fun _ => by rfl))
    refine (congrArg (PMF.map _) (st _ _)).trans (Eq.trans ?_ (congrArg (PMF.map _) (st _ _)).symm)
    refine Eq.trans ?_ (congrArg (fun p => PMF.map _ (PMF.map _ (lazyT _ p _))) e).symm
    exact (PMF.map_comp ..).trans (Eq.symm ((congrArg (fun q => PMF.map _ (PMF.map _ q)) (lazyT_map ..)).trans
      ((congrArg _ (PMF.map_comp ..)).trans (PMF.map_comp ..))))
  · exact (ent' ..).trans (Eq.trans (law_wipe (enter_wipe v.1 e _).symm _ _) (ent' v e (clean w.1, w.2)).symm)
  · exact (ent ..).trans ((congrArg _ (law_no v.1 _ _ e h)).trans (PMF.pure_map ..))
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (ent v e w ▸ hr :)
    exact law_some v.1 _ _ e h y hy
  · let c : Tossed (eng G) := [(a.t.to.getD 0, a.points u, a.last.g)]
    have h6 : ∀ ρ ∈ a.t.to, Fair c ρ a.last.g (a.points u) := fun ρ hρ =>
      ⟨_, List.mem_singleton.2 (by rw [show a.t.to = some ρ from hρ]; rfl), rfl, fun _ _ => rfl⟩
    let z := setCoins w.1.2.2.2.2 c
    refine (law_wipe (gate_wipe v.1 a u o _ c) _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (funext fun u' => ent' v (a.entry u' o) w)).symm
    have all : PadLayer.law (PadLayer.answer (.gate v.1 a u o) z) w.2 = (Common.given prior (a.Agrees u)).bind
        fun u' => PadLayer.law (PadLayer.enter false v.1 (a.entry u' o) z) w.2 := by
      by_cases ht : Takes a.t z.w.1
      · have hp : Passed G placing a u o := ⟨hG, hP _ h2.2.1, h1, h2, h4, h5⟩
        refine law_gate v.1 _ w.2 ?_
        cases hk : a.t.kind with
        | make ρ => exact gate_make _ _ _ hp h3 ht keygenOnEngine hk h6
        | batch P home no K => exact gate_batch _ _ _ hp h3 ht batchOnEngine hk
        | hand P home no ρ => exact gate_hand _ _ _ hp h3 ht reshareOnEngine hk h6
      · exact (law_refused v.1 _ _ a u o ht).trans
          ((congrArg _ (funext fun u' => law_no v.1 _ w.2 (a.entry u' o) ht)).trans (PMF.bind_const _ _)).symm
    rw [all, PMF.map_bind]
    refine congrArg _ (funext fun u' => ?_)
    exact (congrArg _ (law_coins (enter_coins v.1 _ (a.entry u' o) c) _)).trans (PMF.map_comp ..)
  · rw [law_refused v.1 _ _ a u o h, PMF.pure_map]; rfl
  · have h : PadLayer.enter false v.1 e w.1.2.2.2.2 = PadLayer.enter false v.1 e' w.1.2.2.2.2 := by
      rw [PadLayer.enter, PadLayer.enter, enter_honest v.1 _ e e' h1 h2 h3 h4, h1]; rfl
    refine congrArg (V.step · w.2) ?_
    show _ <$> _ <$> PadLayer.enter false v.1 e w.1.2.2.2.2 = _ <$> _ <$> PadLayer.enter false v.1 e' w.1.2.2.2.2
    rw [h, h1]
theorem relaxes : Relaxes := ⟨fun _ _ _ _ last ring k => relaxed last ring k, fun _ =>
  ⟨fun b _ _ _ => by cases b <;> rfl, fun b _ _ _ => by cases b <;> rfl, fun b _ _ _ => by cases b <;> rfl⟩⟩
end MoulinUnaided.Whole.CheckKeys
