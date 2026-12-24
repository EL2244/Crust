import Moulin.Proof.Majority.String.AfterCarry
import Moulin.Proof.Majority.Text.FitUnmoved
open Common.Hop Moulin.Engine MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (M draws)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.SeedLayer (pulled Narrow)
open MoulinUnaided.Whole.CheckLayer (Log Notes padded)
open MoulinUnaided.Whole.PadLayer (Tb setCoins)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α ι Y : Type} (last : α → Box.State G → X Bool)

theorem narrow : Narrow (bound false last) := fun v k k' e z h => by
  have : only e.t.old k = only e.t.old k' := funext fun j => by
    unfold only
    split_ifs with c
    exacts [h j c, rfl]
  exact congrArg (fun o => (fun r : _ × PadLayer.State G => (r.1, if r.1.isSome then z.1 ++ [(e.t.old, o)] else z.1, z.2.1, z.2.2.1, r.2)) <$>
    PadLayer.enter false v e z.2.2.2) this
theorem boxed_profile : (bound false last).ideal.Profile (Ask.isOra ·.1) (fun _ => false) fun _ => 1 := by
  rintro ⟨⟨x, hx⟩ | _ | _, i⟩ s h <;> try cases h
  cases x <;> try cases h
  exact ⟨.ask (.inr _) fun r => .ret ((r, none), []), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
variable (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y)
theorem unread : Maj.Unread (pulled (bound false last) ring k) := fun v z e e' h1 h0 h2 h3 => by
  have h : PadLayer.enter false v.1 e z.2.2.2.2 = PadLayer.enter false v.1 e' z.2.2.2.2 := by
    simp only [PadLayer.enter, Bool.false_eq_true, if_false, h1, enter_batch v.1 z.2.2.2.2.w.1 e e' h1 h0 h2 h3]
  show _ <$> _ <$> PadLayer.enter false v.1 e z.2.2.2.2 = _ <$> _ <$> PadLayer.enter false v.1 e' z.2.2.2.2
  rw [h, h1]
theorem host_box (K) (x : Join.Ask G) (hx : ∀ y, x ≠ .up y) (z : CheckLayer.Log G × Notes G × PadLayer.State G) :
    host 0 K true CheckLayer.padded x z = (fun r => ((r.1, []), z.1, z.2.1, r.2)) <$> PadLayer.answer x z.2.2 := by
  rcases x with y | _ | _
  · exact absurd rfl (hx y)
  all_goals
    show _ <$> ((_ <$> PadLayer.answer _ _) >>= _) = _
    rw [bind_map_left, _root_.map_bind, ← bind_pure_comp]; rfl
theorem host_coins (K) (y) (z : CheckLayer.Log G × Notes G × PadLayer.State G) (c) : host 0 K true CheckLayer.padded (.up y) (z.1, z.2.1, setCoins z.2.2 c) =
    (fun r => (r.1, r.2.1, r.2.2.1, setCoins r.2.2.2 c)) <$> host 0 K true CheckLayer.padded (.up y) z := by
  rw [host, host, serve_coins _ (only_layer 0 y z.1), Functor.map_map, Functor.map_map]
theorem maps {β γ δ δ' : Type} {p : X γ} {q : X β} {f : δ → δ'} {g : γ → δ} {h : β → γ} {k : β → δ'} (e : p = h <$> q)
    (hk : ∀ b, f (g (h b)) = k b) : f <$> g <$> p = k <$> q := by
  rw [e, Functor.map_map, Functor.map_map]; exact congrArg (· <$> q) (funext hk)
theorem lawful (hG : G.Ok) (hP : ∀ t, t.Ok → (placing (kindOf (G := eng G) t)).Ok (kindOf t)) :
    (pulled (bound false last) ring k).IdealRules (layoutOf placing G.cls) := by
  let S := Y × Post G
  let V := pulled (bound false last) ring k
  let grow (w : S × Tb) (P : Finset (Box.Party G)) (i : ι) (r : Option (Box.Party G → Option Long)) :=
    if r.isSome then w.1.2.1 ++ [(P, only P (ring w.1.1 i).1)] else w.1.2.1
  let out {β : Type} (w : S × Tb) (φ : β → Rings G (ComKeys (eng G))) (r : β × PadLayer.State G × Tb) : β × S × Tb :=
    (r.1, (w.1.1, φ r.1, w.1.2.2.1, w.1.2.2.2.1, r.2.1), r.2.2)
  have st {β : Type} (p : X (β × S)) (T) : distM 0 (V.step p T) = (lazyT Ora.law p T).map fun r => (r.1.1, r.1.2, r.2) :=
    Bridge.lawM_ofLaw _ _
  have ent (v e) (w : S × Tb) : distM 0 (V.upper.enter v e w) =
      (PadLayer.law (PadLayer.enter false v.1 e w.1.2.2.2.2) w.2).map (out w (grow w e.t.old v.2)) :=
    (st _ _).trans (by
      rw [PadLayer.law, PMF.map_comp]
      exact (congrArg (fun p => PMF.map _ (lazyT _ p _)) (Functor.map_map ..)).trans
        ((congrArg _ (lazyT_map ..)).trans (PMF.map_comp ..)))
  have box (x : Join.Ask G) (i) (w : S × Tb) (φ) (e : V.answer (x, i) w.1 = (fun r => ((r.1, []), w.1.1, φ r.1, w.1.2.2.1,
      w.1.2.2.2.1, r.2)) <$> PadLayer.answer x w.1.2.2.2.2) :
      distM 0 ((Coin.Prog.ask (x, i) (.ret ·.1)).serve V.upper.answer w) =
        (PadLayer.law (PadLayer.answer x w.1.2.2.2.2) w.2).map (out w φ) := by
    refine (lawM_bind _ _ _).trans ?_
    refine (congrArg (PMF.bind · _) ((st _ _).trans ((congrArg (fun p => PMF.map _ (lazyT _ p _)) e).trans
      ((congrArg _ (lazyT_map ..)).trans (PMF.map_comp ..))))).trans ((PMF.bind_map ..).trans ?_)
    rw [PadLayer.law, PMF.map_comp]; rfl
  have coin (ρ v) (w : S × Tb) := box (.coin ρ v) none w (fun _ => w.1.2.1)
    (maps (host_box _ (.coin ρ v) nofun w.1.2.2) fun _ => rfl)
  have gate (v : Dig × ι) (a u o) (w : S × Tb) := box (.gate v.1 a u o) (some v.2) w (grow w a.t.old v.2)
    (maps (host_box _ (.gate v.1 a u o) nofun w.1.2.2) fun _ => rfl)
  refine ⟨(·.2.2.2.2.w.2), fun z c => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, setCoins z.2.2.2.2 c), fun t z => Takes t z.2.2.2.2.w.1,
    ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩, fun r hr => ?_, ?_, fun v e w c => ?_, fun v e w => ⟨fun h => ?_, fun h r hr => ?_⟩,
      fun ρ v w => (coin ρ v w).trans ?_, fun v a u o w h1 h2 h3 h4 h5 h6 => (gate v a u o w).trans ?_,
      fun v a u o w h => (gate v a u o w).trans ?_, fun v w e e' h1 h2 h3 h4 => ?_⟩, fun _ _ _ => rfl⟩
  · rw [show distM 0 V.upper.init = _ from st _ _] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact mem_of_leaves (P := fun r : _ × S => r.2.2.2.2.2.w.2 = []) (leaves_bind (p := draws k)
      (leaves_true _) fun _ _ => by exact rfl) _ _ hy
  · rintro ⟨_, i⟩ w c ⟨y, rfl⟩
    have e : V.answer (.up y, i) (w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2.1, setCoins w.1.2.2.2.2 c) =
        (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, setCoins r.2.2.2.2.2 c)) <$> V.answer (.up y, i) w.1 :=
      (maps (host_coins _ y w.1.2.2 c) fun _ => rfl).trans
        (Eq.symm (maps (p := _ <$> host 0 _ true CheckLayer.padded (.up y) w.1.2.2) rfl fun _ => by rfl))
    refine (st _ _).trans (Eq.trans ?_ (congrArg _ (st _ _)).symm)
    refine (congrArg (fun p => PMF.map _ (lazyT _ p _)) e).trans ((congrArg _ (lazyT_map ..)).trans
      ((PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_comp ..).symm)))
    rfl
  · refine (ent ..).trans (Eq.trans ?_ (congrArg _ (ent ..)).symm)
    refine (congrArg _ (law_coins (enter_coins v.1 _ e c) _)).trans ((PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_comp ..).symm))
    rfl
  · exact (ent ..).trans ((congrArg _ (law_no v.1 _ _ e h)).trans (PMF.pure_map ..))
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (ent v e w ▸ hr :)
    exact law_some v.1 _ _ e h y hy
  · rw [law_coin]
    split_ifs
    exacts [PMF.map_comp .., PMF.pure_map ..]
  · refine Eq.trans ?_ (congrArg _ (funext fun u' => ent v (a.entry u' o) w)).symm
    refine Eq.trans (congrArg _ ?_) (PMF.map_bind ..)
    by_cases ht : Takes a.t w.1.2.2.2.2.w.1
    · have hp : Passed G placing a u o := ⟨hG, hP _ h2.2.1, h1, h2, h4, h5⟩
      refine law_gate v.1 _ w.2 ?_
      cases hk : a.t.kind with
      | make ρ => exact gate_make _ _ _ hp h3 ht keygenOnEngine hk h6
      | batch P home no K => exact gate_batch _ _ _ hp h3 ht batchOnEngine hk
      | hand P home no ρ => exact gate_hand _ _ _ hp h3 ht reshareOnEngine hk h6
    · exact (law_refused v.1 _ _ a u o ht).trans
        ((congrArg _ (funext fun u' => law_no v.1 _ w.2 (a.entry u' o) ht)).trans (PMF.bind_const _ _)).symm
  · rw [law_refused v.1 _ _ a u o h, PMF.pure_map]; rfl
  · have h : PadLayer.enter false v.1 e w.1.2.2.2.2 = PadLayer.enter false v.1 e' w.1.2.2.2.2 := by
      rw [PadLayer.enter, PadLayer.enter, enter_honest v.1 _ e e' h1 h2 h3 h4, h1]; rfl
    refine congrArg (V.step · w.2) ?_
    show _ <$> _ <$> PadLayer.enter false v.1 e w.1.2.2.2.2 = _ <$> _ <$> PadLayer.enter false v.1 e' w.1.2.2.2.2
    rw [h, h1]
theorem carried : Carried := fun _ _ last => ⟨alike last, narrow last, boxed_profile last,
  fun _ _ ring k => ⟨unread last ring k, lawful last ring k⟩⟩
end MoulinUnaided.Whole.CheckKeys
