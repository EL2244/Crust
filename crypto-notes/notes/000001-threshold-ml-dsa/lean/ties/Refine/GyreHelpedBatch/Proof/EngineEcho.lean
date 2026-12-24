import Refine.GyreHelpedBatch.Proof.EngineInv
import Refine.GyreHelpedBatch.Proof.EngineWire
import Refine.GyreHelpedBatch.Proof.EngineLoops
/-! # Echoes and lists, as the specification hears them -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- What a round of a running helper gives. -/
def out (O : Oracles) {g : Geometry} {α : Type} (w : Part g α) (y : Helper g) (b : Bytes) : Except Abort (Bytes × Helper g) :=
  (y.hear O w b).bind fun y' => (y'.toss O w).speak O w
theorem same_after {g : Geometry} (y : Helper g) {l} (h : takesIn l = 0) : Same y (y.after l) :=
  ⟨rfl, rfl, rfl, by simp [Helper.after, takesIn_append, h]⟩
theorem same_heard {g : Geometry} (O) (y : Helper g) (b) {l} (h : takesIn l = 0) : Same y ((y.absorb O b).after l) :=
  ⟨rfl, rfl, rfl, by simp [Helper.after, Helper.absorb, takesIn_append, h]⟩
variable [Wide] [X : Streams] {O : Oracles} (hX : Draws X O) {g : Geometry} {α P : Type} {w : Part g α} {I : shows.Program P}
  {Y : P → α → Prop} {x : engine.Helper P} {y : Helper g} {geo : pack.Geometry}

theorem toss_eq (h : ∀ t k, y.node O w ≠ .coin t k) : y.toss O w = y := by
  unfold Helper.toss
  split
  · exact absurd ‹_› (h _ _)
  · rfl
theorem speak_echo {k} (h : y.node O w = .echo k) :
    y.speak O w = .ok (y.route O w (fun _ => []) (some (y.echoStage (.echo k))), y) := by unfold Helper.speak; rw [h]
theorem speak_list {v k} (h : y.node O w = .list v k) : y.speak O w = .ok (4 :: wire (v.map (·.1)), y) := by
  unfold Helper.speak; rw [h]
theorem hear_list {v : List Fq} {k} (h : y.node O w = .list (v.map (·, g.D₀)) k) (b) : y.hear O w b = match readLists g.M v.length b with
    | some L => if L w.me ≠ v then .error .Echo
      else if ∀ i < v.length, FitsOn univ g.D₀ fun a => (L a).getD i 0 then
        .ok ((y.absorb O b).after [.listed (polysOf g.M v.length L)]) else .error .Fit
    | none => .error .Malformed := by
  unfold Helper.hear
  rw [h]
  simp only [List.length_map, List.map_map, Function.comp_def, List.map_id']
  cases readLists g.M v.length b with
  | none => rfl
  | some L =>
    have : (∀ i < v.length, FitsOn univ ((v.map (·, g.D₀)).getD i (0, 0)).2 fun a => (L a).getD i 0) ↔
        ∀ i < v.length, FitsOn univ g.D₀ fun a => (L a).getD i 0 := forall₂_congr fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    simp only [this]
theorem route_reply (hv : Valid g) {v : Fin g.M → List Fq} {s : ℕ} {e : alloc.vec.Vec (alloc.vec.Vec U32)} {t : alloc.vec.Vec (Array U8 32#usize)}
    (he : Rows e.val (ofFn v)) (hs : ∀ a, Small (v a))
    (ht : Strings t.val (ofFn fun j => if j = w.me then List.replicate 32 0 else y.mac O w w.me j s)) :
    engine.route e.deref t.deref ⦃ r => Sent r (y.route O w v (some s)) ⦄ :=
  route_spec _ _ (by rwa [deref_val]) (by rwa [deref_val]) hv.bounds.2.2.2.1 hs
theorem polysOf_length (M n L) : (polysOf M n L).length = n := by simp [polysOf]
theorem coin_degree : y.coin O .degree = fun c : Fin 16 => O.values (label "degree") [y.dg, three (lastCoin y.view)] c :=
  funext fun c => congrArg (fun f => O.values _ [y.dg, three (((y.view.filterMap f).getLast?).getD [])] c)
    (funext fun i => by cases i <;> rfl)
theorem stage_list {v k} : y.echoStage (α := α) (.echo (.list v k)) = if echoesIn y.view = 1 then 2 ^ 32 - 3 else echoesIn y.view - 1 :=
  congrArg (fun f => if y.view.countP f = 1 then 2 ^ 32 - 3 else y.view.countP f - 1) (funext fun i => by cases i <;> rfl)
theorem small_nil {M : ℕ} (a : Fin M) : Small ((fun _ => []) a : List Fq) := by simp [GyreHelped.Small]
theorem deref_eq {T : Type} (v : alloc.vec.Vec T) : v.deref = v.slice := (Slice.eq_iff _ _).2 (by rw [deref_val]; rfl)
theorem sealed_stage : engine.SEALED_STAGE ⦃ s => s.val = 2 ^ 32 - 2 ⦄ := by
  unfold engine.SEALED_STAGE
  have : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
  step as ⟨s, hs⟩; simp only [U32.rMax] at hs; omega
theorem dealt_stage : engine.DEALT_STAGE ⦃ s => s.val = 2 ^ 32 - 3 ⦄ := by
  unfold engine.DEALT_STAGE
  have : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
  step as ⟨s, hs⟩; simp only [U32.rMax] at hs; omega
theorem last_stage : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]

include hX
/-- An echo with no values. -/
theorem echo_read {k} (hc : Core O w x) (hn : Named y x) (h : y.node O w = .echo k) (hk : ∀ k', k ≠ .take k') (b : Slice U8)
    (hb : Small b.val) (cs : Slice Usize) (hcs : nats cs.val = ofFn (0 : Fin g.M → ℕ)) : x.delivery I b cs ⦃ r => match r with
      | .Err e => out O w y (bytes b.val) = .error e
      | .Ok a => ∀ s : U32, s.val = y.echoStage (.echo k) → x.test_macs I a.2.deref s ⦃ r' => match r' with
        | .Err e => out O w y (bytes b.val) = .error e
        | .Ok _ => out O w y (bytes b.val) = ((y.after [.echoed]).toss O w).speak O w ⦄ ⦄ := by
  have e : y.hear O w (bytes b.val) = match readDelivery (0 : Fin g.M → ℕ) (bytes b.val) with
      | some (_, t) => if ∀ i, i ≠ w.me → t i = y.mac O w i w.me (y.echoStage (.echo k)) then .ok (y.after [.echoed]) else .error .Echo
      | none => .error .Malformed := by
    unfold Helper.hear
    rw [h]
    cases k <;> first | exact absurd rfl (hk _) | rfl
  refine WP.spec_mono (delivery_spec I x b cs hc.m hc.valid.bounds.2.2.2.1 hcs (by simp) hb) fun r hr => ?_
  unfold out
  rw [e]
  cases hd : readDelivery (0 : Fin g.M → ℕ) (bytes b.val) with
  | none =>
    rw [hd] at hr
    cases r with
    | Ok a => exact hr.elim
    | Err e' => obtain rfl : e' = .Malformed := hr; rfl
  | some vt =>
    rw [hd] at hr
    cases r with
    | Err e' => exact hr.elim
    | Ok a =>
      intro s hs
      refine WP.spec_mono (test_macs_spec I hX x a.2.deref s hc hn (by rw [deref_val]; exact hr.2)) fun r' hr' => ?_
      rw [hr', hs]
      simp only []
      split_ifs <;> rfl

end Refine.GyreHelpedBatch
