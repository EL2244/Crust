import Refine.GyreHelpedBatch.Proof.ServiceBase
/-! # The three steps against the service -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Rust Classical Finset Common Common.Channels Refine.GyreHelped _root_.GyreHelped.Links
open gyre_helped.wire (Abort)
open List (ofFn)
namespace Service
variable {O : Oracles} {K : Kem} {N : Net} {S : ℕ} {w : Scene K.capsule N S} {r : N.R} {σ : Fin S} {a : N.P} {y : Linking}
  {b : Net.Ends N K.capsule} {l : List N.R}

theorem first_holds (h : w.Is O r σ a y) : StepOne O w r σ a y b l := by
  intro hb hs ha true out y' e
  unfold Linking.first at e
  simp only [] at e
  split_ifs at e with all
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  let c (p : N.P) := closed O K y 0 (y.keys (w.num p)) (w.num p)
  let sent (p : N.P) : Option (Bytes × Key) := if p ∈ N.members.erase a then some (c p) else none
  refine ⟨redraw w σ false a (· ∈ N.members.erase a) c, K.key y.fresh, fun p => (sent p).map (·.1), sent,
    redraws fun p hp g => ?_, ?_, ⟨_, rfl, fun p hp => by simp only [sent, if_pos hp]; rfl⟩, ⟨h.order, h.me, h.keys, h.seeds⟩, ?_, fun p hp => ?_⟩
  · rw [show w.pub (N.pair σ false p) = _ from true p (mem_of_mem_erase g) hp]
    exact closed_drawn _ _ _
  · rw [answers_iff]
    simp only [Net.real, hb, hs, if_pos ha, on_bind, on_pure, on_peers]
    refine ⟨sent, fun p => ?_, ?_⟩
    · simp only [sent]
      split_ifs with g
      · exact ⟨c p, on_link g (closed_drawn _ _ _), rfl⟩
      · rfl
    · rw [show Scene.pub (redraw w σ false a (· ∈ N.members.erase a) c) (some σ, a) = K.key y.fresh from congrArg Prod.fst h.keys.2]
  · exact (Function.update_self ..).trans (congrArg Prod.fst h.keys.2).symm
  · refine ⟨c p, if_pos hp, ?_⟩
    have := peer_num h hp
    exact (closed_bytes (all _ this)).trans (if_pos this).symm

theorem second_holds (hr : w.Reads O) (h : w.Is O r σ a y) : StepTwo O w r σ a y b l := by
  intro sent hb hs at1 m out y' e
  unfold Linking.second at e
  simp only [] at e
  split_ifs at e with all
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  let f (p : N.P) : Bytes := y.part m 3136 0 1568 (w.num p)
  let t (p : N.P) : Bytes := y.part m 3136 1568 1568 (w.num p)
  let c (p : N.P) := closed O K y 1 (f p) (w.num p)
  let k (p : N.P) : Key := w.ora (Net.ordered false r a p (((sent p).map (·.2)).getD 0) (K.capsule.decaps y.own (t p)))
  let τ (p : N.P) : Key := w.ora (.link (k p) r a p (w.pub (some σ, a)) (f p) (c p).1)
  let Y (p : N.P) : Option (Key × (Bytes × Key) × Key) := if p ∈ N.members.erase a then some (k p, c p, τ p) else none
  have hk {p} (hp : p ∈ N.members.erase a) :
      keyBytes (k p) = y.ordered O "pair" (w.num p) (y.sent (w.num p)) ((K.dec y.own (t p)).getD []) := by
    obtain ⟨x, hx, ex⟩ := at1.2 p hp
    rw [ordered_bytes hr h false (mem_of_mem_erase hp), opened_bytes (all.2 _ (peer_num h hp)).1, show sent p = some x from hx, ← ex]
    rfl
  refine ⟨redraw w σ true a (fun p => p ∈ N.members.erase a ∧ f p = w.pub (some σ, p)) c, fun p => (Y p).map fun y => (y.2.1.1, y.2.2),
    Function.update (fun p => ((Y p).map (·.1)).getD 0) a (w.own r a).1, fun p => (sent p).map (·.1, t p), f,
    fun p => ((Y p).map (·.2.1.2)).getD 0, redraws fun p _ g => ?_, ?_, ⟨_, _, rfl, fun p hp => ⟨τ p, ?_, ?_⟩⟩,
    ⟨h.order, h.me, h.keys, h.seeds.1.trans (if_neg not_peer).symm, h.seeds.2⟩, (if_neg not_peer).trans at1.1, fun p hp => ?_, fun p hp => ?_⟩
  · rw [show w.pub (N.pair σ true p) = _ from g.2.symm]
    exact closed_drawn _ _ _
  · rw [answers_iff]
    simp only [Net.real, hb, hs, on_bind, on_pure, on_peers]
    refine ⟨Y, fun p => ?_, rfl⟩
    simp only [Y]
    split_ifs with g g'
    · exact ⟨_, ⟨_, on_call.2 (congrArg (K.capsule.decaps · (t p)) h.keys.1), k p, on_call.2 rfl, c p,
        on_link ⟨g, g'⟩ (closed_drawn _ _ _), τ p, on_call.2 rfl, rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, on_call.2 (congrArg (K.capsule.decaps · (t p)) h.keys.1), k p, on_call.2 rfl, c p,
        on_sample.2 (closed_drawn _ _ _), τ p, on_call.2 rfl, rfl⟩, rfl⟩
    · rfl
  · simp only [Y, if_pos hp]; rfl
  · rw [hr.link, hk hp, h.me.2.1, h.me.2.2, ← at1.1]; rfl
  · by_cases e : p = a
    · subst e
      refine (congrArg keyBytes (Function.update_self ..)).trans (h.seeds.1.trans ?_)
      exact (congrArg y.lasting h.me.2.1.symm).trans (if_neg (h.me.2.1 ▸ not_peer : w.num p ∉ y.peers)).symm
    · have g := mem_erase.2 ⟨e, hp⟩
      rw [Function.update_of_ne e]
      simp only [Y, if_pos g]
      exact (hk g).trans (if_pos (peer_num h g)).symm
  · have g := peer_num h hp
    refine ⟨(if_pos g).symm, ?_⟩
    simp only [Y, if_pos hp]
    exact (closed_bytes (all.2 _ g).2).trans (if_pos g).symm

theorem peers_length (h : y.me < y.n) : y.peers.length = y.n - 1 := by
  have : y.peers.toFinset = (range y.n).erase y.me := by ext i; simp [mem_peers, and_comm]
  have nd : y.peers.Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd, this, card_erase_of_mem (mem_range.2 h), card_range]
theorem tag_length {m : Bytes} (hm : m.length = (y.n - 1) * 1600) (h : y.me < y.n) {i : ℕ} (hi : i ∈ y.peers) :
    (y.part m 1600 1568 32 i).length = 32 := by
  have := List.idxOf_lt_length_iff.2 hi
  rw [peers_length h] at this
  simp only [Linking.part, List.length_take, List.length_drop]
  omega

theorem third_holds (hr : w.Reads O) (h : w.Is O r σ a y) : StepThree O w r σ a y b l := by
  intro k cts e s hb hs at2 m x
  let c (p : N.P) : Bytes := y.part m 1600 0 1568 (w.num p)
  let τ (p : N.P) : Key := w.ora (.link (k p) r p a (e p) (w.pub (some σ, a)) (c p))
  let run (p : N.P) : Key := w.ora (Net.ordered true r a p (s p) (K.capsule.decaps y.fresh (c p)))
  let U (p : N.P) : Option Key := if p ∈ N.members.erase a then some (run p) else none
  have me : y.me < y.n := mem_range.1 (h.order.2 ▸ h.me.2.1 ▸ mem_image_of_mem _ h.me.1)
  have hτ {p} (hp : p ∈ N.members.erase a) :
      keyBytes (τ p) = y.mac O (y.lasting (w.num p)) (w.num p) y.me (y.freshKey (w.num p)) (y.freshKey y.me) (c p) := by
    rw [hr.link, at2.2.1 p (mem_of_mem_erase hp), (at2.2.2 p hp).1, h.me.2.1, h.me.2.2, ← at2.1]; rfl
  have runs (res) : w.Answers x (b, l) res ↔ if ∀ p ∈ N.members.erase a, keyOf (y.part m 1600 1568 32 (w.num p)) = τ p then
      res = (true, b.put r a (.linked k (Function.update (fun p => (U p).getD 0) a (w.own r a).2)), l)
      else res = (false, b.put r a .failed, l) := by
    let T (p : N.P) : Option Prop := if p ∈ N.members.erase a then some (keyOf (y.part m 1600 1568 32 (w.num p)) = τ p) else none
    have tested : (∀ p, ∀ z ∈ T p, z) ↔ ∀ p ∈ N.members.erase a, keyOf (y.part m 1600 1568 32 (w.num p)) = τ p :=
      ⟨fun g p hp => g p _ (if_pos hp), fun g p z hz => by
        simp only [T] at hz
        split_ifs at hz with hp
        · exact Option.some.inj hz ▸ g p hp
        · cases hz⟩
    have one (v : N.P → Option Prop) : On (answer w) v (Net.peers a fun p => (fun t : Key => keyOf (y.part m 1600 1568 32 (w.num p)) = t) <$>
        Net.oracle (S := S) (.link (k p) r p a (e p) (w.pub (some σ, a)) (c p))) ↔ v = T := by
      rw [on_peers, funext_iff]
      refine forall_congr' fun p => ?_
      simp only [T]
      split_ifs
      · exact ⟨fun ⟨_, g, e⟩ => by obtain ⟨_, rfl, rfl⟩ := on_map.1 g; exact e.symm, fun e => ⟨_, on_map.2 ⟨_, rfl, rfl⟩, e.symm⟩⟩
      · exact eq_comm
    have two (v : N.P → Option Key) : On (answer w) v (Net.peers a fun p => do
        let t : Key ← Net.kem (.open (some σ, a) (c p))
        show Net.Code N K.capsule S Key from Net.oracle (Net.ordered true r a p (s p) t)) ↔ v = U := by
      rw [on_peers, funext_iff]
      refine forall_congr' fun p => ?_
      have d : answer w (.inl (.open (some σ, a) (c p))) = K.capsule.decaps y.fresh (c p) :=
        congrArg (fun x : Bytes × Bytes => K.capsule.decaps x.2 (c p)) h.keys.2
      simp only [U]
      split_ifs
      · refine ⟨fun ⟨_, g, e⟩ => ?_, fun e => ⟨_, on_bind.2 ⟨_, on_call.2 d, on_call.2 rfl⟩, e.symm⟩⟩
        obtain ⟨_, g1, g2⟩ := on_bind.1 g
        obtain rfl := d.symm.trans (on_call.1 g1)
        obtain rfl := on_call.1 g2
        exact e.symm
      · exact eq_comm
    rw [answers_iff]
    simp only [x, Net.real, hb, hs]
    refine on_bind.trans ((exists_congr fun v => and_congr_left' (one v)).trans (exists_eq_left.trans ?_))
    by_cases g : ∀ p ∈ N.members.erase a, keyOf (y.part m 1600 1568 32 (w.num p)) = τ p
    · rw [if_pos g, if_pos (tested.2 g)]
      exact on_bind.trans ((exists_congr fun v => and_congr_left' (two v)).trans (exists_eq_left.trans eq_comm))
    · rw [if_neg g, if_neg (mt tested.1 g)]
      exact eq_comm
  unfold Linking.third
  simp only []
  refine ⟨fun keys g => ?_, fun g res => ?_⟩
  · split_ifs at g with g1 g2 g3
    obtain rfl := Except.ok.inj g
    refine ⟨_, fun res => (runs res).trans (by
      rw [if_pos fun p hp => by rw [g2 _ (peer_num h hp), ← hτ hp, keyOf_keyBytes]]), fun p hp => ⟨at2.2.1 p hp, ?_⟩⟩
    by_cases e : p = a
    · subst e
      rw [Function.update_self, h.me.2.1]
      exact h.seeds.2.trans (if_neg not_peer).symm
    · have q := mem_erase.2 ⟨e, hp⟩
      rw [Function.update_of_ne e]
      simp only [U, if_pos q]
      refine Eq.trans ?_ (if_pos (peer_num h q)).symm
      rw [Option.getD_some, ordered_bytes hr h true hp, opened_bytes (g3 _ (peer_num h q)), (at2.2.2 p q).2]
      rfl
  · split_ifs at g with g1 g2 g3 <;> try cases g
    rw [runs, if_neg fun all => g2 fun i hi => ?_]
    obtain ⟨p, hp, rfl⟩ := peer_of h hi
    rw [← hτ hp, ← all p hp, keyBytes_keyOf (tag_length (not_not.1 g1) me hi)]
end Service

theorem serves_holds : Serves := fun _ _ _ _ _ _ _ _ _ _ _ hr h =>
  ⟨Service.first_holds h, Service.second_holds hr h, Service.third_holds hr h⟩
end Refine.GyreHelpedBatch
