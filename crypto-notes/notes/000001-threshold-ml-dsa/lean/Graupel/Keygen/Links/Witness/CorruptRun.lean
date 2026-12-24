import Graupel.Keygen.Links.Witness.CorruptOrders
/-! # A whole run of the relay with corrupt parties, for fixed answers -/
noncomputable section
namespace Graupel.Keygen.Links.Corrupt
open Classical Finset Function Common Common.Threshold Whole Relay Relay.Walk
open Graupel.Control (Sure sure_map)
open Whole.Relay (mem_honest)
open _root_.Graupel.Keygen.Links.Control
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {Λ : Tools} {E : Evaluator} {F : Primitives E} {C : Finset Party} {g : (z : Spots Λ) → z.Ans} {w : Held} {W : Walk Λ}
  {u : Both Λ W.T W.N F} {k ι : ℕ}

theorem plays_view {T N} {u : Both Λ T N F} {l : List Part} {p : Part} {v v' : View}
    (h : Plays C g w (viewOf Λ T N F l) u fun a u' => a = v ∧ u' = u)
    (moves : Whole.Relay.Moves (fun z => g (.inl (.inl z))) v (23 + l.length) (p.reply 0 0 0 0 0) v') :
    Plays C g w (viewOf Λ T N F (l ++ [p])) u fun a u' => a = v' ∧ u' = u := by
  obtain ⟨q, e, hq⟩ := moves
  rw [viewOf, List.zipIdx_append, List.foldlM_append]
  refine h.bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, zero_add, e, Option.getD_some, bind_pure]
  exact plays_code (fun _ => rfl) (fun _ => rfl) hq
theorem plays_breaker {T N} {u : Both Λ T N F} (few : #C < T) {t : Table} (e : u.2.2.1.2.1.log.pub = t)
    (events : u.2.2.1.2.1.log.events = (firstConfig T N C F).log.events) {i} (hi : (u.2.2.1.1 i).round = 32) {s}
    (o : Graupel.Control.Opens t.pk s) (msg) : Plays C g w ((Graupel.Control.breaker F T N t.pk msg).via fun x => .ask (.inl (.inl x)) .ret) u
      fun f u' => Sure g ((wire Λ T N C (fun _ => True) F).last f u'.2.2) id := by
  subst e
  refine (plays_code (h := fun | .inl z => .ask (.inl (.inl (.oracle z))) .ret | .inr z => .ask (.inl (.inr (.inl z))) .ret)
    (fun _ => rfl) (fun _ => rfl) (Whole.Relay.sure_signing u.2.2.1.2.1.log.pub.pk _ msg)).mono ?_
  rintro _ u' ⟨rfl, e⟩
  subst u'
  exact sure_map.2 (Sure.via (g := fun z => g (.inl (.inl (.inl z)))) (fun _ => rfl)
    ((Whole.Relay.sure_goal few events (epsilon_spec ⟨_, o⟩) _).mono fun _ v => ⟨⟨i, hi⟩, v⟩))
variable (C W) in
/-- The parties are as the walk says after round ι. -/
def After (ι : ℕ) (u : Both Λ W.T W.N F) : Prop := At C W.toStore (W.view 32).table (W.spot ι) u
variable (h : W.Tied) (mix : Mixes C g W.toStore)
include h mix
theorem plays_parts (hk : k ≤ 9) : Plays C g w (viewOf Λ W.T W.N F (W.parts k)) u fun a u' => a = W.view (23 + k) ∧ u' = u := by
  have shown : W.shown = fun z => g (.inl (.inl z)) := funext fun z => congrFun mix.table _
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [parts_succ]
    exact plays_view (ih (by omega)) (by rw [parts_length, ← shown]; exact moves h (by omega) (by omega))
variable (bit : W.d.made.bit = 1) (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P)
include sizes
include bit in
/-- **The run of the relay**, from a state in which all parties of the committee wait at round 22. -/
theorem plays_begun (hk : k ≤ 9) (hu : At C W.toStore (W.view 32).table W.start u) :
    Plays C g w (begun W.T W.N F W.name W.past W.names 0 k) u fun y u' => y = (W.parts k, W.said (23 + k)) ∧ After C W (23 + k) u' := by
  refine (plays_orders mix (m := W.said 23) (A' := W.spot 23) hu (fun _ => rfl) (fun _ => by exact rfl)
    (fun i l => by rw [said, if_pos l]; exact does_first h) fun _ l => if_neg l).bind ?_
  rintro _ u ⟨rfl, hu⟩
  induction k with
  | zero => exact ⟨rfl, hu⟩
  | succ k ih =>
    rw [List.range'_1_concat, List.foldlM_append]
    refine (ih (by omega)).bind ?_
    rintro _ u ⟨rfl, hu⟩
    rw [List.foldlM_cons, common, sums_eq h (by omega) (by omega), ← parts_succ]
    refine Plays.bind (P := fun y u' => y = (W.parts (k + 1), W.said (23 + (k + 1))) ∧ After C W (23 + (k + 1)) u')
      (Plays.map ((plays_orders mix (m := W.said (23 + k + 1)) (A' := W.spot (23 + k + 1)) hu (fun _ => rfl) (fun _ => by trivial) (fun i l => ?_)
        fun _ l => if_neg l).mono fun _ _ e => ⟨e.1 ▸ rfl, e.2⟩)) fun _ _ => id
    rw [said, if_pos l]
    exact does_round h (by omega) (by omega) l (fine h bit sizes (by omega) (by omega))
variable (fit : Whole.Relay.Fit W.T W.N C) (hu : After C W 32 u)
include fit hu
omit mix in
/-- All honest parties have stored the true t and true shares. -/
theorem stored : (∀ i ∈ honest W.N C, (u.2.2.1.1 i).round = 32) ∧ u.2.2.1.2.1.log.pub.t = image u.2.2.1.2.1.log.pub.A W.d.made.s ∧
    TrueShares W.T W.d.made (honest W.N C) fun i => (State.secrets (u.2.2.1.2.1.state i)).share := by
  have all (i) (m : i ∈ honest W.N C) := (hu.2.2.2 i (mem_honest.1 m).1).2 (mem_honest.1 m).2
  refine ⟨fun i m => congrArg Seat.round (all i m).1.1, ?_, fun l k => ?_⟩
  · rw [((all _ fit.lead_mem).2 _ rfl).2]
    exact (Whole.Relay.t_true (ρ := W.path) sizes).trans (add_zero _)
  obtain ⟨f, low, zero, pts⟩ := Whole.Relay.Path.true_shares (ρ := W.path) (Walk.fit h) (Whole.Relay.Path.opened_ok (ρ := W.path) sizes) rfl
    (fun _ _ => rfl) l k
  refine ⟨f, low, zero, fun n m => ?_⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.1 m
  refine (pts _ (mem_image_of_mem _ (mem_all.2 (mem_honest.1 hj).1))).trans ?_
  dsimp only
  rw [Whole.Relay.party_eq, ((all j hj).2 _ rfl).1]; rfl
theorem plays_breaking (hd : W.d ∈ Whole.Drawn.law.support) (msg) : Plays C g w (breaking W.T W.N F msg (W.parts 9)) u
    fun f u' => Sure g ((wire Λ W.T W.N C (fun _ => True) F).last f u'.2.2) id := by
  refine (plays_parts h mix le_rfl).bind ?_
  rintro _ u' ⟨rfl, e⟩
  subst u'
  have m := mem_honest.1 fit.lead_mem
  have first := (hu.2.2.2 _ m.1).2 m.2
  exact plays_breaker fit.few (first.2 _ rfl).2 hu.1 (congrArg Seat.round first.1.1) (Whole.Relay.opens_at (x := W.streams) (K := 0) hd sizes) msg
end Graupel.Keygen.Links.Corrupt
