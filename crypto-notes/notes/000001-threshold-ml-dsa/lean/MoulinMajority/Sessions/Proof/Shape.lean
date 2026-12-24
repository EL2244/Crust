import MoulinMajority.Sessions.Proof.Claims
import Common.Hops.Proof.PassMeets
import Common.Hops.Proof.PassTop
/-! # The counts of the reduction, and the forger as an algorithm -/
noncomputable section
namespace MoulinMajority.Sessions.Forms
open Classical Common Common.Threshold Common.Hop
variable {G : Setup} {V Y : Type} {D : Form G V Y} {n₀ M₀ S₀ M : ℕ}

theorem mine' (ok : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) {p : Prog (Threshold.Move (plain D)) Threshold.Move.Reply (Forgery (types G V))} {s n}
    (h : Law.Calls Threshold.Move.isOracle p n) : (toGame D).Mine (fun _ => false) (onBelow (!!Move.isOra ·)) p s n := by
  obtain ⟨-, b, c⟩ := few_steps (D := D) (o := onBelow (!!Move.isOra ·)) (k := 0) (e := 0) ok ⟨fun x u => by simpa [onBelow] using u, fun _ => le_rfl⟩
    (n₀ := n₀) (by simpa [onBelow] using room.2.1)
  induction p generalizing s n with
  | ret f => exact ((c f s).mono (Nat.zero_le _)).1
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    refine (if_neg Bool.false_ne_true).mpr ?_
    by_cases o : x.isOracle
    swap; · exact (b x s o).spends (Nat.zero_le _) fun r m le => ih r.1 (Law.calls_mono (h.2 r.1) ((Nat.sub_le ..).trans le))
    rcases x with (z | ⟨key, z⟩) | _ | _ | _
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · simp only [toGame, relay, front]
      cases s.shown.find? fun p => decide (p.2 = key ∧ p.1 = z.pair) <;>
        exact ⟨Nat.zero_le _, fun r => ih r (Law.calls_mono (h.2 r) (Nat.sub_le ..))⟩
    all_goals cases o
theorem counted : Counted := fun G V Y D n₀ M₀ S₀ n M A ok room c m => by
  refine ⟨fun i => ?_, (passes' ok room (Hop.Pass.meets _ _ _ _ _ |>.1 A n c) m).2⟩
  obtain ⟨a, -⟩ := few_steps (D := D) (o := onBelow (!!Move.isOra ·)) (k := 0) (e := 0) ok ⟨fun x u => by simpa [onBelow] using u, fun _ => le_rfl⟩
    (n₀ := n₀) (by simpa [onBelow] using room.2.1)
  have := (Hop.Pass.passes _ _ _ _ _ _ _ _ (toGame D) (fun _ => false) (!Move.isOra ·) id nofun).2.1 A (n₀ + n)
    (fun _ => a.spends (by omega) fun y k le => mine' ok room (Law.calls_mono (c _) (by omega))) i
  simpa only [Bool.not_not] using this
theorem above (ok : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) : Hop.ShapedAbove (toGame D) Threshold.Move.isOracle Move.isOra (·.shown)
    (fun _ => True) (max · 1) (n₀ + 3 * G.n) (M₀ + 645) 1 False := by
  obtain ⟨a, b, c⟩ := few_steps (D := D) (o := Sum.elim Move.isOra fun _ => true) (k := 0) (e := 1) ok
    ⟨fun x u => by simpa using u, fun _ => le_rfl⟩ room.2.1
  obtain ⟨a', b', c'⟩ := few_steps (D := D) (o := onBelow (!Move.isOra ·)) (k := 1) (e := 0) ok ⟨fun _ _ => Bool.toNat_le _, fun _ => le_rfl⟩ room.2.2.1
  refine ⟨fun shown x => match x with
      | .oracle (.inl z) => .ask (Sum.inl (Move.online (.ora z))) .ret
      | .oracle (.inr (k, x)) => match shown.find? fun p => decide (p.2 = k ∧ p.1 = x.pair) with
        | some p => .ask (.inr (.own p.1 x)) .ret
        | none => .ask (.inr (.base k x)) .ret
      | .step .. | .corrupt _ => .ret none
      | .ideal _ x => x.elim,
    fun _ => True, ⟨fun s x u => ?_, fun t x k u => ?_⟩,
    ⟨fun _ => a.spends (by omega) fun _ _ _ => trivial, fun x s u _ => (b x s u).spends (by omega) fun _ _ _ => trivial, fun f s _ => ((c f s).mono (by omega)).1⟩,
    ⟨fun _ => a'.spends (by omega) fun _ _ _ => trivial, fun x s u _ => (b' x s u).spends (by omega) fun _ _ _ => trivial,
      fun f s _ => ((c' f s).mono (by omega)).1⟩, fun _ _ => trivial, False.elim⟩
  all_goals rcases x with (z | ⟨key, z⟩) | _ | _ | _ <;> try cases u
  · rfl
  · simp only [toGame, relay, front]
    cases s.shown.find? fun p => decide (p.2 = key ∧ p.1 = z.pair) <;> rfl
  · exact And.intro rfl ⟨le_max_left .., fun _ => trivial⟩
  · dsimp only
    cases t.find? fun p => decide (p.2 = key ∧ p.1 = z.pair) <;> exact And.intro (le_max_right ..) fun _ => trivial
theorem algorithm : ForgerIsAlgorithm := fun G V Y D n₀ M₀ S₀ M κ ok room => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  obtain ⟨sm, f, -⟩ := KeyOnly.shapes G κ
  obtain ⟨run, shape, u, fw⟩ := (f false).1
  have use (z : Use G) : z.Ans ∈ KeyOnly.kinds ++ [PairStreams, Mac, PairKey] := by cases z <;> simp
  have := Hop.Shaped.comp le_rfl (above ok room) shape
  simp only [max_self, Nat.mul_one, Nat.add_assoc M₀] at this
  refine Hop.Shaped.reduction this (fun A => (run _).trans (Hop.composes ..).symm) rfl ⟨fun | .inl z => ?_ | .inr z => u.1 z,
    fun | .inl z => ?_ | .inr z => List.mem_append_left _ (u.2 z)⟩ (Hop.small_of_kinds (KeyOnly.kinds ++ [PairStreams, Mac, PairKey])
      (fun β m => (List.mem_append.1 m).elim (sm.1 β) fun m => ?_) fun x h => ?_) (Hop.small_const Common.Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (fun x s h => ?_) fw, le_rfl⟩))
  · rcases z with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | _
    exacts [⟨_, inferInstanceAs (Nonempty PairStreams), rfl⟩, ⟨_, inferInstanceAs (Nonempty Mac), rfl⟩,
      ⟨_, inferInstanceAs (Nonempty PairStreams), rfl⟩, ⟨_, inferInstanceAs (Nonempty Mac), rfl⟩, ⟨_, inferInstanceAs (Nonempty PairKey), rfl⟩]
  · rcases z with ⟨_, z⟩ | ⟨_, z⟩ | _
    exacts [use z, use z, List.mem_append_right _ (.tail _ (.tail _ (.head _)))]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> infer_instance
  · rcases x with (z | ⟨_, z⟩) | _ | _ | _ <;> try cases h
    exacts [List.mem_append_left _ (sm.2 (.online (.ora z)) rfl), use z]
  · rcases x with (z | ⟨key, z⟩) | _ | _ | _ <;> try cases h
    · exact .inr ⟨.inl (.online (.ora z)), rfl, rfl, rfl⟩
    simp only [toGame, relay, front]
    cases s.shown.find? fun p => decide (p.2 = key ∧ p.1 = z.pair)
    exacts [.inr ⟨.inr (.base key z), rfl, rfl, rfl⟩, .inr ⟨.inr (.own _ z), rfl, rfl, rfl⟩]
end MoulinMajority.Sessions.Forms
