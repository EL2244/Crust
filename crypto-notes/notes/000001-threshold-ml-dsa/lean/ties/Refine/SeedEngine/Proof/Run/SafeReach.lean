import Refine.SeedEngine.Proof.Run.SafeSend
/-! # The invariant holds in all states that are reached -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {x y : Party} {aes : Cipher}

theorem start_good {k s q held P out} (R : RunOk P) (F : FlowOk P) (e : start k s q held P = .ok (x, out)) : Good x := by
  unfold start at e
  split at e
  swap
  · cases e
  rename_i c
  obtain ⟨⟨⟨-, -, -, -, -, me, -⟩, -⟩, -, p, o⟩ := c
  cases e
  have no {p : Prop} (t : Vec.none.There) : p := absurd rfl t
  refine ⟨⟨R, F, ?_, Nat.zero_le _⟩, rfl, rfl, rfl, rfl, ⟨fun _ _ => no, fun _ _ => no, fun _ _ => no⟩, fun _ _ => no, rfl⟩
  simp only [allTargets, mem_listed, preparers, p, o, Nat.testBit_or]
  simp only [targets, members, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at me
  rcases me with me | me <;> simp [me]
theorem good_lasts (W : Words64) (G : Good x) (h : x.stage ≠ .Joined) (h' : x.stage ≠ .Stopped) : Lasts x.plan x.me x.mem x.done := by
  have := rounds_lt W G.1.1.plain
  have := G.1.2.2.2
  obtain ⟨C, G⟩ := G
  revert G h h'
  cases x.stage <;> intro h h' G
  · exact absurd rfl h
  · exact G.1.lasts G.2.2.1 (by omega)
  · exact G.elim
  · exact G.2.1.lasts G.2.2.2.1 (by omega)
  · exact G
  · exact G
  · exact absurd rfl h'
theorem finish_good (G : Good x) (reply : Bytes) : Good (x.finish reply).2 := by
  refine good_ends G.1 fun u e => ⟨G.1, ?_⟩
  have s : x.stage = .Verdict := by
    by_contra c; rw [if_pos c] at e; cases e
  have L := G.2
  rw [s] at L
  refine ⟨fun t w a f du r => ?_, fun w a f du r => ?_, L.publics, fun w hw t => L.known w hw ?_⟩
  · simpa only [if_neg (Nat.not_le.2 a)] using L.points t w a f du r
  · simpa only [if_neg (Nat.not_le.2 a)] using L.values w a f du r
  · dsimp only at t; split at t
    · exact absurd rfl t
    · exact t
theorem ready_of (G : Good x) {r} (u : x.Until r) : x.stage = .Ready ∧ At x x.done := by
  rcases u.1 with s | s <;> have := G.2 <;> rw [s] at this
  · exact ⟨s, this⟩
  · exact this.elim
theorem good_grows (G : Good x) {r m} (u : x.Until r) (g : Grows x.plan x.me x.done x.mem m) : Good { x with mem := m } := by
  obtain ⟨s, A⟩ := ready_of G u
  refine ⟨G.1, ?_⟩
  rw [show Party.stage { x with mem := m } = .Ready from s]
  exact A.grows G.1 g
theorem gift_good (G : Good x) (g : Gift x y) : Good y := by
  cases g with
  | give w ring c d v h i t _ =>
    exact good_grows G h.2.2 (grows_points (by rintro ⟨_, _, e | e⟩ <;> rw [h.2.1] at e <;> cases e) t
      (fun r => isK_of_isVec (h.1.2.1.symm.trans r ▸ i) t) fun _ => h.2.2.2)
  | «show» p c d v h i t => exact good_grows G h.2.2 (grows_publics t fun _ => isK_of_isVec i t)
  | picks p l h => exact good_grows G h.2.2.2 (grows_publics (by simp [Vec.There]) fun r => by rw [h.2.1.2] at r; cases r)
  | enter w ring c d v h i t =>
    have : ∃ r, x.Until r := by
      have := h.2.2; split at this
      exacts [⟨_, this⟩, ⟨_, this⟩, ⟨_, this.2⟩, this.elim]
    exact good_grows G this.choose_spec (grows_values t (fun r => isK_of_isVec (h.1.2.1.symm.trans r ▸ i) t) h.2.1)
  | hand p ring c d v h i t => exact good_grows G h.2.2.2.1 (grows_handed _)
  | factors i l h =>
    obtain ⟨s, M, wa, kn, L, K⟩ := ready_of G h.1
    obtain ⟨l', hl, e⟩ := h.2.1
    refine ⟨G.1, ?_⟩
    rw [show (x.giveFactors _ _).stage = .Ready from s]
    refine ⟨M, wa, kn, ⟨by simpa [Party.giveFactors] using L.there, fun y h => ?_, fun y h => ?_, fun y h => ?_, fun p y h => ?_,
      fun p y h l b c => ?_⟩, K⟩
    iterate 4
      obtain ⟨y', a, rfl⟩ := Option.map_eq_some_iff.1 h
      first | exact L.early y' a | exact L.weights y' a | exact L.before y' a | exact L.coin p y' a
    obtain rfl : l = l' := Option.mem_unique b hl
    have : l.after.val + 2 ≤ x.done := c
    omega

theorem reached_good (W : Words64) (h : Reached aes x) : Good x := by
  induction h with
  | start k s q held P x out _ R F _ e => exact start_good R F e
  | take x k reply a _ _ e ih => exact (take_fine W ih _).2 a e
  | send x k a _ _ e ih => exact (send_fine W ih).2 a e
  | settle x _ ih => exact settle_good ih
  | finish x reply _ ih => exact finish_good ih _
  | stop x _ ih => exact good_stop ih.1
  | gift x x' _ g ih => exact gift_good ih g

/-! ## What a caller may read -/
section
variable (W : Words64) (h : Reached aes x) (s : x.stage ≠ .Joined) (s' : x.stage ≠ .Stopped)
include W h
theorem reached_rules : RunOk x.plan ∧ FlowOk x.plan ∧ x.me ∈ allTargets x.plan ∧ x.done ≤ rounds x.plan := (reached_good W h).1
include s s'
/-- The points of a drawn wire or of the wire of a place. -/
theorem reached_points (p : x.Prepares) {w : ℕ} (hw : w < x.plan.own_wires.val) (b : StandsBy x.plan w x.done)
    (o : IsDrawn x.plan w ∨ (node x.plan w).op = .Shown)
    (r : (node x.plan w).ring ≠ .Bit ∨ (node x.plan w).output = true) : (x.mem.points w).There :=
  (good_lasts W (reached_good W h) s s').points p w hw (free_of b) (.inr (o.symm.imp_left fun t => ⟨t, b.2.1⟩)) r
/-- The reply of a place with no mask, or in another ring than bits. -/
theorem reached_public {p : ℕ} (hp : p < x.plan.steps.val.length) (r : (step x.plan p).round.val ≤ x.done)
    (m : (step x.plan p).mask = none ∨ (step x.plan p).ring ≠ .Bit) {u : Public} (hu : u ∈ (step x.plan p).public) :
    (x.mem.publics u.val).There :=
  (good_lasts W (reached_good W h) s s').publics p hp r (fun c => m.elim (fun t => by simp [t] at c) fun t => t c.1) u hu
/-- The values of a source that the party knows. -/
theorem reached_values {w : ℕ} (hw : w < x.plan.own_wires.val) (hw' : w < x.plan.nodes.val.length) (d : DrawnFrom x.plan w .Source)
    (k : Knows x.plan w x.me) : (x.mem.values w).There := by
  obtain ⟨-, F, -⟩ := reached_rules W h
  refine (good_lasts W (reached_good W h) s s').values w hw ⟨hw', fun t ht => ⟨fun _ e => ?_, fun a ha e => ?_⟩, fun _ _ _ => .inl d⟩
    (source_drawn d) k
  swap
  · obtain ⟨G', i', e3, e4⟩ := d
    obtain ⟨G, i, e1, e2⟩ := e ▸ F.also.2 t ht a ha
    rcases e1 with e1 | e1 <;> rw [e1] at e3 <;> rcases e3 with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rw [e2] at e4 <;> cases e4
  obtain ⟨p, hp, rfl⟩ := exists_step ht
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨G', i', e3, e4⟩ := d
  rcases (F.masks p hp a ha).1 with ⟨G, i, e1, e2⟩ | ⟨⟨b, e1⟩, -⟩
  · rcases e1 with e1 | e1 <;> rw [e1] at e3 <;> rcases e3 with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rw [e2] at e4 <;> cases e4
  · rw [e1] at e3; rcases e3 with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
/-- Values are there only for wires that the party knows. -/
theorem reached_knows {w : ℕ} (hw : w < x.plan.nodes.val.length) (t : (x.mem.values w).There) : Knows x.plan w x.me :=
  (good_lasts W (reached_good W h) s s').known w hw t
end

end Refine.SeedEngine.Batch.Proof.Safe
