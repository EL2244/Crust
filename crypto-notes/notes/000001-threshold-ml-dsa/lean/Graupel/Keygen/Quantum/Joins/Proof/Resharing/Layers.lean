import Graupel.Keygen.Quantum.Joins.Proof.Resharing.Bound
import Graupel.Keygen.Quantum.Proof.Named
import Graupel.Keygen.Quantum.Joins.Proof.Forms.Staged
import Graupel.Reshare.Strong.Proof.Picks
/-! # The two layers across resharing pass calls -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Moving
open Classical Common Common.Threshold _root_.Graupel.Keygen.Joins Graupel.Keygen.Joins.Paths
open Reshare Reshare.Joins
open Reshare.Strong (Win pointGoal)
open Quantum.Layers (leaves_ite leaves_seq)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {Λ : Links.Tools} {c : Count} {α : Type}
  {win : Win E L kem α} {out : α → α}

theorem is_staging : Is (staging F C Λ c win out) lowered (Keygen.Joins.Ideal.isOracle _) (AfterKeygen.isOracle _) 0 0 1 :=
  (Is.hosted (pre := pure) (fun _ _ => trivial) relaying_marked (fun y x s hx => (relaying_calls y x s hx).1)
    fun y x s hx => Law.calls_mono (relaying_calls y x s hx).2 (Bool.toNat_le _)).congr fun _ y => (lowered_eq y).symm
theorem game_calls (x) (s) : Law.Calls (fun _ => true) ((game F C Λ c win out).answer x s) 8960 := by
  rcases x with ⟨m, r, x⟩ | z | _
  · have step (b) : ((moving F C Λ c win out).answer (.inl (m, r, x)) b).Calls (fun _ => true) 8960 :=
      .ite (step_calls _ Empty.elim (step_all F m r x) _).map trivial
    exact fun b _ => Hop.calls_le (p := (moving F C Λ c win out).answer (.inl (m, r, x)) b) (n := 8960) (m := 0) (step b).law (fun _ => trivial) le_rfl
  · exact ⟨(by decide : 1 ≤ 8960), fun _ => trivial⟩
  · exact fun _ _ => trivial
/-- The steps in the log, at 8,960 calls each. -/
def credit : List (Stored Λ.Hist) ⊕ Board F → ℕ := Sum.elim (fun _ => 0) fun b => 8960 * taken b.g.log
theorem ready_credit (s : List (Stored Λ.Hist) ⊕ Board F) : ∀ b ∈ (Sum.elim (fun l => ((keys L kem).map (Board.first F C)).map
    (l.foldr (moving F C Λ c win out).store)) PMF.pure s : PMF (Board F)).support, 8960 * taken b.g.log ≤ credit s := by
  rcases s with l | b
  · intro b hb
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    clear hb hy
    induction l with
    | nil => exact (congrArg (8960 * ·) (steps_none ..)).le
    | cons _ _ ih => exact ih
  · intro b' hb
    rw [(PMF.mem_support_pure_iff ..).1 hb]; exact le_rfl
theorem paced {l} (last : ∀ y a w, Law.Calls (fun _ => true) (win F y (out a) w) (l + 8960 * taken w)) :
    Paced (game F C Λ c win out) weights 8960 l := by
  refine ⟨credit, rfl, fun _ s => by cases s <;> exact le_rfl, fun x s hx => (via_self _).symm ▸ ?_, fun a s => (via_self _).symm ▸
    fun b hb => Law.calls_map.2 (Law.calls_mono (last ..) (Nat.add_le_add_left (ready_credit s b hb) _))⟩
  refine (Spends.and (Law.calls_iff.1 (game_calls x s)) (?_ : Reach (fun r => credit r.2 ≤ credit s + 8960) _)).imp fun _ _ e => e.2
  rcases x with ⟨m, r, x⟩ | z | _
  · refine fun b hb => reach_of (leaves_seq (P := fun r : _ × Board F => 8960 * taken r.2.g.log ≤ 8960 * taken b.g.log + 8960) ?_
      fun r e => e.trans (Nat.add_le_add_right (ready_credit s b hb) _))
    exact leaves_ite (fun _ => leaves_seq (answer_steps _ m r x b.g) fun r e =>
      show 8960 * taken r.2.log ≤ 8960 * taken b.g.log + 8960 by omega) (Nat.le_add_right ..)
  · exact absurd rfl hx
  · exact fun b hb => le_add_right (ready_credit s b hb)
open Common.Hop in
theorem calls_points (l a w) : Law.Calls (fun _ => true) (pointGoal F l a w) (7 * a.2.2.length + 2 + 8960 * taken w) := by
  obtain ⟨h, msg, S⟩ := a
  have m := calls_via (c' := fun _ : Reshare.Oracles => true) (k := 1) (r := Strong.baseOracle) (calls_via (c' := fun _ : Oracle => true) (k := 1)
    (r := primitives F.base fun _ => 0) (Strong.calls_points (w := w) (msg := msg) (P := fun c r o a => (Reshare.model F).Line w true h r.share ∧ r.msg = msg ∧
      Strong.ReleasedOn l w r o a ∧ IsLeast {j | j ∈ r.signers ∧ (Reshare.model F).Honest w r.share j} c)
      (c := fun | .oracle _ => true | _ => false) (j := 1) fun _ _ _ _ => le_rfl) (by
      rintro (z | _ | _); exacts [calls_call _ (one_mul _).ge, calls_pure _, calls_pure _])) fun _ => calls_call _ (one_mul _).ge
  rw [show Out.steps F w = taken w from congrArg (List.countP · _) (funext fun e => by cases e <;> rfl)] at m
  refine calls_le (n := 7 * S.countP fun _ => true) (Marked.Up.calls_mapM' (fun s => ?_) S)
    (fun _ => calls_add (m := 0) m fun _ => calls_pure _) (by simp; omega)
  exact calls_le (checked (fun _ => one _) ..).law
    (fun _ => calls_add (m := 0) (Prog.Calls.recompute (k := 1) (fun _ => .call_one _) ..).law fun _ => calls_pure _) (by simp)
theorem passes_clashing : Passes (clashing F C Λ c win out) (Keygen.Joins.Ideal.isOracle _) (fun _ => true) 0 8960 0 := by
  unfold clashing
  refine (Is.coded _ (B := fun _ => True) (B' := fun _ => True) ?_ (fun _ => Law.calls_iff.1 ?_) (fun x s hx _ => Law.calls_iff.1 (Law.calls_map.2 ?_))
    (fun _ _ _ => by trivial) (fun _ => Law.calls_iff.1 (calls_none _)) (fun _ _ _ _ => Law.calls_iff.1 (calls_none _)) fun _ _ _ => by trivial).2
  · rintro ((_ | z | _) | z | _ | _ | _) ⟨K, σ, g⟩ hx <;> first | cases hx; done | skip
    exacts [⟨call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, ⟨call (Sum.inl z), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩]
  · exact fun _ _ _ _ => ⟨(by decide : 1 ≤ 8960), fun _ => ⟨(by decide : 1 ≤ 8959), fun _ => ⟨(by decide : 1 ≤ 8958),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  · obtain ⟨K, σ, g⟩ := s
    rcases x with x | z | ch | d | i
    · exact (serve_call ..).symm ▸ Law.calls_map.2 (game_calls x g)
    · exact absurd rfl hx
    · cases σ
      exacts [fun _ _ => trivial, trivial, trivial]
    · cases σ <;> trivial
    · cases σ <;> trivial
theorem layered : Layered := fun c E L kem F C Λ => by
  refine ⟨fun α win out => ⟨is_staging, passes_clashing, fun B => ?_⟩, paced fun _ _ _ => Law.calls_mono (Prog.Calls.law
    ((valid_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) ..).bind_le (b := 0) (fun _ => trivial) le_rfl)) (Nat.le_add_right 4 _),
    fun n => paced fun y a w => Law.calls_mono (calls_points y (Keygen.Joins.first n a) w) (by have := short n a; omega)⟩
  unfold clash clashing
  refine congrArg (Common.collision _ _) (.trans ?_ (congrFun (run_layerOf _ B) ()).symm)
  simp only [Keygen.Joins.Ideal.play, _root_.Quantum.Code.run, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun κ => bind_congr fun K => ?_
  rw [serve_via]
  let g (K) (x) (u) := (forth F C Λ c win out x).serve (Keygen.Joins.Ideal.answer (L.t 0) (L.n 0) (bad C 0) (game F C Λ c win out)
    (fun z => call (Sum.inl z)) K) u
  have := serve_abs (fun v => (K, v)) (h := g K) (h' := fun x u => (fun r => (r.1, u.1, r.2)) <$> g u.1 x u.2) (fun _ _ => rfl)
    (B (IdealKeygen.fill 0 κ.table)) (.choosing κ, (game F C Λ c win out).init)
  exact .symm ((congrArg (· >>= _) this.symm).trans (bind_map_left ..))
end Graupel.Keygen.Quantum.Joins.Moving
