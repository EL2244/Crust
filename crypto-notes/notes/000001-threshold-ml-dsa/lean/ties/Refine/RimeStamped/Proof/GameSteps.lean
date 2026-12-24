import Refine.RimeStamped.Statement.Game
import Refine.RimeStamped.Proof.Model
import Refine.Rime87.Proof.GameTop
/-! # The model's steps draw at most once, and the links and notes that they leave -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
/-- Some face of the masked tie, which the lemmas that are used here do not read. -/
abbrev someShown : MaskedForm.Tie.Shown := ⟨true⟩
attribute [local instance] plainForm someShown
open Classical Common Common.Hop Stamped
export MaskedForm.Tie (Once still_law once_law still_elim still_ite once_of_still once_sample once_late once_early once_map once_via Calm
  calm_pure calm_failure calm_bind calm_map calm_discard calm_elim calm_mapM calm_H calm_expand calm_test calm_need calm_all calm_piece
  calm_keyId calm_load calm_check calm_unbox calm_recover calm_deal calm_view still_pointOf spotBytes_injective cut_stream unif_fst unif_snd
  flag_bit Rel3 decode_some decode_none returned_ok key_arr seed_arr slice_ok elim_eq bind_eq isSome_eq each_ok serve_bind' nested assoc
  flagged flagged_update)
open MaskedForm.Tie (value_pure value_call value_sample value_bind value_map value_each value_ite value_via value_noDraw)
section
variable {ρ : Row} {W : World ρ.n}
attribute [local irreducible] keyCheckOne accept narrow
theorem calm_sign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Calm (Model.identitySign (ρ := ρ) (W := W) seed c m rnd) :=
  calm_bind (calm_H _) fun _ => calm_need _
theorem calm_round (x p seed i a r) : Calm (Model.round (ρ := ρ) (W := W) x p seed i a r) := by
  unfold Model.round
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_failure | exact calm_H _ | exact calm_test _ | exact calm_expand _ | exact calm_keyId ..
    | exact calm_piece .. | exact calm_view .. | exact calm_deal .. | exact calm_sign .. | exact calm_unbox ..
    | exact calm_load .. | apply calm_bind | apply calm_all | apply calm_mapM | apply calm_elim | apply calm_discard
    | apply calm_map | intro _ | split
theorem once_round1 (p seed i) : Once Key (Model.round1 (ρ := ρ) (W := W) p seed i).run := by
  refine fun _ => ⟨⟨rfl, rfl⟩, fun _ => ?_⟩
  refine MaskedForm.Tie.Calm.still (calm_bind (calm_H _) fun _ => ?_)
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_deal .. | apply calm_bind | apply calm_mapM | intro _
variable (g : Group (setting ρ W)) (a : Share (setting ρ W)) (room : Rime.Room)
theorem still_answers (b total D mu ct u) : NoDraw (answers g a b total D mu ct u) := by
  unfold answers Stamped.share masks pick Stamped.H own fips
  repeat' with_reducible first
    | exact noDraw_pure _ | exact noDraw_call _ | intro _ | apply still_ite | apply noDraw_bind | apply noDraw_map | apply noDraw_each
    | apply still_elim
/-- Bind and Sign. -/
def Late : Req ρ W → Prop | .bind .. | .sign .. => True | _ => False
theorem still_step {y : Req ρ W} (h : Late y) (l) : NoDraw (Stamped.step g a room y l) := by
  cases y <;> simp only [Stamped.step]
  · exact h.elim
  · exact h.elim
  · exact noDraw_pure _
  · unfold muOf Stamped.H own fips
    repeat' with_reducible first
      | exact noDraw_pure _ | exact noDraw_call _ | exact still_answers .. | intro _ | apply still_ite | apply noDraw_bind
      | apply noDraw_each | split
theorem once_offer : Once Seed (Stamped.offer (ρ := ρ) (W := W)) := once_early once_sample fun _ => noDraw_call _
theorem once_step (y l) : Once Seed (Stamped.step g a room y l) := by
  cases y
  · simp only [Stamped.step]; split; exacts [once_early once_offer fun _ => trivial, trivial]
  · simp only [Stamped.step]; split
    · refine once_late (noDraw_call _) fun _ => once_late (noDraw_each fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_call _)) fun _ => ?_
      split
      · exact once_late (noDraw_call _) fun _ => once_late (noDraw_call _) fun _ => once_early once_offer fun _ => trivial
      · trivial
    · trivial
  all_goals exact once_of_still (still_step g a room (by trivial) l)
theorem still_route (x) : NoDraw ((Streamed.flows ρ W).route x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_map _ (noDraw_call _)
theorem still_final (k least pair f s) : NoDraw (Model.final (ρ := ρ) (W := W) k least pair f s) :=
  still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ =>
    noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => trivial
end

variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β δ : Type} (O : Oracles φ κ) (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ)
theorem still_answer (x) : NoDraw (a.answer (T := T φ κ) x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_pure _
theorem step_quiet {y : Req ρ (φ.world87 κ)} (h : Late y) (l) : step O g a v y l = step O g a () y l :=
  value_noDraw _ _ _ _ (noDraw_via (noDraw_via (still_step (y := y) _ _ _ h l) still_route) (still_answer a))
attribute [local irreducible] keyCheckOne accept narrow
theorem step_none (y : Req ρ (φ.world87 κ)) (h : ¬ (y matches .offer)) : step O g a v y ⟨none, none⟩ = (none, ⟨none, none⟩, []) := by
  cases y <;> first | rfl | simp at h
theorem commit_shape (f : Seed) (u salt) (S : SignerSet (G φ κ)) (h : a.i ∈ S.1) :
    step O g a f (.commit u salt S) ⟨some u, none⟩ = (none, ⟨none, none⟩, [.commit]) ∨ ∃ (k : Token ρ (φ.world87 κ)) (w : Wh ρ) (u' : Dig),
      k.u = u ∧ k.S = S ∧ step O g a f (.commit u salt S) ⟨some u, none⟩ = (some (k.cm, w, u'), ⟨some u', some (k, none)⟩, [.offer, .commit]) := by
  rw [step_commit O g a f u salt S h]
  cases Body.of _
  exacts [.inl rfl, .inr ⟨_, _, _, rfl, rfl, rfl⟩]
/-- The notes of a session that the coin does not end. -/
def noted (S : SignerSet (G φ κ)) (c : Batch ρ) (y : Asked ρ) (z : Fin ρ.K → Option (Vec 7 Fq)) : List (Note (G φ κ)) :=
  [.bind S (sessionOf O g S c y) (format (stamped O g S c y) y.msg), .answer (sessionOf O g S c y)
    ((List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (pickAt O g S c y k).map (k.val, ·.point))]
theorem sign_shape (k : Token ρ (φ.world87 κ)) (c : Batch ρ) (y : Asked ρ) (h1 : y.ctx.length ≤ 189) (h2 : y.msg.length ≤ ρ.most) :
    ∃ r l, step O g a v (y.req k.u) ⟨none, some (k, some c)⟩ = (r, ⟨none, none⟩, l) ∧
      (l = [] ∧ (r = none ∨ quits a k = true) ∨ ¬ quits a k = true ∧ ∃ z ∈ r, l = noted O g k.S c y z) := by
  rw [step_sign O g a v k c y h1 h2]
  split
  · split
    · exact ⟨_, _, rfl, .inl ⟨rfl, .inr ‹_›⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨‹_›, _, rfl, rfl⟩⟩
  · exact ⟨_, _, rfl, .inl ⟨rfl, .inl rfl⟩⟩
end Rime.Mldsa87.StampedTie
