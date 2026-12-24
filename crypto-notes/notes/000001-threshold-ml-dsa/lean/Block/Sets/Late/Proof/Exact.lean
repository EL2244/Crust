import Block.Late.Proof.Exact
import Block.Sets.Late.Proof.Late
/-! # The note of release is exact, and only round 1 and round 4 touch it -/
noncomputable section
namespace Block.Sets.Late
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open Block.Late (notes fourth releases third_act third_keying calls_digest third_ora third_given calls_ora third_fetch third_bind third_join)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules] {i n : ℕ} {m : Machine}
section
variable {o : (Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool} (ho : ∀ x, o (.inl (.inl x)) = false)
include ho
theorem calls_pick (sid A mu w) : (pick sid (ora <| .hash ·) A mu w).Calls o 0 := Sets.calls_pick (a := 0) (fun _ => calls_ora ho _) A mu w
theorem calls_openV (sid) (x : Attempt) (first d A mu W) : (openV sid x first (ora <| .hash ·) d A mu W).Calls o 0 :=
  Prog.Calls.bind (a := 0) (b := 0) (calls_pick ho ..) fun _ => trivial
theorem calls_assemble (sid pk msg p W y Z) : (assemble sid (ora <| .hash ·) pk msg p W y Z).Calls o 0 :=
  Prog.Calls.bind (a := 4 * 0) (b := 0) (Prog.Calls.accepts (k := 0) (fun _ => calls_ora ho _) _ _ _ _) fun _ => trivial
end
theorem third_batch (sid t old hd L) : (Sets.batch i n m sid t old hd L).Calls fourth 0 := by
  unfold Sets.batch
  split
  · exact third_bind (third_ora _) fun _ => third_bind (third_act _) fun _ => trivial
  · exact third_bind (third_act _) fun _ => trivial
  · exact third_given (third_act _) trivial
  · exact third_given (third_act _) trivial
  · trivial
theorem third_online (sid a msg c L) (h : ∀ σ v W p, L = [.sum σ, .v v, .W W] → c = some p → m.loaded sid = none) : (Sets.online i n m sid a msg c L).Calls fourth 0 := by
  unfold Sets.online
  cases e : m.loaded sid with
  | none => trivial
  | some b =>
    refine third_bind (third_ora _) fun A => ?_
    dsimp only
    split
    · exact third_bind (third_act _) fun _ => third_bind (third_act _) fun _ => trivial
    · refine third_bind (calls_digest (fun _ => rfl) ..) fun _ => third_bind (calls_openV (fun _ => rfl) ..) fun _ => ?_
      split
      exacts [third_bind (third_act _) fun _ => trivial, trivial]
    · exact third_bind (third_act _) fun _ => trivial
    · exact nomatch e.symm.trans (h _ _ _ _ rfl rfl)
    · trivial
theorem third_gather (key msg pub W Z) : (Sets.gather n m key msg pub W Z).Calls fourth 0 := by
  refine third_bind (third_ora _) fun _ => third_bind (calls_digest (fun _ => rfl) ..) fun _ =>
    third_bind (calls_pick (fun _ => rfl) ..) fun _ => ?_
  split
  exacts [third_bind (calls_assemble (fun _ => rfl) ..) fun _ => trivial, trivial]
theorem third {x} (h : releases n x m = none) : (Sets.step i n m x).Calls fourth 0 := by
  cases x with
  | inl c =>
    show (Sets.start i n m c).Calls fourth 0
    unfold Sets.start
    split
    · exact third_bind (third_fetch ..) fun _ => by split; exacts [third_keying .., trivial]
    · trivial
    · exact .ite (third_bind (third_fetch ..) fun _ => by split; exacts [third_keying .., trivial]) trivial
    · exact .ite ⟨le_rfl, fun _ => trivial⟩ trivial
    · cases m.stored _ with
      | none => trivial
      | some x => exact third_bind (third_fetch ..) fun _ => by split; exacts [third_batch .., trivial]
    · exact .ite (third_online _ _ _ _ _ nofun) trivial
    · trivial
    · trivial
  | inr x =>
    unfold Sets.step
    dsimp only
    split
    iterate 3 first | exact third_keying .. | exact third_join .. | exact third_batch ..
    · rename_i run
      refine third_online _ _ _ _ _ fun σ v W p e c => ?_
      cases e; subst c
      simpa only [releases, run, Option.map_eq_none_iff] using h
    exacts [third_gather .., trivial]
omit U in
theorem exact : Exact := fun i n x m => by
  refine ⟨fun l y => ⟨Block.Late.release_mem, fun h => by simp [notes, h]⟩, fun y h => ?_, third⟩
  unfold releases at h
  split at h
  swap; · cases h
  split at h
  swap; · cases h
  rename_i σ _ sid a msg p v W run
  obtain ⟨b, ld, e⟩ := Option.map_eq_some_iff.1 h
  refine ⟨sid, a, msg, p, σ, v, W, b, rfl, run, ld, e.symm, ?_, ?_⟩
  swap
  · simp only [Sets.step, run, Sets.online, ld, Option.elim]; rfl

omit U in
theorem withheld : Withheld := fun B bad a j hj e => if_neg fun h => by simpa [e] using h j hj
end Block.Sets.Late
