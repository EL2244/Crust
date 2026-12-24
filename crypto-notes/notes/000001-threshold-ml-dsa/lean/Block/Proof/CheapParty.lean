import Block.Proof.Cheap
import Block.Statement.Scheme
/-! # A party's step makes at most 39 calls of the oracles and two calls of the resources -/
noncomputable section
namespace Block.Machine
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Prog.Calls Classical
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {c : (IdealSigner.Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool} {a b : ℕ}
  (ha : ∀ z, (c (.inl (.inl z))).toNat ≤ a) (hf : ∀ y, (c (.inl (.inr y))).toNat ≤ b) (hb : ∀ y, (c (.inr y)).toNat ≤ b)
  (i n : ℕ) (m : Machine)
include ha in
theorem calls_ora (z) : (ora z).Calls c a := ⟨ha z, fun _ => trivial⟩
include hb in
theorem calls_act (y) : (act y).Calls c b := ⟨hb y, fun _ => trivial⟩
include hf in
theorem calls_fetch (sid t new) : (m.fetch sid t new).Calls c b := ⟨hf _, fun _ => trivial⟩
include hf in
theorem calls_enter (sid) : (enter sid).Calls c b := ⟨hf _, fun _ => trivial⟩
theorem calls_quiet (k : ℕ) : m.quiet.Calls c k := trivial
theorem calls_given {x : Party Prop} {k : Result} {u v : ℕ} (hx : x.Calls c u) (hk : k.Calls c v) : (m.given x k).Calls c (u + v) :=
  Prog.Calls.bind hx fun _ => Prog.Calls.ite hk trivial
include ha hb in
theorem calls_keying (sid t L) : (m.keying i n sid t L).Calls c (2 * a + (if L = [] then b else 2 * b)) := by
  have o := calls_ora ha; have d := calls_act hb
  unfold keying; dsimp only
  split
  · exact bind_le (d _) (fun _ => calls_quiet _ 0) (by simp)
  · exact bind_le (d _) (fun _ => calls_quiet _ 0) (by simp; omega)
  · exact bind_le (d _) (fun _ => calls_quiet _ 0) (by simp; omega)
  · exact (calls_given _ (d _) (calls_quiet _ 0)).mono (by simp; omega)
  · exact (calls_given _ (d _) (Prog.Calls.bind (o _) fun _ => Prog.Calls.bind (o _) fun _ => Prog.Calls.bind (d _) fun _ =>
      pure _ 0)).mono (by simp; omega)
  · exact bind_le (o _) (fun _ => Prog.Calls.bind (o _) fun _ => Prog.Calls.bind (d _) fun _ => calls_quiet _ 0) (by simp; omega)
  · split
    · exact (calls_given _ (d _) (Prog.Calls.bind (o _) fun _ => Prog.Calls.ite (pure _ 0) (calls_quiet _ 0))).mono (by simp; omega)
    · exact (calls_given _ (d _) (calls_quiet _ 0)).mono (by simp; omega)
  · trivial
include ha hf hb in
theorem calls_join (sid t h l L) : (m.join n sid t h l L).Calls c (a + 2 * b) := by
  have o := calls_ora ha; have d := calls_act hb
  unfold join
  split
  · refine (calls_given _ (d _) (Prog.Calls.bind (calls_fetch hf _ _ _ _) (b := a) fun r => ?_)).mono (by omega)
    split
    · exact bind_le (o _) (fun _ => pure _ 0) le_rfl
    · trivial
  · exact (calls_given _ (d _) (Prog.Calls.bind (o _) fun _ => Prog.Calls.ite (pure _ 0) (calls_quiet _ 0))).mono (by omega)
  · trivial
include ha hb in
theorem calls_batch (sid t old h L) : (m.batch i n sid t old h L).Calls c (a + b) := by
  have o := calls_ora ha; have d := calls_act hb
  unfold batch; dsimp only
  split
  · exact bind_le (o _) (fun _ => Prog.Calls.bind (d _) fun _ => calls_quiet _ 0) le_rfl
  · exact bind_le (d _) (fun _ => calls_quiet _ 0) (by omega)
  · exact (calls_given _ (d _) (calls_quiet _ 0)).mono (by omega)
  · exact (calls_given _ (d _) (calls_quiet _ 0)).mono (by omega)
  · trivial
include ha hb in
theorem calls_online (sid s msg p L) : (m.online i n sid s msg p L).Calls c (35 * a + 2 * b) := by
  have o := calls_ora ha; have d := calls_act hb
  unfold online
  cases m.loaded sid with
  | none => trivial
  | some x =>
    refine bind_le (o _) (fun _ => ?_) (b := 34 * a + 2 * b) (by omega)
    dsimp only
    split
    · exact bind_le (d _) (fun _ => Prog.Calls.bind (d _) fun _ => pure _ 0) (by omega)
    · refine bind_le (digest (fun _ => o _) _ _) (fun _ => Prog.Calls.bind (a := 32 * a) (b := b)
        (bind_le (calls_pick (fun _ => o _) _ _ _) (fun _ => pure _ 0) le_rfl) fun r => ?_) (by omega)
      split
      · exact bind_le (d _) (fun _ => calls_quiet _ 0) le_rfl
      · trivial
    · exact bind_le (d _) (fun _ => calls_quiet _ 0) (by omega)
    · exact bind_le (d _) (fun _ => calls_quiet _ 0) (by omega)
    · trivial
include ha in
theorem calls_gather (key msg pub W Z) : (m.gather n key msg pub W Z).Calls c (39 * a) := by
  have o := calls_ora ha
  unfold gather
  refine bind_le (o _) (fun _ => Prog.Calls.bind (digest (fun _ => o _) _ _) fun _ => Prog.Calls.bind
    (calls_pick (fun _ => o _) _ _ _) (b := 4 * a) fun r => ?_) (by omega)
  split
  · exact bind_le (bind_le (accepts (fun _ => o _) _ _ _ _) (fun _ => pure _ 0) le_rfl) (fun _ => pure _ 0) le_rfl
  · trivial
include ha hf hb in
theorem calls_step (x) : (m.step i n x).Calls c (39 * a + 2 * b) := by
  have k (m : Machine) (sid t) : (m.keying i n sid t []).Calls c (2 * a + b) := calls_keying ha hb i n m sid t []
  have f := calls_fetch hf m
  cases x with
  | inl x =>
    simp only [step]; unfold start
    split
    · refine bind_le (f _ _ _) (fun r => ?_) (b := 2 * a + b) (by omega)
      split; exacts [k _ _ _, trivial]
    · trivial
    · refine Prog.Calls.ite (bind_le (f _ _ _) (fun r => ?_) (b := 2 * a + b) (by omega)) trivial
      split; exacts [k _ _ _, trivial]
    · exact Prog.Calls.ite (bind_le (calls_enter hf _) (fun _ => pure _ 0) (by omega)) trivial
    · rename_i old _ _
      cases m.stored old with
      | none => trivial
      | some y =>
        refine bind_le (f _ _ _) (fun r => ?_) (b := a + b) (by omega)
        split; exacts [calls_batch ha hb i n _ _ _ _ _ _, trivial]
    · exact Prog.Calls.ite ((calls_online ha hb i n _ _ _ _ _ _).mono (by omega)) trivial
    · trivial
    · trivial
  | inr x =>
    simp only [step]
    split
    · exact (calls_keying ha hb i n m _ _ _).mono (by simp; omega)
    · exact (calls_join ha hf hb n m _ _ _ _ _).mono (by omega)
    · exact (calls_batch ha hb i n m _ _ _ _ _).mono (by omega)
    · exact (calls_online ha hb i n m _ _ _ _ _).mono (by omega)
    · exact (calls_gather ha n m _ _ _ _ _).mono (by omega)
    · trivial
end Block.Machine
