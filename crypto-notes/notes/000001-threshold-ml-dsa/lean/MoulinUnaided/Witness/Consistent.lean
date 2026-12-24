import MoulinUnaided.Statement.Consistent
import MoulinUnaided.Witness.Main
/-! # The goals of key consistency speak of runs that happen -/
noncomputable section
set_option synthInstance.maxSize 1024
namespace MoulinUnaided.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open IdealSigner (Oracle)

/-- **An honest party notes a key and stores a share under it**, with a positive chance. -/
def Keeps : Prop := 0 < (model caps).adv (.random Oracle.law) {1}
  (fun _ g => pure (∃ o h, Stores g.log g.state o h ∧ NotedIn g.log (fun _ => True) h.key)) fun _ => keygen
/-- After key generation, it returns the sum of the load shifted by 1 in each place of the key. -/
def shifter : Adversary (scheme caps) (Forgery τ) := fun _ => do
  let (key, _) ← keygen; let t := Task.batch 0 ⟨key, com⟩ {0, 1} .small
  name 1 t
  let (_, d) ← round 1 (.inl (.other (.batch 1 0 {0, 1} .small))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load + ((1, 0, 0) : Auth)) (d .dw)
  vow 1 y ⟨1, t, none, [y]⟩; let _ ← go 1 (.inr .go)
  pure ⟨⟨key, com⟩, [], [], 0, fun _ => false⟩
/-- A false variant of `Truth`: no false key is ever loaded. It fails where the one-time keys of the check are 0. -/
def NeverFalse : Prop := ∀ Q C A, Q.names = 1 → falsehood Q C A = 0

theorem keeps : Keeps := adv_pos (cmd := cmd []) fun _ c A => (can_keygen (one []) rfl A).mono <| by
  rintro _ c ⟨-, B, -, A⟩
  refine mem_true ⟨0, hold0, ⟨0, _, A.told.corrupt ▸ by simp [bad], A.state ▸ stored_0, rfl⟩, 0, 0, _, (A.told.started ..).2 ⟨rfl, one_pos, rfl⟩,
    ⟨0, rfl, trivial⟩, (A.told.noted ..).2 ⟨rfl, List.mem_singleton_self _⟩⟩
abbrev shifted : In := .loaded (1, 0, 0) 0
theorem misloads : 0 < falsehood caps {1} shifter := adv_pos (cmd := cmd []) fun _ c A => by
  refine .bind ((can_keygen (one []) rfl A).mono ?_)
  rintro _ c ⟨rfl, B, F, A⟩
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 := ⟨rfl, rfl⟩
  refine .bind ((can_name A 1 bat).mono fun _ _ A => .bind ((can_round (o := none) (l := []) (m' := bm []) (b' := prep1) (v := 0)
    (one []) A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) F rfl ?_).mono ?_))
  · simp only [cmd, Machine.step, Machine.start, stored_0, Option.elim]
    refine mem_fetch ?_ ?_ (mem_map batch0 (zero_batch _) rfl) ?_
    · rw [name1, prep0, name0]; simp [Prep.may, Prep.give, Prep.empty, bad, Task.S]
    · rw [name1, prep0, name0]; simp [Prep.give, Prep.empty]
    · rw [deliver1]; exact mem_of_eq (b₀ ..)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [z, zero_add]
  refine .bind ((can_vow (m' := bm [shifted]) (m'' := bm [.committed, shifted]) (one []) A (pair1 _ _) F rfl rfl ?_ ?_).mono ?_)
  · rw [bm_step, bm, bm, ← set_set m1 1 (Run.batch 1 bat 0 hold0 []) (Run.batch 1 bat 0 hold0 [shifted])]
    refine run_commit ?_ _
    rw [show (m1.set 1 _).got = m1.got from rfl, got_1]; simp [got1, Batch.check_total, batch0]
  · rw [bm_step, bm, bm, ← set_set m1 1 (Run.batch 1 bat 0 hold0 [shifted]) (Run.batch 1 bat 0 hold0 [.committed, shifted])]; rfl
  rintro _ _ ⟨B, p, F, A⟩
  have last : Run0 table ((bm [.committed, shifted]).step 0 1 (.inr .go)) (prep1, 0) B = .pure (((none, []),
      { (bm [.committed, shifted]).set 1 none with loaded := update m1.loaded 1 (some ⟨bat, 1, 0, hold0, (1, 0, 0), 0⟩) }), (prep1, 0),
      (B.act bad 0 (.passes (Place.at ⟨1, bat, none, [shifted]⟩))).2) := by rw [bm_step]; exact run_passes p
  refine .bind ((can_go (one []) A (.inl ⟨rfl, rfl⟩) (mem_of_eq last)).mono fun _ c ⟨_, A⟩ => .pure ?_)
  refine mem_then _ (mem_pure _) (mem_true (.inr ⟨0, 1, ⟨bat, 1, 0, hold0, (1, 0, 0), 0⟩, named0,
    deliver bad bat named0 ⟨0, batch0.total Size.small.row, 0, fun a => (batch0.tries a).e⟩ 0, A.told.corrupt ▸ by simp [bad],
    by rw [A.state]; simp only [update_self], ?_, by rw [A.shared]; simp only [prep1, Prep.give, update_self], ?_⟩))
  · rw [A.shared, prep1, name1]; simp only [Prep.give, update_self]
  · have lead : bat.lead c.log.Corrupt = 0 := by
      rw [A.told.corrupt]; exact Nat.sInf_eq_zero.2 (.inl ⟨by simp [Task.S], by simp [bad]⟩)
    simp only [lead, deliver1]
    simp only [A.shared, keyVec_zero, named0, Pi.zero_apply, sum_const_zero, add_zero]
    exact fun e => one_ne_zero ((zero_add _).symm.trans (congrFun e 0))
theorem canBeFalse : ¬ NeverFalse := fun h => misloads.ne' (h caps {1} shifter rfl)
end MoulinUnaided.Witness
