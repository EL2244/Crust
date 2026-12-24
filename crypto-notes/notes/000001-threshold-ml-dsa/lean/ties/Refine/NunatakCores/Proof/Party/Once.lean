import Refine.NunatakCores.Proof.Party.Fly
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

namespace Once
/-- The first two parts of the claim. -/
def Keeps (m m' : Memory Flying) : Prop := m'.Apart ∧ ∀ x' ∈ m'.items, ∃ x ∈ m.items, x'.id = x.id ∧ x'.item = x.item
variable {m m' : Memory Flying} {i : ℕ} {a : Opened Flying}
theorem of_below (h : m.Apart) (s : Memory.Below (· = .free) m m') : Keeps m m' :=
  ⟨(s.shrinks (fun _ e => by cases e) h).1, (s.shrinks (fun _ e => by cases e) h).2.1⟩
theorem keys_refly (o : Option Flying) : (m.refly i o).keys = m.keys := by
  refine List.ext_getElem? fun j => ?_
  simp only [Memory.keys, Memory.refly, List.getElem?_map, List.getElem?_modify]
  cases m.attempts[j]? <;> simp
  split <;> rfl
theorem mem_refly (ha : m.attempts[i]? = some a) {o : Option Flying} {x : Opened Flying} (hx : x ∈ (m.refly i o).attempts) :
    x = { a with flight := o } ∨ ∃ j ≠ i, m.attempts[j]? = some x := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  by_cases c : j = i
  · subst c; rw [Memory.refly_at _ _ _ ha] at hj; exact .inl (Option.some.inj hj).symm
  · exact .inr ⟨j, c, by simpa [Memory.refly, List.getElem?_modify_ne _ _ (Ne.symm c)] using hj⟩
theorem Keeps.refly (k : Keeps m m') (o : Option Flying) : Keeps m (m'.refly i o) := by
  refine ⟨?_, k.2⟩
  unfold Memory.Apart; rw [keys_refly]; exact k.1
theorem alone (h : m.Apart) (ha : m.attempts[i]? = some a) (f' : Flying) : ∀ x ∈ (m.refly i (some f')).attempts,
    if x.key = a.key then (some f').isSome ∧ x = { a with flight := some f' } else x ∈ m.attempts := by
  intro x hx
  rcases mem_refly ha hx with rfl | ⟨j, c, hj⟩
  · exact (if_pos rfl).mpr ⟨rfl, rfl⟩
  · refine (if_neg fun e => ?_).mpr (List.mem_of_getElem? hj)
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    exact c ((List.Nodup.getElem_inj_iff h.2.1 (hi := by simpa [Memory.keys] using hj') (hj := by simpa [Memory.keys] using hi)).1
      (by simpa [Memory.keys] using e))
end Once
open Once

theorem entry_refused {P A} {m m' : Memory Flying} {b why} (h : m.Apart) (e : Signer.entry P A m b = some (.error why, m')) : m.Shrinks m' := by
  have same : m.Shrinks m := (Memory.Below.refl (ok := (· = .free)) m).shrinks (fun _ e => by cases e) h
  have none : m.Shrinks ⟨[], []⟩ := ⟨by simp [Memory.Apart, Memory.names, Memory.keys], by simp, by simp⟩
  have shut : ∀ i, m.Shrinks (m.close i) := fun i => ((spentOnce_holds _ m h).2.1 i).1
  have h1 : ∀ a b, Signer.approved P A m a b = (.error why, m') → m.Shrinks m' := fun a b e => by
    unfold Signer.approved at e
    dsimp only at e
    repeat' split at e
    all_goals cases e <;> exact same
  have h2 : ∀ i a, Signer.start P A m i a = (.error why, m') → m.Shrinks m' := fun i a e => by
    unfold Signer.start at e
    dsimp only at e
    split at e <;> cases e
    exact same
  have h3 : ∀ i f b, Signer.reply P m i f b = (.error why, m') → m.Shrinks m' := fun i f b e => by
    unfold Signer.reply at e
    dsimp only at e
    generalize (if P.share.group.profile.stages.val < f.sent then _ else _ : ℕ) = len at e
    generalize take _ _ _ _ _ = x at e
    split at e
    · cases e; exact same
    split at e
    · cases e; exact same
    split at e
    · cases e
    split at e
    · cases e; exact same
    split at e <;> cases e
    exact none
  have h4 : ∀ i a f, Signer.advance P m i a f = some (.error why, m') → m.Shrinks m' := fun i a f e => by
    unfold Signer.advance at e
    dsimp only at e
    split at e
    · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 e; cases e
    split at e
    · cases e; exact shut _
    split at e <;> obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 e <;> cases e
  unfold Signer.entry at e
  dsimp only at e
  generalize (if P.share.group.profile.approvers.val = 0 then 3 else 4) = top at e
  split at e
  · cases e; exact same
  split at e
  · exact (Prod.mk.inj (Option.some.inj e)).2 ▸ same
  split at e
  · cases e
  split at e
  · exact h1 _ _ (Option.some.inj e)
  split at e
  · exact h2 _ _ (Option.some.inj e)
  split at e
  · cases e; exact same
  split at e
  exacts [h3 _ _ _ (Option.some.inj e), h4 _ _ _ e]

theorem once_holds : Once := by
  intro P A m b m' h
  refine ⟨fun _ => entry_refused h, fun len more e => ?_⟩
  dsimp only
  suffices s : Keeps m m' ∧ _ from ⟨s.1.1, s.1.2, s.2⟩
  have same : Keeps m m := of_below h (.refl m)
  unfold Signer.entry at e
  dsimp only at e
  have top4 : (if P.share.group.profile.approvers.val = 0 then 3 else 4) ≤ 4 := by split <;> omega
  generalize (if P.share.group.profile.approvers.val = 0 then 3 else 4) = top at e top4
  generalize (b.getD 0 0).val = kind at e ⊢
  split at e
  · cases e
  rename_i range
  split at e
  · obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    split at e <;> cases e
    exact ⟨same, (if_neg (by omega)).mpr ⟨rfl, fun _ x => .inl x⟩⟩
  rename_i i a c
  obtain ⟨i', hi, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨a', ha, c⟩ := Option.map_eq_some_iff.1 c
  cases c
  have ta : Signer.target m b = some a := by rw [Signer.target, hi]; exact ha
  have shut : ∀ x ∈ (m.close i).attempts, x ∈ m.attempts := fun x hx => (Memory.close_below m i).subset hx
  split at e
  · cases e
    exact ⟨of_below h (Memory.close_below _ _), (if_neg (by omega)).mpr ⟨rfl, fun x hx => .inl (shut x hx)⟩⟩
  split at e
  · have e := Option.some.inj e
    unfold Signer.approved at e
    dsimp only at e
    split at e
    · cases e
    rename_i c1
    split at e <;> cases e
    rename_i c2
    refine ⟨⟨?_, fun x hx => ⟨x, hx, rfl, rfl⟩⟩, (if_neg (by omega)).mpr ⟨rfl, fun x hx => ?_⟩⟩
    · have : ∀ g : Opened Flying → Opened Flying, (∀ x, (g x).key = x.key) → Memory.Apart ⟨m.items, m.attempts.map g⟩ := fun g hg => by
        have : Memory.keys ⟨m.items, m.attempts.map g⟩ = m.keys := by simp [Memory.keys, Function.comp_def, hg]
        unfold Memory.Apart; rw [this]; exact h
      exact this _ fun x => by split <;> rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      split
      · rename_i c3
        refine .inr ⟨a, ta, .inr ⟨‹_›, ⟨fun z => c1 (.inl (by simp [z, listed])), ?_⟩, y, hy, c3.1, by simpa using c3.2, rfl⟩⟩
        rw [← not_not.1 c2]; exact List.take_prefix ..
      · exact .inl hy
  split at e
  · have e := Option.some.inj e
    unfold Signer.start at e
    dsimp only at e
    split at e <;> cases e
    rename_i c1
    have n : a.flight = none := Option.not_isSome_iff_eq_none.1 (mt Or.inl c1)
    refine ⟨same.refly _, (if_pos (.inl ‹_›)).mpr ⟨a, ta, _, ?_, alone h ha _⟩⟩
    unfold Signer.Advances
    simp only [n, and_self, and_true]
    exact fun z => by_contra fun y => c1 (.inr ⟨z, y⟩)
  split at e
  · cases e
  rename_i f c
  obtain ⟨hf, c⟩ := Option.filter_eq_some_iff.1 c
  have c := of_decide_eq_true c
  split at e
  · rename_i k1
    have e := Option.some.inj e
    unfold Signer.reply at e
    dsimp only at e
    generalize (if P.share.group.profile.stages.val < f.sent then _ else _ : ℕ) = len' at e
    split at e
    · cases e
    split at e
    · cases e
    rename_i s t et
    have k : (P.share.group.profile.stages.val < f.sent → ∃ x, unpackQ 11 (((b.drop 10).drop (replyBytes P.share.group.profile f.sent)).take 32) = some x ∧
        Check P.share s f.own (fOf x, kOf (((b.drop 10).drop (replyBytes P.share.group.profile f.sent + 32)).take 32))) → ∀ {m' more},
        m' = (if t then Signer.fly m i { f with view := s, d := next f.d ((b.drop 10).take (replyBytes P.share.group.profile f.sent)), waits := false }
          else m.close i) → more = ([] : Bytes) → Keeps m m' ∧ more = [] ∧ ∀ a' ∈ m'.attempts, a' ∈ m.attempts ∨ ∃ a ∈ Signer.target m b,
            kind = 1 ∧ (∃ f ∈ a.flight, ∃ f', f.message = bytes A.message.val ∧ f.waits ∧ Signer.Takes P f (b.drop 10) f' ∧
              a' = { a with flight := some f' }) ∨ kind = 4 ∧ Signer.Macs P A a (b.drop 10) ∧ ∃ y ∈ m.attempts, y.key.1 = a.key.1 ∧
              y.flight = none ∧ a' = { y with approved := some (bytes A.message.val) } := by
      rintro ch _ _ rfl rfl
      cases t
      · exact ⟨of_below h (Memory.close_below _ _), rfl, fun x hx => .inl (shut x hx)⟩
      · refine ⟨same.refly _, rfl, fun x hx => ?_⟩
        rcases mem_refly ha hx with rfl | ⟨j, -, hj⟩
        · exact .inr ⟨a, ta, .inl ⟨k1, f, hf, _, c.1, c.2.2 k1, ⟨s, et, rfl, ch⟩, rfl⟩⟩
        · exact .inl (List.mem_of_getElem? hj)
    rw [if_neg (by omega)]
    split at e
    · cases e; exact k (fun z => by omega) rfl rfl
    split at e
    · cases e
    rename_i x ex
    split at e <;> cases e
    exact k (fun _ => ⟨x, ex, ‹_›⟩) rfl rfl
  have w : f.waits = false := by simpa using mt c.2.1 ‹_›
  rw [if_pos (by omega)]
  unfold Signer.advance at e
  dsimp only at e
  split at e
  · rename_i last
    obtain ⟨x, ex, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    refine ⟨of_below h (Memory.close_below _ _), a, ta, none, ?_, fun x hx => (if_neg fun e => ?_).mpr (shut x hx)⟩
    · unfold Signer.Advances
      simp only [hf, if_pos last]
      exact ⟨c.1, w, ex, trivial⟩
    · exact ((leaves_holds _ m h).1 i a ha).1 (e ▸ List.mem_map_of_mem hx)
  rename_i last
  split at e
  · cases e
  rename_i k m1 sp
  obtain ⟨s1, s2, s3, a', ha', s4, s5⟩ := (spentOnce_holds _ m h).1 _ _ _ _ sp
  cases ha.symm.trans ha'
  have at1 := Memory.spend_attempts sp
  have ha1 : m1.attempts[i]? = some a := at1 ▸ ha
  have kp : Keeps m m1 := of_below h (Memory.spend_below sp)
  split at e <;> rename_i blk <;> obtain ⟨x, ex, e⟩ := Option.map_eq_some_iff.1 e <;> cases e <;>
    refine ⟨kp.refly _, a, ta, _, ?_, at1 ▸ alone s3.1 ha1 _⟩ <;> unfold Signer.Advances
  · simp only [hf, if_neg last, if_pos blk]
    exact ⟨c.1, w, k, s1, s4, s5, s2, ex, trivial⟩
  · simp only [hf, if_neg last, if_neg blk]
    exact ⟨c.1, w, k, s1, s4, s5, s2, x.2, ex, rfl⟩

end Refine.NunatakCores
