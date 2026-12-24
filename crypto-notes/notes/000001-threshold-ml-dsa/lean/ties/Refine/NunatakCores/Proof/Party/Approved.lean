import Refine.NunatakCores.Proof.Party.Start
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores.Proof
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

omit X in
theorem blocks_iff {α : Type} [Inhabited α] (g : α → Bytes) (hg : ∀ v, (g v).length = 32) (l : List α) (b : Bytes) (hb : 32 * l.length ≤ b.length) :
    (∀ j < l.length, g l[j]! = (b.drop (32 * j)).take 32) ↔ b.take (32 * l.length) = l.flatMap g := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons] at hb
    have e : b.take (32 * (l.length + 1)) = b.take 32 ++ (b.drop 32).take (32 * l.length) := by
      rw [show 32 * (l.length + 1) = 32 + 32 * l.length by ring, List.take_add]
    have ih := ih (b.drop 32) (by simp; omega)
    have l1 : (b.take 32).length = (g x).length := by rw [hg, List.length_take]; omega
    rw [List.length_cons, e, List.flatMap_cons, Nat.forall_lt_succ_left]
    simp only [List.drop_drop, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.mul_zero, List.drop_zero, Nat.mul_add, Nat.mul_one,
      Nat.add_comm _ 32] at ih ⊢
    rw [ih]
    exact ⟨fun ⟨u, v⟩ => by rw [u, v], fun u => ⟨(List.append_inj u l1).1.symm, (List.append_inj u l1).2⟩⟩

omit X in
theorem mac_length (P : Party) (A : Approval) (g : Bytes) (l a j : ℕ) : (Signer.mac P A g l a j).length = 32 := by
  simp [Signer.mac, approval, short, Mldsa.read]

theorem macs_loop {P : Party} (h : FitParty P) (A : Approval) (g : Array U8 64#usize) (b : Slice U8) (from' : alloc.vec.Vec Usize)
    (hf : ∀ v ∈ from'.val, v.val < P.share.group.profile.n.val) (hb : 32 * from'.val.length ≤ b.val.length) :
    Party.approvals_loop0 ⟨0#usize, from'.len⟩ P.share.me P.layer b from' true (Array.make 4#usize [P.share.group.kid, P.keys.«name», g, A.message])
      ⦃ r => (r = true ↔ ∀ j < (nats from'.val).length,
        Signer.mac P A (bytes g.val) (nats from'.val)[j]! (nats from'.val)[j]! P.share.me.val = ((bytes b.val).drop (32 * j)).take 32) ⦄ := by
  unfold Party.approvals_loop0
  have big := b.property
  refine spec_mono (all_loop _ (fun j => Signer.mac P A (bytes g.val) (nats from'.val)[j]! (nats from'.val)[j]! P.share.me.val =
    ((bytes b.val).drop (32 * j)).take 32) _ _ true (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < from'.val.length := by simpa using hi
    have hv := hf _ (List.getElem_mem hi)
    have hl : from'.val[i.val].val < P.layer.val.val.length := by rw [h.layer_length]; exact hv
    simp only [Party.approvals_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Pool.index_eq _ _ hi,
      Pool.index_eq _ _ hl]
    refine spec_bind (approval_spec ..) fun want hw => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s1, e6, e7⟩
    refine spec_bind (SeedEngine.Proof.same_spec ..) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have n : (nats from'.val)[i.val]! = from'.val[i.val].val := by simp [nats, hi]
    have k : (Signer.layer P)[from'.val[i.val].val]! = bytes (P.layer.val.val[from'.val[i.val].val]).val := by simp [Signer.layer, keyBytes, hl]
    rw [Bool.and_eq_true, hc, n, Signer.mac, k, ← bytes_inj, e6, List.slice, bytes_take, bytes_drop, e3, show i5.val - 32 * i.val = 32 by omega]
    simp only [Array.val_to_slice, hw]
    rfl
  · intro it it' x e
    simp [Party.approvals_loop0.body, e]
  · intro r hr
    simpa using hr

/-- A ready attempt of the batch g keeps the digest of the message. -/
def mark (g msg : Array U8 64#usize) (o : pool.Open) : pool.Open := if o.batch = g ∧ o.flight.isNone then { o with approved := some msg } else o

omit X in
theorem mark_loop (v : alloc.vec.Vec pool.Open) (msg g : Array U8 64#usize) :
    Party.approvals_loop1 ⟨0#usize, v.len⟩ v msg g ⦃ r => r.val = v.val.map (mark g msg) ⦄ := by
  unfold Party.approvals_loop1
  refine index_loop _ (fun k (w : alloc.vec.Vec pool.Open) => ∀ j, w.val[j]? = if j < k then v.val[j]?.map (mark g msg) else v.val[j]?) _ _ _ v
    (by simp) (by simp) ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < v.val.length := by simpa using hi
    have wi : w.val[i.val]? = some v.val[i.val] := by rw [hw, if_neg (lt_irrefl _), List.getElem?_eq_getElem hi]
    have keep : mark g msg v.val[i.val] = v.val[i.val] → ∀ j, w.val[j]? = if j < i.val + 1 then v.val[j]?.map (mark g msg) else v.val[j]? := by
      intro c j
      by_cases d : j = i.val
      · subst d; rw [wi, if_pos (by omega), List.getElem?_eq_getElem hi, Option.map_some, c]
      · rw [hw]; simp only [show j < i.val + 1 ↔ j < i.val by omega]
    simp only [Party.approvals_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vec_get _ _ wi, vec_get_mut _ _ wi, array_eq, core.option.Option.is_none]
    split
    · rename_i c
      split
      · rename_i c'
        refine (spec_ok _).2 ⟨_, rfl, fun j => ?_⟩
        have lw := (List.getElem?_eq_some_iff.1 wi).1
        rw [alloc.vec.Vec.set_val_eq]
        by_cases d : j = i.val
        · subst d
          rw [List.getElem?_set_self lw, if_pos (by omega), List.getElem?_eq_getElem hi, Option.map_some, mark, if_pos ⟨by simpa using c, c'⟩]
        · rw [List.getElem?_set_ne (Ne.symm d), hw]; simp only [show j < i.val + 1 ↔ j < i.val by omega]
      · rename_i c'
        exact (spec_ok _).2 ⟨_, rfl, keep (if_neg fun x => c' x.2)⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, keep (if_neg fun x => c (by simp [x.1]))⟩
  · intro it it' w e hw
    simp only [Party.approvals_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem? fun j => ?_⟩
    rw [hw, List.getElem?_map]
    split
    · rfl
    · rename_i c; rw [List.getElem?_eq_none (by simpa using c)]; rfl

omit X in
theorem opened_mark {φ : Type} (ρ : pool.Flight → φ) (g msg : Array U8 64#usize) (o : pool.Open) : opened ρ (mark g msg o) =
    if (opened ρ o).key.1 = bytes g.val ∧ (opened ρ o).flight.isNone then { opened ρ o with approved := some (bytes msg.val) } else opened ρ o := by
  have : ((opened ρ o).key.1 = bytes g.val ∧ (opened ρ o).flight.isNone) ↔ (o.batch = g ∧ o.flight.isNone) := by
    simp only [opened, arr_inj, Option.isNone_map]
  unfold mark
  by_cases c : o.batch = g ∧ o.flight.isNone
  · rw [if_pos c, if_pos (this.2 c)]; rfl
  · rw [if_neg c, if_neg (mt this.1 c)]

theorem approved_spec (_W : Words64) {P : Party} (h : FitParty P) (A : Approval) (i : Usize) (b : Slice U8) (out : Bytes) {a : pool.Open}
    (ha : P.pool.attempts.val[i.val]? = some a) :
    Party.approvals P A i b ⦃ r P' => Did P out b.val.length (Signer.approved P A (memory flying P.pool) (opened flying a) (bytes b.val))
      (counted r) P' out ⦄ := by
  obtain ⟨-, h2, -⟩ := h.opened ha
  unfold Party.approvals Signer.approved
  simp only [vec_get _ _ ha, bind_tc_ok]
  refine spec_bind (SeedEngine.Batch.Proof.members_spec _) fun from' hf => ?_
  have ea : listed (opened flying a).approvers = nats from'.val := hf.symm
  have small : from'.val.length ≤ 32 := by have := SeedEngine.Batch.Proof.listed_le a.approvers.val; rwa [← hf, nats_length] at this
  simp only [ea, nats_length, bytes_length]
  step as ⟨c, hc⟩
  split
  · rw [if_pos (.inl (by simp_all))]
    exact (spec_ok _).2 ⟨rfl, h, rfl, rfl⟩
  · have pos : 0 < from'.val.length := by rw [List.length_pos_iff]; simp_all
    step as ⟨i2, e2⟩
    split
    · rw [if_pos (.inr (by scalar_tac))]
      exact (spec_ok _).2 ⟨rfl, h, rfl, rfl⟩
    · have hb : 32 * from'.val.length ≤ b.val.length := by scalar_tac
      rw [if_neg (by omega)]
      step as ⟨both, eb⟩
      have apart : Disjoint (members a.approvers.val) (members a.signers.val) :=
        (h.pool.attempts _ (List.mem_of_getElem? (memory_at id ha))).2.1.2.1
      have zero : both = 0#u32 := UScalar.eq_of_val_eq
        ((show both.val = (a.approvers &&& a.signers).val from eb).trans ((SeedEngine.Proof.Naming.members_disjoint _ _).1 apart))
      rw [if_neg (by simp [zero])]
      refine spec_bind (macs_loop h A a.batch b from' (fun v hv => Sign.listed_lt h2 _ (hf ▸ List.mem_map_of_mem hv)) hb) fun good hg => ?_
      rw [blocks_iff (fun v => Signer.mac P A (bytes a.batch.val) v v P.share.me.val) (fun v => mac_length ..) _ _ (by simpa using hb), nats_length] at hg
      split
      · rw [if_neg (by exact not_not.2 (hg.1 ‹_›))]
        refine spec_bind (mark_loop ..) fun v hv => ?_
        step as ⟨i6, e6⟩
        refine ⟨rfl, h.touch (fun _ x => if x.key.1 = bytes a.batch.val ∧ x.flight.isNone then { x with approved := some (bytes A.message.val) } else x)
          ?_ fun j x hx => ?_, by simp [counted, e6], hb, by simp, by simp, ?_⟩
        · simp only [memory, hv, List.map_map, Memory.mk.injEq, true_and]
          refine List.ext_getElem? fun j => ?_
          simp only [List.getElem?_map, List.getElem?_mapIdx]
          cases P.pool.attempts.val[j]? with
          | none => rfl
          | some x => exact congrArg some (opened_mark ..)
        · have := (h.pool.attempts x (List.mem_of_getElem? hx)).2.2.2.2.2
          split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, this⟩
        · simp only [memory, hv, List.map_map, Memory.mk.injEq, true_and]
          exact List.map_congr_left fun x _ => opened_mark ..
      · rw [if_pos (by exact mt hg.2 ‹_›)]
        exact (spec_ok _).2 ⟨rfl, h, rfl, rfl⟩

end Refine.NunatakCores
