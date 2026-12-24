import Refine.NunatakCores.Proof.Party.Fit
import Refine.NunatakCores.Proof.Sign.Digests
import Refine.NunatakCores.Proof.Profile.Rows
import Refine.NunatakCores.Proof.View.Take
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Order
import Refine.SeedEngine.Proof.Plan.Calls
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

theorem flying_inj {p : Profile} {f f' : pool.Flight} (h : FitFlight p f) (h' : FitFlight p f') (e : flying f = flying f') : f = f' := by
  obtain ⟨a, b, c, d, x, ⟨y, z⟩, u⟩ := f
  obtain ⟨a', b', c', d', x', ⟨y', z'⟩, u'⟩ := f'
  simp only [flying, Flying.mk.injEq, Prod.mk.injEq, bytes_inj] at e
  obtain ⟨e1, e2, e3, e4, e5, ⟨e6, e7⟩, e8⟩ := e
  rw [Aeneas.Std.Array.ext _ _ e1, show b = b' from Proof.shown_inj h.1 h'.1 e2, Aeneas.Std.Array.ext _ _ e3, UScalar.eq_of_val_eq e4, e5,
    show y = y' from faithful_holds.2.1 _ _ h.2.1 h'.2.1 e6, show z = z' from faithful_holds.1 e7, alloc.vec.Vec.ext _ _ e8]

theorem withdraw_spec {P : Party} (h : FitParty P) : Party.withdraw P ⦃ P' => With P P' (Memory.closeFlights
    { memory id P.pool with attempts := (memory id P.pool).attempts.map fun a => { a with approved := none } }) ⦄ := by
  unfold Party.withdraw Party.withdraw_loop
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec pool.Open => v.val = P.pool.attempts.val.map fun a => { a with approved := none }) ?_ fun v hv => ?_
  · refine index_loop _ (fun i (v : alloc.vec.Vec pool.Open) =>
      v.val = P.pool.attempts.val.mapIdx fun j a => if j < i then { a with approved := none } else a) _ _ _ _ (by simp)
      (List.ext_getElem (by simp) (by simp)) ?_ ?_
    · rintro i it it' v hi e h1
      have l : v.val.length = P.pool.attempts.val.length := by simp [h1]
      have hi : i.val < P.pool.attempts.val.length := by simpa using hi
      simp only [Party.withdraw_loop.body, e, bind_tc_ok]
      step as ⟨o, back, ho, hb⟩
      refine ⟨_, rfl, List.ext_getElem (by simp [hb, l]) fun j a b => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem_set, List.getElem_mapIdx, ho, h1]
      by_cases c : i.val = j
      · subst c; simp
      · rw [if_neg c]; exact if_congr (by omega) rfl rfl
    · rintro it it' v e h1
      simp only [Party.withdraw_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h1.trans (List.ext_getElem (by simp) fun j a b => ?_)⟩
      have : j < P.pool.attempts.val.length := by simpa using a
      simp [this]
  have e : memory id { P.pool with attempts := v } =
      { memory id P.pool with attempts := (memory id P.pool).attempts.map fun a => { a with approved := none } } := by
    simp [memory, hv, opened, Function.comp_def]
  have f : FitParty { P with pool := { P.pool with attempts := v } } := h.touch (fun _ a => { a with approved := none })
    (by rw [e]; exact congrArg _ (List.ext_getElem (by simp) (by simp)))
    fun i a ha => ⟨rfl, rfl, rfl, rfl, rfl, (h.pool.attempts a (List.mem_of_getElem? ha)).2.2.2.2.2⟩
  refine spec_bind (pools_holds _ id _ P.limits).2.2.2.2.1 fun pl e' => (spec_ok _).2 ⟨rfl, e ▸ e', ?_⟩
  exact f.below (e' ▸ Memory.closeFlights_below _)

variable [X : nunatak_cores.Ext]
theorem approve_loop_spec {P : Party} (h : FitParty P) (A : Approval) (g : Array U8 64#usize) (S : ℕ) (hS : S < 2 ^ P.share.group.profile.n.val)
    (v : alloc.vec.Vec Usize) (hv : nats v.val = listed S) :
    Party.approve_loop P ⟨0#usize, v.len⟩ P.layer v (alloc.vec.Vec.new U8) (Array.make 4#usize [P.share.group.kid, P.keys.«name», g, A.message])
      ⦃ r => bytes r.val = (listed S).flatMap fun l => Signer.mac P A (bytes g.val) l P.share.me.val l ⦄ := by
  unfold Party.approve_loop
  have big := @usize_big
  have len : v.val.length ≤ 32 := by rw [← nats_length, hv]; exact Batch.Proof.listed_le S
  refine index_loop _ (fun i (o : alloc.vec.Vec U8) => o.val.length = 32 * i ∧
    bytes o.val = ((listed S).take i).flatMap fun l => Signer.mac P A (bytes g.val) l P.share.me.val l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [Party.approve_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have ej : (listed S)[i.val]? = some j.val := by rw [← hv, hj]; simp [nats, hi]
    have lt : j.val < P.layer.val.val.length := h.layer_length ▸ Proof.Sign.listed_lt hS _ (List.mem_of_getElem? ej)
    step as ⟨z, hz⟩
    subst hz
    step as ⟨k, hk⟩
    refine spec_bind (Proof.approval_spec _ _ _ _) fun a ha => ?_
    simp only [ct.open, lift, bind_tc_ok]
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', h1]; omega, ?_⟩
    rw [ho', List.take_add_one, ej, bytes_append, h2, List.flatMap_append, to_slice_val, ha]
    simp [Signer.mac, Signer.layer, keyBytes, hk, lt]
  · rintro it it' o e ⟨-, h2⟩
    simp only [Party.approve_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h2, List.take_of_length_le (by simp [← hv])]

theorem approve_spec (_W : Words64) {P : Party} (A : Approval) (b : Slice U8) (h : FitParty P) :
    Party.approve P A b ⦃ r => Matches Sent r (Signer.approves P A (bytes b.val)) ⦄ := by
  have row := h.row
  have := row.n_le
  have := h.share.me
  unfold Party.approve Signer.approves
  dsimp only
  split
  · have : b.val.length ≠ 68 := by scalar_tac
    simp [this, Matches]
  have len : b.val.length = 68 := by scalar_tac
  rw [if_neg (by simp [len])]
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨S, hS⟩
  have eS : S.val = number ((bytes b.val).drop 64) := by
    rw [show S = core.num.U32.from_le_bytes (Array.make 4#usize [i1, i2, i3, i4]) from UScalar.eq_of_val_eq (congrArg BitVec.toNat hS),
      u32_from_le, e1, e2, e3, e4, ← bytes_drop]
    congr 2
    refine List.ext_getElem (by simp [len]) fun i h1 h2 => ?_
    have : i < 4 := by simpa using h1
    interval_cases i <;> simp
  have eg : bytes (back s2).val = (bytes b.val).take 64 := by
    rw [hb, Array.from_slice_val _ _ (by rw [hs2]; simpa using ‹s1.length = 64›), hs2, hs1, ← bytes_take]; rfl
  rw [← eS, ← eg]
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (Proof.t_spec row) fun i7 e7 => ?_
  refine spec_bind (Pₘ := fun x => x = (P.share.group.profile, back s2,
    decide ((members S.val).card = T P.share.group.profile ∧ S.val < 2 ^ P.share.group.profile.n.val))) ?_ ?_
  · have c : i6 = i7 ↔ (members S.val).card = T P.share.group.profile := by rw [← e5, ← e7]; scalar_tac
    split
    · step as ⟨i8, e8⟩
      have : i8 = 0#u32 ↔ S.val < 2 ^ P.share.group.profile.n.val := by
        rw [← Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _), ← Nat.shiftRight_eq_div_pow, ← e8]; scalar_tac
      simp [this, c.1 ‹_›]
    · simp [mt c.2 ‹_›]
  rintro _ rfl
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun x => x = true ↔ ((members S.val).card = T P.share.group.profile ∧ S.val < 2 ^ P.share.group.profile.n.val) ∧
    0 < P.share.group.profile.approvers.val) ?_ fun fits hf => ?_
  · split
    · rename_i c; simp only [decide_eq_true_eq] at c; simp [c]
    · rename_i c; simp only [decide_eq_true_eq] at c; simp [c]
  simp only [array_ne, bind_tc_ok, Signer.Under]
  by_cases c1 : A.kid = P.share.group.kid
  swap
  · simp [c1, Matches]
  by_cases c2 : A.tr = P.share.group.tr
  swap
  · simp [c1, c2, Matches]
  by_cases c3 : fits = true
  swap
  · have := mt hf.2 c3
    simp only [c1, c2, c3, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
    rw [if_neg (by tauto)]; simp [Matches]
  obtain ⟨⟨f1, f2⟩, f3⟩ := hf.1 c3
  simp only [c1, c2, c3, f1, f2, f3, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, if_true, true_and]
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  have c : i9 = 1#u32 ↔ S.val.testBit P.share.me.val = true := by
    have := Naming.members_mem S.val P.share.me.val (by omega)
    rw [mem_members, ← e8, and_iff_right (show P.share.me.val < 32 by omega)] at this
    rw [this, UScalar.eq_equiv, e9, UScalar.val_and]; rfl
  split
  · simp [c.1 ‹_›, Matches]
  rw [if_pos (mt c.2 ‹_›)]
  refine spec_bind (Batch.Proof.members_spec S) fun v hv => spec_bind (approve_loop_spec h A _ _ f2 v hv) fun o ho => (spec_ok _).2 ho

end Refine.NunatakCores
