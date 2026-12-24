import Refine.GlazeSamples.Proof.Setup.Request
/-! # The bytes of a task, and the channel on it -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
variable [X : glaze_lasting_samples.Ext] {a : Ask} {t : moulin_mpc.task.Task} (ht : partsOf t = (task a) ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices) (fit : a.Fits)
include ht fit
omit X in
theorem task_signers : t.signers.val.length ≤ 32 := by
  have := congrArg List.length ht.2.2
  have := fit.2.2.2
  simp [nats, Ask.indices] at *; omega
theorem write_task (w : Wide) : moulin_mpc.task.Task.write t ⦃ y => bytes y.val = encode (task a) ∧ y.val.length < 2 ^ 20 ⦄ := by
  unfold Wide at w
  have len := task_signers ht fit
  have six : (partsOf t).length = 6 := by rw [ht.1]; rfl
  have all : ∀ p ∈ partsOf t, p.length ≤ 1000 := fun p hp => by
    have none : t.resharing = none := by cases e : t.resharing <;> simp [partsOf, e] at six ⊢
    have n : ((t.name.map (bytes ·.val)).getD []).length ≤ 64 := by cases t.name <;> simp
    simp only [partsOf, none, Option.map_none, Option.getD_none, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (simp [wide_length, nats, -List.length_flatMap] <;> omega)
  unfold moulin_mpc.task.Task.write
  refine spec_bind (parts_spec (by omega)) fun v hv => ?_
  rw [← deref_val] at hv
  refine spec_bind (encode_owned_spec _ (hv ▸ fun p hp => by have := all p hp; omega) ?_) fun u hu => ?_
  · have := List.sum_le_card_nsmul ((partsOf t).map (·.length + 10)) 1010 (by simpa using fun p hp => by have := all p hp; omega)
    rw [hv]; simp only [List.length_map, smul_eq_mul] at this; omega
  simp only [secret_deref, bind_tc_ok]
  refine spec_mono (to_vec_spec _) fun r hr => ⟨by rw [hr, deref_val, hu, hv, ht.1], ?_⟩
  rw [← bytes_length, hr, deref_val, hu, hv]
  have := length_flatMap_le (l := partsOf t) (g := fun p => leftEncode (8 * p.length) ++ p) (c := 2000) fun p hp => by
    have := all p hp
    have : Nat.clog 256 (8 * p.length + 1) ≤ 2 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
    simp [leftEncode]; omega
  exact this.trans_lt (by omega)
theorem task_is' (w : Wide) (y : Slice U8) : (moulin_mpc.task.Task.is t y >>= core.result.Result.is_ok) ⦃ b =>
    (b = true ↔ bytes y.val = encode (task a)) ∧ (b = true → y.val.length < 2 ^ 20) ⦄ := by
  unfold moulin_mpc.task.Task.is
  simp only [LawfulMonad.bind_assoc]
  refine spec_bind (write_task ht fit w) fun v ⟨hv, lv⟩ => spec_bind (same_spec _ _) fun b hb => ?_
  rw [deref_val] at hb
  have e : b = true ↔ bytes y.val = encode (task a) := by rw [hb, ← hv, bytes_inj, eq_comm]
  rw [Wire.check_eq]
  cases b <;> simp only [bind_tc_ok, core.result.Result.is_ok, if_true, Bool.false_eq_true, if_false, spec_ok]
  · exact ⟨by simpa using e, nofun⟩
  · exact ⟨by simpa using e, fun _ => hb.1 rfl ▸ lv⟩
omit X in
theorem channel_spec {j : Usize} {k : alloc.vec.Vec U8} {key} {seed} (hs : bytes seed.val = a.seed) (p : Bool)
    (hk : p → j.val < a.N ∧ k.val.length = 32 * a.N ∧ ∀ i < a.N, i ≠ j.val → key i = ((bytes k.val).drop (32 * i)).take 32) :
    moulin_mpc.channel.Channel.party t 0#usize j k (some seed) ⦃ n => ChannelIs { n with is_party := p } (channel a j.val key p) ∧ n.is_party ⦄ := by
  unfold moulin_mpc.channel.Channel.party moulin_mpc.parties.Parties.of
  simp only [Rust.vec_clone, bind_tc_ok]
  refine (spec_ok _).2 ⟨⟨by simp [partiesOf, channel, Ask.channel, ht.2.1, ht.2.2], parties_fine fit, rfl, by simp [channel, Ask.channel, bytes]; rfl, by simp [channel, Ask.channel, bytes]; rfl,
    rfl, rfl, congrArg some ht.1, fun _ e => Option.some.inj e ▸ rfl, congrArg some hs, nofun, fun c => ?_⟩, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hk c
  simp only [channel, Ask.channel, Parties.others, Parties.places, Ask.indices, List.length_range', Nat.add_zero, List.mem_range, List.length_range]
  exact ⟨h1, h2, fun i hi => have := List.nodup_range.mem_erase_iff.1 hi; h3 i (List.mem_range.1 this.2) this.1⟩
end Refine.GlazeSamples.Setup
