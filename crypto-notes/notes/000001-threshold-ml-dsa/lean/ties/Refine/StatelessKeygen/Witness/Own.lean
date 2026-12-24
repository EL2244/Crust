import Refine.StatelessKeygen.Witness.Kept
import Refine.StatelessKeygen.Proof.Coord.Top
/-! # What the digest of a coordinator's disk tests, and what it does not -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64 branch_ok)
open Coord (Shape turns)
/-- **A disk serves its own key.** A coordinator writes a disk and restarts on it, and one that takes over under another key is refused on it.
One secret serves both keys, so at the crate's calls this case needs a collision of tr. -/
def OtherRefused : Prop := Words64 → ∃ X C u key key' secret fresh earlier c y, @Laws X C ∧ ShortStart u key secret earlier ∧
  ShortStart u key' secret earlier ∧ @Steered X 0 c ∧ c.key.val = key.val ∧ @stored.Coordinator.disk X c = ok y ∧ Short y.val ∧
  (∃ c', @stored.Coordinator.restart X u key secret fresh earlier y.deref = ok (.Ok c')) ∧
  (∃ c', @Coordinator.take_over X u key' secret fresh earlier = ok (.Ok c')) ∧
  ∃ e, @stored.Coordinator.restart X u key' secret fresh earlier y.deref = ok (.Err e)
/-- **Two disks under one key.** One key restarts on bytes that keep a list, and on bytes that hold no certificate. No order of writes is
stated, and no call is shown to have written these bytes. -/
def OlderPasses : Prop := Words64 → ∃ X C u key secret fresh earlier x x', @Laws X C ∧ ShortStart u key secret earlier ∧
  (∃ c, @stored.Coordinator.restart X u key secret fresh earlier x = ok (.Ok c) ∧ Kept c) ∧
  ∃ c, @stored.Coordinator.restart X u key secret fresh earlier x' = ok (.Ok c) ∧ c.chosen.certificate = none ∧ ¬ Kept c

/-- No hello, no list, no item: the body that a coordinator writes before its first reply. -/
def bare : Bytes := zeros 4 ++ (zeros 1 ++ (zeros 16 ++ []))
theorem bare_length : bare.length = 21 := by simp [bare]
theorem loads0 [Outside] {c : Coordinator} (s : Slice U8) (e : bytes s.val = bare) :
    stored.Coordinator.load c s ⦃ o => o.1 = .Ok true ∧ o.2 = c ⦄ := by
  unfold stored.Coordinator.load
  simp only [new_eq, bind_tc_ok]
  refine passed_bind (hellos_pass (inside_new s) e) fun r i e => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine sure (read_flag_took r i) (e ▸ flag_zero _) ?_
  rintro _ r₁ rfl i₁ e₁
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false]
  refine passed_bind (dealers_pass i₁ e₁) fun r₃ i₃ e => ?_
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, if_true, done_eq r₃ i₃, e, decide_true]
  exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem restarts0 (w : Words64) {u key} (e : toPurpose u = purpose) (ek : bytes key.val = 0 :: zeros 1951)
    (st : ShortStart u key key (alloc.vec.Vec.new _).slice) {x : Slice U8} (ex : bytes x.val = n4 1 ++ unit ++ bare ++ unit) :
    @stored.Coordinator.restart outsideOne u key key allOnes (alloc.vec.Vec.new _).slice x ⦃ r => ∃ c, r = .Ok c ∧ c.chosen.certificate = none ∧ ¬ Kept c ⦄ := by
  letI := outsideOne
  obtain ⟨c, run, h, hi, hp, hl, hc⟩ := begun w e (by simpa using congrArg List.length ek) st
  have := bare_length; have := unit_length
  have lx : x.val.length = 68 + bare.length + 64 := by have := congrArg List.length ex; simp at this; omega
  unfold stored.Coordinator.restart
  simp only [run, branch_ok, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨n, en⟩
  have hn : n.val = 68 + bare.length := by scalar_tac
  step as ⟨s1, es1, ls1⟩
  refine spec_bind (Coord.disk_digest_spec lawsOne w key s1 st.2.1 (by scalar_tac)) fun a ea => ?_
  obtain rfl : a = arr 64#usize 1 := bytes_arr_inj.1 (ea.trans (by rw [bytes_arr, ek, seal_at]; rfl))
  step as ⟨s2, es2⟩
  have b0 : bytes (arr 64#usize 1).val = bytes s2.val := by
    rw [es2, bytes_drop, ex, List.drop_left' (by simp; omega), bytes_arr]; rfl
  simp only [Array.Insts.CoreCmpPartialEqSlice.ne, Slice.Insts.CoreCmpPartialEqArray.ne, same_list _ _ b0, bind_tc_ok,
    Bool.false_eq_true, if_false]
  step as ⟨s3, es3⟩
  rw [show oracle.RULES = ok 1#u32 from rfl, bind_tc_ok]
  step as ⟨a1, ea1⟩
  have b1 : bytes s3.val = bytes a1.val := by
    rw [es3, ea1, List.slice, bytes_take, bytes_drop, ex, List.append_assoc, List.append_assoc, List.drop_zero,
      List.take_left' (by simp)]
    have := (u32_to_le 1#u32).symm
    simp only [core.num.U32.to_le_bytes, Std.Array.from_val] at this
    exact this
  simp only [same_list _ _ b1, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨s4, es4⟩
  have b2 : bytes s4.val = bytes c.pi.val := by
    rw [es4, hp, List.slice, bytes_take, bytes_drop, ex, List.append_assoc, List.append_assoc, List.drop_left' (by simp),
      List.take_left' (by simpa)]
  simp only [same_list _ _ b2, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨s5, es5⟩
  have b3 : bytes s5.val = bare := by
    rw [es5, List.slice, bytes_take, bytes_drop, ex, List.append_assoc, List.drop_left' (by simp; omega),
      List.take_left' (by scalar_tac)]
  refine spec_bind (loads0 s5 b3) ?_
  rintro ⟨_, c'⟩ ⟨rfl, rfl⟩
  exact (spec_ok _).2 ⟨_, rfl, (Coord.of_ok (Coord.take_over_opened lawsOne w st) run c' rfl).2.2⟩

theorem olderPasses : OlderPasses := fun w => by
  obtain ⟨u, e, s⟩ := exPurpose
  obtain ⟨key, ek, k⟩ := exSlice (0 :: zeros 1951) (by simp)
  have st : ShortStart u key key (alloc.vec.Vec.new _).slice := ⟨s, k, k, (by decide : 0 < 2 ^ 20), nofun⟩
  have := stored_length; have := unit_length; have := bare_length
  obtain ⟨x, ex, sx⟩ := exSlice (n4 1 ++ unit ++ stored ++ unit) (by simp; omega)
  obtain ⟨x', ex', sx'⟩ := exSlice (n4 1 ++ unit ++ bare ++ unit) (by simp; omega)
  obtain ⟨_, g, c, rfl, kc⟩ := spec_imp_exists (restarts w e ek st ex)
  obtain ⟨_, g', c', rfl, kc'⟩ := spec_imp_exists (restarts0 w e ek st ex')
  exact ⟨outsideOne, callsOne, u, key, key, _, _, x, x', lawsOne, st, ⟨c, g, kc⟩, c', g', kc'⟩
section
open Coord
variable [Outside] (w : Words64)
theorem push0 {r r1 : alloc.vec.Vec U8} {o : Bytes} {k : ℕ} {b : U8} (hr : bytes r.val = o ++ zeros k) (e1 : r1.val = r.val ++ [b]) (eb : b.val = 0) :
    bytes r1.val = o ++ zeros (k + 1) := by
  obtain rfl : b = 0#u8 := UScalar.eq_of_val_eq eb
  rw [e1, bytes_append, hr, zeros, zeros, List.replicate_succ', List.append_assoc]; rfl
include w
theorem hellos0 (d : Dealt) (h : ∀ x ∈ d.hellos.val, x = none) (o : alloc.vec.Vec U8) (ho : o.val.length < 2 ^ 10) :
    stored.Coordinator.disk_loop0 ⟨0#usize, params.PARTIES⟩ d o ⦃ d' r => d' = d ∧ bytes r.val = bytes o.val ++ zeros 4 ⦄ := by
  unfold stored.Coordinator.disk_loop0
  have := big64 w
  refine turns _ (fun k r => bytes r.val = bytes o.val ++ zeros k) _ _ _ _ four_le (by simp [zeros]) ?_ ?_
  · intro k it it' r hk e hr
    have hk := lt_four hk
    have lr : r.val.length = o.val.length + k := by simpa [zeros] using congrArg List.length hr
    simp only [stored.Coordinator.disk_loop0.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have nx := h x (at_mem ex)
    step as ⟨b, eb⟩
    step as ⟨r1, e1⟩
    step as ⟨y, ey⟩
    have ny := h y (at_mem ey)
    rw [ny]
    exact (spec_ok _).2 ⟨rfl, push0 hr e1 (by simp [eb, nx])⟩
  · intro it it' r e hr
    rw [parties] at hr
    simp only [stored.Coordinator.disk_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hr⟩
theorem dealer0 (d : Dealt) (h : GoodDealt 0 d) (i : Usize) (hi : i.val < 4) (o : alloc.vec.Vec U8)
    (ho : o.val.length < 2 ^ 20) : stored.Coordinator.disk_loop2_loop0 ⟨0#usize, params.PARTIES⟩ d o i ⦃ d' r =>
      d' = d ∧ bytes r.val = bytes o.val ++ zeros 4 ⦄ := by
  unfold stored.Coordinator.disk_loop2_loop0
  have := big64 w
  refine turns _ (fun k r => bytes r.val = bytes o.val ++ zeros k) _ _ _ _ four_le (by simp [zeros]) ?_ ?_
  · intro k it it' r hk e hr
    have hk := lt_four hk
    have lr : r.val.length = o.val.length + k := by simpa [zeros] using congrArg List.length hr
    simp only [stored.Coordinator.disk_loop2_loop0.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have gy := (h.items x (at_mem ex) y (at_mem ey)).1
    step as ⟨b, eb⟩
    step as ⟨r1, e1⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    have g := (h.items u (at_mem eu) v (at_mem ev)).1
    have inner : stored.Coordinator.disk_loop2_loop0_loop0 ⟨0#usize, v.len⟩ d.items r1 i k ⦃ z => z = r1 ⦄ := by
      unfold stored.Coordinator.disk_loop2_loop0_loop0
      exact no_turn stepsSize _ v.len (by simp; exact List.length_eq_zero_iff.1 (by omega)) _ r1 r1 fun it it' n => by
        simp only [stored.Coordinator.disk_loop2_loop0_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind inner ?_
    rintro _ rfl
    exact (spec_ok _).2 ⟨rfl, push0 hr e1 (by have : y.val.length = 0 := by omega
                                              scalar_tac)⟩
  · intro it it' r e hr
    rw [parties] at hr
    simp only [stored.Coordinator.disk_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hr⟩
theorem dealers0 (d : Dealt) (h : GoodDealt 0 d) (o : alloc.vec.Vec U8) (ho : o.val.length < 2 ^ 10) :
    stored.Coordinator.disk_loop2 ⟨0#usize, params.PARTIES⟩ d o ⦃ r => bytes r.val = bytes o.val ++ zeros 16 ⦄ := by
  unfold stored.Coordinator.disk_loop2
  refine turns _ (fun k (y : Dealt × alloc.vec.Vec U8) => y.1 = d ∧ bytes y.2.val = bytes o.val ++ zeros (4 * k)) _ _ _ _ four_le
    ⟨rfl, by simp [zeros]⟩ ?_ ?_
  · rintro k it it' ⟨d', r⟩ hk e ⟨rfl, hr⟩
    have hk := lt_four hk
    dsimp only at hr
    have lr : r.val.length = o.val.length + 4 * k := by simpa [zeros] using congrArg List.length hr
    simp only [stored.Coordinator.disk_loop2.body, e, bind_tc_ok]
    step with dealer0 w _ h k hk r (by omega) as ⟨d2, r2, e2, l2⟩
    exact ⟨e2, by rw [l2, hr, List.append_assoc, zeros, zeros, zeros, ← List.replicate_add]; rfl⟩
  · rintro it it' ⟨d', r⟩ e ⟨-, hr⟩
    rw [parties] at hr
    simp only [stored.Coordinator.disk_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 hr
/-- The disk of a coordinator with no hello, no list and no item. -/
theorem disk0 {C : Calls} (law : Laws C) (c : Coordinator) (h : Shape 0 c) (hh : ∀ x ∈ c.dealt.hellos.val, x = none)
    (hb : c.chosen.bound = false) (hc : c.chosen.certificate = none) (r1 : oracle.RULES = ok 1#u32) :
    stored.Coordinator.disk c ⦃ x => bytes x.val = n4 1 ++ bytes c.pi.val ++ bare ++
      C.G "coordinator-disk" (Stateless.str8 (bytes c.key.val) ++ (n4 1 ++ bytes c.pi.val ++ bare)) ⦄ := by
  unfold stored.Coordinator.disk
  have := big64 w
  rw [r1, bind_tc_ok]
  step as ⟨a, ea⟩
  have ba : bytes a.val = n4 1 := by
    rw [ea]
    have := (u32_to_le 1#u32).symm
    simp only [core.num.U32.to_le_bytes, Std.Array.from_val] at this
    exact this.symm
  step as ⟨s, es⟩
  step as ⟨o, eo⟩
  step as ⟨s1, es1⟩
  step as ⟨o1, eo1⟩
  step with hellos0 w c.dealt hh o1 (by simp [eo1, eo, es, es1]) as ⟨d, o2, ed, l2⟩
  subst ed
  have b1 : bytes o1.val = n4 1 ++ bytes c.pi.val := by rw [eo1, eo, es, es1, bytes_append, to_slice_val, to_slice_val, ba]
  have n2 : o2.val.length = 72 := by simpa [zeros, b1] using congrArg List.length l2
  simp only [hb, hc, Bool.false_eq_true, if_false, bind_tc_ok, core.option.Option.is_some, Option.isSome_none]
  step as ⟨b, eb⟩
  step as ⟨o3, e3⟩
  have b3 := push0 l2 e3 (by simp [eb])
  rw [disk_loops]
  step with dealers0 w _ h.dealt o3 (by simp [e3]; omega) as ⟨o8, l8⟩
  have b8 : bytes o8.val = n4 1 ++ bytes c.pi.val ++ bare := by rw [l8, b3, b1, List.append_assoc]; rfl
  have n8 : o8.val.length = 89 := by simpa [bare_length] using congrArg List.length b8
  step with Coord.disk_digest_spec law w c.key.deref o8.deref (by simp [h.key]) (by simp [n8]) as ⟨d, ed⟩
  step as ⟨s, es⟩
  step as ⟨x, ex⟩
  rw [ex, bytes_append, es, to_slice_val, ed, deref_val, deref_val, b8]
end

theorem dealt_none : Dealt.Insts.CoreDefaultDefault.default ⦃ d => ∀ x ∈ d.hellos.val, x = none ⦄ := by
  unfold Dealt.Insts.CoreDefaultDefault.default
  simp only [core.default.DefaultBool.default, bind_tc_ok]
  repeat (rw [Coord.array_default _ _ (by first | rfl | exact Coord.array_default _ _ rfl)]; simp only [bind_tc_ok])
  exact (spec_ok _).2 (Coord.all_repeat rfl)
def Empty (c : Coordinator) : Prop := Shape 0 c ∧ bytes c.pi.val = unit ∧ (∀ x ∈ c.dealt.hellos.val, x = none) ∧
  c.chosen.bound = false ∧ c.chosen.certificate = none
theorem begun2 (w : Words64) {u key secret} (e : toPurpose u = purpose) (ek : key.val.length = 1952)
    (st : ShortStart u key secret (alloc.vec.Vec.new _).slice) :
    ∃ c, @Coordinator.take_over outsideOne u key secret allOnes (alloc.vec.Vec.new _).slice = ok (.Ok c) ∧ Empty c := by
  obtain ⟨r, run, g⟩ := spec_imp_exists (@Coord.take_over_spec outsideOne _ lawsOne w _ _ _ allOnes _ st)
  suffices ∃ c, r = .Ok c ∧ (Shape 0 c → Empty c) from this.elim fun c hc => ⟨c, hc.1 ▸ run, hc.2 (g c hc.1)⟩
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (@well_formed_spec outsideOne _ lawsOne u)
  obtain rfl : b = true := hb.2 (e ▸ serves_purpose)
  obtain ⟨π, eπ, hπ⟩ := spec_imp_exists (@purpose_digest_spec outsideOne _ lawsOne w u st.1.1 st.1.2)
  have l : ¬ (key.len != ext.ID_PK_LEN) = true := by
    have n : ext.ID_PK_LEN.val = 1952 := by unfold ext.ID_PK_LEN; rfl
    simp [UScalar.eq_equiv, n, ek]
  have i : @ext.identity_hash outsideOne key = ok (arr 64#usize 0) := rfl
  have j : @ext.secret_hash outsideOne secret = ok (some (arr 64#usize 0)) := rfl
  have n (a : Option (Std.Array U8 64#usize)) : core.cmp.PartialEq.ne.trait_default
      (nunatak_stateless.core.option.Option.Insts.CoreCmpPartialEqOption
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) a a = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
  obtain ⟨_, d₁, q₁⟩ := spec_imp_exists dealt_none
  obtain ⟨_, d₂, q₂⟩ := spec_imp_exists Coord.chosen_default
  obtain ⟨_, d₃, -⟩ := spec_imp_exists (@Coord.circuit_default outsideOne)
  obtain ⟨_, d₄, -⟩ := spec_imp_exists Coord.ending_default
  unfold Coordinator.take_over Coordinator.new Coordinator.take_over_loop at run
  simp only [i, j, bind_tc_ok, eb, if_true, l, Bool.false_eq_true, if_false, n, array_copy, eπ, to_vec_eq, lift, not_zeros, d₁, d₂, d₃, d₄,
    link.boxed, Counts.Insts.CoreDefaultDefault.default, branch_ok] at run
  generalize hc : Coordinator.mk .. = c at run
  obtain ⟨_, ex, rfl⟩ := spec_imp_exists (no_turn stepsSize 0#usize (alloc.vec.Vec.new (alloc.vec.Vec U8)).slice.len rfl
    (fun x => @Coordinator.take_over_loop.body outsideOne (alloc.vec.Vec.new _).slice x.1 x.2) c c fun it it' n => by
      simp only [Coordinator.take_over_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair])
  rw [ex, bind_tc_ok] at run
  refine ⟨_, (Result.ok_injective run).symm, fun s => ⟨s, ?_⟩⟩
  clear run ex s g
  subst hc
  exact ⟨hπ.trans (ones_at _ _ _ (by decide)), q₁, q₂.2.2.1, q₂.2.1⟩

theorem otherRefused : OtherRefused := fun w => by
  obtain ⟨u, e, s⟩ := exPurpose
  obtain ⟨key, ek, k⟩ := exSlice (0 :: zeros 1951) (by simp)
  obtain ⟨key', ek', k'⟩ := exSlice (1 :: zeros 1951) (by simp)
  have st : ShortStart u key key (alloc.vec.Vec.new _).slice := ⟨s, k, k, (by decide : 0 < 2 ^ 20), nofun⟩
  have st' : ShortStart u key' key (alloc.vec.Vec.new _).slice := ⟨s, k', k, st.2.2.2⟩
  have := unit_length; have := bare_length
  obtain ⟨c, run, h, hp, hh, hb, hc⟩ := begun2 w e (by simpa using congrArg List.length ek) st
  have kk := (@Coord.of_ok outsideOne _ _ _ _ (@Coord.take_over_opened outsideOne _ lawsOne w _ _ _ _ _ st) run _ rfl).2.1.2.2.1
  obtain ⟨y, ey, by'⟩ := spec_imp_exists (@disk0 outsideOne w _ lawsOne c h hh hb hc rfl)
  rw [kk, ek, seal_at, hp] at by'
  have by2 : bytes y.val = n4 1 ++ unit ++ bare ++ unit := by'
  have ly : y.val.length = 153 := by have := congrArg List.length by2; simp at this; omega
  have sy : Short y.val := by rw [Short, ly]; norm_num
  have by3 : bytes y.deref.val = n4 1 ++ unit ++ bare ++ unit := by rw [Rust.deref_val]; exact by2
  obtain ⟨_, g, c', rfl, -⟩ := spec_imp_exists (restarts0 w e ek st by3)
  obtain ⟨c2, t, -⟩ := begun w e (by simpa using congrArg List.length ek') st'
  obtain ⟨r, g', h'⟩ := spec_imp_exists (@Coord.restart_spec outsideOne _ lawsOne w _ _ _ allOnes _ st' y.deref (by rwa [Rust.deref_val]))
  refine ⟨outsideOne, callsOne, u, key, key', key, _, _, c, y, lawsOne, st, st', @Steered.takeOver outsideOne _ _ _ _ _ _ st run, kk, ey, sy,
    ⟨c', g⟩, ⟨c2, t⟩, ?_⟩
  rcases r with z | a
  · have := (h' z rfl).2.2
    rw [Sealed, Calls.seal, ek', seal_at, by3, List.drop_left' (by simp; omega)] at this
    exact absurd this (by decide)
  · exact ⟨a, g'⟩

end Refine.StatelessKeygen.Witness
