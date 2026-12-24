import Refine.StatelessKeygen.Witness.Coordinator
import Refine.StatelessKeygen.Witness.KeptLoad
import Refine.StatelessKeygen.Witness.Reach
import Refine.StatelessKeygen.Proof.WriteSeeds
/-! # A coordinator reaches a state in which it keeps its list -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64 branch_ok)
open Coord (Shape)

/-- The calls of Witness/Calls, with hashes of ones, but for the digest of a disk, which shows the first byte of the key. -/
@[irreducible] def shows (p x : Bytes) : Fin 64 → Fin 256 := if p = Stateless.ascii "coordinator-disk" then fun _ => x.getD 8 0 + 1 else 1
def callsOne : Calls := { calls with view := fun _ => shows }
@[reducible] def outsideOne : Outside :=
  { outside with toSigning := { outside.toSigning with
      oracle_view := fun p x => ok (arr 64#usize (shows (bytes p.val) (bytes x.val)))
      oracle_view_at := fun _ p x => ok (arr 64#usize (shows (bytes p.val) (bytes x.val))) } }
theorem lawsOne : @Laws outsideOne callsOne := by
  obtain ⟨a, -, -, d, e, f, g, h, i, j, k, l, m, n, o, p, r, s⟩ := laws
  exact @Laws.mk outsideOne callsOne a (fun _ p x _ _ => (spec_ok (arr 64#usize (shows (bytes p.val) (bytes x.val)))).2 (bytes_arr _ _))
    (fun p x _ _ => (spec_ok (arr 64#usize (shows (bytes p.val) (bytes x.val)))).2 (bytes_arr _ _)) d e f g h i j k l m n o p r s
abbrev envOne : Setting := callsOne.env purpose
def unit : Bytes := .ofFn (1 : Fin 64 → Fin 256)
theorem unit_length : unit.length = 64 := List.length_ofFn
theorem ones_at (v s x) (h : Stateless.ascii s ≠ Stateless.ascii "coordinator-disk") : callsOne.Gat v s x = unit :=
  congrArg List.ofFn (show shows (Stateless.ascii s) x = 1 by rw [shows, if_neg h])
theorem seal_at (b : Fin 256) (k x : Bytes) :
    callsOne.G "coordinator-disk" (Stateless.str8 (b :: k) ++ x) = .ofFn fun _ : Fin 64 => b + 1 := by
  refine congrArg List.ofFn (show shows (Stateless.ascii "coordinator-disk") (Stateless.str8 (b :: k) ++ x) = _ from ?_)
  rw [shows, if_pos rfl, Stateless.str8, List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp
theorem same_list (a b : List U8) (h : bytes a = bytes b) : (!·) <$> core.cmp.sameList core.cmp.PartialEqU8 a b = ok false := by
  obtain rfl := bytes_injective h
  unfold core.cmp.sameList
  rw [if_pos rfl, core.cmp.listEq_lawful _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq])]
  simp [Functor.map]

/-- A coordinator that takes over, with no earlier one. -/
def Begun (c : Coordinator) : Prop := Shape 0 c ∧ owned c.ids.val = envOne.ids ∧ bytes c.pi.val = unit ∧
  bytes c.lambda.val = zeros 64 ∧ strings c.coordinators.val = [zeros 64]
theorem begun (w : Words64) {u key secret} (e : toPurpose u = purpose) (ek : key.val.length = 1952)
    (st : ShortStart u key secret (alloc.vec.Vec.new _).slice) :
    ∃ c, @Coordinator.take_over outsideOne u key secret allOnes (alloc.vec.Vec.new _).slice = ok (.Ok c) ∧ Begun c := by
  obtain ⟨r, run, g⟩ := spec_imp_exists (@Coord.take_over_spec outsideOne _ lawsOne w _ _ _ allOnes _ st)
  suffices ∃ c, r = .Ok c ∧ (Shape 0 c → Begun c) from this.elim fun c hc => ⟨c, hc.1 ▸ run, hc.2 (g c hc.1)⟩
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
  obtain ⟨_, d₁, -⟩ := spec_imp_exists Coord.dealt_default
  obtain ⟨_, d₂, -⟩ := spec_imp_exists Coord.chosen_default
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
  refine ⟨congrArg Purpose.ids e, hπ.trans (ones_at _ _ _ (by decide)), rfl, ?_⟩
  dsimp only
  simp [strings, alloc.slice.Slice.into_vec, Std.Array.make]
  exact ofFn_zero 64

def certificate : Certificate := ⟨sigs [0, 1, 2], zeros 1952, zeros 3309⟩
theorem certificate_fits : certificate.Fits := ⟨by simp [certificate, sigs, Sigs.Fits], zeros_length _, zeros_length _⟩
/-- No hello, the list with its certificate, and no commit, forward or item. -/
def stored : Bytes := zeros 4 ++ (bit true ++ (list.bytes ++ (flagged Certificate.bytes (some certificate) ++
  (Sigs.bytes [] ++ (zeros 4 ++ (zeros 16 ++ []))))))
theorem stored_length : stored.length < 2 ^ 20 := by
  have a := certificate_fits.length_le
  have b : list.bytes.length ≤ 2 ^ 14 := by simp [list, Listed.bytes, counted, Header.bytes, header, apart, others, four, List.range_succ]
  simp only [stored, List.length_append, zeros_length, bit, flagged, Option.elim, le_length, Sigs.bytes, counted,
    List.flatMap_nil, List.length_nil]
  omega

/-- A restart on a stored list and certificate gives a coordinator that keeps them. -/
def KeptReached : Prop := Words64 → ∃ X C n c, @Laws X C ∧ n < 2 ^ 20 ∧ @Steered X n c ∧ Kept c
theorem restarts (w : Words64) {u key} (e : toPurpose u = purpose) (ek : bytes key.val = 0 :: zeros 1951)
    (st : ShortStart u key key (alloc.vec.Vec.new _).slice) {x : Slice U8} (ex : bytes x.val = n4 1 ++ unit ++ stored ++ unit) :
    @stored.Coordinator.restart outsideOne u key key allOnes (alloc.vec.Vec.new _).slice x ⦃ r => ∃ c, r = .Ok c ∧ Kept c ⦄ := by
  letI := outsideOne
  obtain ⟨c, run, h, hi, hp, hl, hc⟩ := begun w e (by simpa using congrArg List.length ek) st
  have := stored_length; have := unit_length
  have lx : x.val.length = 68 + stored.length + 64 := by have := congrArg List.length ex; simp at this; omega
  unfold stored.Coordinator.restart
  simp only [run, branch_ok, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨n, en⟩
  have hn : n.val = 68 + stored.length := by scalar_tac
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
  have b3 : bytes s5.val = stored := by
    rw [es5, List.slice, bytes_take, bytes_drop, ex, List.append_assoc, List.drop_left' (by simp; omega),
      List.take_left' (by scalar_tac)]
  refine spec_bind (loads (E := envOne) lawsOne w hi (hp.trans (ones_at _ _ _ (by decide)).symm) h s5 b3 (Trip.list_back _ list_whole _)
    (Trip.maybe_back Trip.certificate_back _ (by rintro _ ⟨⟩; exact certificate_fits) _)
    (Trip.sigs_back [] ⟨by simp, nofun⟩ _) valid_list (by rw [hl]; exact (ones_at _ _ _ (by decide)).trans_ne (by decide))
    ⟨by rw [hc]; exact List.mem_singleton.2 rfl, rfl, enough "accept" [] (by simp) (by simp) le_rfl⟩) ?_
  rintro ⟨_, c'⟩ ⟨rfl, kept⟩
  exact (spec_ok _).2 ⟨_, rfl, kept⟩
theorem keptReached : KeptReached := fun w => by
  obtain ⟨u, e, s⟩ := exPurpose
  obtain ⟨key, ek, k⟩ := exSlice (0 :: zeros 1951) (by simp)
  have st : ShortStart u key key (alloc.vec.Vec.new _).slice := ⟨s, k, k, (by decide : 0 < 2 ^ 20), nofun⟩
  have := stored_length; have := unit_length
  obtain ⟨x, ex, sx⟩ := exSlice (n4 1 ++ unit ++ stored ++ unit) (by simp; omega)
  obtain ⟨_, g, c, rfl, kept⟩ := spec_imp_exists (restarts w e ek st ex)
  exact ⟨outsideOne, callsOne, 0, c, lawsOne, by norm_num, @Steered.restart outsideOne _ _ _ _ _ _ _ st sx g, kept⟩

end Refine.StatelessKeygen.Witness
