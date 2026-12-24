import Refine.ChainLocked.Proof.Boards
import Refine.ChainLocked.Proof.Chains.Parts
import Refine.Chain.Proof.ListAux
import Refine.Freshet.Proof.Round
import Refine.Freshet.Witness.Run
/-! # Three blocks lead to a locked block, and one false vouch bars it -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite)
open Refine.Chain (dig toCommittee toHeader Formed Listed encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Terms Setting vouchBody newMembers keyAt)
open Refine.Freshet.Run (total oracles total_runs)
open Refine.Freshet.Code (slice)
open Refine.RangeKeys.Spec (zeros cut)

namespace Locking
/-- All digests are zero, and the one valid signature is zero. -/
def suite : Suite := ⟨fun _ _ => .replicate 48 0, 1952, pure ([], []), fun _ _ => pure none, fun _ _ σ => σ = zeros 3309⟩
def zero : A48 := .repeat _ 0#u8
theorem dig_zero : dig zero = .replicate 48 0 := Subtype.ext (by decide)
@[reducible] def calls : Ext where
  toChain := ⟨fun _ => ok zero, fun _ => ok zero, fun _ _ σ => ok (decide (bytesOf σ = zeros 3309)), fun _ => ok zero⟩
  toFreshet := total
  ext_frame _ _ := ok none
  ext_shape _ _ := ok none
  prepare_wire_digest _ _ := ok zero
theorem runs (hw : Refine.RangeKeys.Wide) : Runs calls suite oracles ⟨fun _ _ => none, fun _ _ => none⟩ :=
  ⟨hw, @Refine.Chain.Agrees.mk suite calls.toChain (fun _ => (spec_ok _).2 dig_zero) (fun _ => (spec_ok _).2 dig_zero)
    (fun _ => (spec_ok _).2 dig_zero) (fun _ _ _ => (spec_ok _).2 rfl) rfl, total_runs, fun _ _ _ _ => (spec_ok _).2 rfl,
    fun _ _ _ _ => (spec_ok _).2 ⟨rfl, nofun⟩, fun _ _ _ _ => (spec_ok _).2 dig_zero⟩
def member (i : U8) : chain_core.committee.Member := ⟨.repeat _ i, .repeat _ i⟩
def seats : chain_core.committee.Committee := ⟨⟨.from [member 0#u8, member 1#u8, member 2#u8, member 3#u8] (by scalar_tac)⟩⟩
theorem seats_val : seats.members.val = [member 0#u8, member 1#u8, member 2#u8, member 3#u8] := by simp [seats]
theorem formed : Formed seats.members.val := by
  rw [seats_val]
  refine ⟨by decide, by decide, .of_map (·.1.head?) ?_⟩
  decide
theorem size : (toCommittee seats).length = 4 := by simp [toCommittee, seats_val]
theorem listed : ∃ m, members oracles ⟨4⟩ (toCommittee seats) (dig zero) = some m := by
  have keys : (toCommittee seats).flatMap (·.key) = [0, 1, 2, 3].flatMap (List.replicate 1952) := by
    simp [toCommittee, seats_val, Refine.Chain.toMember, member, bytes, byte, -List.reduceReplicate]
  rw [members, keys, newMembers, if_neg (by decide +kernel), if_pos (by decide +kernel)]
  exact ⟨_, rfl⟩
def terms : Terms := ⟨Spec.note (dig zero) 1, 1, 1, 1, zeros 1952⟩
def vouches (σ : Bytes) : _root_.Consensus.Cert := [(0, zeros 3309), (1, zeros 3309), (2, σ)]
def card (σ : Bytes) : Bytes := zeros 64 ++ terms.bytes ++ encodeList 4 (vouches σ)
theorem terms_length : terms.bytes.length = 2023 := by simp [Terms.bytes, terms, Spec.note, zeros, -List.reduceReplicate]
variable {σ : Bytes} (hσ : σ.length = 3309)
include hσ
theorem vouches_listed : Listed 4 3 (encodeList 4 (vouches σ)) (vouches σ) :=
  ⟨by omega, rfl, by simp [vouches], by simp [vouches, hσ, zeros, -List.reduceReplicate], rfl⟩
theorem list_length : (encodeList 4 (vouches σ)).length = 9930 := (Refine.Chain.Coding.listed_shape (vouches_listed hσ)).2.1
theorem card_length : (card σ).length = 12017 := by simp [card, terms_length, list_length hσ, zeros]
theorem vouched_card : vouched suite oracles (toCommittee seats) (dig zero) 1 3 (card σ) =
    if σ = zeros 3309 then some (2087, 12017) else none := by
  obtain ⟨m, hm⟩ := listed
  have read : Refine.Freshet.Spec.readTerms ⟨4⟩ (card σ) 64 = .ok (terms, 2087) := by
    have := readTerms_bytes (s := ⟨4⟩) (τ := terms) ⟨by simp [terms, Spec.note], by simp [terms, Spec.note],
      by simp [terms, Terms.count, zeros, -List.reduceReplicate]; rfl, by simp [terms, Terms.count, zeros, -List.reduceReplicate]⟩ ⟨le_rfl, by decide⟩ (zeros 64)
      (encodeList 4 (vouches σ))
    rwa [terms_length, show (zeros 64).length = 64 from List.length_replicate] at this
  have rest : cut (card σ) 2087 (Setting.listLen ⟨4⟩ 3) = encodeList 4 (vouches σ) := by
    rw [cut, card, List.drop_left' (by simp [terms_length, zeros]), List.take_of_length_le (i := Setting.listLen ⟨4⟩ 3) (list_length hσ).le]
  split_ifs with e
  · refine vouched_iff.2 ⟨terms, m, size ▸ read, size ▸ hm, size ▸ ⟨le_rfl, by decide⟩, rfl, rfl, size ▸ by decide, size ▸ rfl,
      (card_length hσ).ge, ?_⟩
    rw [size, rest]
    refine ⟨_, size ▸ vouches_listed hσ, fun x hx => ?_⟩
    have : x.1 < (toCommittee seats).length ∧ x.2 = zeros 3309 := by
      rw [size]; simp only [vouches, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp [e]
    exact ⟨_, List.getElem?_eq_getElem this.1, decide_eq_true this.2⟩
  · refine Option.eq_none_iff_forall_ne_some.2 fun r hr => ?_
    obtain ⟨τ, _, a, -, -, -, -, -, -, -, c, hc, signed⟩ := vouched_iff.1 hr
    rw [size] at a hc
    rw [← (Prod.mk.inj (Except.ok.inj (read.symm.trans a))).2, rest] at hc
    obtain ⟨_, -, v⟩ := signed (2, σ) (Refine.Chain.listed_unique hc (vouches_listed hσ) ▸ by simp [vouches])
    exact e (of_decide_eq_true v)
/-- All but the last signature. -/
def front : Bytes := 1 :: (zeros 64 ++ terms.bytes ++ (_root_.Consensus.be 2 4 ++ Refine.Chain.bitmap 4 [0, 1, 2] ++ (zeros 3309 ++ zeros 3309)))
theorem card_front : (unbytes (1 :: card σ)).take 8709 = unbytes front := by
  have e : 1 :: card σ = front ++ σ := by simp [card, front, encodeList, vouches]
  have l : front.length = 8709 := by have := congrArg List.length e; simp [card_length hσ, hσ] at this; omega
  rw [e, unbytes, List.map_append, List.take_left' (by rw [List.length_map, l]), unbytes]
omit hσ
def header (h : U64) : chain_core.header.Header := ⟨h, zero, zero, zero, zero⟩
def chain (σ : Bytes) : List (chain_core.committee.Committee × chain_core.header.Header × Slice U8) :=
  [(seats, header 2#u64, slice [0]), (seats, header 1#u64, slice [0]), (seats, header 0#u64, slice (1 :: card σ))]
theorem slice_val {b : Bytes} (h : b.length < 2 ^ 32) : (slice b).val = unbytes b := by
  have := usize_big
  rw [slice, dif_pos (by omega)]; simp
include hσ
theorem walked (hw : Refine.RangeKeys.Wide) : (∀ x ∈ chain σ, Formed x.1.members.val ∧ Small x.2.2.val) ∧
    @walk calls 2#u64 (chain σ) ⦃ r => r.map (·.2) = if σ = zeros 3309 then some true else none ⦄ := by
  have one : (slice [0]).val = unbytes [0] := slice_val (by decide)
  have long : (slice (1 :: card σ)).val = unbytes (1 :: card σ) := slice_val (by simp [card_length hσ])
  have good : ∀ x ∈ chain σ, Formed x.1.members.val ∧ Small x.2.2.val := by
    simp [chain, formed, Small, one, long, card_length hσ]
  refine ⟨good, spec_mono (walks _ _ _ (X := calls) (runs hw) 2#u64 _ (by decide) good) fun r h => ?_⟩
  have turn (k) : ¬ (toHeader (header k)).IsTurn := fun c => c dig_zero
  have some' : (card σ).take 2087 ≠ [] := by simp [← List.length_eq_zero_iff, card_length hσ]
  have := congrArg (Option.map Prod.snd) h
  rw [Option.map_map] at this
  refine this.trans ?_
  have v := vouched_card hσ
  simp only [chain, List.map_cons, List.map_nil, along, bytesOf, one, long, bytes_unbytes, Option.bind_some, Board.after, turn]
  by_cases e : σ = zeros 3309 <;> [rw [if_pos e] at v ⊢; rw [if_neg e] at v ⊢] <;>
    simp [toHeader, header, Refine.Chain.num, _root_.Consensus.IsLast, _root_.Consensus.epochOf, Board.apply, Board.empty, size,
      _root_.Consensus.quorum, _root_.Consensus.faults, v, some']
end Locking
open Locking

theorem locksOne : LocksOne := fun hw => by
  have l0 : (zeros 3309).length = 3309 := List.length_replicate
  have l1 : (List.replicate 3309 (1 : Fin 256)).length = 3309 := List.length_replicate
  obtain ⟨g0, w0⟩ := walked l0 hw
  obtain ⟨g1, w1⟩ := walked l1 hw
  obtain ⟨r, e, h⟩ := spec_imp_exists w0
  obtain ⟨r', e', h'⟩ := spec_imp_exists w1
  rw [if_pos rfl] at h
  rw [if_neg fun c => by cases congrArg List.head? c] at h'
  obtain ⟨⟨b, _⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨calls, _, _, _, runs hw, 2#u64, _, _, b, by decide, fun x hx => (List.mem_append.1 hx).elim (g0 x) (g1 x), e,
    Option.map_eq_none_iff.1 h' ▸ e', by simp [chain, header], ?_⟩
  have kept {σ : Bytes} (hσ : σ.length = 3309) : (slice (1 :: card σ)).val.length = 12018 ∧
      (slice (1 :: card σ)).val.take 8709 = unbytes front := by
    rw [slice_val (by rw [List.length_cons, card_length hσ]; norm_num)]
    exact ⟨by simp [card_length hσ], card_front hσ⟩
  simp only [chain, List.map_cons, List.map_nil, (kept l0).1, (kept l1).1, show max 1 (12018 - 3309) = 8709 from rfl, (kept l0).2,
    (kept l1).2]

end Refine.ChainLocked
