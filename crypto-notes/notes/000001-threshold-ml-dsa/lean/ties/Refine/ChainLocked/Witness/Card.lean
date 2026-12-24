import Refine.ChainLocked.Witness.Card.Data
import Refine.ChainLocked.Witness.Scope
import Refine.ChainLocked.Proof.Boards
import Refine.ChainLocked.Proof.Duties
import Refine.ChainLocked.Proof.Real
/-! # A client takes a card on two real vouches -/
noncomputable section
set_option maxRecDepth 100000
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Members newMembers checkCard readCard vouchBody signers marked signature keyAt be bytesG)
open Refine.Freshet.Run Refine.Freshet.Code
open Refine.RangeKeys.Spec (zeros cut Expands)
open Refine.Chain (toCommittee Formed dig)

attribute [local irreducible] Case.keys Meeting.vouchesN Meeting.seated cutN turned be cut
namespace Meeting
def m₁ : Members := ⟨term, Case.keys, seated⟩
theorem seats_eq : newMembers oracles four term Case.keys = .ok m₁ := by
  have c := hashes_check
  have app (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := Fips204.Pack.number_append x y
  rw [hashes, beq_iff_eq, Fips204.Twin.num_eq] at c
  rw [newMembers, show four.n = 4 from rfl, if_neg (not_not.2 lengths.1), if_pos small.2.2.2.2.2.2.1]
  refine congrArg (fun h => Except.ok (Members.mk term Case.keys h)) (show _ = seated from ?_)
  rw [bytesG_eq oracles_real _ _ 64, gB, gLong_eq, app, app, List.length_append (bs := term), List.length_append, le_length, lengths.1,
    Case.keys, turned_eq (k := 13) (by decide), show term.length = 61 by decide +kernel, pow_one, show number (le 1 4) = 4 by decide,
    show 1 + 7808 = 7809 from rfl, show 7809 + 61 = 7870 from rfl, show number term = Fips204.Pack.number term from rfl]
  exact c
def card : Bytes := zeros 64 ++ terms.bytes ++ be 6621 vouchesN
theorem card_passes [Lock] (ex : Expands key) : checkCard oracles four m₁ 2 card = .ok ⟨zeros 64, terms⟩ := by
  have l : (zeros 64).length = 64 := List.length_replicate
  have rt := readTerms_bytes (τ := terms) ⟨by rw [l_note]; omega, by rw [l_note]; omega, by rw [count_one]; simp [terms, Refine.Freshet.Spec.keyCount]; decide,
    by rw [count_one]; exact l_key⟩ four_ok (zeros 64) (be 6621 vouchesN)
  have expand : terms.Expand := fun k hk => by
    obtain rfl : k = 0 := by rw [count_one] at hk; omega
    have : keyAt terms.keys 0 = key := (cut_zero _ _).trans (List.take_of_length_le l_key.le)
    exact this ▸ ex
  have signed {i : ℕ} (hi : i < 4) (h : vouches i = true) :
      m₁.Signed oracles (i + 1) (vouchBody m₁ (zeros 64) terms) (cut (be 6621 vouchesN) (3 + 3309 * i) 3309) ∨ 2 ≤ i := by
    refine or_iff_not_imp_right.2 fun two => ⟨by omega, by rw [show m₁.keys.length = 7808 from lengths.1]; omega,
      (oracles_real.real.verify .MlDsa65 ..).2 ⟨keys_filled i hi, ?_⟩⟩
    have v := (Fips204.external_keeps _ _ _ _ []).2.1 _ Refine.Mldsa.used (by unfold Fips204.Bound.Le; decide) _
      (Fips204.Witness.verifies_spec (.inr (.inl rfl)) h)
    rw [← cut_be 13 (a := 1952 * i) (m := 1952) (n := 7808), ← Case.keys, ← cut_be 13 (a := 3 + 3309 * i) (m := 3309) (n := 6621)] at v
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 v
    exact Option.some.inj e ▸ hb
  rw [l] at rt
  rw [checkCard, readCard, card, rt]
  simp only [Bind.bind, Except.bind, if_pos expand, pure, Except.pure]
  rw [List.append_assoc, List.take_left' l]
  refine if_pos ⟨[1, 2], ?_, by decide, fun j hj => ?_⟩ <;>
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, l])]
  · rw [← List.take_append_drop 3 (be 6621 vouchesN), list_head]
    have : ((be 6621 vouchesN).drop 3).length = 6618 := by rw [List.length_drop, be_length]
    generalize (be 6621 vouchesN).drop 3 = r at this
    have m : marked four ([0, 4, 3] ++ r) = [1, 2] := marked_eq _ _ _ _
    rw [signers, m, List.length_append, this]
    exact if_pos ⟨by decide, rfl, rfl, rfl, rfl, by decide⟩
  · rw [signature, show four.listLen j = 3 + 3309 * j from rfl]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [(signed (by omega) vouches0).resolve_right (by omega), (signed (by omega) vouches1).resolve_right (by omega)]
theorem key_length {i : ℕ} (h : i < 4) : (keyAt Case.keys i).length = 1952 := by
  rw [keyAt, Refine.RangeKeys.cut_length, lengths.1]; omega
def seat (i : U8) (h : i.val < 4) : chain_core.committee.Member :=
  ⟨.repeat _ i, .from (unbytes (keyAt Case.keys i.val)) (by simpa using key_length h)⟩
def seats : chain_core.committee.Committee :=
  ⟨⟨.from [seat 0#u8 (by decide), seat 1#u8 (by decide), seat 2#u8 (by decide), seat 3#u8 (by decide)] (by scalar_tac)⟩⟩
end Meeting
open Meeting

theorem cardPasses : CardPasses := fun hw rnd => by
  obtain ⟨⟨_⟩, -⟩ := fieldExists
  obtain ⟨-, ex, -⟩ := shares_eq oracles_real
  have val : seats.members.val = [seat 0#u8 (by decide), seat 1#u8 (by decide), seat 2#u8 (by decide), seat 3#u8 (by decide)] := by
    simp [seats]
  have formed : Formed seats.members.val := by
    rw [val]
    refine ⟨by decide, by decide, .of_map (·.1.head?) ?_⟩
    simp only [List.map_cons, List.map_nil, seat]
    decide
  have each : (toCommittee seats).map (·.key) = [0, 1, 2, 3].map (keyAt Case.keys) := by
    simp [toCommittee, val, Refine.Chain.toMember, seat]
  have keys : (toCommittee seats).flatMap (·.key) = Case.keys := by
    rw [List.flatMap_def, each]
    have := cut_add Case.keys 0
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, keyAt, ← List.append_assoc]
    rw [← cut_add Case.keys 0 1952 1952, ← cut_add Case.keys 0 (1952 + 1952) 1952, ← cut_add Case.keys 0 (1952 + 1952 + 1952) 1952,
      cut_zero, List.take_of_length_le lengths.1.le]
  let C : Scope := ⟨toCommittee seats, dig zero, 0, ⟨four, ⟨[], [], 0, 0, 0, []⟩, none, none⟩, [], false⟩
  have both := ((duties (Refine.Chain.screened rnd) oracles (same_real rnd oracles_real.real) C m₁ four_ok
    ((List.length_map _).symm.trans (congrArg _ each)) (fun y hy => by
      obtain ⟨i, hi, e⟩ := List.mem_map.1 (each ▸ List.mem_map_of_mem (f := _root_.Consensus.Member.key) hy)
      rw [← e]; exact key_length (by simp at hi; omega)) (by
      rw [members, show C.K = toCommittee seats from rfl, keys]; exact toOption_eq.2 seats_eq)).2 0 card ⟨zeros 64, terms⟩).1
  rw [show C.s = four from rfl, show four.f + 1 = 2 from rfl] at both
  have passes := both.2 ⟨card_passes (by unfold key; exact ex), rfl, rfl⟩
  have long : card.length = 8708 := by simp [card, l_bytes, zeros]
  obtain ⟨e, -⟩ := slice_is hw (b := card) (long.trans_lt (by norm_num))
  have short : Small (slice card).val := by rw [Small, ← bytes_length, e, long]; norm_num
  obtain ⟨r, ran, h, -⟩ := spec_imp_exists ((boards _ _ _ (X := Meeting.calls) (runs hw rnd) zero 0#u64 (slice card) short).2.2.2.2.2.2.2 seats formed).2.2.1
  rw [bytesOf, e] at h
  obtain ⟨k, rfl, -⟩ := Option.map_eq_some_iff.1 (h.trans passes)
  exact ⟨Meeting.calls, oracles, _, runs hw rnd, oracles_real.real, seats, zero, 0#u64, slice card, k, formed, keys, short, ran⟩

end Refine.ChainLocked
