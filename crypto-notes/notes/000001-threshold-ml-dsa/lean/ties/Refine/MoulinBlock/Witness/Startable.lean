import Refine.MoulinBlock.Statement.Startable
import Refine.MoulinBlock.Proof.Task
import Refine.MoulinUnaided.Proof.Hand
/-! # A committee of two at each key set, the key 0, and the start of a block -/
noncomputable section
namespace Refine.MoulinBlock.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Classical Finset
open Refine.MoulinUnaided hiding check_eq
open Refine.MoulinUnaided.Wire

abbrev blank : Bytes := List.replicate 64 0
def setByte : Size → Fin 256 | .small => 5 | .large => 6
def pair (k : Size) : Com := ⟨[2, 2, setByte k] ++ (List.replicate 1568 0 ++ (List.replicate 1568 1 ++ List.replicate 40 0))⟩
variable (k : Size)
theorem pair_keys : (pair k).indices.map (pair k).key = [List.replicate 1568 0, List.replicate 1568 1] := by
  cases k <;> decide +kernel
theorem pair_serves : (pair k).set = 5 ∧ 2 ≤ 40 ∨ (pair k).set = 6 ∧ 2 ≤ 128 := by cases k <;> decide
theorem pair_valid : (pair k).Valid := by
  refine ⟨by cases k <;> decide +kernel, by cases k <;> decide, by cases k <;> decide, by cases k <;> decide, .inr ?_,
    by rw [pair_keys]; decide +kernel⟩
  cases k <;> decide
variable (O : Calls)
def group : Group := ⟨(pair k).hash O, blank, 0, 0, 0, blank⟩
def job : Job := ⟨2, 238, (pair k).hash O, [1, 2], blank, []⟩
def member : Identity := ⟨blank, blank, List.replicate 1568 0⟩
def stored : Share := ⟨group k O, pair k, 1, 0, 0, blank⟩
theorem hash_length : ((pair k).hash O).length = 64 := List.length_ofFn
theorem admits : Admits O (job k O) (pair k) (group k O) :=
  ⟨rfl, rfl, rfl, rfl, show (pair k).Quorum [1, 2] from ⟨by cases k <;> decide, by simp, by cases k <;> decide⟩, pair_serves k⟩
theorem job_formed : (job k O).Formed :=
  ⟨by simp [job], hash_length k O, by simp [job], by simp [job], by simp [job], .inr ⟨List.length_replicate, .inl ⟨rfl, rfl⟩⟩⟩
theorem task_short : (encode (parts (job k O))).length ≤ 512 := by
  simp only [encode, parts, Job.parts, job, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.length_append, hash_length,
    List.length_replicate]
  decide +kernel
theorem octets (y : Bytes) (h : y.length ≤ 2 ^ 31) : ∃ v : alloc.vec.Vec U8, bytes v.val = y :=
  to_vec (p := fun l : List U8 => bytes l = y) ⟨_, bytes_unbytes _⟩ fun l e => small_le (by rw [← bytes_length, e]; exact h)

variable [X : moulin_unaided.Ext]
theorem startable : Startable := by
  intro k
  obtain ⟨a, ha⟩ := exists_bytes (N := 64#usize) ((pair k).hash calls) (hash_length _ _)
  obtain ⟨z, hz⟩ := exists_bytes (N := 64#usize) blank List.length_replicate
  obtain ⟨m, hm⟩ := exists_matrix 0 0
  obtain ⟨t, ht⟩ := exists_vecQ (0 : Vec 6 Fq) (by norm_num)
  obtain ⟨b, hb⟩ := exists_bytes (N := 1952#usize) (group k calls).pk.encode (by rw [PK.length_encode]; rfl)
  obtain ⟨v, hv⟩ := octets blank (by simp)
  obtain ⟨pub, hp⟩ := octets member.pub (List.length_replicate.trans_le (by norm_num))
  obtain ⟨c, hc⟩ := octets (pair k).bytes (by rw [(pair_valid k).1]; cases k <;> decide)
  obtain ⟨p, hP⟩ := exists_vecP (authValues (0 : _root_.MoulinUnaided.Auth)) (by norm_num)
  obtain ⟨q, hq⟩ := exists_vecQ (0 : Vec 5 Fq) (by norm_num)
  obtain ⟨y, hy⟩ := octets (encode (parts (job k calls))) ((task_short k _).trans (by norm_num))
  have two : (pair k).N = 2 := rfl
  refine ⟨⟨v, v, pub⟩, member, ⟨⟨a, z, ⟨m, t, b⟩, z⟩, c, 1#u8, p, q, v⟩, stored k calls, y.deref, ⟨⟨hv, List.length_replicate⟩, hv, hp⟩,
    ⟨⟨ha, hz, hz, ⟨hm, hb, _, ht, rfl⟩, ht⟩, ⟨hc, pair_valid k⟩, rfl, hP, hq, hv,
      ⟨hash_length _ _, List.length_replicate, List.length_replicate⟩, pair_valid k, rfl, le_rfl, by simp [stored, two],
      by simp [stored, two]⟩, by cases k <;> rfl, fun ε ω fresh => ⟨?_, ?_⟩⟩ <;> rw [Rust.deref_val, hy]
  · have place : (job k calls).place 1 = .ok 0 := by simp [Job.place, job]
    have listed : (pair k).place member.pub = .ok 0 := by
      rw [Com.place, pair_keys, if_pos (by decide +kernel)]; exact congrArg _ (by decide +kernel)
    simp only [Blocking.party, admit_eq (job_formed k calls) rfl rfl (task_short k _), ok_bind, check, place, listed,
      show (stored k calls).com = pair k from rfl, show (stored k calls).group = group k calls from rfl, if_pos (admits k calls),
      show (stored k calls).index = 1 from rfl, if_true, Coins.nonce, due, pure, Except.pure, Wire.begin, zero_add]
    rw [if_pos (by simp [Job.channel, Parties.places, senders, nonces, plain, job])]
    exact ⟨_, rfl⟩
  · exact ⟨_, by rw [Blocking.coordinator, check, if_pos (by exact admits k calls)]; rfl⟩
omit X in
theorem lent : Lent := fun _ => (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
end Refine.MoulinBlock.Witness
