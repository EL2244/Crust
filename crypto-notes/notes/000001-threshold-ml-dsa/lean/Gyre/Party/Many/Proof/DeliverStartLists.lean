import Gyre.Party.Many.Statement.Claim
import Gyre.Party.Many.Proof.AlgebraDeal
import Gyre.Party.Bridge.Proof.DeliverStart
/-! # The list of a first message, read by numbers and by parties -/
noncomputable section
namespace Gyre.Party.Many
variable [Bridge.Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Party.Bridge (digestOf digestBytes length_digestBytes)
open Gyre.Records (Sigs)
open Gyre.Records.Typed (In Hellos Use roll everyone numbers hellos pairs roll_mem mem_everyone)
export Gyre.Party.Bridge (digestOf_digestBytes digestBytes_digestOf nodup_noted cut_full cut_of_take take_of_cut records_some batchOf_some
  embed_stream extract_sub bits drawn draws batchOf_congr)
export Gyre.Records.Typed (num)
variable {p : Setup} {κ : Fixed} {K : ℕ} {com : Reshare.Committee p} {O : Oracles} {x : Task} {b : Bytes} {B : Batch}

theorem drop_enc (u : Use) (e : Digest) : (enc (u, e)).drop ((enc (u, e)).length - 64) = digestBytes e := by
  have : enc (u, e) = (0 :: byte (text (useText u)).length :: text (useText u)) ++ digestBytes e := rfl
  rw [this, List.length_append, length_digestBytes, Nat.add_sub_cancel, List.drop_left]
theorem short_text (u : Use) : (text (useText u)).length ≤ 255 := by cases u <;> decide
variable (κ K com) in
/-- The signatures on hellos and on objections in a first message. -/
def helloSigs (B : Batch) (b : Bytes) : Sigs p (primitives p κ K) := fun l => if num com l ∈ B.listed then
  some (show (primitives p κ K).sig.Sig from
    (cut b (1 + B.listed.length + B.listed.idxOf (num com l) * (helloHead + sigBytes)) (helloHead + sigBytes)).drop helloHead) else none
variable (κ K com) in
def objectionSigs (B : Batch) (b : Bytes) : Party p → Sigs p (primitives p κ K) := fun l i =>
  if (num com l, num com i) ∈ B.objections then some (show (primitives p κ K).sig.Sig from (cut b (1 + B.listed.length * (1 + (helloHead + sigBytes)) +
    B.objections.idxOf (num com l, num com i) * (2 + sigBytes)) (2 + sigBytes)).drop 2) else none
variable (κ K com) in
def objectionSet (B : Batch) (b : Bytes) : Finset (Party p × Party p) := {y | (objectionSigs κ K com B b y.1 y.2).isSome}
theorem mem_objectionSet {l i : Party p} : (l, i) ∈ objectionSet κ K com B b ↔ (num com l, num com i) ∈ B.objections := by
  simp only [objectionSet, objectionSigs, mem_filter, mem_univ, true_and]
  split_ifs with q
  exacts [iff_of_true rfl q, iff_of_false (by simp) q]
theorem hellos_isSome {l : Party p} : (hellosOf κ K com B b l).isSome ↔ num com l ∈ B.listed := by
  unfold hellosOf; dsimp only; split_ifs with q <;> simp [q]
/-- The numbers of a record are those of its members. -/
structure Numbered (c : Committee) (com : Reshare.Committee p) : Prop where
  ok : com.Ok
  mem : ∀ l, num com l ∈ c.all → l ∈ com.members
  onto : ∀ a ∈ c.all, ∃ l, num com l = a
section Listed
variable (h : batchOf O x b = some B)
include h
/-- The hello of a listed party. -/
theorem hello_at {l : Party p} (hl : num com l ∈ B.listed) :
    let r := cut b (1 + B.listed.length + B.listed.idxOf (num com l) * (helloHead + sigBytes)) (helloHead + sigBytes)
    ∃ d e, hellosOf κ K com B b l = some (d, e) ∧ r.take helloHead = digestBytes d ++ (show Bytes from e) ∧ e = cut r 64 kemBytes ∧
      (show Bytes from e).length = kemBytes := by
  intro r
  have hk := List.idxOf_lt_length_iff.2 hl
  have long := (records_some (batchOf_some h).2.1).1
  have len : 1 + B.listed.length + B.listed.idxOf (num com l) * (helloHead + sigBytes) + (helloHead + sigBytes) ≤ b.length := by
    have := Nat.mul_le_mul_right (helloHead + sigBytes) (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at this
    rw [Nat.mul_add, Nat.mul_one] at long
    omega
  have e₁ : r.take helloHead = cut b (1 + B.listed.length + B.listed.idxOf (num com l) * (helloHead + sigBytes)) helloHead := take_of_cut _ _ (by omega)
  have l₁ : (r.take helloHead).length = helloHead := by rw [e₁]; exact cut_full (by omega)
  refine ⟨_, _, if_pos hl, ?_, ?_, ?_⟩
  · rw [← e₁, digestBytes_digestOf (by rw [List.length_take, l₁]; decide)]
    show _ = _ ++ List.take _ _
    rw [List.take_of_length_le (l := List.drop _ _) (by rw [List.length_drop, l₁]; decide), List.take_append_drop]
  · rw [← e₁]; exact cut_of_take (by decide)
  · rw [← e₁]; exact cut_full (by rw [l₁]; decide)
variable (S : Numbered x.who com)
include S
theorem listed_member {l} (hl : num com l ∈ B.listed) : l ∈ com.members := S.mem l ((parties_some (batchOf_some h).1).2.2.2.2 _ hl).2.2
theorem hellos_member (l) (hl : (hellosOf κ K com B b l).isSome) : l ∈ com.members := listed_member h S (hellos_isSome.1 hl)
theorem listed_numbers : B.listed = numbers com {l | (hellosOf κ K com B b l).isSome} := by
  obtain ⟨-, -, -, rise, mem⟩ := parties_some (batchOf_some h).1
  refine (Deal.numbers_setOf S.ok rise fun a ha => ?_).symm.trans (congrArg _ ?_)
  · obtain ⟨l, rfl⟩ := S.onto a (mem a ha).2.2
    exact ⟨l, listed_member h S ha, rfl⟩
  · ext l
    simp only [mem_filter, mem_univ, true_and, hellos_isSome, Records.Typed.mem_setOf]
    exact and_iff_right_of_imp (listed_member h S)
theorem roll_listed : (roll com (Records.Typed.listed (hellosOf κ K com B b))).map (num com) = B.listed := by
  rw [Deal.roll_num]
  refine .trans (congrArg _ ?_) (listed_numbers (κ := κ) (K := K) h S).symm
  ext; simp [Records.Typed.listed]
theorem objection_party {a : ℕ × ℕ} (ha : a ∈ B.objections) : ∃ l ∈ com.members, ∃ i ∈ com.members, a = (num com l, num com i) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨-, -, q₁, q₂, -⟩ := (records_some (batchOf_some h).2.1).2.2 k hk
  obtain ⟨l, e₁⟩ := S.onto _ ((parties_some (batchOf_some h).1).2.2.2.2 _ q₁).2.2
  obtain ⟨i, e₂⟩ := S.onto _ ((parties_some (batchOf_some h).1).2.2.2.2 _ q₂).2.2
  exact ⟨l, listed_member h S (e₁ ▸ q₁), i, listed_member h S (e₂ ▸ q₂), Prod.ext e₁.symm e₂.symm⟩
/-- The typed objections, written out, are those of the message. -/
theorem pairs_eq : pairs com (objectionSet κ K com B b) = B.objections := by
  obtain ⟨h₁, h₂, -⟩ := batchOf_some h
  obtain ⟨-, rise, each⟩ := records_some h₂
  have up : (everyone com).Pairwise fun a a' => num com a < num com a' :=
    List.pairwise_map.1 (Deal.roll_rises S.ok fun i hi => by simpa using hi)
  have small : ∀ l i, (l, i) ∈ objectionSet κ K com B b → num com i < 256 := fun l i q => by
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem (mem_objectionSet.1 q)
    have := ((parties_some h₁).2.2.2.2 _ (each k hk).2.2.2.1).2.1
    rwa [e] at this
  have mine : (pairs com (objectionSet κ K com B b)).Pairwise fun a a' => 256 * a.1 + a.2 < 256 * a'.1 + a'.2 := by
    refine List.pairwise_flatMap.2 ⟨fun l _ => List.pairwise_map.2 ((up.filter _).imp fun q => by dsimp only; omega), up.imp fun q a ha a' ha' => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 ha'
    have := small _ _ (of_decide_eq_true (List.mem_filter.1 hi).2)
    dsimp only; omega
  rw [List.pairwise_map] at rise
  refine List.Perm.eq_of_pairwise (fun a a' _ _ q q' => by omega) mine rise
    ((List.perm_ext_iff_of_nodup (mine.imp fun q e => by rw [e] at q; omega) (rise.imp fun q e => by rw [e] at q; omega)).2 fun a => ?_)
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, mem_everyone, decide_eq_true_eq, mem_objectionSet]
  refine ⟨fun ⟨l, _, i, hi, e⟩ => e ▸ hi.2, fun ha => ?_⟩
  obtain ⟨l, hl, i, hi, rfl⟩ := objection_party h S ha
  exact ⟨l, hl, i, ⟨hi, ha⟩, rfl⟩
/-- The typed hellos, written out, are those of the message. -/
theorem hellos_eq : hellos com (hellosOf κ K com B b) = (List.range B.listed.length).map fun k =>
    let r := cut b (1 + B.listed.length + k * (helloHead + sigBytes)) helloHead
    (B.listed.getD k 0, digestOf (r.take 64), (show (primitives p κ K).kem.EK from cut r 64 kemBytes)) := by
  have r := roll_listed (κ := κ) (K := K) h S
  have nd : B.listed.Nodup := (parties_some (batchOf_some h).1).2.2.2.1.imp ne_of_lt
  have e : hellos com (hellosOf κ K com B b) = ((roll com (Records.Typed.listed (hellosOf κ K com B b))).map (num com)).map fun a =>
      let r := cut b (1 + B.listed.length + B.listed.idxOf a * (helloHead + sigBytes)) helloHead
      (a, digestOf (r.take 64), (show (primitives p κ K).kem.EK from cut r 64 kemBytes)) := by
    rw [List.map_map, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun l hl => ?_
    have : num com l ∈ B.listed := hellos_isSome.1 (by simpa [Records.Typed.listed] using roll_mem.1 hl)
    simp only [hellosOf, if_pos this]; rfl
  rw [e, r]
  refine List.ext_getElem (by simp) fun k k₁ _ => ?_
  have hk : k < B.listed.length := by simpa using k₁
  simp only [List.getElem_map, List.getElem_range, nd.idxOf_getElem, List.getD_eq_getElem _ _ hk]
/-- The text that names the batch is the typed list as the code absorbs it. -/
theorem list_raw (wide : Bool) (task : Digest) (hb : b.length < 2 ^ 62) :
    let text := digestBytes task ++ b.take (1 + B.listed.length) ++ heads b (1 + B.listed.length) B.listed.length helloHead (helloHead + sigBytes) ++
      heads b (1 + B.listed.length * (1 + (helloHead + sigBytes))) B.objections.length 2 (2 + sigBytes)
    let y : In p (primitives p κ K) := .hash (.list task (hellos com (hellosOf κ K com B b)) (pairs com (objectionSet κ K com B b)))
    raw κ K wide y = some (.digest, byte 13 :: text) ∧ Fits κ K y ∧ text.length + 1 < 2 ^ 64 := by
  intro text y
  obtain ⟨h₁, h₂, -⟩ := batchOf_some h
  obtain ⟨o₁, o₂, o₃⟩ := records_some h₂
  obtain ⟨p₁, -, p₃, -, p₅⟩ := parties_some h₁
  have long (k) (hk : k < B.listed.length) : 1 + B.listed.length + k * (helloHead + sigBytes) + (helloHead + sigBytes) ≤ b.length := by
    have := Nat.mul_le_mul_right (helloHead + sigBytes) (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at this
    rw [Nat.mul_add, Nat.mul_one] at o₁
    omega
  have a₁ : b.take (1 + B.listed.length) = byte B.listed.length :: (List.range B.listed.length).map fun k => byte (B.listed.getD k 0) := by
    refine p₁.trans (congrArg (List.cons _) (List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]) fun k k₂ _ => ?_))
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (show k < B.listed.length from List.length_map (f := byte) ▸ k₂)]
  have a₂ : heads b (1 + B.listed.length) B.listed.length helloHead (helloHead + sigBytes) = ((List.range B.listed.length).map fun k =>
      let r := cut b (1 + B.listed.length + k * (helloHead + sigBytes)) helloHead
      digestBytes (digestOf (r.take 64)) ++ cut r 64 kemBytes).flatten := by
    rw [heads, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun k hk => ?_)
    have l₁ := cut_full (n := helloHead) ((Nat.add_le_add_left (Nat.le_add_right ..) _).trans (long k (List.mem_range.1 hk)))
    dsimp only
    rw [digestBytes_digestOf (by rw [List.length_take, l₁]; decide)]
    show _ = _ ++ List.take _ _
    rw [List.take_of_length_le (l := List.drop _ _) (by rw [List.length_drop, l₁]; decide), List.take_append_drop]
  have a₃ : heads b (1 + B.listed.length * (1 + (helloHead + sigBytes))) B.objections.length 2 (2 + sigBytes) =
      (B.objections.map fun c => [byte c.1, byte c.2]).flatten := by
    rw [heads, List.flatMap_def]
    refine congrArg _ (List.ext_getElem (by simp) fun k k₁ k₂ => ?_)
    have hk : k < B.objections.length := by simpa using k₁
    have long : 1 + B.listed.length * (1 + (helloHead + sigBytes)) + k * (2 + sigBytes) + (2 + sigBytes) ≤ b.length := by
      have := Nat.mul_le_mul_right (2 + sigBytes) (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this; omega
    simp only [List.getElem_map, List.getElem_range, (o₃ k hk).1]
    rw [← take_of_cut _ _ (show 2 ≤ 2 + sigBytes by omega)]
    generalize hr : cut b _ (2 + sigBytes) = r
    have := hr ▸ cut_full long
    rcases r with _ | ⟨a, _ | ⟨a', r⟩⟩ <;> simp only [List.length_cons, List.length_nil] at this
    · omega
    · omega
    · simp only [List.getD_cons_zero, List.getD_cons_succ, List.take_succ_cons, List.take_zero, byte_val]
  have heads_le : ∀ i n k s, (heads b i n k s).length ≤ n * k := fun i n k s => by
    rw [heads, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ k fun y hy => ?_).trans (by simp)
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    simp [cut]
  simp only [y, hellos_eq h S, pairs_eq h S]
  refine ⟨?_, ⟨by simpa using p₃, fun m hm => ?_, fun a ha => ?_⟩, ?_⟩
  · simp only [raw, text, a₁, a₂, a₃, List.append_assoc, List.cons_append, List.map_map, List.length_map, List.length_range]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
    have hk := List.mem_range.1 hk
    refine ⟨by rw [List.getD_eq_getElem _ _ hk]; exact (p₅ _ (List.getElem_mem hk)).2.1, cut_full ?_⟩
    rw [cut_full ((Nat.add_le_add_left (Nat.le_add_right ..) _).trans (long k hk))]; decide
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    exact ⟨(p₅ _ (o₃ k hk).2.2.1).2.1, (p₅ _ (o₃ k hk).2.2.2.1).2.1⟩
  · have b₁ := heads_le (1 + B.listed.length) B.listed.length helloHead (helloHead + sigBytes)
    have b₂ := heads_le (1 + B.listed.length * (1 + (helloHead + sigBytes))) B.objections.length 2 (2 + sigBytes)
    simp only [text, List.length_append, length_digestBytes, List.length_take, helloHead, sigBytes] at *
    omega
end Listed
open Gyre.Party.Bridge (wd su suiteOf) in
open Gyre.Records.Typed (Duty) in
/-- The rows of a dealing are those of the code. -/
theorem duty_rows (code : Coded wd p) {x : Task} {d : Duty p (primitives p κ K)} (job : d.job = typedJob x) (wide : x.wide = wd)
    (hT : d.who.com.T = x.who.T) (hf : d.who.com.f = x.who.f) (share : x.sharing.isSome ↔ x.kind ≠ .keygen)
    (sign : x.kind = .sign → x.attempts ≤ 64) (next : x.kind = .reshare → ∃ c ∈ x.target, d.next.com.f = c.f ∧ c.f ≤ 64)
    (M : Hellos p (primitives p κ K)) :
    x.rows #{i | (M i).isSome} = d.rows M ∧ d.rows M ≤ p.rows ∧ d.rows M ≤ 2 ^ 30 := by
  have suite : x.suite = su := by rw [Task.suite, wide]; rfl
  have len : 1280 ≤ su.len ∧ su.len ≤ 2 ^ 20 := by unfold su suiteOf; split <;> decide
  obtain ⟨-, -, room, used⟩ := code
  have both : p.used (some (Nat.pair (Records.Typed.setting d.job d.who.com d.next.com) 0)) #{i | (M i).isSome} = x.rows #{i | (M i).isSome} ∧
      x.values ≤ 2944 + 64 * su.len := by
    unfold Records.Typed.setting
    rw [used, job, hT, hf]
    unfold typedJob Task.rows Task.values
    rw [suite]
    rcases k : x.kind with _ | _ | _
    · exact ⟨by simp, by dsimp only; omega⟩
    · obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (share.2 (by simp [k]))
      have := Nat.mul_le_mul_right su.len (sign k)
      simp only [e, if_true]
      exact ⟨by rw [if_neg (by omega), if_pos (by omega), show (2 * x.attempts + 1) / 2 = x.attempts by omega], by omega⟩
    · obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (share.2 (by simp [k]))
      obtain ⟨c, e', q, few⟩ := next k
      simp only [e, Option.mem_def.1 e', q, Option.elim_some, if_neg (show ¬ Kind.reshare = .sign by simp)]
      exact ⟨by rw [if_neg (by omega), if_neg (by omega), show (2 * c.f + 2) / 2 - 1 = c.f by omega], by omega⟩
  have le := (rows_le_values x #{i | (M i).isSome}).trans both.2
  have e : d.rows M = x.rows #{i | (M i).isSome} := by rw [Duty.rows, both.1, min_eq_right (le.trans room)]
  exact ⟨e.symm, e ▸ le.trans room, e ▸ le.trans (by omega)⟩
end Gyre.Party.Many
