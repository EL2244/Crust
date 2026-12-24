import Aggregate.Outer.Proof.Entries.Map
import Aggregate.Outer.Proof.Entries.Tie
import Aggregate.Outer.Proof.Entries.Top
import Aggregate.Outer.Statement.KeyLists
/-! # The security theorem at the fixed parameter sets: the two statement forms

This module treats two statement forms, and shows that the first meets the conditions that the security proof reads (`FormOk`). The first form takes
pair lists or one message, and for each inner proof it puts a shard's digits, a bitmap and a message digest into the
statement. The second form takes one message and puts one bitmap and the 27 words of that message into the statement.
The module checks facts on the table of systems of the first form by kernel evaluation, among them that each listed system has `cz` +
23 free accumulator coordinates (section 8 of specs/aggregate-proof-system.md). -/
open Aggregate.Iop.Fields

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Classical Finset Aggregate.Iop.Chains Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.Decode

namespace Aggregate.Iop.KeyLists

variable {Nw : ℕ} (F : Fixed Nw)

structure FormOk (X : Form Nw) : Prop where
  fits : ∀ b, ∀ kd ∈ kindOf b, X.len b ≤ 2 ^ kd.sl
  small : X.suite < 2 ^ 8
  named : ∀ s n k call part, X.steps s n k call part → X.named s n k (X.names s call part)
  least : ∀ com b n call part acc w j m,
    let s := X.shape b
    let k := X.k b
    let nm := X.names s call part
    s.Holds n → X.steps s n k call part → X.more b s k (stmtFor F X com b nm acc) w →
    (j, m) ∈ X.pairs s k call part →
    let c := X.least b s k nm w j m
    c < k ∧ j < n ∧ X.shard b s k nm w c = s.shard j ∧ s.offset j ∈ (X.inner b s k nm w c).bm ∧
      (∀ o ∈ (X.inner b s k nm w c).bm, o < s.indices n (s.shard j)) ∧
      (X.inner b s k nm w c).M (s.offset j) = m

theorem sum_bits (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (∑ z ∈ range n, if P z then 2 ^ z else 0) < 2 ^ n ∧
      ∀ j < n, ((∑ z ∈ range n, if P z then 2 ^ z else 0).testBit j ↔ P j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (∑ z ∈ range (n + 1), if P z then 2 ^ z else 0) =
        2 ^ n * (if P n then 1 else 0) + ∑ z ∈ range n, if P z then 2 ^ z else 0 := by
      rw [sum_range_succ, add_comm]; split_ifs <;> simp
    rw [e]
    refine ⟨?_, fun j hj => ?_⟩
    · have := ih.1; rw [pow_succ]; split_ifs <;> omega
    · rw [Nat.testBit_two_pow_mul_add _ ih.1]
      by_cases h : j < n
      · rw [if_pos h]; exact ih.2 j h
      · obtain rfl : j = n := by omega
        rw [if_neg h]
        split_ifs with hP <;> simp [hP]

theorem length_four {α β : Type} (l : List α) (f : α → List β) (h : ∀ x, (f x).length = 4) :
    (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; omega

theorem setBits_bitWords (s : Finset ℕ) {lc : ℕ} (hlc : 6 ≤ lc) (hs : ∀ p ∈ s, p < 2 ^ lc)
    (rest : List Word) :
    setBits Fields.β (fun i => Fields.word ((bitWords s (2 ^ lc / 64) ++ rest).getD i 0)) (2 ^ lc) = s := by
  have hd : 2 ^ lc = 64 * 2 ^ (lc - 6) := by
    rw [show 64 = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  have key : ∀ p < 2 ^ lc, (bit Fields.β (Fields.word ((bitWords s (2 ^ lc / 64) ++ rest).getD
      (p / 64) 0)) (Fin.ofNat 64 p) = 1 ↔ p ∈ s) := by
    intro p hp
    have hi : p / 64 < 2 ^ lc / 64 := by omega
    have hz : p % 64 < 64 := Nat.mod_lt _ (by norm_num)
    rw [words.2.2.2.2.2, List.getD_append _ _ _ _ (by simpa [bitWords] using hi)]
    have e : (bitWords s (2 ^ lc / 64)).getD (p / 64) 0 =
        wd (∑ z ∈ range 64, if 64 * (p / 64) + z ∈ s then 2 ^ z else 0) := by
      simp [bitWords, List.getD_eq_getElem?_getD, hi]
    have h := sum_bits (fun z => 64 * (p / 64) + z ∈ s) 64
    rw [e, wd, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt h.1]
    have h2 := h.2 _ hz
    rw [Nat.div_add_mod] at h2
    rw [← h2]
    split_ifs with hb <;> simp [hb]
  ext p
  rw [setBits, mem_filter, mem_range]
  exact ⟨fun h => (key p h.1).1 h.2, fun h => ⟨hs p h, (key p (hs p h)).2 h⟩⟩

/-- `blank` builds a form from a table of systems and a payload size alone. Every other field is trivial: unit types,
empty lists, constant zeros and predicates that always hold. The kernel can then evaluate the lengths of statements by
computation. -/
def blank (table : List (ℕ × ℕ × ℕ × ℕ)) (size : Shape → ℕ → ℕ) : Form 0 :=
  ⟨Unit, Unit, Unit, 0, table, size, fun _ _ _ _ _ => True, fun _ _ _ _ => [], fun _ _ _ => (),
    fun _ _ _ _ => True, fun _ _ _ _ => [], fun _ _ _ => [], fun _ _ _ _ _ => True,
    fun _ _ _ _ _ _ => 0, fun _ _ _ _ _ _ => ⟨0, ∅, fun _ => [], 0⟩, fun _ _ _ _ _ _ _ => 0⟩

def blankEach : Form 0 := blank [(17, 8, 8, 1), (19, 8, 8, 1), (21, 8, 8, 4), (23, 8, 8, 4),
  (113, 10, 10, 1), (115, 10, 10, 1), (117, 10, 10, 4), (119, 10, 10, 4), (25, 14, 12, 1),
  (27, 14, 12, 1), (121, 14, 12, 4), (123, 14, 12, 4)]
  fun s k => k * (s.lc - s.ln + 2 ^ s.ln / 64 + 7)

/-- `blankWide` is the blank form that stands for the one-message form `wide`, with a table of twelve rows whose system
bytes lie between 185 and 253. Its payload size for a shape `s` is `2 ^ s.lc / 64 + 27` words, whatever the count of
inner proofs. These are the words of one bitmap and the 27 words of the message. -/
def blankWide : Form 0 := blank [(185, 8, 8, 1), (187, 8, 8, 1), (189, 8, 8, 4), (191, 8, 8, 4),
  (231, 10, 10, 1), (233, 10, 10, 1), (235, 10, 10, 4), (237, 10, 10, 4), (247, 14, 12, 1),
  (249, 14, 12, 1), (251, 14, 12, 4), (253, 14, 12, 4)] fun s _ => 2 ^ s.lc / 64 + 27

def TableOk {Nw : ℕ} (X : Form Nw) : Prop :=
  (∀ b, ∀ kd ∈ kindOf b, X.len b ≤ 2 ^ kd.sl) ∧ ∀ b : Cls, X.table.lookup b.val ≠ none →
    (kindOf b).isSome = true ∧
      #{k | ClaimFold.zOf (pinOf b).MU (pinOf b).M (cz (X.shape b)) k = none} = cz (X.shape b) + 23

theorem table_each : TableOk blankEach := by unfold TableOk; decide +kernel

theorem mem_pairList {s : Shape} {k : ℕ} {es : ℕ → Entry} {call : Call} {p : ℕ × Bytes}
    (h : p ∈ pairList s k es call) : p ∈ call.pairs s k es := by
  cases call with
  | each pairLists => exact List.mem_flatten.1 h
  | one M =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    obtain ⟨c, hc, hj⟩ := mem_biUnion.1 ((mem_sort _).1 hj)
    exact ⟨⟨c, mem_range.1 hc, hj⟩, rfl⟩

theorem each_ok : FormOk F (each F) where
  fits := table_each.1
  small := by show 0x77 < 2 ^ 8; norm_num
  named s n k call es h c hc := ⟨h.2.2.1 c hc, by simp [each, Call.msgList], fun M hM => by
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hM
    exact message_short (call := call) (by cases call <;> exact h.2.1) _ _⟩
  least com b n call es acc w j m := by
    intro s k nm hs h _ hp c
    obtain ⟨c₀, hc₀, o₀, ho₀, e₀, g₀⟩ := index_pairs s n k es call j m h.1 h.2.2.2 (mem_pairList hp)
    have lt := fun c (hc : c < k) o (ho : o ∈ (es c).bm) =>
      Shape.lt_indices.1 ((h.2.2.1 c hc).2.1 o ho)
    obtain ⟨hc, hj, hg⟩ : c ∈ {c | c < k ∧ j ∈ (es c).indices s ∧
        gives (call.msgList s (es c)) (es c).bm (s.offset j) = m} :=
      Nat.sInf_mem ⟨c₀, hc₀, mem_image.2 ⟨o₀, ho₀, e₀⟩, by
        rw [← e₀, Shape.offset_index (lt c₀ hc₀ o₀ ho₀).1]; exact g₀⟩
    obtain ⟨o, ho, e⟩ := mem_image.1 hj
    have et : (es c).t = s.shard j := by rw [← e, Shape.shard_index (lt c hc o ho).1]
    refine ⟨hc, e ▸ (lt c hc o ho).2, et, ?_, fun o' ho' => et ▸ (h.2.2.1 c hc).2.1 o' ho', hg⟩
    rw [← e, Shape.offset_index (lt c hc o ho).1]
    exact ho

end Aggregate.Iop.KeyLists
