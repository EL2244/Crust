import RobustTables.Statement.Progress
import RobustTables.Witness.Rows.Firm

/-! # A rule for the next step that the books admit

The coordinator lists the oldest items that all active parties have prepared, three positions a step. If these are too few, all active parties prepare a new batch,
of which one attempt is audited. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Moulin (Digits)
variable {p : Profile} (X : Firm p) (B : Books p)

namespace Rows
/-- The names in `l` whose items all active parties have prepared, the oldest first. -/
def serving (g : Name → Item) (l : List Name) : List Name := (l.filter fun n => decide (B.active ⊆ X.makers (g n))).dedup
/-- The commitment of an attempt in stock. -/
def commitment (a : Name) : Digits := ((B.attempts.find? (·.attempt = a)).map (·.w)).getD 0
/-- The first batch that has not begun and that all active parties prepare. -/
def fresh : Name := sInf {b | b ∉ B.batches.map (·.1) ∧ X.crew b = B.active}
variable {X B}
theorem mem_serving {g l n} : n ∈ serving X B g l ↔ n ∈ l ∧ B.active ⊆ X.makers (g n) := by simp [serving]
theorem le_serving {g} {l l' : List Name} (h : l'.Nodup) (sub : ∀ n ∈ l', n ∈ l ∧ B.active ⊆ X.makers (g n)) : l'.length ≤ (serving X B g l).length :=
  (h.subperm fun n hn => mem_serving.2 (sub n hn)).length_le
theorem commitment_mem {a : Name} (h : a ∈ B.attempts.map (·.attempt)) : ∃ y ∈ B.attempts, y.attempt = a ∧ y.w = commitment B a := by
  obtain ⟨y, hy, e⟩ := List.mem_map.1 h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, hy, decide_eq_true e⟩ : (B.attempts.find? (·.attempt = a)).isSome)
  exact ⟨z, List.mem_of_find?_eq_some hz, by simpa using List.find?_some hz, by rw [commitment, hz]; rfl⟩
theorem fresh_mem (h : Laid X) (hT : p.T ≤ #B.active) : fresh X B ∉ B.batches.map (·.1) ∧ X.crew (fresh X B) = B.active := by
  obtain ⟨b, hb, n⟩ := (h.often _ hT).exists_notMem_finset (B.batches.map (·.1)).toFinset
  exact Nat.sInf_mem (s := {b | b ∉ B.batches.map (·.1) ∧ X.crew b = B.active}) ⟨b, fun e => n (List.mem_toFinset.2 e), hb⟩
theorem zip_apart {a κ : List Name} (ha : a.Nodup) (hκ : κ.Nodup) : (a.zip κ).Pairwise fun x y => x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  induction a generalizing κ with
  | nil => simp
  | cons x a ih =>
    cases κ with
    | nil => simp
    | cons y κ =>
      rw [List.nodup_cons] at ha hκ
      exact List.pairwise_cons.2 ⟨fun z hz => ⟨fun e : x = z.1 => ha.1 (e ▸ (List.of_mem_zip hz).1), fun e : y = z.2 => hκ.1 (e ▸ (List.of_mem_zip hz).2)⟩, ih ha.2 hκ.2⟩
end Rows
open Rows

/-- The stock holds `3 k` attempts, `3 k` kits and a coin that all active parties have prepared. -/
def Enough (k : ℕ) : Prop := 3 * k ≤ (serving X B .attempt (B.attempts.map (·.attempt))).length ∧ 3 * k ≤ (serving X B .kit B.kits).length ∧
  serving X B .coin B.coins ≠ []
/-- The list on the oldest such items, among the first `T` active parties. -/
def oldest (k : ℕ) (msg : Bytes) : Listing p where
  signers := panel B.active 0 p.T
  msg := msg
  coin := (serving X B .coin B.coins).headD 0
  positions := (((serving X B .attempt (B.attempts.map (·.attempt))).zip (serving X B .kit B.kits)).take (3 * k)).map fun x => ⟨x.1, commitment B x.1, x.2⟩
/-- The rule, for lists of `k` steps and any choice `msg` of the next message. -/
def rule (k : ℕ) (msg : Books p → Bytes) (B : Books p) : Turn p :=
  if Enough X B k then .list (oldest X B k (msg B)) (List.replicate k 3) else .batch (fresh X B) 1

variable {X B} {k Q : ℕ}
theorem Rows.oldest_admitted (k1 : 1 ≤ k) (k5 : k ≤ 5) (hT : p.T ≤ #B.active) (h : Enough X B k) (msg : Bytes) :
    B.Admits X Q (.list (oldest X B k msg) (List.replicate k 3)) := by
  obtain ⟨ha, hκ, hn⟩ := h
  have sub : (oldest X B k msg).signers ⊆ B.active := filter_subset _ _
  have len : (oldest X B k msg).positions.length = 3 * k := by simp only [oldest, List.length_map, List.length_take, List.length_zip]; omega
  have coin : (oldest X B k msg).coin ∈ serving X B .coin B.coins := by
    obtain ⟨n, l, e⟩ := List.exists_cons_of_ne_nil hn
    simp only [oldest, e, List.headD_cons, List.mem_cons, true_or]
  have mem : ∀ x ∈ (oldest X B k msg).positions, x.attempt ∈ serving X B .attempt (B.attempts.map (·.attempt)) ∧ x.kit ∈ serving X B .kit B.kits ∧
      x.commit = commitment B x.attempt := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨(List.of_mem_zip (List.mem_of_mem_take hy)).1, (List.of_mem_zip (List.mem_of_mem_take hy)).2, rfl⟩
  refine ⟨sub, card_panel _ _ hT, fun y hy => sub.trans ?_, ?_, fun e => by rw [e] at len; simp at len; omega, by omega, (mem_serving.1 coin).1,
    fun x hx => ⟨(mem_serving.1 (mem x hx).2.1).1, (mem x hx).2.2 ▸ commitment_mem (mem_serving.1 (mem x hx).1).1⟩, by simp [len, mul_comm], ?_⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact (mem_serving.1 coin).2
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    exacts [(mem_serving.1 (mem x hx).1).2, (mem_serving.1 (mem x hx).2.1).2]
  · refine List.nodup_flatMap.2 ⟨fun x _ => by simp, List.pairwise_map.2 ?_⟩
    refine ((zip_apart (List.nodup_dedup _) (List.nodup_dedup _)).sublist (List.take_sublist _ _)).imp fun {x y} e => ?_
    simp [onFun, List.Disjoint, e.1, e.2]
  · interval_cases k <;> decide

/-- **The books admit the rule at each turn** while `T` active parties are left, for lists of 3 to 15 positions, and as long as a new batch fits under the cap. -/
theorem rule_admitted (h : Laid X) (k1 : 1 ≤ k) (k5 : k ≤ 5) (msg : Books p → Bytes) (B : Books p) (hT : p.T ≤ #B.active)
    (cap : ¬ Enough X B k → B.tries + 36 ≤ Q) : B.Admits X Q (rule X k msg B) := by
  unfold rule
  split_ifs with e
  · exact oldest_admitted k1 k5 hT e _
  · have := fresh_mem h hT
    exact ⟨this.1, this.2.subset, by simp [h.attempts], by simpa [h.attempts] using cap e⟩
/-- **`T` active parties are left** among `3f + 1` holders while only members of a set of at most `f` are named or late. -/
theorem enough_active {ε : ℝ} (ok : X.Ok ε) {C : Finset p.Party} (hC : #C ≤ p.f) (blame : B.named ∪ B.late ⊆ C) : p.T ≤ #B.active := by
  have := card_le_card blame
  have e : #B.active = p.N - #(B.named ∪ B.late) := by rw [Books.active, card_univ_sdiff, Fintype.card_fin]
  obtain ⟨a, b, -⟩ := ok.holders
  omega
/-- **Each batch of the rule has 200 items and audits one of its 36 attempts,** which is the premise on batches of `FewFoul` at `β = 36` and `ρ = 35`. All active parties
prepare it while `T` are left. -/
theorem rule_batches (h : Laid X) (msg : Books p → Bytes) (B : Books p) (b a : ℕ) (e : rule X k msg B = .batch b a) :
    (X.items b).length = 200 ∧ a = 1 ∧ (p.T ≤ #B.active → X.crew b = B.active) ∧
      let n := (X.attempts b).length; n ≤ 36 ∧ (n = 0 ∨ 1 ≤ a) ∧ (n - a : ℝ) ≤ 35 * a := by
  unfold rule at e
  split_ifs at e
  cases e
  exact ⟨by simp [h.items], rfl, fun hT => (fresh_mem h hT).2, by norm_num [h.attempts]⟩
/-- **After a batch with no event the rule lists.** All active parties have prepared the batch, and it gave 15 or more distinct attempts of its own. -/
theorem rule_lists {ε : ℝ} (h : Laid X) (ok : X.Ok ε) (k5 : k ≤ 5) (msg : Books p → Bytes) {b : Name} {x : List Stock} (hb : B.active ⊆ X.crew b)
    (apart : (x.map (·.attempt)).Nodup) (own : ∀ y ∈ x, y.attempt ∈ X.attempts b) (many : 15 ≤ x.length) :
    let B' := B.afterBatch X b (.ok x); rule X k msg B' = .list (oldest X B' k (msg B')) (List.replicate k 3) := by
  intro B'
  have made {y : Item} (hy : y ∈ X.items b) : B'.active ⊆ X.makers y := by rw [makers, ((ok.items b).2 y).1 hy]; exact hb
  refine if_pos ⟨?_, ?_, List.ne_nil_of_mem (a := 36 * b) (mem_serving.2 ⟨?_, made (by simp [h.items])⟩)⟩
  · refine le_trans (by simp; omega) (le_serving apart fun n hn => ⟨?_, made ?_⟩)
    · simp only [B', Books.afterBatch, List.map_append, List.mem_append, hn, or_true]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn
      simpa [h.items, h.attempts] using own y hy
  · refine le_trans (by simp; omega) (le_serving (l' := List.range' (128 * b) 128) (List.nodup_range' (step := 1)) fun n hn => ⟨?_, made ?_⟩)
    · exact List.mem_append_right _ (List.mem_filterMap.2 ⟨.kit n, by simpa [h.items] using hn, rfl⟩)
    · simpa [h.items] using hn
  · exact List.mem_append_right _ (List.mem_filterMap.2 ⟨.coin _, by simp [h.items], rfl⟩)

end RobustTables.Witness
