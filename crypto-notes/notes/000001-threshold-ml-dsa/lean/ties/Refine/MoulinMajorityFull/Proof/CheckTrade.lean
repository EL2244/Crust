import Refine.MoulinMajorityFull.Proof.CheckCame
import Refine.MoulinMajorityFull.Proof.LinkSendDefs
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof Finset
open Classical
open Common (Bytes)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G} {n : ℕ}

omit X in
theorem sum_map_le {α : Type} (l : List α) (g : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, g a ≤ B) : (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [Nat.succ_mul]; omega

omit X in
theorem trade_fits (hC : Checks t n) {c : ℕ} (hc : c < 6) {f : MoulinMajority.Field G} (hf : (checkRounds t).getD c [] = [f])
    {i : Party G} (hi : i ∈ t.parties) {H : Here G} {s : Stage} (ht : H.l.task = t) (hseat : H.l.party = i)
    (hfl : H.l.fields = [f]) {fs : alloc.vec.Vec wire.Field} {c0 : wire.Field} (hc0 : fs.val = [c0])
    {kept : Bool} (hF : FieldIs t H.l.n kept c0 f)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hruns : s = .shows → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hkeys : H.bare = false → ∀ j ∈ t.partyList.erase i, (H.keys j).length = 64) (hn : H.l.n ≠ 0) :
    TradeFits fs H s .other := by
  have hfl' : (H.staged .other).l.fields = [f] := hfl
  have hnew := hC.new
  have all := allParties_length_le hC.ok hC.task
  have hold : t.partyList.length ≤ 256 := le_trans (by simp [allParties]) all
  have hne : t.partyList ≠ [] := by
    intro e; have := (Finset.mem_sort (· ≤ ·)).2 hi; simp [Task.partyList] at e; simp_all
  have hdn : t.dealers ≠ [] := by
    unfold Task.dealers
    split
    · simpa [Task.partyList, Task.parties] using hne
    · intro e; rw [List.take_eq_nil_iff] at e; rcases e with e | e
      · omega
      · exact hne (by simpa [Task.partyList] using e)
  have hdl : t.dealers.length ≤ 256 := by
    refine le_trans ?_ hold
    unfold Task.dealers; split
    · simp [Task.partyList, Task.parties]
    · exact List.length_take_le' _ _
  obtain ⟨-, -, t3, t4⟩ := hC.thin hc hf hF
  have kinds : (∃ x, f = .list x ∧ x.length ≤ 2) ∨ (∃ φ, f = .sum t.dealers φ ∧ φ.length = 1) ∨
      (∃ x m, f = .echo "gate" t.partyList t.partyList x m ∧ x.length = 2 ∧ m.length = 2) := by
    interval_cases c <;> simp only [checkRounds, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true] at hf <;>
      subst hf <;> simp
  have hsend : f.senders t ≠ [] := by
    rcases kinds with ⟨x, rfl, -⟩ | ⟨φ, rfl, -⟩ | ⟨x, m, rfl, -⟩ <;> simpa [Field.senders]
  refine ⟨⟨c0, by simp [hc0], fun e => hsend ?_⟩, fun ⟨c1, h1, e⟩ => ?_, ?_, ?_, hshow, hruns, ?_, ?_, ?_, fun _ _ _ => hn⟩
  · rw [← hF.1, e]; rfl
  · obtain rfl : c1 = c0 := by simpa [hc0] using h1
    exact absurd e (hF.2.1 hnew).1
  ·
    intro bare
    rw [hfl', ht, hseat]
    have big := Code.usize_big
    rcases kinds with ⟨x, rfl, hx⟩ | ⟨φ, rfl, hφ⟩ | ⟨x, m, rfl, hx, hm⟩
    · have h1 : Loops.piecesCount ([Field.list x].flatMap (·.common t)) ≤ 256 * 3 := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.common, Field.senders, Loops.piecesCount,
          List.map_map]
        refine (sum_map_le _ _ 3 fun j _ => by simp [Function.comp, Field.entry]; omega).trans (Nat.mul_le_mul_right _ hdl)
      refine ⟨by omega, ?_⟩
      cases bare <;> simp [replyFieldsOf, formsOf, privateForms, Field.sources, Field.targets, Loops.piecesCount]
    · refine ⟨by simp [Field.common, Loops.piecesCount, hφ]; omega, ?_⟩
      cases bare <;> simp [replyFieldsOf, formsOf, privateForms, Field.sources, Field.targets, Loops.piecesCount]
    · have h1 : Loops.piecesCount ([Field.echo "gate" t.partyList t.partyList x m].flatMap (·.common t)) ≤ 256 * 5 := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.common, Field.senders, Loops.piecesCount,
          List.map_map]
        refine (sum_map_le _ _ 5 fun j _ => by simp [Function.comp, Field.entry, hC.zero]; split <;> (try simp) <;> omega).trans
          (Nat.mul_le_mul_right _ hold)
      refine ⟨by omega, ?_⟩
      cases bare
      · simp only [replyFieldsOf, Bool.false_eq_true, if_false, formsOf, privateForms, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Loops.piecesCount, List.map_map]
        have hs : (Field.sources t i (Field.echo "gate" t.partyList t.partyList x m)).length ≤ 256 :=
          (List.length_filter_le _ _).trans hold
        refine (sum_map_le _ _ 1 fun j _ => by simp [Field.piece]).trans ?_
        omega
      · simp [replyFieldsOf, formsOf, Loops.piecesCount]
  ·
    intro bare
    rw [hfl', ht, hseat]
    have big := Code.usize_big
    rcases kinds with ⟨x, rfl, hx⟩ | ⟨φ, rfl, hφ⟩ | ⟨x, m, rfl, hx, hm⟩
    · have h1 : sizeOf' (formsOf (·.common t) [Field.list x]) ≤ 256 * 400 := by
        simp only [formsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.common, Field.senders, sizeOf',
          List.map_map]
        refine (sum_map_le _ _ 400 fun j _ => by simpa [Function.comp] using t3 j).trans (Nat.mul_le_mul_right _ hdl)
      refine ⟨by omega, ?_⟩
      cases bare <;> simp [replyFieldsOf, formsOf, privateForms, Field.sources, Field.targets, sizeOf'] <;> omega
    · refine ⟨?_, ?_⟩
      · have := t4 _ _ rfl
        simp [formsOf, Field.common, sizeOf']; omega
      · cases bare <;> simp [replyFieldsOf, formsOf, privateForms, Field.sources, Field.targets, sizeOf'] <;> omega
    · have h1 : sizeOf' (formsOf (·.common t) [Field.echo "gate" t.partyList t.partyList x m]) ≤ 256 * 400 := by
        simp only [formsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.common, Field.senders, sizeOf',
          List.map_map]
        refine (sum_map_le _ _ 400 fun j _ => by simpa [Function.comp] using t3 j).trans (Nat.mul_le_mul_right _ hold)
      refine ⟨by omega, ?_⟩
      cases bare
      · simp only [replyFieldsOf, Bool.false_eq_true, if_false, formsOf, privateForms, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, sizeOf', List.map_map]
        have hs : (Field.sources t i (Field.echo "gate" t.partyList t.partyList x m)).length ≤ 256 :=
          (List.length_filter_le _ _).trans hold
        have hb := (sum_map_le (Field.sources t i (Field.echo "gate" t.partyList t.partyList x m))
          ((fun x => x.1.size + x.2) ∘ fun _ => Field.pieceAt t i (Field.echo "gate" t.partyList t.partyList x m)) 32
          fun j _ => Nat.le_of_eq (by rfl)).trans (Nat.mul_le_mul_right _ hs)
        omega
      · simp [replyFieldsOf, formsOf, sizeOf'] <;> omega
  ·
    intro k g hk _ k' hk' g' _
    rw [hfl'] at hk
    have : k = 0 := by cases k <;> simp_all
    omega
  ·
    intro _ g hg htag
    rw [hfl'] at hg
    obtain rfl := List.mem_singleton.1 hg
    rw [ht, hseat]
    rcases kinds with ⟨x, rfl, -⟩ | ⟨φ, rfl, -⟩ | ⟨x, m, rfl, -⟩
    · cases htag
    · cases htag
    · exact (((olds_pairwise t).and (olds_nodup t)).imp fun h => lt_of_le_of_ne h.1 h.2).filter _
  ·
    intro hb g hg htag j hj
    rw [hfl'] at hg
    obtain rfl := List.mem_singleton.1 hg
    rw [ht, hseat] at hj
    rcases kinds with ⟨x, rfl, -⟩ | ⟨φ, rfl, -⟩ | ⟨x, m, rfl, -⟩
    · cases htag
    · cases htag
    · simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
      refine hkeys hb j ((List.mem_erase_of_ne fun e => ?_).2 hj.1)
      subst e
      exact (List.Nodup.not_mem_erase (olds_nodup t)) (of_decide_eq_true hj.2)
end Refine.MoulinMajorityFull.Check
