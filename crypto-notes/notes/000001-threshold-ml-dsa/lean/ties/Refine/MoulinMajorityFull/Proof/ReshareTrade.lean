import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.ReplayForm
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireReaders
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem tradeFits_one {H : Here G} (htr : H.l.attempts = 0) (htt : H.l.task.attempts = 0) {f : MoulinMajority.Field G}
    (hfl : H.l.task.rounds.getD H.l.n [] = [f]) {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hfrom : c.from ≠ .Coordinator) (hnr : c.from ≠ .Rounders)
    (hpc : Loops.piecesCount (f.common H.l.task) ≤ 2 ^ 20)
    (hpp : ∀ bare : Bool, Loops.piecesCount (formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare [f])) ≤ 2 ^ 20)
    (hsc : sizeOf' (f.common H.l.task) ≤ 2 ^ 20)
    (hsp : ∀ bare : Bool, sizeOf' (formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare [f])) ≤ 2 ^ 20)
    (hseeds : H.seeds = []) (hruns : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hpart : (H.l.task.partners H.l.party).length ≤ 256)
    (hkeys : Tagged f = true → ∀ j ∈ f.sources H.l.task H.l.party, (H.keys j).length = 64) (hn0 : H.l.n ≠ 0) :
    TradeFits fs H .committed .other := by
  have hbig := Code.usize_big
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [f] := by rw [MoulinMajorityFull.Coordinator.Again.fields_of htr, hfl]
  refine { fromParty := ⟨c, by simp [hfs], hfrom⟩,
            newRounders := fun _ c' hc' => by rw [hfs, List.mem_singleton] at hc'; subst hc'; exact hnr,
            pieces := fun bare => ⟨?_, ?_⟩, forms := fun bare => ⟨?_, ?_⟩, shows := ?_,
            runs := fun h => by simp at h, first := ?_, sorted := fun h => absurd htt h, keys := ?_,
            tagN := fun _ _ _ => hn0 }
  · rw [hf0, hF]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
  · rw [hf0, hF]; have := hpp bare; omega
  · rw [hf0, hF]; simp only [formsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
  · rw [hf0, hF]; have := hsp bare; omega
  · rw [hseeds, List.flatten_nil, List.nil_append, List.length_flatMap]
    have : ((H.l.task.partners H.l.party).map fun j => (H.runs j).length).sum ≤ (H.l.task.partners H.l.party).length * 64 := by
      refine (List.sum_le_card_nsmul _ 64 ?_).trans (by simp)
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      rw [hruns j hj]
    have : (H.l.task.partners H.l.party).length * 64 ≤ 256 * 64 := Nat.mul_le_mul_right _ hpart
    omega
  · intro i g hg _ i' hi' g' hg'
    rw [hf0, hF] at hg hg'
    rcases i with _ | i
    · omega
    · simp at hg
  · intro _ g hg htag j hj
    rw [hf0, hF, List.mem_singleton] at hg
    subst hg
    exact hkeys htag j hj

omit X in
theorem piecesCount_const {α : Type} (l : List α) (y : Form × ℕ) :
    Loops.piecesCount (l.map fun _ => y) = l.length * (y.1.length + 1) := by
  induction l with
  | nil => simp [Loops.piecesCount]
  | cons a l ih => simp only [Loops.piecesCount, List.map_cons, List.map_map, List.sum_cons, List.length_cons] at ih ⊢; rw [ih]; ring

omit X in
theorem sizeOf'_const {α : Type} (l : List α) (y : Form × ℕ) :
    sizeOf' (l.map fun _ => y) = l.length * (y.1.size + y.2) := by
  induction l with
  | nil => simp [sizeOf']
  | cons a l ih => simp only [sizeOf', List.map_cons, List.map_map, List.sum_cons, List.length_cons] at ih ⊢; rw [ih]; ring

omit X in
theorem tradeFits_echo {H : Here G} (htr : H.l.attempts = 0) (htt : H.l.task.attempts = 0) (w : String) (S' T' : List (Party G))
    (x : Form) (hfl : H.l.task.rounds.getD H.l.n [] = [.echo w S' T' x]) {fs : alloc.vec.Vec wire.Field} {c : wire.Field}
    (hfs : fs.val = [c]) (hfr : c.from = .Old ∨ c.from = .All ∨ c.from = .New) (hT'nd : T'.Nodup)
    (hS'len : S'.length ≤ 256) (hxl : x.length ≤ 4) (hx : x.size ≤ 2 ^ 10)
    (hseeds : H.seeds = []) (hruns : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hpart : (H.l.task.partners H.l.party).length ≤ 256)
    (hkeys : ∀ j ∈ S', j ≠ H.l.party → (H.keys j).length = 64) (hn0 : H.l.n ≠ 0) :
    TradeFits fs H .committed .other := by
  have hsrc : ((Field.echo w S' T' x : MoulinMajority.Field G).sources H.l.task H.l.party).length ≤ 256 :=
    (List.length_filter_le _ _).trans (by simpa [Field.senders] using hS'len)
  have hent : ∀ j, (Field.echo w S' T' x : MoulinMajority.Field G).entry H.l.task j = x := fun j => by simp [Field.entry]
  have hcom : (Field.echo w S' T' x : MoulinMajority.Field G).common H.l.task = S'.map fun _ => (x, 0) := by
    simp only [Field.common, Field.senders, hent]
  have hpriv : ∀ bare : Bool, formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare [Field.echo w S' T' x]) =
      if bare then [] else ((Field.echo w S' T' x : MoulinMajority.Field G).sources H.l.task H.l.party).map fun _ => (([] : Form), 32) := by
    intro bare
    cases bare <;> simp [replyFieldsOf, formsOf, privateForms, Field.piece]
  refine tradeFits_one htr htt hfl hfs (by rcases hfr with h | h | h <;> simp [h])
    (by rcases hfr with h | h | h <;> simp [h]) ?_ (fun bare => ?_) ?_ (fun bare => ?_) hseeds hruns hpart ?_ hn0
  · rw [hcom, piecesCount_const]
    dsimp only
    have := Nat.mul_le_mul hS'len (show x.length + 1 ≤ 5 by omega)
    omega
  · rw [hpriv]
    split
    · simp [Loops.piecesCount]
    · rw [piecesCount_const]; simp only [List.length_nil, Nat.zero_add, Nat.mul_one]; omega
  · rw [hcom, sizeOf'_const]
    simp only [Nat.add_zero]
    have := Nat.mul_le_mul hS'len hx
    omega
  · rw [hpriv]
    split
    · simp [sizeOf']
    · rw [sizeOf'_const]
      have := Nat.mul_le_mul_right 32 hsrc
      simp only [Form.size, List.map_nil, List.sum_nil, Nat.zero_add]
      omega
  · intro _ j hj
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
    exact hkeys j hj.1 (fun e => by subst e; exact ((hT'nd.mem_erase_iff).1 (of_decide_eq_true hj.2)).1 rfl)

omit X in
theorem tradeFits_sum {H : Here G} (htr : H.l.attempts = 0) (htt : H.l.task.attempts = 0) (S' : List (Party G)) (φ : Form)
    (hfl : H.l.task.rounds.getD H.l.n [] = [.sum S' φ]) {fs : alloc.vec.Vec wire.Field} {c : wire.Field}
    (hfs : fs.val = [c]) (hfr : c.from = .Old) (hφl : φ.length ≤ 4) (hφ : φ.size ≤ 2 ^ 20)
    (hseeds : H.seeds = []) (hruns : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hpart : (H.l.task.partners H.l.party).length ≤ 256) (hn0 : H.l.n ≠ 0) :
    TradeFits fs H .committed .other := by
  have hsrc : (Field.sum S' φ : MoulinMajority.Field G).sources H.l.task H.l.party = [] := by simp [Field.sources, Field.targets]
  refine tradeFits_one htr htt hfl hfs (by simp [hfr]) (by simp [hfr]) ?_ (fun bare => ?_) ?_ (fun bare => ?_) hseeds hruns
    hpart (fun h => by simp [Tagged] at h) hn0
  · simp only [Field.common, Loops.piecesCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · cases bare <;> simp [replyFieldsOf, formsOf, privateForms, hsrc, Loops.piecesCount]
  · simp only [Field.common, sizeOf', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · cases bare <;> simp [replyFieldsOf, formsOf, privateForms, hsrc, sizeOf']

end Refine.MoulinMajorityFull
