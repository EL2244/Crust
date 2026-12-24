import Refine.MoulinMajorityFull.Proof.BatchStaged
import Refine.MoulinMajorityFull.Proof.CoordinatorOutBase
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeCommit
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireRounds
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Spread
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem echoRound_ok (hok : G.Ok) (hw : System.Platform.numBits = 64) {s : Stage} {H : Here G} (hn0 : H.l.n ≠ 0) (hs : s ≠ .shows)
    (hat : ¬ (H.l.task.attempts ≠ 0 ∧ H.l.runBelow.isLeft)) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsm : Small H.l.task)
    (hnew : H.l.task.receiverList = []) (hseat : H.l.party ∈ H.l.task.parties)
    (hkeys : ∀ j ∈ H.l.task.partyList, j ≠ H.l.party → (H.keys j).length = 64)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    {step : Step} (w : String) (x : Form) (hx : x.size ≤ 2 ^ 20)
    (hfl : (H.staged step).l.fields = [.echo w H.l.task.partyList H.l.task.partyList x])
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : ∀ kept, FieldIs H.l.task H.l.n kept c (.echo w H.l.task.partyList H.l.task.partyList x)) (hxl : x.length ≤ 4)
    {v : Vals} (hcut : cut (Form.span x) v = v) {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {e : alloc.vec.Vec U8}
    (hdt : dt.val = [e]) (he : bytes e.val = MoulinMajority.pack x v) (hnamed : bytes c.named.val = (H.staged step).l.picks) :
    LinkRoundK s fs dt H { entry := fun _ => if H.l.party ∈ H.l.task.parties then v else 0 } H.l.task.parties
      (decide (H.l.party ∈ H.l.task.parties)) false step := by
  wlog hf0 : H.staged step = H generalizing H with W
  · refine linkRoundK_staged ?_
    apply W <;> first | exact staged_idem _ _ | exact LinkIs.staged (by assumption) _ | assumption | (rw [staged_idem]; assumption)
  have hF : H.l.fields = [.echo w H.l.task.partyList H.l.task.partyList x] := by rw [← hfl, hf0]
  have hS : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hseat
  have hnd : H.l.task.partyList.Nodup := Finset.sort_nodup _ _
  have hent : (Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G).entry H.l.task H.l.party = x := by simp [Field.entry]
  have hone : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.echo w H.l.task.partyList H.l.task.partyList x][i]? = some f →
      i = 0 ∧ f = .echo w H.l.task.partyList H.l.task.partyList x := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hy : Yields X.toTables (H.entry { entry := fun _ => if H.l.party ∈ H.l.task.parties then v else 0 }
      (.echo w H.l.task.partyList H.l.task.partyList x)) (MoulinMajority.pack x v) := by
    simp only [Here.entry, hent, if_pos hseat]
    exact gives_pure (X := X.toTables) _
  have hsent : ∀ i (hi : i < fs.val.length) f, (H.staged step).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X.toTables ((H.staged step).entry { entry := fun _ => if H.l.party ∈ H.l.task.parties then v else 0 } f)
        (bytes (dt.val[i]'(by rw [hdt]; rw [hfs] at hi; simpa using hi)).val) := by
    intro i hi f hf hs
    rw [hf0, hF] at hf
    obtain ⟨rfl, rfl⟩ := hone hf
    rw [hf0]
    simpa [hdt, he] using hy
  have hfacts : EntryFacts H step := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  refine ⟨⟨?_, ?_, ?_, ht, hnp, hsm⟩, ?_⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hc false) .nil⟩
      (by simp [hdt, hfs]) hsent hfacts ?_ ?_ fun i hi f hf _ => ?_
    · intro i f hf hs _ _
      rw [hf0, hF] at hf
      obtain ⟨rfl, rfl⟩ := hone hf
      refine ⟨hn0, fun j hj => ?_⟩
      simp only [Field.targets] at hj
      obtain ⟨hne, hj⟩ := (hnd.mem_erase_iff).1 hj
      exact hkeys j hj hne
    · intro cr i hi w' xf hf
      rw [hf0, hF] at hf
      obtain ⟨-, h⟩ := hone hf
      cases h
    · rw [hfl] at hf
      obtain ⟨rfl, -⟩ := hone hf
      simpa [hfs] using hnamed
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HasReply
      rw [hf0, hF]
      simp [hS]
    · rw [hf0, hF]; simp [List.filter_cons, Tagged]
    · rw [hf0, hF]; simp only [List.filter_cons, List.filter_nil, Listed]; split <;> simp
    · intro f hf _ j hj _
      rw [hf0, hF] at hf
      simp only [List.mem_singleton] at hf
      subst hf
      simpa [Field.senders, Task.partyList] using hj
    · refine listsPass_of X.toTables H _ _ _ _ _ fun _ _ => ⟨.echo w H.l.task.partyList H.l.task.partyList x, ?_, trivial, ?_⟩
      · rw [hf0, hF]
        unfold firstListed
        refine find_map_fst (a := (Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G)) ?_ ?_
        · intro y hy
          simp only [commonSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hy
          obtain ⟨z, -, rfl⟩ := hy
          rfl
        · obtain ⟨k, hk, hkS⟩ := List.getElem_of_mem hS
          refine ⟨((Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G), some H.l.party), ?_, by simp⟩
          simp only [commonSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map]
          refine ⟨(some H.l.party, (x ++ [], 0)), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          refine ⟨k, by simp [Field.common, Field.senders]; omega, ?_⟩
          simp only [Field.common, Field.senders, List.getElem_zip]
          rw [List.getElem_append_left (by simpa using hk)]
          simp [hkS, Field.entry]
      · simp only [hent, if_pos hseat]
        exact hcut
    · constructor
      · rintro ⟨h1, -⟩; exact absurd h1 hs
      · rintro ⟨htr, -, hl, -, -⟩; exact absurd ⟨htr, hl⟩ hat
  · have hall := allParties_length_le hok ht
    have hlen : ∀ c' ∈ fs.val, c'.entry.val.length = x.length ∧ c'.other_entry.val.length = x.length := by
      intro c' hc'
      rw [hfs, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨-, -, -, -, h1, h2, -⟩ := hc false
      exact ⟨by simpa using h1.length_eq, h2.length_eq⟩
    have hsize : entrySize H.l H.l.party (.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G) = x.size := by
      have := entry_length X.toTables H { entry := fun _ => if H.l.party ∈ H.l.task.parties then v else 0 }
        (.echo w H.l.task.partyList H.l.task.partyList x) (by simpa [Field.senders] using hS) (by simp) (by simp) (by simp) (by simp) hy
      rw [← this, Byte.pack_length]
    have htag : tagCount H.l.task H.l.party (.echo w H.l.task.partyList H.l.task.partyList x) ≤ 256 := by
      simp only [tagCount, Field.targets]
      have := List.length_erase_le (l := H.l.task.partyList) (a := H.l.party)
      have : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
      omega
    refine ⟨by scalar_tac, fun c' hc' => ?_, by simp [hf0, hF], ?_⟩
    · obtain ⟨h1, h2⟩ := hlen c' hc'
      rw [h1, h2]
      have : (allParties H.l.task).length * (x.length + x.length + 33) ≤ 256 * 41 := Nat.mul_le_mul hall (by omega)
      scalar_tac
    · rw [hf0, hF]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [if_pos (by simpa [Field.senders] using hS), hsize]
      scalar_tac
  ·
    have hall := allParties_length_le hok ht
    have hl : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
    have hnewE : H.l.task.receivers = ∅ := by
      have := congrArg List.length hnew; simpa [Task.receiverList] using this
    obtain ⟨hside, hnn, -⟩ := hc false
    have hfrom : c.from ≠ .Coordinator := by
      intro e'
      rw [e'] at hside
      simp [sideParties, Field.senders] at hside
      rw [hside] at hS
      simp at hS
    have hsrcs : ∀ j ∈ (Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G).sources H.l.task H.l.party,
        j ∈ H.l.task.partyList ∧ j ≠ H.l.party := by
      intro j hj
      simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
      exact ⟨hj.1, fun e' => by subst e'; exact (hnd.not_mem_erase) (of_decide_eq_true hj.2)⟩
    have hs' : (Field.sources H.l.task H.l.party (.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G)).length ≤ 256 :=
      le_trans (List.length_filter_le _ _) (by simpa [Field.senders] using hl)
    have big := MoulinMajorityFull.Coordinator.Out.wide hw
    have hrep : ∀ bare : Bool, replyFieldsOf bare [(Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G)] =
        [Field.echo w H.l.task.partyList H.l.task.partyList x] ∨
        replyFieldsOf bare [(Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G)] = [] := by
      intro bare; cases bare <;> simp [replyFieldsOf]
    have hxs : H.l.task.partyList.length * x.size ≤ 256 * 2 ^ 20 := Nat.mul_le_mul hl hx
    refine ⟨⟨c, by simp [hfs], hfrom⟩, fun ⟨c'', hc'', h''⟩ c' hc' => ?_, fun bare => ?_, fun bare => ?_, hshow,
      fun h' => absurd h' hs, fun i f' hf' _ i' hi' => ?_, fun _ f' hf' _ => ?_, fun _ f' hf' _ j hj => ?_,
      fun _ _ _ => hn0⟩
    · rw [hfs, List.mem_singleton] at hc''
      subst hc''
      exact absurd h'' (hnn hnewE).1
    · rw [hf0, hF]
      refine ⟨?_, ?_⟩
      · have : H.l.task.partyList.length * (x.length + 1) ≤ 256 * 5 := Nat.mul_le_mul hl (by omega)
        simp [Field.common, Field.senders, Field.entry, Loops.piecesCount]; scalar_tac
      · rcases hrep bare with e' | e' <;> rw [e']
        · simp [privateForms, Field.piece, Loops.piecesCount, formsOf]; scalar_tac
        · simp [formsOf, Loops.piecesCount]
    · rw [hf0, hF]
      refine ⟨?_, ?_⟩
      · simp [Field.common, Field.senders, Field.entry, sizeOf', formsOf, Form.size] at *; scalar_tac
      · rcases hrep bare with e' | e' <;> rw [e']
        · simp [privateForms, Field.piece, sizeOf', formsOf, Form.size]; scalar_tac
        · simp [formsOf, sizeOf']; scalar_tac
    · rw [hf0, hF] at hf'
      rcases i with _ | i
      · omega
      · simp at hf'
    · rw [hf0, hF, List.mem_singleton] at hf'
      subst hf'
      simp only [Field.sources, Field.senders, Field.targets]
      exact (((olds_pairwise H.l.task).and (olds_nodup H.l.task)).imp fun h => lt_of_le_of_ne h.1 h.2).filter _
    · rw [hf0, hF, List.mem_singleton] at hf'
      subst hf'
      obtain ⟨hj1, hj2⟩ := hsrcs j hj
      exact hkeys j hj1 hj2
end Spread
end Refine.MoulinMajorityFull
