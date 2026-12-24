import Refine.MoulinMajorityFull.Proof.BatchStaged
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.ReshareTrade
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireRounds
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem tradeFits_oneF {H : Here G} {f : MoulinMajority.Field G} (hF : H.l.fields = [f]) {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hfrom : c.from ≠ .Coordinator) (hnr : c.from ≠ .Rounders)
    (hpc : Loops.piecesCount (f.common H.l.task) ≤ 2 ^ 20)
    (hpp : ∀ bare : Bool, Loops.piecesCount (formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare [f])) ≤ 2 ^ 20)
    (hsc : sizeOf' (f.common H.l.task) ≤ 2 ^ 20)
    (hsp : ∀ bare : Bool, sizeOf' (formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare [f])) ≤ 2 ^ 20)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hsorted : H.l.task.attempts ≠ 0 → Tagged f = true → (f.sources H.l.task H.l.party).Pairwise (· < ·))
    (hkeys : Tagged f = true → ∀ j ∈ f.sources H.l.task H.l.party, (H.keys j).length = 64) (hn0 : H.l.n ≠ 0) :
    TradeFits fs H .committed .other := by
  wlog hf0 : H.staged .other = H generalizing H with W
  · refine tradeFits_staged ?_
    apply W <;> first | exact staged_idem _ _ | exact LinkIs.staged (by assumption) _ | assumption | (rw [staged_idem]; assumption)
  have hbig := Code.usize_big
  refine { fromParty := ⟨c, by simp [hfs], hfrom⟩,
            newRounders := fun _ c' hc' => by rw [hfs, List.mem_singleton] at hc'; subst hc'; exact hnr,
            pieces := fun bare => ⟨?_, ?_⟩, forms := fun bare => ⟨?_, ?_⟩, shows := ?_,
            runs := fun h => by simp at h, first := ?_, sorted := fun h g hg htag => by rw [hf0, hF, List.mem_singleton] at hg; subst hg; exact hsorted h htag, keys := ?_,
            tagN := fun _ _ _ => hn0 }
  · rw [hf0, hF]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
  · rw [hf0, hF]; have := hpp bare; omega
  · rw [hf0, hF]; simp only [formsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
  · rw [hf0, hF]; have := hsp bare; omega
  · exact hshows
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
theorem tradeFits_echoF {H : Here G} (w : String) (S' T' : List (Party G))
    (x : Form) (hF : H.l.fields = [.echo w S' T' x]) {fs : alloc.vec.Vec wire.Field} {c : wire.Field}
    (hfs : fs.val = [c]) (hfr : c.from = .Old ∨ c.from = .All ∨ c.from = .New) (hT'nd : T'.Nodup)
    (hS'len : S'.length ≤ 256) (hxl : x.length ≤ 4) (hx : x.size ≤ 2 ^ 10)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hS'sorted : S'.Pairwise (· < ·))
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
  refine tradeFits_oneF hF hfs (by rcases hfr with h | h | h <;> simp [h])
    (by rcases hfr with h | h | h <;> simp [h]) ?_ (fun bare => ?_) ?_ (fun bare => ?_) hshows (fun _ _ => ?_) ?_ hn0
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
  · simp only [Field.sources]
    exact hS'sorted.filter _
  · intro _ j hj
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
    exact hkeys j hj.1 (fun e => by subst e; exact ((hT'nd.mem_erase_iff).1 (of_decide_eq_true hj.2)).1 rfl)

theorem echoRoundF (hok : G.Ok) {H : Here G} (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsm : Small H.l.task)
    (hat : H.l.runBelow.isLeft = false) (hn0 : H.l.n ≠ 0) (w : String) (hgv : w ≠ "gv") (S' T' : List (Party G)) (x : Form)
    (hx : x.size ≤ 2 ^ 20) (hF : H.l.fields = [.echo w S' T' x])
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : ∀ kept, FieldIs H.l.task H.l.n kept c (.echo w S' T' x)) (hxl : x.length ≤ 4)
    (hT : H.l.party ∈ T') (hT'nd : T'.Nodup) (hT'len : T'.length ≤ 256)
    {echo : Finset (Party G)} (hecho : ∀ j ∈ S', j ≠ H.l.party → j ∈ echo)
    (hkeys : H.l.party ∈ S' → ∀ j ∈ T', j ≠ H.l.party → (H.keys j).length = 64)
    {b : Message G} {lists : Bool} (hlists : lists = true → H.l.party ∈ S')
    (hcut : H.l.party ∈ S' → cut (Form.span x) (b.entry H.l.party) = b.entry H.l.party) {e : alloc.vec.Vec U8}
    (he : H.l.party ∈ S' → bytes e.val = MoulinMajority.pack x (b.entry H.l.party)) :
    LinkRound .committed fs (vecOne e) H b echo lists false .other := by
  wlog hf0 : H.staged .other = H generalizing H with W
  · refine linkRound_staged ?_
    apply W <;> first | exact staged_idem _ _ | exact LinkIs.staged (by assumption) _ | assumption | (rw [staged_idem]; assumption)
  have hent : (Field.echo w S' T' x : MoulinMajority.Field G).entry H.l.task H.l.party = x := by simp [Field.entry]
  have hone : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.echo w S' T' x][i]? = some f → i = 0 ∧ f = .echo w S' T' x := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hy : Yields X.toTables (H.entry b (.echo w S' T' x)) (MoulinMajority.pack x (b.entry H.l.party)) := by
    simp only [Here.entry, hent]
    exact gives_pure (X := X.toTables) _
  have hsent : ∀ i (hi : i < fs.val.length) f, (H.staged .other).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X.toTables ((H.staged .other).entry b f)
        (bytes ((vecOne e).val[i]'(by simp [vecOne_val, hfs] at hi ⊢; omega)).val) := by
    intro i hi f hf hs
    rw [hf0, hF] at hf
    obtain ⟨rfl, rfl⟩ := hone hf
    have hS : H.l.party ∈ S' := by simpa [Field.senders] using hs
    rw [hf0]
    simpa [vecOne_val, he hS] using hy
  have hfacts : EntryFacts H .other := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  refine ⟨?_, ?_, ?_, ht, hnp, hsm⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hc false) .nil⟩
      (by simp [vecOne_val, hfs]) hsent hfacts ?_ ?_
      (named_plain (kept := false) (n := H.l.n) (t := H.l.task) (by rw [hf0, hF, hfs]; exact .cons (hc false) .nil) rfl
        (by rw [hf0, hF]; simp [hgv.symm]))
    · intro i f hf hs _ _
      rw [hf0, hF] at hf
      obtain ⟨rfl, rfl⟩ := hone hf
      have hS : H.l.party ∈ S' := by simpa [Field.senders] using hs
      refine ⟨hn0, fun j hj => ?_⟩
      simp only [Field.targets] at hj
      obtain ⟨hne, hj⟩ := (hT'nd.mem_erase_iff).1 hj
      exact hkeys hS j hj hne
    · intro cr i hi w' xf hf
      rw [hf0, hF] at hf
      obtain ⟨-, h⟩ := hone hf
      cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HasReply
      rw [hf0, hF]
      simp [hT]
    · rw [hf0, hF]; simp [List.filter_cons, Tagged]
    · rw [hf0, hF]; simp only [List.filter_cons, List.filter_nil, Listed]; split <;> simp
    · intro f hf _ j hj hne
      rw [hf0, hF] at hf
      simp only [List.mem_singleton] at hf
      subst hf
      exact hecho j (by simpa [Field.senders] using hj) hne
    · refine listsPass_of X.toTables H _ _ _ _ _ fun hl _ => ⟨.echo w S' T' x, ?_, trivial, ?_⟩
      · have hS : H.l.party ∈ S' := hlists hl
        rw [hf0, hF]
        unfold firstListed
        refine find_map_fst (a := (Field.echo w S' T' x : MoulinMajority.Field G)) ?_ ?_
        · intro y hy
          simp only [commonSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hy
          obtain ⟨z, -, rfl⟩ := hy
          rfl
        · obtain ⟨k, hk, hkS⟩ := List.getElem_of_mem hS
          refine ⟨((Field.echo w S' T' x : MoulinMajority.Field G), some H.l.party), ?_, by simp⟩
          simp only [commonSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map]
          refine ⟨(some H.l.party, (x ++ [], 0)), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          refine ⟨k, by simp [Field.common, Field.senders]; omega, ?_⟩
          simp only [Field.common, Field.senders, List.getElem_zip]
          rw [List.getElem_append_left (by simpa using hk)]
          simp [hkS, Field.entry]
      · simp only [hent]
        exact hcut (hlists hl)
    · simp [hat]
  · have hall := allParties_length_le hok ht
    have hlen : ∀ c' ∈ fs.val, c'.entry.val.length = x.length ∧ c'.other_entry.val.length = x.length := by
      intro c' hc'
      rw [hfs, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨-, -, -, -, h1, h2, -⟩ := hc false
      exact ⟨by simpa using h1.length_eq, h2.length_eq⟩
    have htag : tagCount H.l.task H.l.party (.echo w S' T' x) ≤ 256 := by
      simp only [tagCount, Field.targets]
      have := List.length_erase_le (l := T') (a := H.l.party)
      omega
    refine ⟨by scalar_tac, fun c' hc' => ?_, by simp [hf0, hF], ?_⟩
    · obtain ⟨h1, h2⟩ := hlen c' hc'
      rw [h1, h2]
      have : (allParties H.l.task).length * (x.length + x.length + 33) ≤ 256 * 41 := Nat.mul_le_mul hall (by omega)
      scalar_tac
    · rw [hf0, hF]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      by_cases hS : H.l.party ∈ S'
      · have hsize : entrySize H.l H.l.party (.echo w S' T' x : MoulinMajority.Field G) = x.size := by
          have := entry_length X.toTables H b (.echo w S' T' x) (by simpa [Field.senders] using hS) (by simp) (by simp)
            (by simp) (by simp) hy
          rw [← this, Byte.pack_length]
        rw [if_pos (by simpa [Field.senders] using hS), hsize]
        scalar_tac
      · rw [if_neg (by simpa [Field.senders] using hS)]
        scalar_tac

end Refine.MoulinMajorityFull
