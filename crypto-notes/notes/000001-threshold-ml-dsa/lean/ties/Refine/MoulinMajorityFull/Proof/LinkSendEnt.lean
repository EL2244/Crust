import Refine.MoulinMajorityFull.Proof.JoinTakeOrder
import Refine.MoulinMajorityFull.Proof.LinkSendList
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem listed_ent {H : Here G} {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G}
    {echo : Finset (Party G)} {lists spread : Bool} {step : Step} (hF : RoundC X.toTables fs dt H b echo lists spread step)
    {common private' : Bytes} {cx : Cut G}
    (hcx : cutAt H.bare (sentRun H b echo lists spread step).l common private' = some cx) :
    ∃ ent, (∀ y, cx.listed H.l.party = some y →
        Yields X.toTables ((sentRun H b echo lists spread step).entry (sentRun H b echo lists spread step).l.last y.1) ent) ∧
      (ListedPasses cx H.l.party (codeFields (H.staged step).l.fields) dt.val ↔ ∀ y, cx.listed H.l.party = some y → y.2 = ent) := by
  have yuniq {α : Type} {p : Prg α} {a a' : α} (ha : Yields X.toTables p a) (ha' : Yields X.toTables p a') : a = a' := by
    have h1 := (ha { past := [], host := none }).1; have h2 := (ha' { past := [], host := none }).1
    rw [h1] at h2
    simpa using h2
  have hlen : fs.val.length = (codeFields (H.staged step).l.fields).length := by
    obtain ⟨kept, hk⟩ := hF.fields; exact hk.length_eq
  have at_i (i : ℕ) (f : MoulinMajority.Field G) (hi : (codeFields (H.staged step).l.fields)[i]? = some f) (hs : H.l.party ∈ f.senders H.l.task) :
      Yields X.toTables ((sentRun H b echo lists spread step).entry (sentRun H b echo lists spread step).l.last f)
        (bytes (dt.val.getD i (alloc.vec.Vec.new U8)).val) := by
    have hi' : i < fs.val.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
    have := hF.sent i hi' f hi hs
    rw [List.getD_eq_getElem _ _ (hF.length ▸ hi')]
    exact this
  rcases hy : cx.listed H.l.party with _ | y
  · refine Exists.intro [] (And.intro (fun y' h => nomatch h) (Iff.intro (fun _ y' h => nomatch h) (fun _ y' h => ?_)))
    rw [hy] at h; cases h
  ·
    obtain ⟨i0, hi0, hs0⟩ : ∃ i0, (codeFields (H.staged step).l.fields)[i0]? = some y.1 ∧ H.l.party ∈ y.1.senders H.l.task := by
      rw [listed_find] at hy
      obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 hy
      have hzm := List.mem_of_find?_eq_some hz
      have htest := List.find?_some hz
      rw [cutAt_cs hcx] at hzm
      obtain ⟨g, hg, hgm⟩ := List.mem_flatMap.1 (List.of_mem_zip hzm).1
      obtain ⟨w, hw, hzeq⟩ := List.mem_map.1 hgm
      replace hzeq := hzeq.symm
      rw [hzeq] at htest
      simp only [listedTest, decide_eq_true_eq] at htest
      have hws : some H.l.party ∈ (g.senders H.l.task).map some ++ [none] := by
        rw [← htest.1]; exact (List.of_mem_zip hw).1
      have hgs : H.l.party ∈ g.senders H.l.task := by simpa using hws
      obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.1 (mem_codeFields_sent hg hgs)
      refine ⟨i0, ?_, ?_⟩
      · rw [← hzy, hzeq]; exact hi0
      · rw [← hzy, hzeq]; exact hgs
    refine ⟨bytes (dt.val.getD i0 (alloc.vec.Vec.new U8)).val, fun y' hy' => ?_, ?_⟩
    · cases hy'
      exact at_i i0 y.1 hi0 hs0
    · constructor
      · intro hp y' hy'
        cases hy'
        exact hp y hy i0 hi0
      · intro hp y' hy' i hi
        rw [hy] at hy'; cases hy'
        rw [hp y rfl]
        exact yuniq (at_i i0 y.1 hi0 hs0) (at_i i y.1 hi hs0)

theorem listsPass_headT2 {H : Here G} {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {step : Step}
    (hL : ListsPass X.toTables H b echo lists spread step) {common private' : Bytes} {cx : Cut G}
    (hcx : cutAt H.bare (sentRun H b echo lists spread step).l common private' = some cx) {ent : Bytes}
    (hent : ∀ y, cx.listed H.l.party = some y →
        Yields X.toTables ((sentRun H b echo lists spread step).entry (sentRun H b echo lists spread step).l.last y.1) ent)
    (hpass : ∀ y, cx.listed H.l.party = some y → y.2 = ent) :
    ¬ headT2 X.toTables common (sentRun H b echo lists spread step) cx := by
  exact hL common private' cx hcx (fun y hy => hpass y hy ▸ hent y hy) (sidOf X.toTables (sentRun H b echo lists spread step).l cx)
    (dgOf X.toTables (sentRun H b echo lists spread step).l cx common) (auditOf X.toTables (sentRun H b echo lists spread step).l cx)

end Refine.MoulinMajorityFull
