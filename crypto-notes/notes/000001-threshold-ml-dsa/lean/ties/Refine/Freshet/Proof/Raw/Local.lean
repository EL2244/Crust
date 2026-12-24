import Refine.Freshet.Proof.Raw.Steps
/-! # A request reads the lots of its own session and one table alone -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
open Oracle
variable [Lock] {Y : Setting} {T T' : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {g : Group} {s : State Y} {S : Seats Y}

/-- The table T with the lots and the digests of tables of T'. -/
def join (T T' : Y.Table) : Y.Table
  | .commit e op => T' (.commit e op) | .draw e σ => T' (.draw e σ) | .g (.table x e) => T' (.g (.table x e)) | z => T z
def Digest : Point Y.G → Prop | .g (.table ..) => True | _ => False
/-- The tables agree but on digests of tables and on lots of other sessions. -/
def Near (κ : Fin Y.U) (T T' : Y.Table) : Prop := ∀ z, num z = none ∧ ¬ Digest z ∨ num z = some κ → T z = T' z
theorem Near.join (h : Near κ T T') : T' = join T T' := funext fun z => by
  cases z
  case g z => cases z <;> first | rfl | exact (h _ (.inl ⟨rfl, id⟩)).symm
  all_goals first | rfl | exact (h _ (.inl ⟨rfl, id⟩)).symm
section Local
variable (h : ∀ z, num z = some κ → T' z = T z)
include h
theorem draw_local : drawOf (join T T') κ = drawOf T κ := funext₂ fun _ _ => h _ rfl
theorem pad_local : padOf (join T T') κ = padOf T κ := by funext i b; rw [padOf, padOf, draw_local h]; exact h _ rfl
theorem held_local : heldOf (join T T') κ = heldOf T κ := by delta heldOf; rw [draw_local h]; rfl
theorem out_local (A) : outOf (join T T') A κ = outOf T A κ := by delta outOf; rw [draw_local h, pad_local h, held_local h]; rfl
theorem streams_local (g) : streamsOf g (join T T') κ = streamsOf g T κ := by delta streamsOf pointsOf; rw [held_local h]; rfl
theorem dealer_local : dealerMark g (join T T') a κ = dealerMark g T a κ := by
  delta dealerMark; rw [out_local h, streams_local h, draw_local h, pad_local h]; rfl
end Local
variable (h : Near κ T T')
include h
theorem Near.lots : ∀ z, num z = some κ → T' z = T z := fun z e => (h z (.inr e)).symm
theorem Near.closes : closes g T' a k s κ = closes g T a k s κ := by
  rw [h.join]; delta Whole.closes; rw [out_local h.lots, streams_local h.lots]; rfl
theorem Near.keys (ok : Y.Ok) (sid) : keyVectors (Y := Y) (tabled a T' κ sid [] 0 fun _ _ => none) = keyVectors (tabled a T κ sid [] 0 fun _ _ => none) := by
  delta keyVectors; rw [commit_tabled ok only_none only_none h.lots]
theorem Near.wants (ok : Y.Ok) (t x req) : Wants T' a S κ t g x req = Wants T a S κ t g x req := by
  have e (π ks) := h (.tab κ π ks) (.inl ⟨rfl, id⟩)
  have p := planKeys_congr (g := g) (O := tabled a T' κ t.sid [] 0 fun _ _ => none) (O' := tabled a T κ t.sid [] 0 fun _ _ => none) x.plan x.session.sid x.sorted
    x.digests req fun _ _ _ => by rw [commit_tabled ok only_none only_none h.lots]
  unfold Wants
  dsimp only
  rw [h.keys ok, p]
  simp only [e]
theorem Near.pair (ok : Y.Ok) (R : Fresh Y) (x : Local) : (oraclesFor g T a s κ l R x c = based Y a ∧ oraclesFor g T' a s κ l R x c = based Y a) ∨
    ∃ own pd m, Fair m ∧ oraclesFor g T a s κ l R x c = tabled a T κ (s.notes κ l).sid own pd m ∧ oraclesFor g T' a s κ l R x c = tabled a T' κ (s.notes κ l).sid own pd m ∧
      ∀ y req columns, x = .opened y → c = .vouch req columns → pd = (s.notes κ l).plan.elim 0 fun π => T (.tab κ π
        (keyVectors (tabled a T κ (s.notes κ l).sid [] 0 fun _ _ => none) y (bytes req.val))) := by
  have e1 : dealerMark g T' a κ = dealerMark g T a κ := by rw [h.join]; exact dealer_local h.lots
  have e2 : corruptMark g T' κ = corruptMark g T κ := by rw [h.join]; rfl
  have e3 (j) : weightMark (T' (.weights κ j (outOf T' a.2 κ j).hd)) = weightMark (T (.weights κ j (outOf T a.2 κ j).hd)) := by
    rw [show outOf T' a.2 κ = outOf T a.2 κ by rw [h.join]; exact out_local h.lots _, h _ (.inl ⟨rfl, id⟩)]
  have e4 (π ks) := h (.tab κ π ks) (.inl ⟨rfl, id⟩)
  unfold oraclesFor
  simp only [e1, e2, e3, ← e4]
  split
  · exact .inr ⟨_, _, _, (only_dealer _ _ _ _).mono, rfl, rfl, nofun⟩
  · refine .inr ⟨_, _, _, ?_, rfl, rfl, nofun⟩
    split
    · split
      · exact (only_corrupt _ _ _ _ _ _).mono
      · cases (s.notes κ _).links l
        exacts [only_none, (only_taker _ _ _ _ _).mono]
    · exact only_none
  · exact .inr ⟨_, _, _, (only_pads _ _).mono, rfl, rfl, nofun⟩
  · exact .inr ⟨_, _, _, (only_shower (fun j => (s.notes κ j).links l) l).mono, rfl, rfl, nofun⟩
  · exact .inr ⟨_, _, _, (only_pads _ _).mono, rfl, by rw [h.keys ok], fun _ _ _ e e' => by cases e; cases e'; rfl⟩
  · exact .inr ⟨_, _, _, only_none, rfl, rfl, nofun⟩
  · exact .inl ⟨rfl, rfl⟩
theorem Near.agree {sid own pd m} (hm : Fair m) : Agree (tabled a T κ sid own pd m) (tabled a T' κ sid own pd m) (freeLabels ++ (lotLabels ++ viewLabels)) := by
  refine ⟨fun s hs x => ?_, tabled_rest.trans tabled_rest.symm⟩
  obtain ⟨m1, m2⟩ := (by decide +kernel : ∀ s ∈ freeLabels ++ (lotLabels ++ viewLabels), s ∈ allLabels ∧ s ≠ "freshet/table") s hs
  have e : formMark T κ sid own pd s x = formMark T' κ sid own pd s x := by
    unfold formMark; split
    · next c =>
      rw [h c.choose]
      rcases form_cases c.choose_spec with ⟨_, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, -, e, -⟩ | ⟨e, -⟩ | ⟨_, e, -⟩ |
        ⟨_, _, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, _, e, -⟩ <;>
        first | exact absurd e m2 | (rw [e]; first | exact .inr rfl | exact .inl ⟨rfl, id⟩)
    · rfl
  cases d : (m.or (formMark T κ sid own pd)) s x with
  | none => exact (both_miss hm d m1).trans (both_miss hm (by rw [Mark.or, ← e]; exact d) m1).symm
  | some y => exact (both_hit hm d).same (both_hit hm (by rw [Mark.or, ← e]; exact d))
/-- The step is the same on both tables, if they agree on the table that it hashes. -/
theorem Near.step (ok : Y.Ok) (hg : g.s = Y.s) (placed : ∀ z y, place S z = some y → y.1 = label "freshet/table" → T z = T' z) (R : Fresh Y) (x : Local) (me seed lasting)
    (ses : ∀ y ∈ session x, y.sid = (s.notes κ l).sid ∧ y.shape = shapeOf (Y.sh κ))
    (cl : ∀ y req columns, x = .opened y → c = .vouch req columns → Wants T a S κ (s.notes κ l) g y (bytes req.val)) :
    step (oraclesFor g T a s κ l R x c) g (shapeOf (Y.sh κ)) me seed lasting x c = step (oraclesFor g T' a s κ l R x c) g (shapeOf (Y.sh κ)) me seed lasting x c := by
  rcases h.pair (g := g) (a := a) (s := s) (l := l) (c := c) ok R x with ⟨e, e'⟩ | ⟨own, pd, m, hm, e, e', hp⟩ <;> rw [e, e']
  have A := h.agree (a := a) (sid := (s.notes κ l).sid) (own := own) (pd := pd) hm
  refine step_of A.mono (fun y req ex _ => deal_same A.mono y ?_ fun i b _ seed => ?_) (fun y req columns ex ec => vouch_same A.mono y _ (by rw [A.commit]) fun keys e1 e2 => ?_)
    fun τ u _ => ⟨A.notarize, A.checkClaim, by rw [A.finalize (funext fun x => h _ (.inl ⟨rfl, id⟩))]⟩
  · rw [show y.session.shape = _ from (ses _ (ex ▸ rfl)).2]
    refine le_trans (le_of_eq ?_) (lots_le ok κ)
    rw [← Rows.lots_eq hg, ← (ok.shapes κ).2.1]; rfl
  · delta Prepare.form draw Prepare.cover
    rw [A.commit, A.bytes "freshet/draw", A.vals "freshet/draw", A.bits "freshet/cover"]
  · obtain ⟨z, f1, f2⟩ := cl y req columns ex ec keys (by
      rw [Option.mem_def, show some keys = Except.toOption (.ok keys : Except ℕ _) from rfl, ← e1]
      refine congrArg _ (planKeys_congr _ _ _ _ _ fun _ _ _ => ?_)
      rw [commit_tabled ok only_none hm fun z e => h z (.inr e)]) e2
    rw [← hp y req columns ex ec] at f1
    have f3 := (form_table f1).2.2.2.1 (s.notes κ l).sid own
    dsimp only
    rw [hg]
    exact ((tabled_form ok hm f3).same (placed z _ f2 rfl ▸ tabled_form ok hm f3)).bytes 64

end Refine.Freshet.Whole.Raw
