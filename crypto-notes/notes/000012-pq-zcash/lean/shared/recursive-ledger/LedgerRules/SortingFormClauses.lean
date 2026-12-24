import LedgerRules.SortingFormGames
import LedgerRules.SortRoundedAnchors
import LedgerRules.SortStaleBlocks
import LedgerRules.SortNotions
/-! What the sorting form designS (s.D) of the recursive design meets of Criterion at the 16 standard settings, clause by clause.
    Related forms: the refusing designV, the model designPS of the recursive design, and designN = prof designV. -/
namespace LedgerRules.SortingForm
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.TallyMatch
theorem Dials.sort {P two} (d : Dials P two) : Sort.Dials P two := ⟨d.vt, d.win, d.ok, d.lag⟩
instance {P two R} [f : Flo P (hGap P two R)] : Lives P two R := ⟨f.life⟩
instance (s : Sw) : Rich s.par := ⟨s.flo.v⟩
variable (s : Sw) (mde : Mode)
/-- Criterion less Extract and its two leak clauses; of the soft games refork is met, and delegAll, order, syncList are not claimed; Oblivious and Admit for all moves, no stolen disk, any number of stamps -/
theorem passes_open : (∀ (W : Type) [DecidableEq W] (o : Ops W), Wire (s.D W o) ∧ Params (s.D W o) = true) ∧
    (∀ lt, StrictTotal lt → PostLaw (s.D Term (symOps lt))) ∧ (∀ g, g ∉ [.delegAll, .order, .syncList] → Meets s.D mde g) ∧
    (∀ g, g.classI = true → MeetsAll s.D mde g 0 (2 ^ 256) 1 (calls _ _ _ g)) ∧ Oblivious s.D ∧ Admit s.D :=
  ⟨fun W _ o => ⟨Safe.X.wireS (design_wire o _ _ _), params s W o⟩, fun _ _ => design_post _ s.par s.two s.rows,
    games s.ok _ mde, class_one s.ok _ mde, Sort.oblivious s.ok.sort _, Sort.admits_all_plays s.ok.sort _⟩
/-- the four notions, every coalition, at one stamp an honest block (lone), where the design takes every honest step (lost on taken alone) -/
theorem four (ow : s.own = false) (adm : List Ev → Bool) : Sort.Four s.D fun x => adm x && lone x && okAll x := (Sort.notions s.ok.sort _ false ow adm).1
/-- WIDE runs (merges, lifts, cuts, forks, many stamps) at shapeM: hostile moves while strangers and miners read what C has seen;
    the aligned clause when they do not; honest runs for every coalition -/
theorem wide_runs (ow : s.own = false) (adm : List Ev → Bool) : let g := dialOf s.par s.two s.rows
    (∀ a C, LawAt s.D .fresh (fun x => adm x && wide allowAll x && rigid C x.reverse) shapeM a C ∧
      PrivAl s.D .fresh (fun x => adm x && wide allowAll x && loose C x.reverse) shapeM a C) ∧
    Sort.All s.D .fresh (fun x => adm x && allPre (wide allowAll) x && inPool g x) shapeM :=
  ⟨fun a C => ⟨(Sort.four s.ok.sort _ ow adm a C).2.2.2.2, Sort.aligned s.ok.sort _ ow adm a C⟩, (Sort.unseen_all s.ok.sort _ false ow adm).1⟩
/-- at leakK: honest runs (exact twins in), and active runs for each coalition -/
theorem own_leak : let g := dialOf s.par s.two s.rows
    Sort.All s.D mde (inPas g) (leakK g) ∧ ∀ a C, LawAt s.D mde (pinned (inFree g) a C) (leakK g) a C ∧ LawAt s.D mde (pinned (inLed g) a C) (leakK g) a C :=
  ⟨(Sort.passive s.ok.sort _ mde (by obtain ⟨_ | _, _, _, _⟩ := s <;> rfl) s.decl).1,
    fun a C => ⟨(Sort.active s.ok.sort _ mde s.decl a C _ (.inl rfl)).1, (Sort.active s.ok.sort _ mde s.decl a C _ (.inr rfl)).1⟩⟩
/-- at L0 itself (lost on admBase: SortingForm.lost), on the class with rounded anchors -/
theorem target_leak (ow : s.own = false) : let g := dialOf s.par s.two s.rows
    Sort.All s.D mde (fun x => inPool g x && decl g s.decl x && pAll g s.decl x.reverse && AllowedLeakage.rounded s.decl x) (leakBaseD s.decl) :=
  (Sort.exact s.ok.sort _ false mde ow s.decl).1
end LedgerRules.SortingForm
#print axioms LedgerRules.SortingForm.passes_open
#print axioms LedgerRules.SortingForm.games
#print axioms LedgerRules.SortingForm.any_hash
#print axioms LedgerRules.SortingForm.four
#print axioms LedgerRules.SortingForm.wide_runs
#print axioms LedgerRules.SortingForm.own_leak
#print axioms LedgerRules.SortingForm.target_leak
#print axioms LedgerRules.Sort.pool
