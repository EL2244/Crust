import LedgerRules.SortingFormClauses
import LedgerRules.CloserRule
import LedgerRules.SortCrossLift
import LedgerRules.SortOwnKeysPaid
import LedgerRules.SortMempoolParts
import LedgerRules.SortNodePool
import LedgerRules.SortHonestCuts
import LedgerRules.SortFoldedChange
import LedgerRules.SortGridBuiltSlot
import LedgerRules.SortOwnKeysBuilt
import LedgerRules.UngroundedRequest
import LedgerRules.SortingLosses
import LedgerRules.RecursiveViewLosses
import LedgerRules.NodeLosses
import LedgerRules.SortCrossLiftBuilt
import LedgerRules.SortSyncView
import LedgerRules.SortAnchorBlock
/-! Privacy at the 16 settings (8 with own = false). N: the node (pool packs show the tower's parts), V: the recursive view; both refuse unsorted
    and empty stamps. cut B: B, and by the requests each honest cut keeps an honest payment and removes no offer.
    dim C B: cut B, and C is shown no pool pack and offers none. These theorems do not cover Rerun, Extract, either-order rows, released seals or bytes.
    Honest classes: accounts paid by name, no key or object of C, every lift inside the tip's index, no swapped or regrouped sibling.
    Not proved at these settings: Criterion, both leak clauses, Notions. -/
namespace LedgerRules.SettingsPrivacy
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.SortingForm LedgerRules.Sort LedgerRules.Priv.TallyMatch
abbrev N (s : Sw) : Design := node s.par (hGap s.par s.two s.rows) true none
abbrev V (s : Sw) : Design := designV s.par s.two s.rows true
abbrev cut := cook true
abbrev dim (C : List Role) (B : List Ev → Bool) := chain C (cook true B)
variable (s : Sw) (mde : Mode) (a : List Acct) (C : List Role)
local notation "g" => dialOf s.par s.two s.rows
/-- OblAtO with the class on the first play, and the second clause, no stolen disk, every coalition -/
theorem open_ : ∀ D ∈ [N s, V s], PassiveSlot.OblAtO D (fun _ => True) (cut noDisk) a C ∧ PassiveSlot.AdmitAt D (cut noDisk) a C := by
  simp only [List.forall_mem_cons]; exact ⟨(open_cut s.ok.sort s.rows true a C).imp_left fun h p q _ _ => h p q, (obl_node s.ok.sort s.rows true a C).1, nofun⟩
/-- Honest runs at the design's leak: unseen merges and lifts, re-proofs, forks, exact twins, many stamps. V: every coalition; N: the chain;
    N, a silent peer of the pool: each wallet proof in a shown pack as if sent alone -/
theorem honest : AllAt (V s) mde (cut (inPool g)) (leakK g) a C ∧ AllAt (N s) mde (dim C (inPool g)) (leakK g) a C ∧
    ∀ τ, Pool.Lists g C τ → AllAt (N s) mde (cut fun x => true && inPool g x) (Pool.parts g τ (leakK g)) a C :=
  have h := (pool_all s.ok.sort s.rows true mde).1
  ⟨h.1.at a C, h.2 a C, fun _ li => (pool_partial s.ok.sort s.rows true mde a C li fun _ => true).2⟩
/-- and C is paid on keys of its own atoms (a premise on the first play) -/
theorem paid_ : AllW (V s) a C mde (cut (inPaid g)) (leakK g) ∧ AllW (N s) a C mde (dim C (inPaid g)) (leakK g) :=
  (paid s.ok.sort s.rows true mde a C s.decl (fun _ => 0) id).1.2
/-- the recursive view with the list service, the service in C or not: the design's leak and the row of lists; shown decoys are fresh -/
theorem served : AllAt (nodeS s.par (hGap s.par s.two s.rows) true) mde (cut fun x => true && inPool g x && Lists.listed g C x) (Lists.leakL g (UnseenMerges.ListView.epo s.par s.two s.rows)) a C :=
  lists s.ok.sort s.rows true mde (fun _ => true) a C
/-- L0 itself, observers of the chain, honest solo runs with the tally's verdicts (decl: no job or press to anyone, cuts keep the host, no lift over an index turn),
    no read served, one closer a release (relFn), closers on the 16-grid; over turns, on a tested class, L0 of the run read with at most two stamps -/
theorem at_target (ow : s.own = false) : let B x := inPool g x && decl g s.decl x && (noAsk g C x && relFn g C s.decl x x && Priv.TallyMatch.closes 16 C s.decl x)
    (AllAt (V s) mde (cut B) (leakBaseD s.decl) a C ∧ AllAt (N s) mde (dim C B) (leakBaseD s.decl) a C) ∧
    AllAt (V s) mde (cut (inTwo 16 s.decl g C)) (IndexedForms.leakY g s.decl) a C ∧ AllAt (N s) mde (dim C (inTwo 16 s.decl g C)) (IndexedForms.leakY g s.decl) a C :=
  ⟨(closers s.ok.sort s.rows true mde 16 ow s.decl a C).2, (xlift2 s.ok.sort s.rows true mde 16 s.decl a C).2⟩
/-- L0 and the anchor's block: V for the pool too, any anchors inside one index (hGap) -/
theorem block_ (ow : s.own = false) : AllAt (V s) mde (cut (inBlock g s.decl C)) (leakBaseAnd .ancBlock s.decl) a C ∧
    QuadSorting.Cores s.par s.two 13 8 16384 true (QuadSorting.All · mde · (leakBaseAnd .ancBlock s.decl) a C) C (inBlock (dialOf s.par s.two 16384) s.decl C) :=
  ⟨(block s.ok.sort s.rows true mde ow s.decl a C).2.1, QuadSorting.block true (s.quadOk false 16384) mde ow s.decl a C⟩
/-- Hostile moves. The four notions (no list is played) where the design takes every honest step, one payment an honest block; with strangers and many stamps at shapeM, while
    they read only what C has seen (so never for the chain alone once closers lift) -/
theorem four (ow : s.own = false) (adm : List Ev → Bool) : Four (V s) (fun x => adm x && lone x && okAll x) ∧
    PrivOn (N s) .fresh (cut fun x => wide allowAll x && (noAgg x && lone x)) shape ∧
    LawAt (V s) .fresh (cut fun x => adm x && wide allowAll x && rigid C x.reverse) shapeM a C ∧
    LawAt (N s) .fresh (cut fun x => adm x && wide allowAll x && sentTo C x.reverse) shapeM a C :=
  ⟨(notions s.ok.sort s.rows true ow adm).2, (forks_node s.ok.sort s.rows true ow).1, (four_rej s.ok.sort s.rows true ow adm a C).1, four_node s.ok.sort s.rows true ow adm a C⟩
/-- on taken itself, no verdict of the design read: honest solo runs that fit the recursive design (ground, window, rows, room; no read, no hostile move) -/
theorem fit (ow : s.own = false) : let B x := (taken s.decl x && fits g s.decl x && lone x) && plain allowAll x; PrivOn (V s) .fresh B shape ∧ Count (V s) .fresh B shape :=
  (notions_fit s.ok.sort s.rows true ow s.decl _ fun _ => id).2
/-- at the design's leak, on classes that one move leaves; no theorem relates the recursive design to L0 after a hostile write with content -/
theorem active : ∀ F, F = inFree g ∨ F = inLed g → LawAt (V s) mde (cut (pinned F a C)) (leakK g) a C ∧ LawAt (N s) mde (dim C (pinned F a C)) (leakK g) a C :=
  fun F e => (active_rej s.ok.sort s.rows true mde s.decl a C F e).1
/-- Tables of 16,384 rows (hash unsplit, orders with ends). Designs: sorted, V, N on the chain -/
theorem built (adm : List Ev → Bool) : let k := dialOf s.par s.two 16384; let Z := QuadSorting.Cores s.par s.two 13 8 16384 true
    Z (PassiveSlot.OblAtO · PassiveSlot.ends · a C) C noDisk ∧ Z (PassiveSlot.AdmitAt · · a C) C noDisk ∧ Z (QuadSorting.All · mde · (leakK k) a C) C (inPool k) ∧
    Z (PassiveSlot.AllWO · a C PassiveSlot.ends mde · (leakK k)) C (inPaid k) ∧ Z (QuadSorting.Law · mde · (leakK k) a C) C (inActive k a C) ∧ (s.own = false →
      Z (QuadSorting.Law · .fresh · shapeM a C) C (fun x => adm x && wide allowAll x && rigid C x.reverse) ∧
      Z (QuadSorting.Law · .fresh · shape a C) C (fun x => adm x && wide allowAll x && noAgg x && lone x) ∧
      Z (QuadSorting.All · mde · (leakBaseD s.decl) a C) C fun x => inPool k x && decl k s.decl x && (noAsk k C x && relFn k C s.decl x x && Priv.TallyMatch.closes 16 C s.decl x)) :=
  have h := s.quadOk false 16384
  ⟨QuadSorting.oblivious true h a C, QuadSorting.admits_all_plays true h a C, (QuadSorting.passive true h mde a C s.decl _ (.inl rfl)).1,
    (QuadSorting.paid true h mde a C s.decl (fun _ => 0) id).1, (QuadSorting.active true h mde a C s.decl).1, fun ow => ⟨QuadSorting.four true h a C ow adm, QuadSorting.forks true h a C ow adm,
      QuadSorting.ruled_of true h mde a C (fun _ => 0) (rule 16 1 0 fun _ => 0) s.decl fun x b => by
        simp only [policy, Bool.and_eq_true] at b ⊢; exact ⟨b.1.1, cor_of_decl s.par.MAX.toNat_lt ow b.1.2, b.2.1, ruled_of_closes b.2.2⟩⟩⟩
theorem turn_at : ∀ h ∈ [4607, 4608], Par.stdFour.x h = h / 4608 := by decide
end LedgerRules.SettingsPrivacy
#print axioms LedgerRules.SettingsPrivacy.open_
#print axioms LedgerRules.SettingsPrivacy.honest
#print axioms LedgerRules.SettingsPrivacy.paid_
#print axioms LedgerRules.SettingsPrivacy.served
#print axioms LedgerRules.SettingsPrivacy.at_target
#print axioms LedgerRules.SettingsPrivacy.block_
#print axioms LedgerRules.SettingsPrivacy.four
#print axioms LedgerRules.SettingsPrivacy.fit
#print axioms LedgerRules.SettingsPrivacy.active
#print axioms LedgerRules.SettingsPrivacy.built
