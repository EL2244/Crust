import LedgerRules.SortManyStamps
import LedgerRules.NoPackTransfer
/-! Privacy of the recursive design's node model designPS = prof (designS), tower profile (pool packs show their parts), for a coalition C that is
    shown no pool pack and offers none (dark C). Each class says what else C may do; the passive ones bar its objects and keys. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges.PoolPartsShown
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) (mde : Mode) (a : List Acct) (C : List Role)
abbrev chain (C : List Role) (B : List Ev → Bool) : List Ev → Bool := fun x => B x && dark C x
def AllAt (D : Design) (mde : Mode) (B : List Ev → Bool) (L : Leak) (a : List Acct) (C : List Role) : Prop := LawAt D mde B L a C ∧ WholeAt D mde B L a C
include d
theorem law_chain {B L} (nd : ∀ x, B x = true → noDisk x = true) (h : LawAt (design P two R) mde B L a C) : LawAt (designPS P two R none) mde (chain C B) L a C :=
  have s := sim (R := R) d.ok d.vt d.lag; ⟨priv_S s d.vt nd h.1, count_S s h.2⟩
theorem all_chain {B L} (nd : ∀ x, B x = true → Priv.DeliverySim.pasv x = true) (h : All (design P two R) mde B L) : AllAt (designPS P two R none) mde (chain C B) L a C :=
  ⟨law_chain d R mde a C (fun x b => calm_disk (List.all_eq_true.2 (pasv_calm (nd x b)))) ⟨h.1.1 a C, h.1.2 a C⟩, whole_S (sim d.ok d.vt d.lag) h.2⟩
/-- passive runs, unseen merges, at the design's leak and at L0 with the anchor's block -/
theorem passive_chain [Lives P two R] (hp : P.pend = false) (dc) : let g := dialOf P two R; let D := designPS P two R none
    AllAt D mde (chain C (inPas g)) (leakK g) a C ∧
    AllAt D mde (chain C fun x => inPas g x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) a C :=
  have h := passive_K d.ok d.vt d.lag d.win hp R mde dc
  ⟨all_chain d R mde a C (fun _ b => by simp only [inPas, Bool.and_eq_true] at b; exact b.1.1.1) h.1,
   all_chain d R mde a C (fun _ b => by simp only [inPas, Bool.and_eq_true] at b; exact b.1.1.1.1.1) h.2.2⟩
theorem pending_chain [Lives P two R] (dc) : let g := dialOf P two R; let D := designPS P two R none
    AllAt D mde (chain C (inPend g)) (leakK g) a C ∧
    AllAt D mde (chain C fun x => inPend g x && Priv.TallyMatch.corBase g dc x && Priv.TallyMatch.plain0 g dc x) (leakBaseAnd .ancBlock dc) a C :=
  have h := pend_K R d.ok d.vt d.lag d.win mde dc
  ⟨all_chain d R mde a C (fun _ b => by simp only [inPend, Bool.and_eq_true] at b; exact b.1.1.1) h.1,
   all_chain d R mde a C (fun _ b => by simp only [inPend, Bool.and_eq_true] at b; exact b.1.1.1.1.1) h.2.2⟩
/-- hostile moves in; here rigid leaves strangers and miners of several stamps only packs that were mined, so an honest block is one payment when first shown -/
theorem four_chain (ow : P.own = false) : LawAt (designPS P two R none) .fresh (chain C fun x => wide allowAll x && rigid C x.reverse) shapeM a C :=
  law_chain d R .fresh a C (fun _ b => plain_disk (Bool.and_eq_true_iff.1 b).1) (wide_K d.ok d.vt d.lag ow R fun _ => Bool.and_eq_true_iff.1)
end LedgerRules.Sort
#print axioms LedgerRules.Sort.passive_chain
#print axioms LedgerRules.Sort.pending_chain
#print axioms LedgerRules.Sort.four_chain
