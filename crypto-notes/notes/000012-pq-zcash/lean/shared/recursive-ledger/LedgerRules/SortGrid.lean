import LedgerRules.SortRoundedAnchors
import LedgerRules.EmptyBlockLifts
/-! L0 itself bounds the views of C when every anchor shown to C is a function F of the numbers that L0 gives to C (tree, parents, expiries,
    places in time): any F, any forks. For the chain the closers' rule is proved to be such an F.
    Conjecture: for the pool no F holds all plays of the policy. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) [Lives P two R] (em : Bool) (mde : Mode) (f : Doc Unit → Nat) (F : Doc Unit → Doc Unit)
theorem AllAt.leak {D mde B L L' a C} (h : AllAt D mde B L a C) (e : L C = L' C) : AllAt D mde B L' a C := by
  simp only [AllAt, LawAt, PrivAt, CountAt, Fr, UnseenMerges.PoolPartsShown.WholeAt, ← e] at h ⊢; exact h
theorem All.at {D mde B L} (h : All D mde B L) (a C) : AllAt D mde B L a C := ⟨⟨h.1.1 a C, h.1.2 a C⟩, h.2 a C⟩
/-- the sorting core, the refusing core, and the node for those that see the chain only -/
def Cores (P : Par) (two : Bool) (R : Nat) (em : Bool) (mde : Mode) (B : List Ev → Bool) (L : Leak) (a : List Acct) (C : List Role) : Prop :=
  AllAt (designS P two R) mde B L a C ∧ AllAt (designV P two R em) mde (cook em B) L a C ∧ AllAt (node P (hGap P two R) em none) mde (chain C (cook em B)) L a C
/-- C serves no read; releases and anchors shown to C follow from L0 -/
def policy (g : CoreLeakView.Dial) (dc : AllowedLeakage.Decl) (C : List Role) (x : List Ev) : Bool := noAsk g C x && relFn g C dc x x && ruled f F dc C x
include d
theorem ruled_of (dc) (a C) {B} (s : ∀ x, B x = true → inPool (dialOf P two R) x = true ∧ corBase (dialOf P two R) dc x = true ∧
    policy f F (dialOf P two R) dc C x = true) : Cores P two R em mde B (leakBaseD dc) a C := by
  have t := (twins_Q R d.ok d.vt d.lag d.win mde).sub fun x h => (s x h).1
  let L : Leak := fun C' => if C' = C then leakBaseD dc C else leakK (dialOf P two R) C'
  have k : ∀ C' x y, B x = true → B y = true → x.length = y.length → LeakEq (L C' x) (L C' y) → HK (dialOf P two R) C' x y := fun C' x y a b n l => by
    have hb := hbit_pasv (t.cls x a).2.2 (t.cls y b).2.2 n
    by_cases e : C' = C
    · subst e; rw [show L C' = _ from if_pos rfl] at l
      exact hk_rel ⟨rfl, rfl, fun _ => rfl⟩ (s x a).2.1 (s y b).2.1 hb (s x a).2.2 (s y b).2.2 l
    · rw [show L C' = _ from if_neg e] at l
      exact kk_of_iso ⟨rfl, rfl, fun _ => rfl⟩ l
  have h : All (design P two R) mde B L := ⟨t.law (dial_ok d.ok d.vt R) k, t.whole (dial_ok d.ok d.vt R) k⟩
  have e : L C = leakBaseD dc C := if_pos rfl
  have r := all_rej d R em mde h
  exact ⟨((all d R mde h).at a C).leak e, (r.1.at a C).leak e, (r.2 a C).leak e⟩
/-- honest runs on decl (moves and verdicts as in the main corollary): both privacy clauses, Count and whole runs at L0 -/
theorem grid (ow : P.own = false) (dc) (a C) : let g := dialOf P two R
    Cores P two R em mde (fun x => inPool g x && decl g dc x && policy f F g dc C x) (leakBaseD dc) a C :=
  have mx := P.MAX.toNat_lt
  ruled_of d R em mde f F dc a C fun x h => by
    simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, cor_of_decl mx ow h.1.2, h.2⟩
/-- the tested class (corBase) -/
theorem grid_tested (dc) (a C) : let g := dialOf P two R
    Cores P two R em mde (fun x => inPool g x && corBase g dc x && policy f F g dc C x) (leakBaseD dc) a C :=
  ruled_of d R em mde f F dc a C fun x h => by simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.grid
#print axioms LedgerRules.Sort.grid_tested
