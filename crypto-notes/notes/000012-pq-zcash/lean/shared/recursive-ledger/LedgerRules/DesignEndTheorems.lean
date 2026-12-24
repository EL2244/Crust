import LedgerRules.ClausePremises
import LedgerRules.ShapeRecipes
import LedgerRules.SortRoundedAnchors
/-! The end theorems for the refusing recursive design designV (all coalitions) and the node designN (coalitions shown no pack of the whole ledger); any number of stamps a block. Boxes ideal. -/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LedgerRules.Law
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.TwoOrders.BlindTight LedgerRules.Criterion.UnseenMerges LedgerRules.Priv LedgerRules.Sort LedgerRules.Priv.TallyMatch List Classical
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {D : Design} {mde : Mode} {B : List Ev → Bool}
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat} {Rd lw} {s : Strat W A} {w w' : A → Ev × Nat} {Sm}
theorem AnyOrd.flat (an : AnyOrd D mde B accts roles) : Exp.Flat ⟨D, accts, roles, mde, B, Rd, lw, s, w, Sm⟩ := ⟨fun p g => (an p g).2, fun p r g => (an p g).1 r⟩
/-- one value for each class of leaks -/
noncomputable def canon (L : Leak) : Leak := fun C x => choose (⟨_, Obs.Iso.refl _⟩ : ∃ d, LeakEq (L C x) d)
theorem canon_iso (L C x) : LeakEq (L C x) (canon L C x) := choose_spec (⟨_, Obs.Iso.refl _⟩ : ∃ d, LeakEq (L C x) d)
theorem canon_of {L C x y} (h : LeakEq (canon L C x) (canon L C y)) : LeakEq (L C x) (L C y) := Obs.Iso.trans (canon_iso ..) (Obs.Iso.trans h (Obs.Iso.symm (canon_iso ..)))
theorem canon_eq {L C x y} (h : LeakEq (L C x) (L C y)) : canon L C x = canon L C y := by
  have : LeakEq (L C x) = LeakEq (L C y) := funext fun _ => propext ⟨Obs.Iso.trans (Obs.Iso.symm h), Obs.Iso.trans h⟩
  simp only [canon, this]
/-- CountAt at the class of the leak counts all frames of the class -/
theorem countBox_canon {L} (h : CountAt D mde B (canon L) accts roles) : CountBox D mde B L accts roles := fun p q g g' l e =>
  let ⟨f, a, b⟩ := h p q g g' (canon_eq l ▸ Obs.Iso.refl _) e
  have k : ∀ d, FrBox mde B L p p d → Fr mde B (canon L) p p d := fun _ ⟨r, x, y, z, v⟩ => ⟨r, x, y, (canon_eq z).symm, v⟩
  ⟨f, fun d m => let ⟨r, x, y, z, v⟩ := a d (k d m); ⟨r, x, y, Obs.Iso.trans l (canon_of (z ▸ Obs.Iso.refl _)), v⟩, fun d e m n => b d e (k d m) (k e n)⟩
variable (P two em R roles) in
/-- a property T on the refusing recursive design and on the node -/
def Both (T : Design → (List Ev → Bool) → Prop) (B : List Ev → Bool) : Prop := T (designV P two R em) (cook em B) ∧ T (designN P two R em none) (chain roles (cook em B))
variable (D accts roles mde B) in
/-- Every byte adversary that requests, reads, calls the hash and has secrets revealed adaptively, writes nothing into the system and keeps the
    challenger's check (both readings in the class, equal leak L) has advantage at most 2MN/|W|. -/
def QuietSafe (L : Leak) : Prop := ∀ (W G A : Type) [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] (a : Nat) (e : Code W G a) lw (s : Strat W A) w w' Sm n M N,
  let X : Exp W A := ⟨D, accts, roles, mde, B, fun _ _ => False, lw, s, w, Sm⟩
  StrictTotal lw → (∀ x, Sm x → cst x = true) → X.Byte e n M N → (X.other w').Byte e n M N → X.Quiet L (fun _ => w') → X.Adv w' L e n M N fun _ => 0
variable (D accts roles mde B) in
/-- With hostile moves: at most 2MN/|W| and the chance, on fresh labels, that the left run is cut short, leaves the class or has no match. -/
def ActSafe (Rd : Doc Term → Term → Prop) (L : Leak) : Prop := ∀ (W G A : Type) [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] (a : Nat) (e : Code W G a) lw (s : Strat W A) w w' Sm n M N,
  let X : Exp W A := ⟨D, accts, roles, mde, B, Rd, lw, s, w, Sm⟩
  StrictTotal lw → (∀ x, Sm x → cst x = true) → X.Byte e n M N → (X.other w').Byte e n M N → X.Pre → (X.other w').Pre →
    X.Adv w' L e n M N fun U => (Finset.univ.filter fun o : Om W G a U => X.Off L w' n (labI U e.c o)).card
variable (d : Dials P two) (em R mde accts roles)
include d
theorem quiet_of {g L} (t : Twins P two R g mde B) (h : All (design P two R) mde B L) : Both P two em R roles (QuietSafe accts roles · mde · L) B := by
  have lc := loc_calm em R accts roles mde d t; have h1 := all_rej d R em mde h
  refine ⟨?_, ?_⟩ <;> intro W G A _ _ _ _ a e lw s w w' Sm n M N X o sm b b' q
  · exact Exp.quietNoWrite ⟨fun _ => wire_V .., lc.1, rdOk_nil, o, sm⟩ (h1.1.1.2 _ _) b b' (fun _ _ => id) (any_V em R accts roles mde d t).flat q
  · exact Exp.quietNoWrite ⟨fun _ => wire_N .., lc.2, rdOk_nil, o, sm⟩ (h1.2 _ _).1.2 b b' (fun _ _ => id) (any_N em R accts roles mde d t).flat q
/-- at the recursive design's own leak -/
theorem quiet_K [Lives P two R] : let g := dialOf P two R; Both P two em R roles (QuietSafe accts roles · mde · (leakK g)) (inPool g) :=
  quiet_of em R accts roles mde d (twins_Q R d.ok d.vt d.lag d.win mde) (pool_K R d.ok d.vt d.lag d.win mde {}).1
/-- at L0, on the class of Sort.exact -/
theorem quiet_0 [Lives P two R] (ow : P.own = false) (dc) : let g := dialOf P two R; let B x := inPool g x && decl g dc x && pAll g dc x.reverse && AllowedLeakage.rounded dc x
    Both P two em R roles (QuietSafe accts roles · mde · (leakBaseD dc)) B := by
  intro g B; have mx := P.MAX.toNat_lt
  exact quiet_of em R accts roles mde d ((twins_Q R d.ok d.vt d.lag d.win mde).sub fun x h => by simp only [B, Bool.and_eq_true] at h; exact h.1.1.1)
    (exact_K d R mde dc (B := B) fun x h => by
      simp only [B, Bool.and_eq_true] at h; exact ⟨h.1.1.1, cor_of_decl mx ow h.1.1.2, plain_of_decl mx ow h.1.1.2 h.1.2, h.2⟩).1
/-- every class and leak L for which the device has its clauses at canon L (not implied by the clauses at L) -/
theorem act_of {L} (hp : P.pend = false) (nd : ∀ x, B x = true → noDisk x = true) (h : LawAt (design P two R) mde B (canon L) accts roles) :
    Both P two em R roles (ActSafe accts roles · mde · (RdK P) L) B := by
  refine ⟨?_, ?_⟩ <;> intro W G A _ _ _ _ a e lw s w w' Sm n M N X o sm b b'
  · exact Exp.bytes ⟨fun _ => wire_V .., (loc_V em R accts roles d (.act nd hp)).loc mde, rdOk_K P, o, sm⟩ (countBox_canon (law_rej d R em mde h).1.2) b b'
  · exact Exp.bytes ⟨fun _ => wire_N .., (loc_N em R accts roles d (.act nd hp)).loc mde, rdOk_K P, o, sm⟩ (countBox_canon (law_rej d R em mde h).2.2) b b'
theorem wide_of {L : Leak} (ow : P.own = false) (l : ∀ x y, LeakEq (L roles x) (L roles y) → LeakEq (shapeM roles x) (shapeM roles y))
    (m : ∀ x, B x = true → inPlain x = true ∧ rigid roles x.reverse = true) : LawAt (design P two R) .fresh B L accts roles :=
  have s : StaticAt (design P two R) .fresh B L accts roles := fun p q g g' e => static_wide (parts_K d.ok d.vt d.lag ow R) m p q g g' (l _ _ e)
  have r := LedgerRules.Criterion.Rerun.at (mde := .fresh) (rerun_K d.ok d.vt d.lag R)
  ⟨privAt_of r (admit_K d.vt) s fun x h => plain_disk (m x h).1, (unique_wide d.ok d.vt d.lag ow R m).count (privX_of r s fun x h => plain_disk (m x h).1)⟩
omit d in
/-- the classes with hostile moves: wide runs (shapeM), the recursive design's leak, L0 (the allowed leakage) on rounded anchors -/
def Three (P : Par) (two : Bool) (R : Nat) (accts : List Acct) (roles : List Role) (mde : Mode) (dc : AllowedLeakage.Decl) (S : Mode → (List Ev → Bool) → Leak → Prop) : Prop := let g := dialOf P two R
  (P.own = false → ∀ adm : List Ev → Bool, S .fresh (fun x => noDisk x && adm x && wide allowAll x && rigid roles x.reverse) shapeM) ∧
  S mde (pinned (inFree g) accts roles) (leakK g) ∧ S mde (fun x => pinned (inFree g) accts roles x && corBase g dc x && plain0 g dc x && AllowedLeakage.rounded dc x) (leakBaseD dc)
theorem three_of [Lives P two R] [Rich P] (dc) {S} (h : ∀ mde B L, (∀ x, B x = true → noDisk x = true) → LawAt (design P two R) mde B (canon L) accts roles → S mde B L) :
    Three P two R accts roles mde dc S := by
  unfold Three; intro g
  have D := dial_ok (two := two) d.ok d.vt R; have dl := dial_all d.lag d.win R; have an := @Bool.and_eq_true_iff
  have f : Follows P two R g mde (inFree g) := Follows.or (follows_of D (fun _ h => (an.1 h).1) fun _ _ => CoalitionObjects.obeys_wild D dl)
    ⟨fun _ h => (an.1 (an.1 h).1).1, fun _ _ p h => (DeliveryRuns.fol_wildD D dl p h).imp_right (·.1)⟩
  have nd : ∀ x, pinned (inFree g) accts roles x = true → noDisk x = true := fun x b => reverse_reverse x ▸ actv_nd (f.1 x (an.1 (an.1 b).1).1)
  exact ⟨fun ow adm => h _ _ _ (fun x h => (an.1 (an.1 (an.1 h).1).1).1) (wide_of R accts roles d ow (fun _ _ => canon_of) fun x h => ⟨(an.1 (an.1 h).1).2, (an.1 h).2⟩),
    h _ _ _ nd (f.law D d.lag (fun _ => id) fun _ _ _ _ l _ => kk_of_iso ⟨rfl, rfl, fun _ => rfl⟩ (canon_of l)),
    h _ _ _ (fun x b => nd x (an.1 (an.1 (an.1 b).1).1).1) (f.law D d.lag (fun x b => (an.1 (an.1 (an.1 b).1).1).1) fun _ _ a b l h =>
      hk_of_A ⟨rfl, rfl, fun _ => rfl⟩ (an.1 (an.1 (an.1 a).1).1).2 (an.1 (an.1 (an.1 b).1).1).2 h (an.1 (an.1 a).1).2 (an.1 (an.1 b).1).2
        (by rw [AllowedLeakage.round_eq (an.1 a).2, AllowedLeakage.round_eq (an.1 b).2]; exact canon_of l))⟩
theorem act_K [Lives P two R] [Rich P] (hp : P.pend = false) (dc) : Three P two R accts roles mde dc fun mde B L => Both P two em R roles (ActSafe accts roles · mde · (RdK P) L) B :=
  three_of R accts roles mde d dc fun mde _ _ => act_of em R accts roles mde d hp
omit d
/-- the standard parameters meet both floors -/
theorem std_floors : Lives Par.stdFour false 16400 ∧ Rich Par.stdFour := ⟨⟨by decide⟩, ⟨by decide⟩⟩
end LedgerRules.Law
#print axioms LedgerRules.Law.act_K
#print axioms LedgerRules.Law.quiet_K
#print axioms LedgerRules.Law.quiet_0
#print axioms LedgerRules.Law.std_floors
