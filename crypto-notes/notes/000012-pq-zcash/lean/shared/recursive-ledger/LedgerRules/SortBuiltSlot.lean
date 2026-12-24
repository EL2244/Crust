import LedgerRules.RefusingCoreOblivious
import LedgerRules.AnchorRounding
import LedgerRules.FoldedShapeShown
import LedgerRules.ActiveSlotPrivacy
import LedgerRules.ActivePrivacy
import LedgerRules.PlainRunClass
/-! Privacy of the sorting cores and of the NODE on the built slot hQuad (hash not split), for orders with a least and a
    greatest word; any number of stamps a block. -/
namespace LedgerRules.QuadSorting
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Criterion.PlanWorlds.WireOrder LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim
variable (P : Par) (two : Bool) (d m R : Nat) (em : Bool)
def designQuadS : Design := fun _ _ o => coreS o P (hQuad P two false d m R) (fun _ => 0) (arch o P _)
def designQuadV : Design := fun _ _ o => coreV o P em (hQuad P two false d m R) (fun _ => 0) (arch o P _)
abbrev nodeQuad : Design := node P (hQuad P two false d m R) em none
def Law (D : Design) (mde : Mode) (B : List Ev → Bool) (L : Leak) (a : List Acct) (C : List Role) : Prop := PrivAtO D ends mde B L a C ∧ CountAtO D ends mde B L a C
def All (D : Design) (mde : Mode) (B : List Ev → Bool) (L : Leak) (a : List Acct) (C : List Role) : Prop := Law D mde B L a C ∧ WholeAtO D ends mde B L a C
/-- a clause T on three cores: sorted; refusing (uncut: every honest cut keeps a payment if em, nothing at em = false); the node, when C is shown
    no pool pack and offers none (dark) -/
def Cores (T : Design → (List Ev → Bool) → Prop) (C : List Role) (B : List Ev → Bool) : Prop :=
  T (designQuadS P two d m R) B ∧ T (designQuadV P two d m R em) (fun x => B x && UnseenMerges.RefuseUnsorted.uncut em x) ∧
  T (nodeQuad P two d m R em) (fun x => B x && UnseenMerges.RefuseUnsorted.uncut em x && UnseenMerges.PoolPartsShown.dark C x)
theorem dk_eq (C) (B : List Ev → Bool) : (fun x => B x && UnseenMerges.RefuseUnsorted.uncut em x && UnseenMerges.NearestNode.dk em C x) = fun x => B x && UnseenMerges.RefuseUnsorted.uncut em x && UnseenMerges.PoolPartsShown.dark C x :=
  funext fun x => by simp only [UnseenMerges.NearestNode.dk]; cases UnseenMerges.RefuseUnsorted.uncut em x <;> simp
theorem act_eq : ActiveSlot.inActive = inActive := by
  have : ∀ x, ActiveSlot.clean x = clean x := fun x => by induction x with | nil => rfl | cons e _ i => cases e <;> simp only [ActiveSlot.clean, clean, i]
  funext g a C x; rw [ActiveSlot.inActive, this]; rfl
variable {P two d m R} (h : P.QuadOk two false d m R) (mde : Mode) (a : List Acct) (C : List Role)
include h
theorem law {B L} (k : Law (designQuad P two false d m R) mde B L a C) : Cores P two d m R em (Law · mde · L a C) C B :=
  have l := hQuad_plaw h.ok h.start
  have s := sim_K h.ok h.live.vt l; have r := RefusingCore.sim (em := em) h.ok h.live.vt l; have v := NodeModel.sim (em := em) h.ok h.live.vt l
  ⟨⟨priv_S s k.1, count_S s k.2⟩, ⟨RefusingCore.priv_S r k.1, RefusingCore.count_S r k.2⟩, dk_eq em C B ▸ ⟨NodeModel.priv_S v (RefusingCore.priv_S r k.1), NodeModel.count_S v (RefusingCore.count_S r k.2)⟩⟩
theorem all {B L} (k : All (designQuad P two false d m R) mde B L a C) : Cores P two d m R em (All · mde · L a C) C B :=
  have l := hQuad_plaw h.ok h.start; have z := law em h mde a C k.1; have r := RefusingCore.whole_S (RefusingCore.sim (em := em) h.ok h.live.vt l) k.2
  ⟨⟨z.1, whole_S (sim_K h.ok h.live.vt l) k.2⟩, ⟨z.2.1, r⟩, z.2.2, dk_eq em C B ▸ NodeModel.whole_S (NodeModel.sim h.ok h.live.vt l) r⟩
/-- OblAtO, all moves, no stolen disk -/
theorem oblivious : Cores P two d m R em (OblAtO · ends · a C) C noDisk :=
  have l := hQuad_plaw h.ok h.start; have r := RefusingCore.obl_S (RefusingCore.sim (em := em) h.ok h.live.vt l) ((privQuad h).2 a C)
  ⟨obl_S (sim_K h.ok h.live.vt l) (privQuad h).2 a C, r, dk_eq em C _ ▸ NodeModel.obl_S (NodeModel.sim h.ok h.live.vt l) r⟩
/-- AdmitAt, all moves and orders, no stolen disk -/
theorem admits_all_plays : Cores P two d m R em (AdmitAt · · a C) C noDisk :=
  have l := hQuad_plaw h.ok h.start; have r := RefusingCore.admit_S (RefusingCore.sim (em := em) h.ok h.live.vt l) ((privQuad h).1 a C)
  ⟨admit_S (sim_K h.ok h.live.vt l) (privQuad h).1 a C, r, dk_eq em C _ ▸ NodeModel.admit_S (NodeModel.sim h.ok h.live.vt l) r⟩
theorem honest [fl : Flo P (hQuad P two false d m R)] {F : List Ev → Bool} (f : F = inPool (dialOf P two R) ∨ P.pend = false ∧ F = inPas (dialOf P two R)) {B L} (s : ∀ x, B x = true → F x = true)
    (hk : ∀ C x y, B x = true → B y = true → x.map PostAnswers.hbit = y.map PostAnswers.hbit → LeakEq (L C x) (L C y) → HK (dialOf P two R) C x y) :
    Cores P two d m R em (All · mde · L a C) C B :=
  have an := @Bool.and_eq_true_iff
  have i := fun x b => (f.elim (fun e => (an.1 (e ▸ s x b :)).imp_right .inr) fun e => ⟨e.2 ▸ s x b, .inl e.1⟩ : inPas _ x = true ∧ (P.pend = false ∨ onces _ x.reverse = true))
  have pv : ∀ x, B x = true → pasv x = true := fun x b => (an.1 (an.1 (an.1 (i x b).1).1).1).1
  have k := passiveQuad h mde (fun x b => (i x b).1) (fun x b => (i x b).2) fun C x y p q n => hk C x y p q (hbit_pasv (pv x p) (pv y q) n)
  all em h mde a C ⟨⟨k.1.1 a C, k.1.2 a C⟩, k.2 a C⟩
/-- Honest runs: A, B, Count, whole runs; unseen merges, lifts, cuts, forks, exact twins, blocks of many stamps. F: inPool (pend on or off),
    or inPas (pend off). Last rows: L0 with the anchor's block; L0 itself when every released anchor is rounded. -/
theorem passive [fl : Flo P (hQuad P two false d m R)] (dc) : let g := dialOf P two R; ∀ F, F = inPool g ∨ P.pend = false ∧ F = inPas g → let N B L := Cores P two d m R em (All · mde · L a C) C B
    N F (leakK g) ∧ N (fun x => F x && corBase g dc x) (leakC g dc) ∧ N (fun x => F x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) ∧
    N (fun x => F x && corBase g dc x && plain0 g dc x && AllowedLeakage.rounded dc x) (leakBaseD dc) := fun F f =>
  have dk : DOk (dialOf P two R) := ⟨rfl, rfl, fun _ => rfl⟩; have an := @Bool.and_eq_true_iff
  ⟨honest em h mde a C f (fun _ => id) fun _ _ _ _ _ _ => kk_of_iso dk, honest em h mde a C f (fun _ b => (an.1 b).1) fun _ _ _ p q n => hk_of_C dk (an.1 p).2 (an.1 q).2 n,
   honest em h mde a C f (fun _ b => (an.1 (an.1 b).1).1) fun _ _ _ p q n => hk_of_A dk (an.1 (an.1 p).1).2 (an.1 (an.1 q).1).2 n (an.1 p).2 (an.1 q).2,
   honest em h mde a C f (fun _ b => (an.1 (an.1 (an.1 b).1).1).1) fun _ _ _ p q n l => hk_of_A dk (an.1 (an.1 (an.1 p).1).1).2 (an.1 (an.1 (an.1 q).1).1).2 n
     (an.1 (an.1 p).1).2 (an.1 (an.1 q).1).2 (by rw [AllowedLeakage.round_eq (an.1 p).2, AllowedLeakage.round_eq (an.1 q).2]; exact l)⟩
/-- the class of the main corollary (moves and verdicts): L0 with the anchor's block, and L0 when rounded -/
theorem exact [fl : Flo P (hQuad P two false d m R)] (ow : P.own = false) (dc) : let g := dialOf P two R; let B x := inPool g x && decl g dc x && pAll g dc x.reverse
    Cores P two d m R em (All · mde · (leakBaseAnd .ancBlock dc) a C) C B ∧ Cores P two d m R em (All · mde · (leakBaseD dc) a C) C fun x => B x && AllowedLeakage.rounded dc x := by
  intro g B
  have an := @Bool.and_eq_true_iff; have mx := P.MAX.toNat_lt
  have k := fun C x y (p : B x = true) (q : B y = true) n => hk_of_A (C := C) ⟨rfl, rfl, fun _ => rfl⟩ (cor_of_decl mx ow (an.1 (an.1 p).1).2) (cor_of_decl mx ow (an.1 (an.1 q).1).2) n
    (plain_of_decl mx ow (an.1 (an.1 p).1).2 (an.1 p).2) (plain_of_decl mx ow (an.1 (an.1 q).1).2 (an.1 q).2)
  exact ⟨honest em h mde a C (.inl rfl) (fun _ b => (an.1 (an.1 b).1).1) k, honest em h mde a C (.inl rfl) (fun _ b => (an.1 (an.1 (an.1 b).1).1).1)
    fun C x y p q n l => k C x y (an.1 p).1 (an.1 q).1 n (by rw [AllowedLeakage.round_eq (an.1 p).2, AllowedLeakage.round_eq (an.1 q).2]; exact l)⟩
/-- the four notions: any class inside the union of the four wide classes, hostile moves in; rigid: strangers, and miners of two or more stamps,
    read what C has seen or offered (on the node, dark leaves only mined packs) -/
theorem four (ow : P.own = false) (adm : List Ev → Bool) :
    Cores P two d m R em (Law · .fresh · shapeM a C) C fun x => adm x && wide allowAll x && rigid C x.reverse :=
  law em h .fresh a C (wideQuad h ow (fun x b => by simp only [Bool.and_eq_true] at b; exact ⟨b.1.2, b.2⟩) fun _ _ => rfl)
/-- no stranger, one stamp an honest block: the fixed shape -/
theorem forks (ow : P.own = false) (adm : List Ev → Bool) :
    Cores P two d m R em (Law · .fresh · shape a C) C fun x => adm x && wide allowAll x && noAgg x && lone x :=
  law em h .fresh a C (wideQuad h ow (fun x b => by simp only [Bool.and_eq_true] at b; exact ⟨b.1.1.2, noAgg_rigid b.1.1.2 b.1.2 b.2⟩)
    fun x b => by simp only [Bool.and_eq_true] at b; exact shape_eq C x b.1.2)
/-- the plain fold: either layout, against the request with its change folded -/
theorem fold (adm : List Ev → Bool) : Cores P two d m R em (Law · .fresh · (shapeMX P) a C) C (fun x => adm x && wide allowAll x && rigid C x.reverse) ∧
    Cores P two d m R em (Law · .fresh · (Own.shapeX P) a C) C fun x => adm x && wide allowAll x && noAgg x && lone x :=
  ⟨law em h .fresh a C (ownQuad (fun x b => by simp only [Bool.and_eq_true] at b; exact ⟨b.1.2, b.2⟩) (fun _ _ => rfl) h),
   law em h .fresh a C (ownQuad (fun x b => by simp only [Bool.and_eq_true] at b; exact ⟨b.1.1.2, noAgg_rigid b.1.1.2 b.1.2 b.2⟩)
    (fun x b => by simp only [Bool.and_eq_true] at b; exact shapeX_eq b.1.2) h)⟩
/-- hostile moves on inActive (verdicts tested against the ledger; no delivery, no twin block; rigid binds miners of two or more stamps) -/
theorem active [fl : Flo P (hQuad P two false d m R)] (dc) : let g := dialOf P two R; let N B L := Cores P two d m R em (Law · mde · L a C) C B
    N (inActive g a C) (leakK g) ∧ N (fun x => inActive g a C x && corBase g dc x) (leakC g dc) ∧
    N (fun x => inActive g a C x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  have k := act_eq ▸ (activeQuad h mde dc).1 a C; ⟨law em h mde a C k.1, law em h mde a C k.2.1, law em h mde a C k.2.2⟩
omit h in
theorem stdFour : Par.stdFour.QuadOk false false 13 8 R :=
  ⟨by constructor <;> first | (intro _; rfl) | decide, ⟨rfl, by decide, by decide, by decide⟩, by simp only [hQuad]; decide, by decide⟩
end LedgerRules.QuadSorting
#print axioms LedgerRules.QuadSorting.oblivious
#print axioms LedgerRules.QuadSorting.admits_all_plays
#print axioms LedgerRules.QuadSorting.passive
#print axioms LedgerRules.QuadSorting.exact
#print axioms LedgerRules.QuadSorting.four
#print axioms LedgerRules.QuadSorting.forks
#print axioms LedgerRules.QuadSorting.fold
#print axioms LedgerRules.QuadSorting.active
