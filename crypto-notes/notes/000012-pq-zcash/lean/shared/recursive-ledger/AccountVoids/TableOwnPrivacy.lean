import HostLayer.ResultsTable
import AccountVoids.TablePrivacyEnds
import AccountVoids.SplitTagTransfer
import AccountVoids.ConcreteSlotProgs
/-! Privacy on the table's own objects tabB, tabA (built slot hB: split tag, read with ends; signD; host disk; no ask), honest runs, orders with ends. -/
namespace LedgerRules.SharedClauses
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SplitTagCore LedgerRules.HostCore LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.SortingForm LedgerRules.Sort LedgerRules.Priv.TallyMatch LedgerRules.SettingsPrivacy LedgerRules.ChainCircuits.BuiltSettings SplitTag Sp
section
variable {D : Design} {a C ok}
theorem swap {W} [DecidableEq W] {c : Core W} {E} (k) : (⟨c.sign, id, k⟩ : OtherDevice.Swap c).Law E fun _ => True :=
  ⟨fun _ _ => rfl, fun _ => rfl, trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem like_mute : Like (mute D) D a C ok (own false) ∧ Like D (mute D) a C ok (own false) :=
  ⟨like_of fun _ _ _ => ⟨bisS (swap _) nofun⟩, like_of fun lt _ _ => have b := bisS (ak := false) (swap (c := mute D Term (symOps lt)) (D Term (symOps lt)).ask) nofun; ⟨b⟩⟩
theorem on_on (B G) : on (on B G) G = on B G := funext fun x => by simp only [on, Bool.and_assoc, Bool.and_self]
theorem all_split {X0 ρ X Y Z mde B L} (ft : Fit X0 ρ (mute X) (mute Y)) (z : Like Z Y a C ends (own false)) (cl : ∀ x, B x = true → PaymentKeys.calm x = true ∧ PaymentKeys.noHk x = true)
    (h : QuadSorting.All X mde B L a C) : QuadSorting.All Z mde (on B (own false)) L a C :=
  on_on B _ ▸ allQuad (z.trans like_mute.2) (SplitTag.split ft (fun x b => cl x (Bool.and_eq_true_iff.1 b).1) (allQuad like_mute.1 h))
end
abbrev Pat := (W : Type) → [DecidableEq W] → Ops W → Ops W
abbrev via (π : Pat) (D : Design) : Design := fun W _ o => D W (π W o)
theorem fits {P : Par} (hP : P.Ok) (hv : P.vt = .empty) (two d m R) (π : Pat) {ρ} (hπ : ∀ l, π Term (symOps l) = om ρ l)
    (i : ∀ t ∈ [0, 6, 7, 67, 68], ∀ xs, ρ t xs = xs) (c : ∀ H ∈ [cy 6 1000, cy 1000 6, SplitTag.up], ∀ t xs, ρ t (xs.map (F H)) = (ρ t xs).map (F H)) :
    let V := DV P (hQuad P two false d m R) true; let N := node P (hQuad P two false d m R) true none
    Fit (mute V) ρ (mute (via π V)) (mute (via π (DV P (hQuads P two d m R) true))) ∧ Fit (mute N) ρ (mute (via π N)) (mute (via π (node P (hQuads P two d m R) true none))) := by
  have k := fun (D : Design) l => congrArg (mute D Term) (hπ l).symm
  have p := VoidMachine.TermBytes.progsQuad hv two false d m R
  obtain ⟨Q, rfl⟩ : ∃ Q, P = nrmP Q := ⟨P, by have := funext hP.on; cases P; cases hv; cases this; rfl⟩
  have e := fun l sp φ => @core_eq Term _ (om ρ l) sp φ d m R two Q ⟨false⟩ true
  exact ⟨⟨prog_mute (p.2.1 true), fun _ _ => rfl, i, c, k _, fun l φ => (e l false φ).trans (k (DV _ _ _) l), fun l φ => (e l true φ).trans (k (DV _ _ _) l), fun _ => rfl⟩,
    prog_mute (p.2.2 true none), fun _ _ => rfl, i, c, k _, fun l φ => (congrArg (prof (symOps l) · none) (e l false φ)).trans (k (node _ _ _ _) l),
    fun l φ => (congrArg (prof (symOps l) · none) (e l true φ)).trans (k (node _ _ _ _) l), fun _ => rfl⟩
/-- TRANSFER: the privacy clauses on a class of honest runs pass from the cores on hQuad to tabB and tabA on the built slot -/
theorem carry_built [LedgerRules.ChainCircuits.Stream] (s : Sw) (priv mde a C) {B L} (cl : ∀ x, B x = true → inPool (dialOf s.par s.two 16384) x = true)
    (h : QuadSorting.Cores s.par s.two 13 8 16384 true (QuadSorting.All · mde · L a C) C B) :
    QuadSorting.All (objM s.par (HB s) priv) mde (on (cut B) (own false)) L a C ∧ QuadSorting.All (objN s.par (HB s) priv) mde (on (dim C B) (own false)) L a C :=
  have f := fits s.ok.ok s.ok.vt s.two 13 8 16384 (fun _ _ o => o) (ρ := fun _ => id) (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ => rfl; have an := @Bool.and_eq_true_iff
  have c := fun x (b : cut B x = true) => inPas_cls (an.1 (cl x (an.1 b).1)).1
  ⟨all_split f.1 ((like_B s.ok.ok ..).trans (like_end ..).1) c h.2.1, all_split f.2 ((like_A s.ok.ok ..).trans (like_end ..).2) (fun x b => c x (an.1 b).1) h.2.2⟩
/-- the built slot at the 16 settings, either disk -/
theorem built_slot [LedgerRules.ChainCircuits.Stream] (s : Sw) (priv mde a C) : EndsQuad s priv mde a C (HB s) :=
  have h := built s mde a C fun _ => true
  ⟨carry_built s priv mde a C (fun _ => id) h.2.2.1, fun ow => ⟨carry_built s priv mde a C (fun _ b => by simp only [Bool.and_eq_true] at b; exact b.1.1) (h.2.2.2.2.2 ow).2.2,
    carry_built s priv mde a C (fun _ b => by simp only [inBlock, Bool.and_eq_true] at b; tauto) (block_ s mde a C ow).2⟩⟩
/-- The table's objects. tabB: every coalition at leakK and at L0 with the anchor's block, the chain at L0. tabA: coalitions shown no pool pack. -/
theorem table_priv (mde a C) : let s := SettingsGames.stdSetting; let g := dialOf .stdFour false 16384
    let Z B L := QuadSorting.All tabB mde (on (cut B) (own false)) L a C ∧ QuadSorting.All tabA mde (on (dim C B) (own false)) L a C
    Z (inPool g) (leakK g) ∧ Z (inBase s C g) (leakBaseD s.decl) ∧ Z (inBlock g s.decl C) (leakBaseAnd .ancBlock s.decl) :=
  have h := @built_slot ⟨true⟩ SettingsGames.stdSetting false mde a C; ⟨h.1, h.2 rfl⟩
/-- tabC is like the served core on the built slot; privacy of that served core is unproved -/
theorem tabC_like (a C) : Like tabC (S SettingsGames.stdSetting) a C (fun _ => True) (own true) := @like_C _ stdFour_ok _ _ _ _ _ endOrd
theorem like_S [SvOrd] (P Hs a C ok) : Like (nodeS P Hs true) (DV P Hs true) a C ok (own false) := like_of fun l _ _ => let c := nodeS P Hs true Term (symOps l)
  have b := bisA (c := DV P Hs true Term (symOps l)) (Y := ⟨c.Ask, c.docAsk, c.want, c.serve, c.sign, id, c.ask⟩) (Gd := fun _ => True)
    ⟨fun _ _ => rfl, fun _ => rfl, trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩; ⟨b⟩
/-- tabC while NO ask is made (its wallet does ask): as tabB -/
theorem tabC_mute (mde a C) : let s := SettingsGames.stdSetting; let g := dialOf .stdFour false 16384; let Z B L := QuadSorting.All tabC mde (on (cut B) (own false)) L a C
    Z (inPool g) (leakK g) ∧ Z (inBase s C g) (leakBaseD s.decl) ∧ Z (inBlock g s.decl C) (leakBaseAnd .ancBlock s.decl) := by
  intro s g Z; have an := @Bool.and_eq_true_iff; have h := built s mde a C fun _ => true; let _ := endOrd
  have k : Like tabC (DV .stdFour (hQuads .stdFour false 13 8 16384) true) a C ends (own false) := ((like_obj (ak := false) (dkL _ (HB s) false) (dkL_law stdFour_ok false) _ (devL_law stdFour_ok (dkL_law stdFour_ok false))
    (fun W _ o => (dkL _ _ false W o).ask) nofun).trans (like_S ..)).trans (like_end ..).1
  have f : ∀ {B L}, (∀ x, B x = true → inPool g x = true) → _ → Z B L := fun m => all_split (fits stdFour_ok rfl false 13 8 16384 (fun _ _ o => o) (ρ := fun _ => id) (fun _ => rfl)
    (fun _ _ _ => rfl) fun _ _ _ _ => rfl).1 k fun x b => inPas_cls (an.1 (m x (an.1 b).1)).1
  exact ⟨f (fun _ => id) h.2.2.1.2.1, f (fun _ h => (an.1 (an.1 h).1).1) (h.2.2.2.2.2 rfl).2.2.2.1, f (fun _ h => (an.1 (an.1 h).1).1) (block_ s mde a C rfl).2.2.1⟩
end LedgerRules.SharedClauses
#print axioms LedgerRules.SharedClauses.tabC_mute
#print axioms LedgerRules.SharedClauses.built_slot
#print axioms LedgerRules.SharedClauses.table_priv
#print axioms LedgerRules.SharedClauses.tabC_like
#print axioms LedgerRules.HostCore.table
