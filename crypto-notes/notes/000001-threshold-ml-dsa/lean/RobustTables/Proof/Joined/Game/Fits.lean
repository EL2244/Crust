import RobustTables.Proof.Joined.Game.Wires
import RobustTables.Proof.Joined.FormsAffine

/-! # Hands and answers have degree `f`, and their points on corrupt holders are known -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTools (lies_point point_only_zero mem_holding)
open RobustTools.Proof (affineLies lies_veil veil_self)
open RobustTables.Sworn.Fitting (lies_fill lies_list lies_span)
namespace Fitting

section Masks
variable {hid : Finset (Sets p.Party p.f)} (w : (J.accountingOn C hid).Masks) (j : p.Party) (st : J.Y.Dg) (S : J.toJoint.Statement)
/-- Masks from streams keep the degree. -/
theorem lies_masked {h : p.Party → (J.accountingOn C hid).Hand} {c : Ring} (hm : ∀ i, Lies (J.Y.points c) Set.univ p.f fun l => (h l c).2 i) (i) :
    Lies (J.Y.points c) Set.univ p.f fun l => (Accounting.masked (G := J.accountingOn C hid) w j st S l (h l) c).2 i := by
  refine (hm i).add ?_
  cases i with
  | input i =>
    dsimp only
    split_ifs
    exacts [lies_point (J.Y.points c) _ _ _, lies_point (J.Y.points c) _ _ _, Lies.const _ _ _ 0]
  | level n m =>
    dsimp only
    split_ifs
    exacts [lies_point (J.Y.points c) _ _ _, Lies.const _ _ _ 0]
  | last => exact lies_point (J.Y.points c) _ _ _
theorem fit_masked {h : p.Party → (J.accountingOn C hid).Hand} {c : Ring} (hf : Fit (J.Y.points c) ((J.accounting C).forms c) Set.univ p.f (h · c)) :
    Fit (J.Y.points c) ((J.accounting C).forms c) Set.univ p.f fun l => Accounting.masked (G := J.accountingOn C hid) w j st S l (h l) c :=
  ⟨hf.1, lies_masked w j st S hf.2⟩
end Masks
/-- A corrupt holder has no hidden part of a mask. -/
theorem masked_mem (w : (J.accounting C).Masks) (j st) (S : J.toJoint.Statement) {l : p.Party} (hl : l ∈ C) (h : (J.accounting C).Hand) :
    Accounting.masked w j st S l h = h := by
  have z (c : Ring) (a) (q : Sets p.Party p.f → J.Y.carrier c) : (J.Y.points c).point a (only (holding p.f C) q) l = 0 :=
    point_only_zero _ a (fun U hU => mem_holding.1 hU hl) q
  funext c
  refine Prod.ext rfl (funext fun i => ?_)
  show (h c).2 i + _ = _
  refine add_eq_left.2 ?_
  cases i with
  | input i =>
    dsimp only
    split_ifs
    exacts [z .., z .., rfl]
  | level n m =>
    dsimp only
    split_ifs
    exacts [z .., rfl]
  | last => exact z ..
theorem fit_known (k : J.Streams C) (j st) (S : J.Statement) {u : p.Party → (c : Ring) → J.WireOf c → J.Y.carrier c} {c : Ring}
    (hu : ∀ y, Lies (J.Y.points c) Set.univ p.f (u · c y)) :
    Fit (J.Y.points c) ((J.accounting C).forms c) Set.univ p.f fun l => withKnown k j st S l (u l) c :=
  fit_masked (hid := (holding p.f C)ᶜ) k.1 j st (flat C S) (h := fun l c => (u l c, 0)) ⟨fun _ ha => lies_span hu ha, fun _ => Lies.const _ _ _ 0⟩
end Fitting
open Fitting

theorem fits : Fits := fun p X J _ _ C U ε k fine ok => by
  have slot (c : Ring) : (J.Y.points c).Slot (J.Y.base c) := (ok.ledger.fine.2.2 c).1
  obtain ⟨lies, same⟩ := wires p X J C U ε fine ok
  refine ⟨fun W j st S c => fit_known k j st S (lies W c), fun z W sm w s => ⟨fun c => ?_, fun l hl => ?_⟩,
    fun z w key a t s u side sm tr l hl => ?_, fun j src runs st S t W sm => ?_⟩
  · refine (((affineLies _ _ _ _ _ _ _ _ _ _ (Groups.deltaAffine (J.accounting C).toChecks z.claim z.talk c (fine_of ok).1 s)
      (fit_masked w z.prover z.st (flat C z.claim) (fit_known k z.prover z.st z.claim (lies W c)))).add
        (lies_list _ fun x _ => Lies.const_mul _ ?_)).add (lies_fill _ _ fine.card.le _ _)).add (lies_veil _ _ _ _ _)
    exact lies_masked w _ _ (flat C fun _ => ⟨[], [], 0, [], []⟩)
      (fit_known k _ _ (fun _ => ⟨[], [], 0, [], []⟩) (u := fun _ => 0) fun _ => Lies.const _ _ _ 0).2 _
  · funext c
    simp only [Summary.points, masked_mem _ _ _ _ hl]
  · funext c
    simp only [Summary.points, same w key a t s u z.sources z.runs side tr l hl, Points.fill_mem (slot c) _ _ (fine.sub hl)]
  · refine ⟨fun l c => veil (J.Y.points c) (J.Y.base c) j (only (holding p.f C)ᶜ (k.2 j sm c)) l, fun c => ?_, fun w l c => ?_⟩
    · exact ((lies_veil _ _ _ _ _).sharesAt (Set.mem_univ j)).congr (fun _ _ => rfl) (veil_self ..)
    · simp only [Summary.points, List.map_nil, List.sum_nil, add_zero, Points.fill, Pi.zero_apply, zero_mul, sum_const_zero]

end RobustTables.Knitting
