import RobustTables.Proof.Joined.Whole.Wires
import RobustTables.Proof.Joined.FormsAffine

/-! # Hands and answers have degree f, and their points on corrupt holders are known -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTools (lies_point point_only_zero mem_holding)
open RobustTools.Proof (affineLies lies_veil veil_self)
open RobustTables.Sworn.Fitting (lies_fill lies_list lies_span)
namespace Fitting

section Masks
variable {hid : Finset (Sets p.Party p.f)} (w : (accountingOn J.toJoint C hid).Masks) (j : p.Party) (st : J.Y.Dg) (S : Whole.Statement J.toJoint)
/-- Masks from streams keep the degree. -/
theorem lies_masked {h : p.Party → (accountingOn J.toJoint C hid).Hand} {c : Ring} (hm : ∀ i, Lies (J.Y.points c) Set.univ p.f fun l => (h l c).2 i) (i) :
    Lies (J.Y.points c) Set.univ p.f fun l => (Accounting.masked (G := accountingOn J.toJoint C hid) w j st S l (h l) c).2 i := by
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
theorem fit_masked {h : p.Party → (accountingOn J.toJoint C hid).Hand} {c : Ring} (hf : Fit (J.Y.points c) ((accounting J.toJoint C).forms c) Set.univ p.f (h · c)) :
    Fit (J.Y.points c) ((accounting J.toJoint C).forms c) Set.univ p.f fun l => Accounting.masked (G := accountingOn J.toJoint C hid) w j st S l (h l) c :=
  ⟨hf.1, lies_masked w j st S hf.2⟩
end Masks
/-- A corrupt holder has no hidden part of a mask. -/
theorem masked_mem (w : (accounting J.toJoint C).Masks) (j st) (S : Whole.Statement J.toJoint) {l : p.Party} (hl : l ∈ C) (h : (accounting J.toJoint C).Hand) :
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
theorem fit_known (k : Streams J.toJoint C) (j st) (S : Statement J) {u : p.Party → (c : Ring) → WireOf J.toJoint c → J.Y.carrier c} {c : Ring}
    (hu : ∀ y, Lies (J.Y.points c) Set.univ p.f (u · c y)) :
    Fit (J.Y.points c) ((accounting J.toJoint C).forms c) Set.univ p.f fun l => withKnown k j st S l (u l) c :=
  fit_masked (hid := (holding p.f C)ᶜ) k.1 j st (flat C S) (h := fun l c => (u l c, 0)) ⟨fun _ ha => lies_span hu ha, fun _ => Lies.const _ _ _ 0⟩
end Fitting
open Fitting

theorem fits : Fits := fun p F Y C C' E J _ _ Z ε G k => by
  have fine := G.tied.joined.fine
  have slot (c : Ring) : (J.Y.points c).Slot (J.Y.base c) := (G.ok.ledger.fine.2.2 c).1
  obtain ⟨lies, same⟩ := wires p F Y C C' E J Z ε G
  refine ⟨fun src W j st S c => fit_known k j st S (lies src W c), fun z W sm w s => ⟨fun c => ?_, fun l hl => ?_⟩,
    fun z a t s L side sm kept stands l hl => ?_, fun j src st S t W sm => ?_⟩
  · refine (((affineLies _ _ _ _ _ _ _ _ _ _ (Groups.deltaAffine (accounting J.toJoint C).toChecks z.claim z.talk c (fine_of G.ok).1 s)
      (fit_masked w z.prover z.st (flat C z.claim) (fit_known k z.prover z.st z.claim (lies z.sources W c)))).add
        (lies_list _ fun x _ => Lies.const_mul _ ?_)).add (lies_fill _ _ fine.card.le _ _)).add (lies_veil _ _ _ _ _)
    exact lies_masked w _ _ (flat C fun _ => ⟨[], [], 0, [], []⟩)
      (fit_known k _ _ (fun _ => ⟨[], [], 0, [], []⟩) (u := fun _ => 0) fun _ => Lies.const _ _ _ 0).2 _
  · funext c
    simp only [Summary.points, masked_mem _ _ _ _ hl]
  · funext c
    simp only [Summary.points, same a t s L z.sources side kept stands l hl, Points.fill_mem (slot c) _ _ (fine.sub hl)]
  · refine ⟨fun l c => veil (J.Y.points c) (J.Y.base c) j (only (holding p.f C)ᶜ (k.2 j sm c)) l, fun c => ?_, fun w l c => ?_⟩
    · exact ((lies_veil _ _ _ _ _).sharesAt (Set.mem_univ j)).congr (fun _ _ => rfl) (veil_self ..)
    · simp only [Summary.points, List.map_nil, List.sum_nil, add_zero, Points.fill, Pi.zero_apply, zero_mul, sum_const_zero]

end RobustTables.Whole.Knit.Hop
