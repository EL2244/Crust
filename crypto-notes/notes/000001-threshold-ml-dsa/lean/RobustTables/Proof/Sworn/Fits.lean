import RobustTables.Proof.Sworn.Plan
import RobustTools.Proof.Verdict
import RobustTools.Proof.FormsAffine

/-! # Hands and answers have degree `f`, and their points on corrupt holders are known -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open RobustTools (lies_point point_only_zero mem_holding)
open RobustTools.Proof (affineLies deltaForm lies_veil veil_self)
open SeedEngine.Points (Shares)

namespace Fitting
section Points
variable {H R R' : Type} [CommRing R] [CommRing R'] {π : Points H R} {π' : Points H R'} {S : Set H} {d : ℕ} {y : H → R}
theorem lies_fill (π : Points H R) (a : R) {B : Finset H} (hB : #B ≤ d) (v : R) (y : H → R) : Lies π S d (π.fill a B v y) := by
  have h1 := (Shares.phi π 0 a S B).const_mul v
  have h2 := Shares.sum (π := π) (a := 0) (S := S) (d := #B) B
    (y := fun l j => y l * ((π.x j - a) * Ring.inverse (π.x l - a) * π.phi (π.x l) (B.erase l) (π.x j))) (v := fun l => _) fun l hl =>
      (((((Shares.points π 0 S).sub_const a).mul_const _).mul (Shares.phi π 0 (π.x l) S (B.erase l))).const_mul (y l)).mono
        (by rw [card_erase_of_mem hl]; have := card_pos.2 ⟨l, hl⟩; omega)
  exact (Lies.of_shares (h1.add h2)).mono hB
theorem lies_map (m : R →+ R') (hp : ∀ j z, m (π.x j * z) = π'.x j * m z) (h : Lies π S d y) : Lies π' S d fun l => m (y l) :=
  let ⟨_, a⟩ := h.shares 0
  .of_shares (a.map_add (a' := 0) m hp fun z => by rw [zero_mul, zero_mul, map_zero])
theorem lies_hom (m : R →+* R') (hp : ∀ j, m (π.x j) = π'.x j) (h : Lies π S d y) : Lies π' S d fun l => m (y l) :=
  lies_map (m : R →+ R') (fun j z => by simp [hp]) h
theorem lies_sum {ι : Type} (t : Finset ι) {y : ι → H → R} (h : ∀ i ∈ t, Lies π S d (y i)) : Lies π S d fun l => ∑ i ∈ t, y i l := by
  induction t using Finset.induction_on with
  | empty => simpa using Lies.const π S d 0
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem lies_list {ι : Type} (t : List ι) {y : ι → H → R} (h : ∀ i ∈ t, Lies π S d (y i)) : Lies π S d fun l => (t.map fun i => y i l).sum := by
  induction t with
  | nil => simpa using Lies.const π S d 0
  | cons i t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
/-- Constants and sums of wires keep the degree. -/
theorem lies_span {J : Type} {u : H → J → R} (h : ∀ i, Lies π S d (u · i)) {φ : (J → R) → R}
    (hφ : φ ∈ Submodule.span R (insert (1 : (J → R) → R) (Set.range fun i v => v i))) : Lies π S d fun l => φ (u l) := by
  induction hφ using Submodule.span_induction with
  | mem φ e =>
    rcases e with rfl | ⟨i, rfl⟩
    exacts [Lies.const π S d 1, h i]
  | zero => exact Lies.const π S d 0
  | add _ _ _ _ a b => exact a.add b
  | smul k _ _ a => exact a.const_mul k
end Points

variable {C' : Finset p.Party} {ε : ℝ}
theorem lies_maskPoint {R : Type} [CommRing R] (π : Points p.Party R) (hC : #C' = p.f) {away : p.Party → Finset p.Party} (ha : ∀ j, #(away j) = p.f)
    (e : Sym2 p.Party) (r : R) (y : p.Party → R) (j : Option p.Party) : Lies π Set.univ p.f fun l => maskPoint C' away π e r y l j := by
  cases j with
  | none => exact lies_fill π _ hC.le _ _
  | some j =>
    by_cases h : j ∈ e <;> simp only [maskPoint, h, if_true, if_false]
    exacts [lies_fill π _ (ha j).le _ _, Lies.const _ _ _ 0]
/-- Each wire has degree `f`. -/
theorem lies_hand (fine : X.Fine C C' ε) (ok : Y.Ok C) (W : X.World) (c : Ring) (y : X.WireOf c) :
    Lies (Y.points c) Set.univ p.f fun l => handOf Y C' W l c y := by
  have hC := fine.card
  have ha (j) := (ok.away j).1
  cases c with
  | key =>
    cases y with
    | owner a o =>
      by_cases h : o ∈ owners a <;> simp only [handOf, World.hand, keyPoints, h, if_true, if_false]
      exacts [lies_fill _ _ hC.le _ _, Lies.const _ _ _ 0]
    | mask d e j => exact lies_maskPoint X.R.ptsK hC ha _ _ _ _
    | _ => exact lies_fill X.R.ptsK _ hC.le _ _
  | wide =>
    cases y with
    | mask d e j => exact lies_maskPoint X.R.ptsL hC ha _ _ _ _
    | _ => exact lies_fill X.R.ptsL _ hC.le _ _
  | lane =>
    cases y with
    | zero a i => exact lies_hom (π := X.R.ptsQ) X.emb (fun _ => rfl) (lies_fill _ _ hC.le _ _)
    | lane a i => exact lies_hom (π := X.R.ptsQ) X.emb (fun _ => rfl) (lies_sum _ fun s _ => lies_fill _ _ hC.le _ _)
    | key s i => exact lies_hom (π := X.R.ptsQ) X.emb (fun _ => rfl) (lies_fill _ _ hC.le _ _)
  | word =>
    cases y with
    | first a i => exact lies_hom (π := X.R.pts₁) Y.in₁ ok.words.1 (lies_fill _ _ hC.le _ _)
    | second a i => exact lies_map (π := X.R.pts₂) Y.in₂ ok.words.2.1 (lies_fill _ _ hC.le _ _)

section Masks
variable {hid : Finset (Sets p.Party p.f)} (w : (Y.accountingOn C hid).Masks) (j : p.Party) (st : Y.Dg) (S : Y.Statement)
/-- Masks from streams keep the degree. -/
theorem lies_masked {h : p.Party → (Y.accountingOn C hid).Hand} {c : Ring} (hm : ∀ i, Lies (Y.points c) Set.univ p.f fun l => (h l c).2 i) (i) :
    Lies (Y.points c) Set.univ p.f fun l => (Accounting.masked (G := Y.accountingOn C hid) w j st S l (h l) c).2 i := by
  refine (hm i).add ?_
  cases i with
  | input i =>
    dsimp only
    split_ifs
    exacts [lies_point (Y.points c) _ _ _, lies_point (Y.points c) _ _ _, Lies.const _ _ _ 0]
  | level n m =>
    dsimp only
    split_ifs
    exacts [lies_point (Y.points c) _ _ _, Lies.const _ _ _ 0]
  | last => exact lies_point (Y.points c) _ _ _
theorem fit_masked {h : p.Party → (Y.accountingOn C hid).Hand} {c : Ring} (hf : Fit (Y.points c) ((Y.accounting C).forms c) Set.univ p.f (h · c)) :
    Fit (Y.points c) ((Y.accounting C).forms c) Set.univ p.f fun l => Accounting.masked (G := Y.accountingOn C hid) w j st S l (h l) c :=
  ⟨hf.1, lies_masked w j st S hf.2⟩
end Masks
/-- A corrupt holder has no hidden part of a mask. -/
theorem masked_mem (w : (Y.accounting C).Masks) (j st) (S : Y.Statement) {l : p.Party} (hl : l ∈ C) (h : (Y.accounting C).Hand) :
    Accounting.masked w j st S l h = h := by
  have z (c : Ring) (a) (q : Sets p.Party p.f → Y.carrier c) : (Y.points c).point a (only (holding p.f C) q) l = 0 :=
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
theorem fit_known (k : Y.Streams C) (j st) (S : Y.Statement) {u : p.Party → (c : Ring) → X.WireOf c → Y.carrier c} {c : Ring}
    (hu : ∀ y, Lies (Y.points c) Set.univ p.f (u · c y)) :
    Fit (Y.points c) ((Y.accounting C).forms c) Set.univ p.f fun l => withKnown k j st S l (u l) c :=
  fit_masked (hid := (holding p.f C)ᶜ) k.1 j st S (h := fun l c => (u l c, 0)) ⟨fun _ ha => lies_span hu ha, fun _ => Lies.const _ _ _ 0⟩

/-! ## The points of a corrupt holder -/
theorem fill_at {H R : Type} [CommRing R] (π : Points H R) {a : R} {B : Finset H} (v : R) (y : H → R) {l : H} (hl : l ∈ B) (h : IsUnit (π.x l - a)) :
    π.fill a B v y l = y l := by
  rw [Points.fill, π.phi_mem a hl, mul_zero, zero_add, sum_eq_single_of_mem l hl]
  · rw [π.phi_self (notMem_erase l B), Ring.mul_inverse_cancel _ h, mul_one, mul_one]
  · intro m _ hm
    rw [π.phi_mem _ (mem_erase.2 ⟨hm.symm, hl⟩), mul_zero, mul_zero]
theorem maskPoint_mem {R : Type} [CommRing R] {π : Points p.Party R} (h0 : π.Slot 0) (ok : Y.Ok C) (sub : C ⊆ C') {l} (hl : l ∈ C) (e : Sym2 p.Party)
    {r r' : R} (hr : Meets C e → r = r') (y : p.Party → R) (j : Option p.Party) : maskPoint C' Y.away π e r y l j = maskPoint C' Y.away π e r' y l j := by
  cases j with
  | none => simp only [maskPoint, Points.fill_mem h0 _ _ (sub hl)]
  | some j =>
    simp only [maskPoint]
    split_ifs with h
    · by_cases c : j ∈ C
      · rw [hr ⟨j, h, c⟩]
      · have m := (ok.away j).2.2 c hl
        have u := π.apart l j fun e => c (e ▸ hl)
        rw [fill_at π _ _ m u, fill_at π _ _ m u]
    · rfl
/-- The points of a corrupt holder read named values and masks of pairs with a corrupt end. -/
theorem hand_mem (fine : X.Fine C C' ε) (ok : Y.Ok C) {W W' : X.World} (hn : W.named = W'.named) (hp : W.points = W'.points) (hs : W.side = W'.side)
    (hm : ∀ d e, Meets C e → W.masks d e = W'.masks d e) {l} (hl : l ∈ C) : handOf Y C' W l = handOf Y C' W' l := by
  have hR := fine.ok.rings
  have m := fine.sub hl
  funext c y
  cases c with
  | key =>
    cases y with
    | mask d e j =>
      simp only [handOf, World.hand, hs]
      exact maskPoint_mem hR.zero.1 ok fine.sub hl e (fun h => by rw [hm d e h]) _ j
    | _ => simp only [handOf, World.hand, keyPoints, hn, hp, hs, Points.fill_mem hR.zero.1 _ _ m, Points.fill_mem (hR.slots _).1 _ _ m]
  | wide =>
    cases y with
    | mask d e j =>
      simp only [handOf, World.hand, hs]
      exact maskPoint_mem hR.zero.2.1 ok fine.sub hl e (fun h => by rw [hm d e h]) _ j
    | _ => simp only [handOf, World.hand, hn, Points.fill_mem hR.zero.2.1 _ _ m]
  | lane =>
    cases y <;> simp only [handOf, World.hand, Named.atZero, hn, Points.fill_mem hR.zero.2.2 _ _ m, Points.fill_mem (hR.lanes _) _ _ m]
  | word =>
    cases y <;> simp only [handOf, World.hand, hn, Points.fill_mem (hR.slots _).2.1 _ _ m, Points.fill_mem (hR.slots _).2.2 _ _ m]
theorem named_congr {F F' : X.Front} (a : F'.names = F.names) (b : F'.points = F.points) (src side) : Ledger.named F' src side = Ledger.named F src side := by
  simp only [Ledger.named, Front.at', a, b]
end Fitting
open Fitting

theorem fits : Fits := fun p X Y C C' ε k fine ok => by
  have slot (c : Ring) : (Y.points c).Slot (Y.base c) := (ok.fine.2.2 c).1
  refine ⟨fun W j st S c => fit_known k j st S (lies_hand fine ok W c), fun z W sm w s => ⟨fun c => ?_, fun l hl => ?_⟩,
    fun z key a t F F' V side sm hn hp l hl => ?_, fun j src st S t W sm => ?_⟩
  · refine (((affineLies _ _ _ _ _ _ _ _ _ _ (deltaForm _ _ z.claim z.talk z.talk c ok.fine.1 s).1
      (fit_masked w z.prover z.st z.claim (fit_known k z.prover z.st z.claim (lies_hand fine ok W c)))).add
        (lies_list _ fun x _ => Lies.const_mul _ ?_)).add (lies_fill _ _ fine.card.le _ _)).add (lies_veil _ _ _ _ _)
    exact lies_masked w _ _ _ (fit_known k _ _ _ (u := fun _ => 0) fun _ => Lies.const _ _ _ 0).2 _
  · funext c
    simp only [Summary.points, masked_mem _ _ _ _ hl]
  · funext c
    have e : handOf Y C' (worldOf key a t F V z.sources side) l = handOf Y C' (falseOf a t C F' z.sources side) l := by
      refine hand_mem fine ok ?_ ?_ ?_ (fun d e h => ?_) hl <;> simp only [worldOf, falseOf, named_congr hn hp]
      split_ifs
      exacts [(if_pos h).symm, rfl]
    simp only [handOf] at e
    simp only [Summary.points, e, Points.fill_mem (slot c) _ _ (fine.sub hl)]
  · refine ⟨fun l c => veil (Y.points c) (Y.base c) j (only (holding p.f C)ᶜ (k.2 j sm c)) l, fun c => ?_, fun w l c => ?_⟩
    · exact ((lies_veil _ _ _ _ _).sharesAt (Set.mem_univ j)).congr (fun _ _ => rfl) (veil_self ..)
    · simp only [Summary.points, List.map_nil, List.sum_nil, add_zero, Points.fill, Pi.zero_apply, zero_mul, sum_const_zero]

end RobustTables.Sworn
