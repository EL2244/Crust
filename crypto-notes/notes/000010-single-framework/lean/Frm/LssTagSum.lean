import Frm.LssTagMore
namespace Frm.Tag
open Skel Skel.Dist Classical Lean.Grind Frm.Lss Frm.Dl Frm.Mac.Vs
open Comp (Res Simu Le LeB)
set_option linter.unusedSectionVars false
variable {Pt F Pb L X O A C : Type} {lam N : Nat}
/-- The receiver of a reported sum checks the other members of W on the request. A call for keys checks nothing (r₀ fills the place). -/
noncomputable def sumShape (F : Type) (lam : Nat) (r₀ : Req Pt L X O) : Shape Pt (Req Pt L X O) (VQ Pt L X O lam) (VA F X lam) :=
  ⟨Sum.elim (fun q => some q.1) fun _ => none, Sum.elim (fun q => q.2.1.W.filter (· ≠ q.1)) fun _ => [],
    Sum.elim (fun q _ => q.2.1) fun _ _ => r₀, .inl false⟩
variable [Field F] [Mod F X] [Mod F O]
theorem fits_sum (B : BoxPar Pt X O) (α : Al Pt F) (β : Be Pt X lam) (r₀) : Fits (partiesU (Pb := Pb) (L := L) B α β) (sumShape F lam r₀) :=
  ⟨fun t q => by
    refine Asks.map ?_ _
    cases q with
    | info i g => exact (asks_inL (fun _ => nofun) _).map _
    | opn i r =>
      simp only [Mac.Vs.parties]; split
      · exact (asks_inL (fun _ => nofun) _).bind fun x => by split; exact (asks_call nofun).inR.map _; trivial
      · trivial
    | get i r => trivial,
   fun t q => by
    refine Asks.map ?_ _
    cases q with
    | inr j => trivial
    | inl q =>
      simp only [Mac.Vs.parties, Nat.one_ne_zero, if_false]; split
      · exact (asks_check _ fun j m _ _ e => by cases e; exact ⟨nofun, m, rfl⟩).inR.map _
      · trivial⟩
theorem leB_mixed {W H B : Type} {c : A → Nat} {n : Nat} {δ : Rat} (hδ : 0 ≤ δ) (d : Dist W) {R R' : W → Res H B A C}
    (h : ∀ ω, LeB c n δ (R ω) (R' ω)) : LeB c n δ (mix d R) (mix d R') := fun _ T b g hg => by
  rw [out_mix, out_mix]
  refine Rat.le_trans (E_mono d fun ω => h ω _ T b g hg) ?_
  rw [E_add]; exact Rat.add_le_add_left.2 (d.E_le_const hδ fun _ _ => Rat.le_refl)
/-- The index of a payload is the request, and the tag is the one-time value. -/
def sumCode (F : Type) [Field F] [Mod F O] (lam : Nat) (Pt L X : Type) :=
  linear (Z := Req Pt L X O) (O := O) F lam id fun _ (_ : Unit) => 0
variable {f : Nat} {pt inv : Pt → F} {B : BoxPar Pt X O} (U : Lists Pt F X O lam N) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv)
  {w : List (Fin lam → Unit → O)} (r₀ : Req Pt L X O)
/-- Verified sums as in Mac.Vs.vsums, with tags from dealt keys. -/
noncomputable def sums (f : Nat) (pt inv : Pt → F) (B : BoxPar Pt X O) (w : List (Fin lam → Unit → O)) :=
  mix (alLaw U.pts U.fld lam) fun α => mix (beLaw (K := F) U.bet) fun β => (withMacs B.cor (partiesU B α β) (sumShape F lam r₀)).on
    ((belowP f pt inv B U Z L α β).par (macs F (sumCode F lam Pt L X) B.cor (unif w) (Mac.keyLaw U.pts U.fld lam)))
/-- **Verified sums among f + 1 parties from uniform dealt values alone**, with no cap, have error 2 n |K|^(-lam) for n deliveries. -/
theorem sums_ordinary {bad : List Pt} (hw : Full F U.pts U.fld w) (j₀ : Pt) (h : Few f pt inv bad B.cor) (hQ : ∀ W, B.Q W → Big (f + 1) W)
    (hL : Linear F B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) (n : Nat) :
    LeB ((sumShape F lam r₀).cost _) n (n * ((U.fld.length : Rat)⁻¹) ^ lam + 0 + (0 + (0 + n * ((U.fld.length : Rat)⁻¹) ^ lam)))
      (sums U Z r₀ f pt inv B w)
      ((sim F (sumCode F lam Pt L X) B.cor (unif w) (Mac.keyLaw U.pts U.fld lam) (sumShape F lam r₀) _ _).on
        ((simVsums f pt inv B U Z L bad n).on ((Ad.vbox B).on Y))) := by
  have e : (0 : Rat) ≤ ((U.fld.length : Rat)⁻¹) ^ lam := Rat.pow_nonneg (Comp.natInv_nonneg _)
  have p := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) e
  refine Comp.LeB.then (c := deliveries) (I := vsums f pt inv B U Z L) ((leB_mixed p _ fun α => leB_mixed p _ fun β =>
    macs_le (sound_field B.cor hw (fun _ _ a _ => a) j₀) e (fits_sum B α β r₀) _ n).trans (Le.trans0 (R' := mix _ fun α => Simu.on _ (mix _ _))
      (fun _ T g hg => ?_) (mix_realizes Rat.le_refl _ fun α => Comp.le_self _))) ?_ (vsums_le U Z h hQ hL hN n)
  · rw [out_mix, out_mix, Rat.add_zero]
    exact E_mono _ fun α => Rat.le_trans (mix_realizes Rat.le_refl _ (fun β => Comp.le_self _) _ T g hg) (le_of_eq' (Rat.add_zero _))
  · refine cast (congrArg _ (funext fun q => ?_)) (sim_cost _ _ _ _ _)
    rcases q with (q | q) | q <;> rfl
end Frm.Tag
