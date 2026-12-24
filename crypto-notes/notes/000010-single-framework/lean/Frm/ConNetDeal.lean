import Frm.ConNetDef
import Frm.ConStep
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp
variable {Pt A X Pb Sh : Type} {cor : Pt → Bool} {D : Dist (Pb × (Pt → Sh))} {Y : Split Pt A X Pb Sh} {DA' : Dist A} {vis : A → Pt → Sh}

noncomputable def nA (Y : Split Pt A X Pb Sh) : Step (Option (A × X) × List Pt) (NmA Pt A) (Option Pb) := (named Y).adv
/-- **The change of variables**: a dealer whose dealing splits realizes the dealer that takes the known part from the adversary. -/
theorem dealer_splits (hs : Splits cor D Y DA' vis) : Realizes 0 (dealer D cor) (simDeal cor DA' vis) (named Y) := by
  refine Le.of_sim (R := dealer D cor) (R' := (simDeal cor DA' vis).on (named Y))
    (fun s t => ∃ k : Option (A × X), ∃ g, s = (k.map fun k => (Y.pub k.1 k.2, Y.sh k.1 k.2), g) ∧ t = (k.map (·.1), (k, g)))
    (fun f f' hf _ => ?_) (fun s t i r f f' hf _ => ?_) fun s t q r f f' hf _ => ?_
  · exact le2 (E_pure _ _) ((E_map _ _ _).trans (E_pure _ _)) (hf _ _ ⟨none, [], rfl, rfl⟩)
  · obtain ⟨k, g, rfl, rfl⟩ := r
    refine le2 (E_pure _ _) ((E_map _ _ _).trans (E_pure _ _)) ?_
    cases k <;> exact hf _ _ _ ⟨_, g, rfl, rfl⟩
  · obtain ⟨k, g, rfl, rfl⟩ := r
    have keep := fun x => hf x _ _ ⟨k, g, rfl, rfl⟩
    refine le2 rfl (E_wrap (simDeal cor DA' vis).step (nA Y) _ _ q f') ?_
    cases k with
    | none =>
      cases q with
      | start =>
        refine le2 ((E_map (fun k => ((none : Option (Pb ⊕ Sh)), ((some k, g) : DS Pt Pb Sh))) D f).trans
          ((hs.law _).trans ((E_bind _ _ _).trans (E_congr _ fun a => E_map _ _ _))))
          ((E_coin _ _ _ _ _).trans (E_congr _ fun a => (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
            (E_map (fun x => ((none : Option Pb), ((some (a, x), g) : Option (A × X) × List Pt))) Y.gen _)))) ?_
        exact E_mono _ fun a => E_mono _ fun x => hf _ _ _ ⟨some (a, x), g, rfl, rfl⟩
      | _ => exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
    | some k =>
      cases q with
      | start => exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
      | pub => exact le2 (E_pure _ _) ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _))) (keep _)
      | give i =>
        exact le2 (E_pure _ _) ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (E_pure _ _))) (hf _ _ _ ⟨some k, i :: g, rfl, rfl⟩)
      | «show» j =>
        refine le2 (E_pure _ _) (E_ret _ _ _ _) ?_
        have : (if cor j = true then some (Sum.inr (Y.sh k.1 k.2 j)) else none : Option (Pb ⊕ Sh)) =
            if cor j = true then some (.inr (vis k.1 j)) else none := by
          split
          · next c => exact congrArg (fun z => some (Sum.inr z)) (hs.vis _ _ _ c)
          · rfl
        exact this ▸ keep _
/-- The same holds under any protocol π and beside any resource Q. -/
theorem on_split (hs : Splits cor D Y DA' vis) {H B N E H₂ B₂ A₂ C₂ : Type}
    (π : Proto H B N E (Pt ⊕ H₂) (Option (Pb × Sh) ⊕ B₂)) (Q : Res H₂ B₂ A₂ C₂) :
    Realizes 0 (π.on ((dealer D cor).par Q)) (((simDeal cor DA' vis).left A₂ C₂).right N E) (π.on ((named Y).par Q)) :=
  ((dealer_splits hs).parL Q).under π
/-- Every dealing splits with an empty secret, and then the adversary names the key and all shares. -/
theorem splits_all (cor : Pt → Bool) (D : Dist (Pb × (Pt → Sh))) :
    Splits cor D ⟨.pure (), fun a _ => a.1, fun a _ => a.2⟩ D fun a => a.2 :=
  ⟨fun G => by simp only [E_bind, E_map, E_pure], fun _ _ _ _ => rfl⟩

end Frm.Con
