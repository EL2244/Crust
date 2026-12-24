import Refine.MoulinMajorityFull.Proof.PackedCheckWalk
open Common MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

theorem check_packed_meets {I : prep.Running Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {member : Bool} (ht : Packed.Ok t) (laws : ring.HeldLaws X)
    (hL : CheckLaws I line p At t i member) {x : Self} {s : S} (hx : At 12 x s)
    {c : packed.program.Packed} {v : Dealt} {vq : ℕ → Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hv : member = true → v = vals t i (p.own s))
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hq : member = true → ∀ n < (count t true).2, vq n = (Packed.points t i (p.own s) true n).2)
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) :
    Meets X.toTables (fun z : Self × packed.program.Packed => line z.1) endKind (packed.check.check_packed I x c)
      ((earlyP p (Packed.check t i l l')).run s) (line x) fun r z v => r = .Ok () ∧ v.1 = .done () ∧ At 18 z.1 v.2 :=
  check_packed_walk ht laws hL hx hv hc hq hl
end Refine.MoulinMajorityFull.Packed
