import MoulinBinary.Lift
import MoulinBinary.Wide
import MoulinBinary.Facts
import MoulinBinary.BinKit
import CoordinatorBinary.Binaries
/-! A binary that passes the checks carries out a program on public data. -/
namespace Threshold.Moulin.On
open Lang Processor
open Small (Source Data EntryInfo wide_lowers lanedM placed)
open Small.Bridge (View Pair)

theorem carries_of {ε : Type} {code : ε → Lang.Proc} {S : Source} {D : Data} {keeps : List (Nat × EntryInfo)} {entries : List (String × Nat × Nat)}
    (hS : S.Ok) (he : ∀ e, code e ∈ S.E.map (·.2)) (hD : D.Ok D.wide S) (entryInfos : S.E.all (fun x => D.keepOk keeps x.2) = true)
    (ends : S.E.all (fun x => D.endsOk D.wide x.2) = true)
    (places : S.E.all (fun x => entries.lookup x.2.head.name == (D.keep keeps x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true)
    (small : (D.parts.map (·.1)).sum < 2 ^ 32 ∧ D.stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32) (side : D.side entries = true)
    (V : View) (hT : Pair D.T V) : Carries (written V.T D.parts D.stack D.hooks entries code) code :=
  have ⟨k, x⟩ := placed (bare := fun _ => False) (wide_lowers (D.cfg fun _ => none) lanedM) hS hD entryInfos places small he
    (fun e => by
      obtain ⟨x, hx, k⟩ := List.mem_map.1 (he e)
      exact k ▸ (hS.entry x hx).2.2.1.elim fun _ => store_of_wf _)
    (fun e => by
      obtain ⟨x, hx, k⟩ := List.mem_map.1 (he e)
      exact .inl (k ▸ List.all_eq_true.1 ends x hx)) side hT
  ⟨⟨_, k⟩, x, served x⟩
end Threshold.Moulin.On
