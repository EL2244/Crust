import Refine.MoulinMajorityFull.Proof.JoinTakeCover
import Refine.MoulinMajorityFull.Proof.LinkSendDefs
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

def commonSlots (t : MoulinMajority.Task G) (F : List (MoulinMajority.Field G)) : List (MoulinMajority.Field G × Option (Party G)) :=
  F.flatMap fun f => ((f.senders t).map some ++ [none]).zip (f.common t) |>.map fun y => (f, y.1)
def firstListed (t : MoulinMajority.Task G) (F : List (MoulinMajority.Field G)) (j : Party G) : Option (MoulinMajority.Field G) :=
  ((commonSlots t F).find? fun y => y.2 = some j ∧ ¬ y.1 matches .sum ..).map (·.1)
def PackedField : MoulinMajority.Field G → Prop | .list .. => True | .echo .. => True | _ => False

theorem find?_zip_fst {α β : Type} (p : α → Bool) : ∀ (a : List α) (b : List β), a.length = b.length →
    ((a.zip b).find? fun y => p y.1).map (·.1) = a.find? p
  | [], _, _ => rfl
  | x :: a, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.zip_cons_cons, List.find?_cons]
    cases hp : p x
    · exact find?_zip_fst p a b (by simpa using h)
    · rfl

theorem listed_field {bare : Bool} {l : Link G} {common private' : Bytes} {x : Cut G} (h : cutAt bare l common private' = some x)
    (j : Party G) : (x.listed j).map (·.1) = firstListed l.task l.fields j := by
  unfold cutAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cb, hcb, pb, hpb, hx⟩ := h
  simp only [pure, Option.some.injEq] at hx
  subst hx
  unfold Cut.listed firstListed
  rw [Option.map_map]
  have e : ((l.fields.flatMap fun f => ((f.senders l.task).map some ++ [none]).zip (f.common l.task) |>.map (f, ·)).map
      fun x => (x.1, x.2.1)) = commonSlots l.task l.fields := by
    simp [commonSlots, List.map_flatMap, List.map_map, Function.comp_def]
  rw [← e]
  have hlen := cutBy_length hcb
  rw [List.length_map] at hlen
  show Option.map ((fun x : MoulinMajority.Field G × Option (Party G) => x.1) ∘ fun (y : (MoulinMajority.Field G × Option (Party G)) × Bytes) => y.1) _ = _
  rw [← Option.map_map]
  congr 1
  refine find?_zip_fst (fun (y : MoulinMajority.Field G × Option (Party G)) => decide (y.2 = some j ∧ ¬ y.1 matches .sum ..)) _ _ ?_
  simpa using hlen.symm

theorem listsPass_of (X : Tables) (H : Here G) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step)
    (hl : lists = true → spread = false → ∃ f, firstListed H.l.task (H.staged step).l.fields H.l.party = some f ∧
      PackedField f ∧ cut (Form.span (f.entry H.l.task H.l.party)) (b.entry H.l.party) = b.entry H.l.party)
    (hk : lists = true → spread = true → H.l.task.slots = 0 := by intro h₁ h₂; first | cases h₂ | cases h₁) :
    ListsPass X H b echo lists spread step := by
  intro common private' x hcut hT2 rid dg a
  dsimp only
  rintro ⟨hlists, hne⟩
  have hseat : (sentRun H b echo lists spread step).l.party = H.l.party := rfl
  have ht : (sentRun H b echo lists spread step).l.task = H.l.task := rfl
  have hlast : (sentRun H b echo lists spread step).l.last = b := rfl
  have hsprd : (sentRun H b echo lists spread step).spread = spread := rfl
  have hlst : (sentRun H b echo lists spread step).lists = lists := rfl
  rw [hlst] at hlists
  simp only [hseat, ht, hlast, hsprd] at hne hT2
  cases hsp : spread
  · obtain ⟨f, hf, hpk, hcf⟩ := hl hlists hsp
    have hlf := listed_field hcut H.l.party
    change (x.listed H.l.party).map (·.1) = firstListed H.l.task (H.staged step).l.fields H.l.party at hlf
    rw [hf] at hlf
    obtain ⟨⟨f', y⟩, hy, hf'⟩ := Option.map_eq_some_iff.1 hlf
    simp only at hf'
    subst hf'
    have he : (sentRun H b echo lists spread step).entry b f' =
        pure (MoulinMajority.pack (f'.entry H.l.task H.l.party) (b.entry H.l.party)) := by
      cases f' with
      | list x => rfl
      | echo w by' to' x more => rfl
      | _ => exact absurd hpk (by simp [PackedField])
    have hv := (hT2 (f', y) hy ⟨[], none, [], none, none, false⟩).1
    change exec X ((sentRun H b echo lists spread step).entry b f').run _ = _ at hv
    rw [he] at hv
    have hpy : MoulinMajority.pack (f'.entry H.l.task H.l.party) (b.entry H.l.party) = y := by
      rw [ExceptT.run_pure, exec_pure] at hv
      simpa using hv
    apply hne
    rw [hsp] at hne
    simp only [Bool.false_eq_true, if_false, Link.common, hy, Option.elim, ← hpy] at hne
    rw [hsp]
    simp only [Bool.false_eq_true, if_false, Link.common, hy, Option.elim, ← hpy]
    rw [Byte.unpack_pack]
    exact hcf
  · rw [hsp] at hne
    apply hne
    simp [Link.received, hk hlists hsp]
end Refine.MoulinMajorityFull
