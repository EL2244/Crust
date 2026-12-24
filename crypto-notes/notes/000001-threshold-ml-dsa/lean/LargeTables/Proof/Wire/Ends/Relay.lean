import LargeTables.Proof.Wire.Ends.Relay.Sends
import LargeTables.Proof.Wire.Ends.Relay.Keyed
import LargeTables.Proof.Wire.Ends.Relay.List
import LargeTables.Proof.Wire.Ends.Relay.Number
import LargeTables.Proof.Wire.Ends.Relay.Release

/-! # The last board reads only what the ideal steps show -/
noncomputable section
namespace LargeTables.Wire.Ends
namespace Relay
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Shares)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}

theorem turns {s : State R} {B N M ρ S T T'} (F : Fine (R := R) C C') (i : Inv g C C' key s B) (k : Keyed s.desk.book) (t : Tied C s B N M ρ) (e : Same T T')
    (x : Turn R) : Turns g C C' Q ν key x s B N M ρ S T T' := by
  cases x with
  | key => exact turn_key i t e k
  | share y => exact turn_share t e y
  | make y => exact turn_make i t e y
  | hold j y => exact turn_hold i t e j y
  | move x =>
    cases x with
    | hash z => exact turn_hash t e z
    | commit j a => exact turn_commit F i t e j a
    | release j n numbers count π => exact turn_release F i t e j n numbers count π
    | «show» j n a c => exact turn_show i t e j n a c
    | late x =>
      cases x with
      | plus κ l a => exact turn_plus i t e κ l a
      | list j l => exact turn_list F i t e j l
      | number j n a => exact turn_number F i t e j n a
      | take j a w => exact turn_take i t e j a w
      | close j n => exact plain i.1.loc t e (x := .close j n) (.inr (.inl ⟨_, _, rfl⟩)) none
      | spend j y => exact plain i.1.loc t e (x := .spend j y) (.inr (.inr (.inl ⟨_, _, rfl⟩))) none
      | restart j => exact plain i.1.loc t e (x := .restart j) (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))) none
      | _ => exact stay t e none
/-- Each move keeps the relation. -/
theorem step (K : PartAlways) (F : Fine (R := R) C C') (x : Bytes ⊕ Turn R) (a : Left R) (b : Right R) (h : Rel g C C' key a b ∧ Keyed a.1.desk.book) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel g C C' key r.2 r'.2 ∧ Keyed r.2.1.desk.book) 1 0 (hostL g C C' Q ν key x a) (hostR g C C' Q ν key x b) := by
  obtain ⟨s, ⟨B, N⟩, S, T⟩ := a
  obtain ⟨M, T', D, V⟩ := b
  obtain ⟨⟨⟨e, rfl, ρ, rfl, t⟩, i⟩, k⟩ := h
  have keep := always_support (C' := C') (N := N) ((((K p R C C' Q ν g key F).2 x s B i).and (keyed_host (g := g) (C' := C') (Q := Q) (ν := ν) (key := key) k x B)).mono'
    (fun _ _ z => z.1) (fun _ _ _ _ => ⟨trivial, trivial⟩) fun _ _ z => z) (S, T)
  refine Coupled.map ((and_left (Rel := Pairs C) ?_ keep).mono (fun _ _ z => ⟨z.1.1, ⟨z.1.2, z.2.1⟩, z.2.2⟩) le_rfl le_rfl)
  rcases x with z | x
  · simp only [outerHost, relayHost, lawWith_pure, lawWith_map, lawWith_call, above, MoulinCores.Wire.Relay.both, ideal', PMF.pure_map]
    exact .pure ⟨rfl, e, rfl, ρ, rfl, t⟩
  · exact turns F i k t e x
end Relay

theorem partRelay (K : PartAlways) : PartRelay := fun p R C C' Q _ ν start A g F =>
  Relay.of_coupled g C C' Q ν start A (fun key a b => Relay.Rel g C C' key a b ∧ Relay.Keyed a.1.desk.book)
    (fun key => ⟨⟨⟨fun _ => rfl, rfl, fun _ => none, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨_, _, rfl⟩, rfl, rfl, nofun,
      nofun, fun _ d => (d.2 rfl).elim, nofun, nofun⟩, (K p R C C' Q ν g key F).1⟩, fun z => (z rfl).elim⟩)
    (fun _ x s u h => Relay.step K F x s u h) fun _ _ _ h => by obtain ⟨ρ, e, -⟩ := h.1.1.2.2; rw [e]; exact ⟨rfl, rfl⟩

end LargeTables.Wire.Ends
