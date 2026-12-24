import Proof.Left.Rows
import Proof.Left.FlowsSound
import Proof.Kem.Backs
import Proof.Dsa.Backs
import Proof.Sha3.Final
/-! # The rows list the contracts of each target -/
namespace PQ.Left
open PQ.Top
open Spec.Keccak (real)

/-- The row is that of the contract. -/
def Row.For (g : Row) (μ : Meaning) : Prop := g.params = μ.sig.params ∧ g.status = μ.sig.status ∧ g.flow.Ok μ

theorem mem_select {f g} : ∀ {l : List (String × Row)}, (f, g) ∈ l → g ∈ select f l
  | e :: l, h => by
    rw [select]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · split
      · exact List.mem_cons_of_mem _ (mem_select h)
      · exact mem_select h

variable [π : Perm]

theorem commonRow_for (c : Common) (s : Nat) : (commonRow c s).For (c.meaning s) :=
  have e := Common.sig_eq s c
  ⟨congrArg Sig.params e.symm, congrArg Sig.status e.symm, common_ok c s e⟩

/-- No row has the name of a routine whose contract is given for each length. -/
def plainNames (wipe : String) (l : List (String × Row)) : Bool :=
  wipe != "memcmp" && wipe != "spoil" && l.all fun e => e.1 != wipe && e.1 != "memcmp" && e.1 != "spoil"

theorem lists_of {R : String → Meaning → Prop} {a64 wipe l} (names : plainNames wipe l = true)
    (h : ∀ f μ, R f μ → (∃ g, (f, g) ∈ l ∧ g.For μ) ∨ (f = wipe ∧ ∃ n, μ = (Common.wipe a64 n).meaning 0) ∨
      (f = "memcmp" ∧ ∃ n, μ = memcmp n) ∨ f = "spoil" ∧ ∃ n, μ = PQ.spoil n) : Lists R (rowsOf a64 wipe l) := fun f a rows μ e r fit => by
  simp only [plainNames, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at names
  rcases h f μ r with ⟨g, m, k⟩ | ⟨rfl, n, rfl⟩ | ⟨rfl, n, rfl⟩ | ⟨rfl, n, rfl⟩
  · have := names.2 _ m
    simp only [rowsOf, sized, ite_eq_right this.1.1, ite_eq_right this.1.2, ite_eq_right this.2, Option.getD_none, Option.some.injEq] at e
    exact ⟨g, e ▸ mem_select m, k⟩
  · simp only [rowsOf, sized, ite_true, Option.getD_some] at e
    split at e
    · cases e
      rename_i p k
      obtain rfl : n = k := by cases p <;> simpa [Common.meaning, Param.output, admits] using fit
      exact ⟨_, List.mem_singleton_self _, commonRow_for ..⟩
    · cases e
  · simp only [rowsOf, sized, ite_eq_right names.1.1.symm, ite_true, Option.getD_some] at e
    split at e
    · cases e
      rename_i p q k
      obtain rfl : n = k := by cases p <;> cases q <;> simpa [memcmp, Param.input, admits] using fit
      exact ⟨_, List.mem_singleton_self _, commonRow_for (.memcmp n) 0⟩
    · cases e
  · simp only [rowsOf, sized, ite_eq_right names.1.2.symm, ite_eq_right (by decide : "spoil" ≠ "memcmp"), ite_true, Option.getD_some] at e
    split at e
    · cases e
      rename_i p q k r
      obtain rfl : n = k := by
        cases p <;> cases q <;> simp only [PQ.spoil, Param.scratch, Param.input, List.cons_append, admits, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at fit <;> exact fit.1
      exact ⟨_, List.mem_singleton_self _, commonRow_for (.spoil n) 0⟩
    · cases e

theorem kemRow_for {T s} {c : Kem.Call} (h : c.silent T = true) : (kemRow T s c).For (c.meaning T s) := by
  have e := Kem.Call.sig_eq T s c
  cases c with
  | common c => exact commonRow_for c s
  | riding Js r r' =>
    simp only [Kem.Call.silent, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨rfl, rfl, riding_ok _ h.1 r r'⟩
  | _ => exact ⟨rfl, rfl, noFlow_ok _⟩

theorem kem_lists {B : Kem.Build} (sane : B.sane = true) (names : plainNames B.wipe (kemRows B) = true) :
    Lists B.Routines (rowsOf B.L.T.a64 B.wipe (kemRows B)) := lists_of names fun _ _ r => by
  simp only [Kem.Build.sane, Bool.and_eq_true, List.all_eq_true] at sane
  rcases r.cases with ⟨i, x, e, rfl, rfl⟩ | h | h
  · have m := List.mem_of_getElem? e
    exact .inl ⟨_, List.mem_map_of_mem m, kemRow_for (sane.1 x m).1.1.2⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

theorem ownRow_for (T s) (c : Dsa.Own) : (ownRow T s c).For (c.meaning T s) := by
  cases c with
  | maskWith log => exact ⟨rfl, rfl, carrying_ok (Dsa.maskNtt T s (2 ^ log)) rfl⟩
  | commitWith n => exact ⟨rfl, rfl, carrying_ok (Dsa.commitRow T s (Dsa.setOf n)).total rfl⟩
  | _ => exact ⟨rfl, rfl, noFlow_ok _⟩

theorem dsa_lists {B : Dsa.Build} (names : plainNames B.wipe (dsaRows B) = true) :
    Lists B.Routines (rowsOf B.shape.a64 B.wipe (dsaRows B)) := lists_of names fun _ _ r => by
  cases r with
  | own h => exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h)), ownRow_for ..⟩
  | pool h => exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h)), commonRow_for ..⟩
  | wipe => exact .inr (.inl ⟨rfl, _, rfl⟩)
  | memcmp => exact .inr (.inr (.inl ⟨rfl, _, rfl⟩))
  | spoil => exact .inr (.inr (.inr ⟨rfl, _, rfl⟩))
  | verify => exact .inl ⟨_, List.mem_cons_self .., rfl, rfl, noFlow_ok _⟩

theorem sha3_lists (N : Sha3.Pair) : Lists N.Routines (sha3Rows N) := fun f a rows μ e ⟨n, hn, r⟩ _ => by
  cases e
  have m : n ∈ List.range' 1 12 := List.mem_range'_1.2 (by omega)
  rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, mem_select (List.mem_append_left _ (List.mem_map_of_mem m)), rfl, rfl, noFlow_ok _⟩
  · exact ⟨_, mem_select (List.mem_append_right _ (List.mem_map_of_mem m)), rfl, rfl, noFlow_ok _⟩

end PQ.Left
