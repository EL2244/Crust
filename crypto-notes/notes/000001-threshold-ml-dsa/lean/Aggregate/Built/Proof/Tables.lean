import Aggregate.Circuit.Proof.Fidelity.ModDigest
import Aggregate.Circuit.Proof.Fidelity.ModPinnedKind
import Aggregate.Circuit.Proof.Fidelity.ModRows
import Aggregate.Circuit.Proof.Fidelity.ModVerifier
import Aggregate.Outer.Proof.Decoder.Top

/-! # The systems meet the tests of the inner games once the test on the tables passes -/

open Classical Finset
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tie
open Aggregate.Iop.Fidelity.Shown (System sorts)
open Aggregate.Iop.Fidelity.Pinned (Rest)
open Aggregate.Iop.Fidelity.PinsTie (Row)

namespace Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.Fields (K E4)

theorem has_of_tables (name : ℕ → sorts.Dig) {file : ℕ → List UInt8}
    (hP : ∀ b ∈ bytes, ∃ c ∈ pinnedClasses, stackTest (Stack.wants c.2) c.1.n b (file b) = true)
    {b : ℕ} (hb : b ∈ bytes) : ∃ y x r L, Got name file b y x r L := by
  obtain ⟨y, x, h1, h2, hc, hs⟩ := circuit_of b hb
  have hx := List.mem_of_find?_eq_some h2
  obtain ⟨c, hc', ht⟩ := hP b hb
  obtain ⟨L, y', hL, h1', hn, ⟨r₀, hr₀, hrb⟩, all⟩ := stack_sound hc' ht
  obtain rfl : y = y' := by simpa [h1] using h1'
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨r₀, hr₀, decide_eq_true hrb⟩ :
    (Systems.systems.find? fun c => c.pin.byte = b).isSome = true)
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := all r (List.mem_of_find?_eq_some hr)
    (by simpa using List.find?_some hr)
  have ct := class_of hx hc' (hn.symm.trans hs.2.2.2.2.2.2.2.1.symm)
  rw [ct, ← a₁, ← a₂] at a₃
  rw [← a₁, ← hn] at a₄
  refine ⟨y, x, r, L, h1, ⟨hx, hc, hs⟩, ⟨hr, a₁, a₂⟩, hL, ?_,
    fun Z bm s _ hM => ?_, a₄, a₅⟩
  · simp only [End.system, h1, Option.bind_some, h2, hr, hL, Option.map_some]
    rfl
  · obtain ⟨P, M, ids, l, msg⟩ := Z
    dsimp only at hM
    subst hM
    exact stacked_len (a₃ ⟨P, x.tabs.rm Fields.β bm s, ids, ⟨l.R, l.bm, l.msg, 0⟩, msg⟩ bm s rfl)

theorem tested_of_tables (name : ℕ → sorts.Dig) (file : ℕ → List UInt8)
    (hP : ∀ b ∈ bytes, ∃ c ∈ pinnedClasses, stackTest (Stack.wants c.2) c.1.n b (file b) = true)
    (inj : Set.InjOn name {b | b ∈ bytes}) : Tested (systems name file) doms := by
  have get : ∀ z ∈ systems name file, ∃ b ∈ bytes, ∃ y x r L, Got name file b y x r L ∧
      z = made (name b) y x r L := fun z hz => by
    obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 hz
    obtain ⟨y, x, r, L, h⟩ := has_of_tables name hP hb
    exact ⟨b, hb, y, x, r, L, h, Option.some.inj (e.symm.trans h.system)⟩
  refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun z hz z' hz' st a a' => ?_, doms_apart⟩
  · obtain ⟨b, -, y, x, r, L, h, rfl⟩ := get z hz
    obtain ⟨hx, -, s₁, s₂, s₃, s₄, s₅, -, -, s₈, s₉, -⟩ := h.cls
    exact ⟨⟨s₁, s₂, s₃, s₄, h.key, fun k hk => free_mem k hk, s₉⟩, s₅, s₈.symm,
      kind_ok Joint.links_all Joint.rows_all Joint.follows_all hx,
      forced Joint.links_all Joint.rows_all Joint.forces_all hx h.cls.2.1 h.cls.2.2 h.stacked⟩
  · obtain ⟨b, hb, y, x, r, L, h, rfl⟩ := get z hz
    obtain ⟨b', hb', y', x', r', L', h', rfl⟩ := get z' hz'
    obtain rfl : b = b' := inj hb hb' e
    exact congrArg System.pinned (Option.some.inj (h.system.symm.trans h'.system))
  · obtain ⟨b, hb, y, x, r, L, h, rfl⟩ := get z hz
    obtain ⟨b', hb', y', x', r', L', h', rfl⟩ := get z' hz'
    exact congrArg kind (apart_all h.cls.1 h'.cls.1 (before_call h.cls.1 a) (before_call h'.cls.1 a'))

end Aggregate.Iop.Mod.Fidelity.End
