import Gyre.Async.Proof.Model.DealingInv
import Gyre.Async.Quantum.Proof.HashedLemmas.Paths
/-! # Closing the roots of the dealings of a run under any digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Sign
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Dealing Gyre.Async.Hashed.Play Classical
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def flip (e : List (Leaf P A) → List (Leaf P A)) : Opn P A := ⟨e, fun _ _ _ _ y => y, id⟩
/-- The totals in a header that holds its leaves. -/
def sumsOf (s : Sid P A) (H : Header P A) : List (Leaf P A) := H.roots.getD s.n []
variable (D : Digs P A) (c : Ctx K A P) (τ : State P A)
/-- The root of the totals of such a header, as a digest. -/
def sumOn (s : Sid P A) (i : ℕ) (H : Header P A) : List (Leaf P A) :=
  root s H.b i (sumName c s i H.prev H.N) (tree D (Plan.lg s.m) (totalDigs D (sumsOf s H)))
/-- The paths and totals of such a header. -/
def wayOf (s : Sid P A) (i : ℕ) (H : Header P A) : Way A :=
  ⟨fun l h => if l ∈ s.members ∧ l ≠ i then path D (Plan.lg s.m) ((rootOf H l).dropLast.map (leafDig D)) (s.members.idxOf h) ++
      [(rootOf H l).getLast?.elim 0 (D.leaf · 0)] else [],
    fun l => (c.totalAt s i H l).getD [], fun l => path D (Plan.lg s.m) (totalDigs D (sumsOf s H)) (s.members.idxOf l)⟩
/-- The map e sends the roots of each dealing of τ to their digests, and W gives its paths. -/
structure Closes (e : List (Leaf P A) → List (Leaf P A)) (W : Sid P A → ℕ → Header P A → Way A) : Prop where
  nil : e [] = []
  tree : ∀ s i H l, Dealt τ s i H → l ∈ s.members → l ≠ i → e (rootOf H l) = rootOn D s H.b i l (rootOf H l)
  sum : ∀ s i H, Dealt τ s i H → e (sumsOf s H) = sumOn D c s i H
  way : ∀ s i H, Dealt τ s i H → W s i H = wayOf D c s i H
variable {D c τ}
theorem sumsOf_mk {s : Sid P A} {i prev N ks sh} : sumsOf s (c.mkHeader s i prev N ks sh) =
    totals c (c.colW s i prev N (positionRoots c s i prev N ks sh)) s i prev N ks sh := by
  rw [sumsOf, List.getD_eq_getElem?_getD, roots_mkHeader, List.getElem?_append_right positionRoots_length.le,
    positionRoots_length, Nat.sub_self]
  rfl
theorem root_last (J : Inv c τ) {s i H l} (d : Dealt τ s i H) (hl : l ∈ s.members) (hi : l ≠ i) :
    (∃ k, (rootOf H l).getLast? = some (keyLeaf s H.b i l k)) ∧ (rootOf H l).length = s.m + 1 := by
  obtain ⟨⟨ks, sh, hw⟩, -⟩ := dealt_honest J d
  rw [hw.rootOf hl hi]
  exact ⟨⟨_, List.getLast?_concat⟩, by simp [mkRoot, Sid.m]⟩
theorem sums_last (J : Inv c τ) {s i H} (d : Dealt τ s i H) :
    (∃ l xs, (sumsOf s H).getLast? = some (totLeaf s H.b i l xs)) ∧ (sumsOf s H).length = s.m := by
  obtain ⟨⟨ks, sh, hw⟩, -⟩ := dealt_honest J d
  have e : sumsOf s H = _ := (congrArg (sumsOf s) hw.hd).trans sumsOf_mk
  rw [e, totals]
  refine ⟨?_, List.length_map ..⟩
  rw [List.getLast?_map, List.getLast?_eq_some_getLast (List.ne_nil_of_mem hw.mem), Option.map_some]
  split_ifs <;> exact ⟨_, _, rfl⟩
theorem close (J : Inv c τ) (once : ∀ s i H H', Dealt τ s i H → Dealt τ s i H' → H.b = H'.b → H = H') (D : Digs P A) :
    ∃ e, Function.Injective e ∧ Closes D c τ e (wayOf D c) := by
  let T (r r' : List (Leaf P A)) : Prop :=
    (∃ s i H l, Dealt τ s i H ∧ l ∈ s.members ∧ l ≠ i ∧ r = rootOf H l ∧ r' = rootOn D s H.b i l r) ∨
      ∃ s i H, Dealt τ s i H ∧ r = sumsOf s H ∧ r' = sumOn D c s i H
  have small {s i H l} (d : Dealt τ s i H) (hl : l ∈ s.members) : l ≤ 128 := by
    obtain ⟨⟨ks, sh, hw⟩, -⟩ := dealt_honest J d
    exact (members_bounds hl).2.trans (Basic.committeeOk_spec hw.ros).2.1.2
  have fn {r a b} (h : T r a) (h' : T r b) : a = b := by
    rcases h with ⟨s, i, H, l, d, hl, hi, rfl, rfl⟩ | ⟨s, i, H, d, rfl, rfl⟩ <;>
      rcases h' with ⟨s', i', H', l', d', hl', hi', e, rfl⟩ | ⟨s', i', H', d', e, rfl⟩
    · obtain ⟨⟨k, a⟩, -⟩ := root_last J d hl hi
      obtain ⟨⟨k', b⟩, -⟩ := root_last J d' hl' hi'
      rw [← e, a] at b
      simp only [keyLeaf, Option.some.injEq, Leaf.mk.injEq] at b
      obtain ⟨rfl, eb, rfl, rfl, -⟩ := b
      rw [eb]
    · obtain ⟨⟨k, a⟩, -⟩ := root_last J d hl hi
      obtain ⟨⟨k', _, b⟩, -⟩ := sums_last J d'
      rw [← e, a] at b
      simp [keyLeaf, totLeaf] at b
    · obtain ⟨⟨k, a⟩, -⟩ := root_last J d' hl' hi'
      obtain ⟨⟨k', _, b⟩, -⟩ := sums_last J d
      rw [e, a] at b
      simp [keyLeaf, totLeaf] at b
    · obtain ⟨⟨_, _, a⟩, -⟩ := sums_last J d
      obtain ⟨⟨_, _, b⟩, -⟩ := sums_last J d'
      rw [← e, a] at b
      simp only [totLeaf, Option.some.injEq, Leaf.mk.injEq] at b
      obtain ⟨rfl, eb, rfl, -⟩ := b
      rw [once _ _ _ _ d d' eb]
  have back {r r' a} (h : T r a) (h' : T r' a) : r = r' := by
    rcases h with ⟨s, i, H, l, d, hl, hi, rfl, rfl⟩ | ⟨s, i, H, d, rfl, rfl⟩ <;>
      rcases h' with ⟨s', i', H', l', d', hl', hi', rfl, e⟩ | ⟨s', i', H', d', rfl, e⟩ <;>
      simp only [rootOn, sumOn, root, List.cons.injEq, Leaf.mk.injEq, and_true] at e
    · obtain ⟨rfl, eb, rfl, rfl, -⟩ := e
      rw [once _ _ _ _ d d' eb]
    · have := small d hl
      have := e.2.2.2.1
      unfold sumName at this
      omega
    · have := small d' hl'
      have := e.2.2.2.1
      unfold sumName at this
      omega
    · obtain ⟨rfl, eb, rfl, -⟩ := e
      rw [once _ _ _ _ d d' eb]
  have one {r a} (h : T r a) : a.length = 1 ∧ r ≠ [] := by
    rcases h with ⟨s, i, H, l, d, hl, hi, rfl, rfl⟩ | ⟨s, i, H, d, rfl, rfl⟩
    · obtain ⟨⟨k, a⟩, -⟩ := root_last J d hl hi
      exact ⟨rfl, fun e => by simp [e] at a⟩
    · obtain ⟨⟨_, _, a⟩, -⟩ := sums_last J d
      exact ⟨rfl, fun e => by simp [e] at a⟩
  let e (r : List (Leaf P A)) := if h : ∃ a, T r a then h.choose else r ++ r
  have on {r a} (h : T r a) : e r = a := (dif_pos ⟨a, h⟩).trans (fn (Exists.choose_spec ⟨a, h⟩) h)
  have off {r} (h : ¬ ∃ a, T r a) : e r = r ++ r := dif_neg h
  refine ⟨e, fun r r' k => ?_, off fun ⟨_, h⟩ => (one h).2 rfl, fun s i H l d hl hi => on (.inl ⟨s, i, H, l, d, hl, hi, rfl, rfl⟩),
    fun s i H d => on (.inr ⟨s, i, H, d, rfl, rfl⟩), fun _ _ _ _ => rfl⟩
  by_cases h : ∃ a, T r a <;> by_cases h' : ∃ a, T r' a
  · obtain ⟨⟨a, h⟩, a', h'⟩ := And.intro h h'
    rw [on h, on h'] at k
    exact back h (k ▸ h')
  · obtain ⟨a, h⟩ := h
    have := congrArg List.length ((on h).symm.trans (k.trans (off h')))
    rw [(one h).1, List.length_append] at this
    omega
  · obtain ⟨a, h'⟩ := h'
    have := congrArg List.length ((on h').symm.trans (k.symm.trans (off h)))
    rw [(one h').1, List.length_append] at this
    omega
  · rw [off h, off h'] at k
    have := congrArg List.length k
    simp only [List.length_append] at this
    exact (List.append_inj k (by omega)).1
end Gyre.Async.Hashed.Sign
