import KeyMoves.Witness.FanoTools
import KeyMoves.Witness.Instance

/-! # A control: the bare load on an own set-up

* `bare_on_own_shows_key`: `Realizes` fails if the bare load does not test that the set-up is whole.
* `bare_on_own_refused`: the step of the model refuses this load.

The committee has seven lines and `f = 2`, lines 6 and 7 are named, and the family is the Fano plane, of degree 3.
The model admits the kind *own*, and section 3 of proofs/key-moves-by-rows.md refuses it, so the control shows what the test guards once this kind is let in. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- With the test `kind = whole` this is the value of the model. -/
theorem barePointIf_whole {T : Sorts} (D : Design T) : barePointIf D (· = .whole) = State.barePoint D := rfl
/-- The steps of the model, but (L1) and (L2) run on each kind of set-up. -/
def bareAny (T : Sorts) (D : Design T) (C : Picks T) (k : ℕ → T.V) (x : Act T) (st : State T) : Step T := match x with
  | .bare p R su => do pure ([ofVec (← barePointIf D (fun _ => True) st p R su)], st)
  | .vouch p R su c => do
    let (K, j, G) ← st.member D p; let o ← barePointIf D (fun _ => True) st p R su
    guard (c.length = K.f + 1 ∧ poly c ((D.at p).pt j) = o)
    pure ([], st.sign D p [.claim K j .loaded (D.H (.bare (D.H (.genesis G)) K R su (c.headD 0) (D.H (.rest c.tail))))])
  | x => step D C k x st

namespace BareOnOwn
abbrev D := design [6, 7]
abbrev K := com 0 0 7
/-- A dealer deals the key. The adversary names the points of lines 6 and 7. -/
def birth : Birth T₀ := ⟨K, .whole, K.all, 0, [], true, [0, (3, 4), (8, 9)]⟩
/-- Genesis, a set-up on the Fano plane, and the named lines open their parts. The result holds both names and the seeds of line 2. -/
def course : Script T₀ (ℕ × ℕ × (Finset ℕ → Key T₀)) := do
  enterAll D K
  let G ← firstKey D birth 1 (5, 7)
  let z ← setUp D K .own K.all K.all
  let st ← look
  each (st.logs.wraps.filter fun w => st.Knows D w.stream) .unwrap
  pure (G.kid, z.su D, (← need ((st.place 2).setups (z.su D))).node)
def ran := course.run (world (bareAny T₀ D (picks D))) (·.1) 0 ({}, 0)
@[irreducible] def acts : List (Act T₀) := (ran.map (·.2.2)).getD []
@[irreducible] def names : ℕ × ℕ × (Finset ℕ → Key T₀) := (ran.map (·.1)).getD (0, 0, fun _ => .own 0)
/-- The members whose seeds line 2 holds. Each misses line 6 or line 7. -/
def held : List (Finset ℕ) := fano.filter (2 ∉ ·)
def last : List (Act T₀) := .bare 2 names.1 names.2.1 :: held.map fun U => .look (names.2.2 U) (.seed names.2.1 U (.shift names.1))
/-- The value at 0 through the point `v` of line 2 and the points of the named lines. -/
def keyFrom (v : F × F) : F × F := rings.through {2, 6, 7} (fun j => if j = 2 then v else poly birth.zero (rings.pt j)) 0
/-- The adversary takes the mask off the bare value of line 2, and compares the value at 0 with the key. -/
def test (os : List (List (Val T₀))) : Prop :=
  keyFrom (vec (os.headD []) + (List.zipWith (fun U o => rings.off U 2 • vec o) held os.tail).sum) = (5, 7)
abbrev Set (st : State T₀) (key : F × F) : Prop := Loads D st 2 names.1 names.2.1 2 .own fano names.2.2 (birth.point D (picks D) key 2) ∧
  ∀ U ∈ held, st.Knows D (names.2.2 U)

set_option maxRecDepth 100000 in
theorem facts : (∃ z ∈ quiet (world (bareAny T₀ D (picks D))) acts ({}, 0), Set z.1 (5, 7)) ∧
    (∃ z ∈ quiet (idealIn D (picks D) (bareAny T₀ D (picks D))) acts (({}, {}), 0), Set z.1.1 0) ∧
    (∀ o ∈ [Act.opensCoin, Act.weighs, Act.tests], acts.countP o = 0 ∧ last.countP o = 0) ∧
    keyFrom (birth.point D (picks D) (5, 7) 2) = (5, 7) ∧ keyFrom (birth.point D (picks D) 0 2) = 0 := by decide +kernel
theorem shown {st key} (h : Set st key) (t k) : ∃ os, Read (bareAny T₀ D (picks D) k) t st last os ∧
    (test os ↔ keyFrom (birth.point D (picks D) key 2) = (5, 7)) := by
  let r := piece D t names.1 names.2.1 names.2.2
  refine ⟨[ofVec (birth.point D (picks D) key 2 - (held.map fun U => rings.off U 2 • (r U).1.1).sum)] :: held.map fun U => [r U], .cons ⟨rfl, ?_⟩ ?_, ?_⟩
  · simp only [bareAny, val_bind, barePointIf_val (ok := fun _ => True) h.1 trivial, Option.bind_some, val_pure]; rfl
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun U hU => ⟨rfl, look_val (C := picks D) (k := k) (h.2 U hU)⟩
  · simp only [test, List.headD_cons, List.tail_cons, List.zipWith_map_right, List.zipWith_self]
    exact iff_of_eq (congrArg (keyFrom · = (5, 7)) (sub_add_cancel ..))
end BareOnOwn

open BareOnOwn in
/-- **The bare load needs a whole set-up.** Without this test one bare value shows the key on each table. Line 2 lies in the one member whose seed is hidden,
so the named lines hold all its seeds. They take the mask off, and have three points of degree 2. The written simulator runs on zeros and gives another
value. After the birth the environment makes acts of the network and of the named lines only. The theorem speaks of this simulator, one key and this family,
and of no other own set-up. -/
theorem bare_on_own_shows_key : ¬ RealizesIn bareAny := by
  obtain ⟨⟨z, e, h⟩, ⟨z', e', h'⟩, c, k₁, k₀⟩ := facts
  exact not_realizesIn_reads (design_ok [6, 7]) (picks_ok _) test c e e' (fun t => (shown h t z.2).imp fun _ a => ⟨a.1, a.2.2 k₁⟩)
    fun t => (shown h' t 0).imp fun _ a => ⟨a.1, fun x => absurd (k₀ ▸ a.2.1 x) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
open BareOnOwn in
/-- After the same acts the step of the model refuses the bare load, and it reads no entry of the table for this. -/
theorem bare_on_own_refused : ∃ z ∈ quiet (world (step D (picks D))) acts ({}, 0), BareOnOwn.Set z.1 (5, 7) ∧
    ∃ r ∈ still (world (step D (picks D)) (.bare 2 names.1 names.2.1) z), r.1.isNone := by decide +kernel

end KeyMoves.Witness
