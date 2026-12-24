import Refine.Frazil.Statement.Options
import Refine.Frazil.Proof.Garble.Facts
import Refine.SeedEngine.Proof.Relay.Codes
/-! # First parts and rests open -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Common (Bytes)
open Refine.Mldsa (read)

namespace Opens
theorem under_get (t : Tape) (x : Bytes) (i : ℕ) : (under t x)[i]? = x[i]?.map fun y => .ofNat 256 (y.val ^^^ (t i).val) := by
  by_cases h : i < x.length
  · simp [under, xorBytes, Refine.Mldsa.read, h]
  · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by simpa using h)]; rfl
theorem under_take (t : Tape) (x : Bytes) (n : ℕ) : under t (x.take n) = (under t x).take n :=
  List.ext_getElem? fun i => by
    simp only [under_get, List.getElem?_take]
    split <;> rfl
/-- Bytes from place n on read no earlier byte. -/
theorem under_drop (t : Tape) {x y : Bytes} {n : ℕ} (h : x.drop n = y.drop n) : (under t x).drop n = (under t y).drop n :=
  List.ext_getElem? fun i => by
    have := congrArg (·[i]?) h
    simp only [List.getElem?_drop] at this
    simp only [List.getElem?_drop, under_get, this]
theorem parts (t u : Tape) (terms z : Bytes) : let body := under t (terms ++ under u (List.replicate 8 0 ++ z)); let n := terms.length
    let head := under t (body.take (n + 8))
    head.take n = terms ∧ under u (head.drop n) = List.replicate 8 0 ∧
      (under u ((under t (List.replicate (n + 8) 0 ++ body.drop (n + 8))).drop n)).drop 8 = z := by
  intro body n head
  have e : head = terms ++ under u (List.replicate 8 0) := by
    simp only [head, body, n, under_take, under_under, List.take_length_add_append]
    rw [← under_take, List.take_left' (by simp)]
  refine ⟨by rw [e, List.take_left' rfl], by rw [e, List.drop_left' rfl, under_under], ?_⟩
  have a : (under t (List.replicate (n + 8) 0 ++ body.drop (n + 8))).drop (n + 8) = (under u (List.replicate 8 0 ++ z)).drop 8 := by
    rw [under_drop t (y := body) (List.drop_left' (by simp)), under_under, List.drop_length_add_append]
  rw [under_drop u (y := under u (List.replicate 8 0 ++ z)) (by rw [List.drop_drop, a]), under_under, List.drop_left' (by simp)]
end Opens

theorem opens_hold : Opens := by
  intro s o f a terms reject accept p j y i head ix len d pos hi
  have kit : f.positions[i]!.2 = o.kitAt i := by
    rw [pos, Opened.kitAt, getElem!_pos o.positions i hi, getElem!_pos _ i (by simpa using hi), List.getElem_map]
  have := Opens.parts (oracle "frazil/body" (o.d ++ le 1 i ++ o.chain))
    (oracle "frazil/lock" (o.d ++ le 1 i ++ le 1 j ++ lockKey (Guarded p) (o.kitAt i) accept)) terms
    (pack 23 ((List.range (bundles p)).map fun t =>
      (respond (lanes p) (laneWeight p · j) (lanePoints (working s)) ((nats a.packed.val)[·]!) (o.challenge i) t).val))
  simp only [head, y, Opened.sealed, ix, if_true, Live.unlocked, d, kit, headBytes, ← len, wrapped, locked]
  exact ⟨this.1, this.2.1, _, rfl, this.2.2⟩

end Refine.Frazil.Honest
