import Refine.PingoHelped.Proof.Keys.Relay
import Refine.PingoHelped.Proof.Sums
import Refine.PingoHelped.Proof.Rounds
import Refine.PingoHelped.Proof.ThenKeys
import Common.Ladder.Proof.Ring
/-! # The record holds the image of the sum of all pieces -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)

open Refine.Pingo.Witness (Eats) in
theorem forwards : Forwards := by
  intro x g n hn h
  have h2 : 2 ≤ n ∧ n < 5 := by simp at hn; omega
  have h (j) : (g j).length = [64, 64, 64 + x.part, 64, 4627][n]! := by rw [h]; simp at hn; rcases hn with rfl | rfl <;> simp
  let m := (range x.row.N).map g
  have lm : m.length = x.row.N := by simp [m]
  have e := (Eats.need (e := .Refused) (And.intro lm h2.2)).bind0 (f := fun _ => (range x.row.N).mapM
      (fun i => Kg.sorted x n m[i]! i) >>= fun y => pure ((range x.row.N).map fun j => y.flatMap (·.1) ++ y.flatMap (·.2[j]!)))
    (Eats.mapM0 _ (fun i => (g i, (range x.row.N).map fun _ => [])) fun i hi => by
      rw [getElem!_pos m i (by simpa [lm] using hi)]
      simp only [m, List.getElem_map, List.getElem_range]
      refine Eats.within ((Eats.take (h i)).bind1 (Eats.mapM0 _ (fun _ => []) fun j _ => ?_).last)
      rw [if_neg (by omega)]; exact .pure _).last []
  refine e.trans ?_
  congr 3
  refine List.map_congr_left fun j hj => ?_
  have hj : j < x.row.N := by simpa using hj
  simp [List.flatMap_map, hj]
theorem image_sum (x : Plan) (rho : Bytes) (l : List ℕ) (f : ℕ → Pair) (c) :
    (l.map fun j => Run.imageOf x rho (f j) c).sum = Run.imageOf x rho (l.map f).sum c := by
  unfold Run.imageOf
  generalize (if x.line.stock then 1 else (1024 : Fq)⁻¹) = w
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, Common.Ladder.image_zero, smul_zero]; rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Common.Ladder.image_add, smul_add]; rfl
theorem carrier_bit {x : Plan} (h : x.Valid) {y} (hy : y ∈ x.pieces) : y.1.testBit y.2 := by
  have s := h.small
  obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.1 hy
  have g := List.getElem_mem hm
  have lt : (if x.line.kind = 0 then m % x.widest else 0) < (members x.holders[m]).length := by
    split
    · rename_i c
      have : x.holders[m] ∈ lex (range x.row.N) x.widest := by generalize x.holders[m] = G at g; rwa [Plan.holders, if_pos c] at g
      exact (Nat.mod_lt _ s.level.1).trans_eq ((mem_lex_iff (s.row.2.2.1.trans (by norm_num)) ..).1 this).2.symm
    · exact (s.holders.2.2 _ g).2.1
  dsimp only
  rw [getElem!_pos (members x.holders[m]) _ lt]
  exact (mem_members.1 (List.getElem_mem lt)).2
theorem joins : Joins := by
  intro C x s m y sid did coins k hv hp hk ag j hj r hr
  obtain ⟨u, w, sh⟩ := Rd.shared hp
  have root (i) (hi : i < x.row.N) (G : ℕ) (hG : G.testBit i) : (y i).1.1.k.root G = k.root G := by
    obtain ⟨-, -, -, -, -, e6, -, e8, -, -⟩ := sh i hi
    exact root_same (k := { k with i }) (k' := (y i).1.1.k) (e8.trans hk.symm) e6 (ag i hi).1 (ag i hi).2.2 G hG
  have car (i) (hi : i < x.row.N) : (y i).1.1.k.carried = ({ k with i } : Keyed).carried := by
    obtain ⟨-, -, -, -, -, e6, -, e8, -, -⟩ := sh i hi
    unfold Keyed.carried
    rw [e8, e6, show ({ k with i } : Keyed).x = x from hk]
    refine congrArg _ (List.map_congr_left fun p hp' => ?_)
    obtain ⟨a, b⟩ := List.mem_filter.1 hp'
    have bit : p.1.testBit i := by have := carrier_bit hv a; rwa [of_decide_eq_true b] at this
    rw [(piece_same (k := { k with i }) (k' := (y i).1.1.k) (e8.trans hk.symm) e6 (ag i hi).1 (ag i hi).2.1 (ag i hi).2.2 p.1 bit).2]
    subst hk; rfl
  obtain ⟨z, e, ⟨er, rg⟩, -, ht⟩ := cancels C x s m y sid did coins hp (fun a ha b hb => by
    rw [root a ha _ (by simp [Nat.testBit_or]), root b hb _ (by simp [Nat.testBit_or]), Nat.or_comm]) j hj r hr
  refine ⟨z, e, ⟨er, rg⟩, fun c => ?_⟩
  have rho (i) (hi : i < x.row.N) : (y i).1.1.rho = z.rho := by
    rw [er, (sh i hi).2.2.2.2.2.2.2.2.1, (sh j hj).2.2.2.2.2.2.2.2.1]
  have tot := (sums k (hk ▸ hv)).1
  simp only [hk] at tot
  rw [ht c, List.map_congr_left (g := fun i => Run.imageOf x z.rho ({ k with i } : Keyed).carried c) fun i hi => by
    rw [rho i (List.mem_range.1 hi), car i (List.mem_range.1 hi)], image_sum]
  subst hk
  rw [(sums k hv).1]

end Refine.PingoHelped
