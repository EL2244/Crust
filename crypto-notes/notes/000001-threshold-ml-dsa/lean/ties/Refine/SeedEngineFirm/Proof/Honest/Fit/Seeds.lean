import Refine.SeedEngineFirm.Proof.Honest.Fit.Keeps
import Refine.SeedEngine.Proof.Honest.Curve
import Refine.SeedEngine.Proof.Keys.Keyed
import Refine.SeedEngine.Proof.Draw.Base
/-! # Points from the seeds of one set-up -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Fit
open Aeneas Aeneas.Std Rust seed_engine Finset Polynomial Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
open Common (Bytes)
open _root_.SeedEngine (Interp.zeros Interp.eval_zeros Interp.natDegree_zeros Interp.prod_self)
variable {t : keys.Terms} {setup : Bytes} {seed : ℕ → Bytes} {A l : ℕ} {k : ℕ → keys.Keys} {R : Type}

theorem setupsAgree : SetupsAgree := fun t setup seed k h A hA => ⟨hA, fun j hj => by
  obtain ⟨a, b, c, d⟩ := h.fit j (members_lt hA hj)
  exact ⟨⟨keysServe_holds.1 _ ⟨by rw [← a.plain]; exact a, by simp [Marked, a.plain], by simp [a.plain]⟩, a.sets⟩, b, c, d, h.seeds j (members_lt hA hj)⟩⟩

/-- All sets of f holders. -/
def allSets (t : keys.Terms) : Finset ℕ := (range (2 ^ t.n.val)).filter fun U => #(members U) = t.f.val
theorem sum_sets [AddCommMonoid R] (t : keys.Terms) (B : ℕ) (g : ℕ → R) :
    ((sets t.n.val t.f.val B).map g).sum = ∑ U ∈ allSets t, if U &&& B = 0 then g U else 0 := by
  rw [← List.sum_toFinset _ ((sets_sorted ..).imp ne_of_lt), ← sum_filter]
  exact sum_congr (by ext U; simp [mem_sets, allSets, and_assoc]) fun _ _ => rfl
theorem and_pow {U j : ℕ} : U &&& 2 ^ j = 0 ↔ ¬ U.testBit j := by
  rw [Nat.and_two_pow]
  cases U.testBit j <;> simp
/-- The sum of a holder runs over the sets without it. -/
theorem held_sum [AddCommMonoid R] (O : OneSetup t setup seed A k) (hl : l ∈ members A) (g : ℕ → Bytes → R) :
    ∑ i ∈ range (k l).sets.val.length, g (nats (k l).sets.val)[i]! (keyList (k l).seeds)[i]! =
      ∑ U ∈ allSets t, if U.testBit l then 0 else g U (seed U) := by
  obtain ⟨hk, e1, e2, -, hs⟩ := O.2 l hl
  have e : nats (k l).sets.val = sets t.n.val t.f.val (2 ^ l) := by rw [hk.2, e1, e2]
  calc _ = ((nats (k l).sets.val).map fun U => g U (seed U)).sum := by
        rw [Draw.sum_map_range, nats_length]
        refine sum_congr rfl fun i hi => ?_
        have hi : i < (nats (k l).sets.val).length := by simpa using hi
        rw [hs, getElem!_pos (List.map seed _) _ (by simpa using hi), List.getElem_map, ← getElem!_pos (nats (k l).sets.val) i hi]
    _ = _ := by simp only [e, sum_sets, and_pow, ite_not]

variable [CommRing R] {x : ℕ → R} {a : R}
/-- The sum of the pieces times the polynomials of their sets. -/
def spread (t : keys.Terms) (x : ℕ → R) (a : R) (p : ℕ → R) : R[X] := ∑ U ∈ allSets t, Interp.zeros x a (members U) * C (p U)
theorem spread_degree (p : ℕ → R) : (spread t x a p).natDegree ≤ t.f.val :=
  natDegree_sum_le_of_forall_le _ _ fun _ hU => (natDegree_mul_C_le _ _).trans ((Interp.natDegree_zeros ..).trans (mem_filter.1 hU).2.le)
theorem spread_eval (p : ℕ → R) (j : ℕ) : (spread t x a p).eval (x j) = ∑ U ∈ allSets t, phi x a U j * p U := by
  simp only [spread, eval_finsetSum, eval_mul, eval_C, Interp.eval_zeros, phi]
theorem spread_slot (h : ∀ u < t.n.val, IsUnit (a - x u)) (p : ℕ → R) : (spread t x a p).eval a = ∑ U ∈ allSets t, p U := by
  simp only [spread, eval_finsetSum, eval_mul, eval_C, Interp.eval_zeros]
  exact sum_congr rfl fun U hU => by
    rw [Interp.prod_self _ _ _ fun u hu => h u (members_lt (mem_range.1 (mem_filter.1 hU).1) hu), one_mul]
theorem phi_zero {U j : ℕ} (h : j ∈ members U) : phi x a U j = 0 := prod_eq_zero h (by rw [sub_self, zero_mul])
/-- The point of a holder is the value of this polynomial. -/
theorem held_point (O : OneSetup t setup seed A k) (hl : l ∈ members A) (g : ℕ → Bytes → R) :
    ∑ i ∈ range (k l).sets.val.length, phi x a (nats (k l).sets.val)[i]! l * g (nats (k l).sets.val)[i]! (keyList (k l).seeds)[i]! =
      (spread t x a fun U => g U (seed U)).eval (x l) := by
  rw [held_sum O hl fun U s => phi x a U l * g U s, spread_eval]
  refine sum_congr rfl fun U _ => ?_
  split
  · rw [phi_zero (mem_members.2 ⟨(mem_members.1 hl).1, ‹_›⟩), zero_mul]
  · rfl

theorem keysShared : KeysShared := fun t setup seed A k kid O B hB => by
  have piece (l) (hl : l ∈ members A) (w : ℕ → K) : overMissing (k l) kid B w = ∑ i ∈ range (k l).sets.val.length, w (nats (k l).sets.val)[i]! *
      (fun U s => if U &&& B = 0 then keyPiece setup kid s U B else 0) (nats (k l).sets.val)[i]! (keyList (k l).seeds)[i]! := by
    simp only [overMissing, sum_filter, mul_ite, mul_zero, (O.2 l hl).2.2.2.1]
  refine ⟨?_, fun l hl b => congrArg kBytes ?_⟩
  · rcases (members A).eq_empty_or_nonempty with e | ⟨j, hj⟩
    · exact ⟨C _, by simp, eval_C, by simp [e]⟩
    have h : Valid t := (O.2 j hj).2.1 ▸ (O.2 j hj).1.1.valid
    refine ⟨_, spread_degree (x := pointE (degreeOf t)) (a := 0) fun U => if U &&& B = 0 then keyPiece setup kid (seed U) U B else 0, ?_, fun l hl => ?_⟩
    · rw [spread_slot fun u hu => by simpa [slotE] using slotE_apart h (s := 0) h.2.2.2.2.1 hu, wholeKey, sum_sets]
    · simp only [keyPoint, piece l hl, (O.2 l hl).2.1, (O.2 l hl).2.2.1]
      exact (held_point O hl fun U s => if U &&& B = 0 then keyPiece setup kid s U B else 0).symm
  · rw [piece l hl, held_sum O hl fun U s => 1 * if U &&& B = 0 then keyPiece setup kid s U B else 0, wholeKey, sum_sets]
    refine sum_congr rfl fun U _ => ?_
    split
    · rename_i c
      rw [if_neg fun e => by simpa [c, b] using congrArg (·.testBit l) e]
    · rw [one_mul]

/-- Fresh vectors lie on polynomials, which are zero at each holder that lies in all sets of the family. -/
theorem fresh_fit (aes) (h : Valid t) (O : OneSetup t setup seed A k) (label nm) (F : ℕ → Prop) (asks : List (program.Ring × ℕ)) (i : ℕ)
    (hs : Served asks[i]!.1) (S : ℕ) (y : ℕ → Vec) (hy : ∀ l ∈ members S, l ∈ members A ∧ y l = freshOf aes (k l) label nm F asks i ∨
      (∀ U, F U → U.testBit l) ∧ y l = .zero (widened asks[i]!.1) asks[i]!.2) : Lie t (widened asks[i]!.1) asks[i]!.2 S y := by
  obtain ⟨R, _, ⟨V⟩⟩ := exists_view h (viewed_wide hs)
  refine (V.lie' ..).2 fun c hc => ?_
  let m := degreeOf t
  let cl := unitClass asks[i]!.1
  let first := perBlock cl * cl * classRange + ∑ e ∈ range i with unitClass asks[e]!.1 = cl, rowUnits m asks[e]!.1 asks[e]!.2 (decide (cl < 3))
  let g (U : ℕ) (s : Bytes) : R := if F U then (V.val (rowOf m asks[i]!.1 asks[i]!.2 (decide (cl < 3)) fun u =>
    unitAt aes t.long (Mldsa.read (prf s label (setup ++ le 4 U ++ nm)) 0 64) cl (first + u))).getD c 0 else 0
  refine ⟨_, spread_degree (x := V.x) (a := V.ρ (slotAt t 0)) fun U => g U (seed U), fun l hl => ?_⟩
  rcases hy l hl with ⟨hA, e⟩ | ⟨hF, e⟩
  · obtain ⟨-, e1, e2, e3, -⟩ := O.2 l hA
    rw [← held_point O hA g]
    simp only [e, freshOf, if_neg (show ¬ asks[i]!.2 = 0 by omega), V.lane hc, sum_filter, e1, e2, V.phis, streamKey, e3, g, mul_ite, mul_zero,
      first, cl, m, View.x]
  · simp only [e, V.lane_zero, spread_eval]
    refine sum_eq_zero fun U _ => ?_
    by_cases c : F U
    · rw [phi_zero (mem_members.2 ⟨(mem_members.1 hl).1, hF U c⟩), zero_mul]
    · simp only [g, if_neg c, mul_zero]

theorem veilsFit : VeilsFit := fun aes t setup seed A k h O j hj g => by
  refine ⟨fun asks i _ hs => fresh_fit aes h O _ _ _ asks i hs A _ fun l hl => .inl ⟨hl, rfl⟩, fun rings i hi hs => ?_⟩
  have e : (rings.map (·, 1))[i]! = (rings[i]!, 1) := by simp [hi]
  have := fresh_fit aes h O "seed-engine/firm-veil" (digest "seed-engine/firm-veil-name" (le 1 j ++ g)) (·.testBit j) (rings.map (·, 1)) i
    (by rwa [e]) (A ||| 2 ^ j) (fun l => if l = j then .zero (widened rings[i]!) 1 else veilOf aes (k l) j g rings i) fun l hl => ?_
  · rwa [e] at this
  by_cases c : l = j
  · exact .inr ⟨fun U b => c ▸ b, by rw [if_pos c, e]⟩
  · rw [members_or, members_pow (by have := (sizes h).1; omega)] at hl
    exact .inl ⟨by simpa [c] using hl, if_neg c⟩

end Refine.SeedEngineFirm.Honest.Fit
