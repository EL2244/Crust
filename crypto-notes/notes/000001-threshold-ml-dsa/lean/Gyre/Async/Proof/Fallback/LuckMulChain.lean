import Gyre.Async.Proof.Fallback.LuckMulCore
import Gyre.Async.Proof.Fallback.LuckVec
import Gyre.Async.Proof.Signing.LuckAgree
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Luck Gyre.Async.Whole Gyre.Async.Whole.Chain
variable {L : Type} [Field L] [Algebra Fq L]

def uptoM (y : MulCall (V L)) : List (MulCall (V L)) := preM y ++ [y]
theorem uptoM_calls {y : MulCall (V L)} (hy : isM y) : ∀ z ∈ uptoM y, isM z := fun z hz => by
  rcases List.mem_append.1 hz with hz | hz
  · unfold preM at hz
    split_ifs at hz
    · cases hz
    · obtain rfl := List.mem_singleton.1 hz
      exact Nat.zero_le _
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact Nat.zero_le _
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Nat.zero_le _
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
        exact (List.length_take_le' ..).trans hy
  · obtain rfl := List.mem_singleton.1 hz
    exact hy
theorem uptoM_before {y : MulCall (V L)} {j z} (hz : (uptoM y)[j]? = some z) : ∀ u ∈ preM z, u ∈ (uptoM y).take j := by
  intro u hu
  rcases get_last hz with ⟨hj, h⟩ | ⟨rfl, rfl⟩
  swap
  · rwa [uptoM, List.take_left]
  rw [uptoM, List.take_append_of_le_length hj.le]
  obtain ⟨s, ds, st, i, n, dg, hs, ts, v⟩ := y
  simp only [preM] at hj h ⊢
  split_ifs at hj h ⊢
  · cases hj
  · obtain rfl : j = 0 := by simpa using hj
    obtain rfl := Option.some.inj h
    simp [preM] at hu
  · rcases j with _ | _ | j
    · obtain rfl := Option.some.inj h
      simp [preM] at hu
    · obtain rfl := Option.some.inj h
      simpa [preM] using hu
    · have hj' : j < (v.length - 1) / 2 := by simpa [roundsM] using hj
      have e : (roundsM s ds st i hs ts v)[j]? = some (callM s ds st i hs ts (v.take (2 * j + 2)) 2) := by
        simp [roundsM, hj']
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ, e] at h
      obtain rfl := Option.some.inj h
      have e2 : roundsM s ds st i hs ts (v.take (2 * j + 2)) = (roundsM s ds st i hs ts v).take j := by
        unfold roundsM
        rw [← List.map_take, List.take_range, min_eq_left hj'.le, List.length_take, min_eq_left (by omega),
          show (2 * j + 2 - 1) / 2 = j by omega]
        exact List.map_congr_left fun b hb => by
          rw [List.take_take, min_eq_left (by have := List.mem_range.1 hb; omega)]
      simpa only [preM, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, e2, List.take_succ_cons] using hu

variable (p : Setup L) (s : Sid ℕ (V L)) (ds : List (Stmts ℕ (V L))) (st : Step) (j : ℕ)
def topM (pf : Proof ℕ (V L)) : MulCall (V L) :=
  if pf.masked.length ≤ 58 then callM s ds st j (p.veiled s j pf.hashes) pf.ts pf.masked 3
  else callM s ds st j (p.veiled s j pf.hashes) pf.ts (pf.masked.take 58) 2
theorem isM_topM (pf : Proof ℕ (V L)) : isM (topM p s ds st j pf) := by
  unfold topM
  split_ifs with h
  · exact h
  · exact List.length_take_le ..
theorem upto_topM (pf : Proof ℕ (V L)) : uptoM (topM p s ds st j pf) =
    callM s ds st j (p.veiled s j pf.hashes) [] [] 0 :: callM s ds st j (p.veiled s j pf.hashes) pf.ts [] 1 ::
      tailX (callM s ds st j (p.veiled s j pf.hashes) pf.ts · 2) (callM s ds st j (p.veiled s j pf.hashes) pf.ts · 3) pf.masked := by
  by_cases h : pf.masked.length ≤ 58
  · simp [uptoM, preM, topM, tailX, rndsX, roundsM, h, List.take_of_length_le h]
  · simp [uptoM, preM, topM, tailX, rndsX, roundsM, h]

end Gyre.Async.Base.Luck
