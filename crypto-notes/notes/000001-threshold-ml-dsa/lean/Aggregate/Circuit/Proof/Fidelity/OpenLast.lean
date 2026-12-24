import Aggregate.Circuit.Proof.Fidelity.OpenAlg
open Aggregate.Iop.Inner

open Finset

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Field E] [Algebra K E]

noncomputable def walked (cm : ℕ → K) (R : Run E) (q₀ : ℕ) (fld : ℕ → ℕ) (g u i : E) (q : ℕ → E) : E :=
  (List.range R.code.queries).foldl (fun a j => g * a +
    (∏ b ∈ range R.code.n, (q b + algebraMap K E (cm (R.code.pos j (fld (q₀ + j)) >>> b))) +
      i * R.y (R.code.pos j (fld (q₀ + j))))) u

theorem walked_last (cm : ℕ → K) (R : Run E) (q₀ : ℕ) (fld : ℕ → ℕ) (g u i : E) (q : ℕ → E) :
    g ^ 2 * walked cm R q₀ fld g u i q = g ^ (2 + R.code.queries) * u +
      terms cm R.code (q₀ + R.code.queries) q₀ fld g q + i * rowsClaim R (q₀ + R.code.queries) q₀ fld g := by
  simpa [walked] using set_sum cm R (q₀ + R.code.queries) q₀ fld g u i q le_rfl

theorem walked_first (cm : ℕ → K) (R : Run E) (n : ℕ) (fld : ℕ → ℕ) (g i : E) (q : ℕ → E) :
    g ^ (2 + n) * walked cm R 0 fld g 0 i q =
      terms cm R.code (R.code.queries + n) 0 fld g q + i * rowsClaim R (R.code.queries + n) 0 fld g := by
  simpa [walked] using set_sum cm R (R.code.queries + n) 0 fld g 0 i q (by omega)

noncomputable def next (s : E × ((ℕ → E) → E)) (ms : List (E × E × E)) (size tot : ℕ) (pt : ℕ → E)
    (z v g : E) (y : ℕ → E) (c : Code) : Run E :=
  ⟨after ms (s.1 + g * v), fun r => s.2 (Open.mix size r pt) + oodTerm tot z g (Open.mix size r pt), y, c⟩

theorem listing_last (two : (2 : E) = 0) (cm : ℕ → K) (R G : Run E) (yA yB : ℕ → E) (cA cB : Code)
    (ptA ptB ptC q : ℕ → E) (fld0 fld1 fld2 : ℕ → ℕ) (ms0 ms1 ms2 : List (E × E × E))
    (zA zj zC z0 v0 z1 v1 g0 g1 g2 gv x igv id a0 a1 a2 : E) (hA : cA.n = G.code.n)
    (hs : cB.n ≤ cA.n) (hm : cA.n ≤ R.code.n) :
    let B := Open.mix cB.n ptC ptB
    let A := Open.mix cA.n B ptA
    let RA := next (afterQueries cm R none zA fld0 g0) ms0 cA.n R.code.n ptA z0 v0 g0 yA cA
    let RB := next (afterQueries cm RA (some G) zj fld1 g1) ms1 cB.n (cA.n + 1) ptB z1 v1 g1 yB cB
    (∀ b < R.code.n, A b * q b = 1 + A b) → B cA.n * x = 1 + B cA.n → igv * gv = 1 → id * (gv * x) = 1 →
    (ms0.map (·.2.2)).prod * ∏ b ∈ range cA.n, A b = ∏ b ∈ range R.code.n, A b →
    (ms1.map (·.2.2)).prod * ∏ b ∈ range cB.n, A b = (∏ b ∈ range cA.n, A b) * B cA.n →
    (ms2.map (·.2.2)).prod = ∏ b ∈ range cB.n, A b →
    a0 = (gv * x * (walked cm R 0 fld0 g0 0 id q * g0 +
      ∏ b ∈ range R.code.n, (q b + z0 ^ 2 ^ (R.code.n - 1 - b))) + v0) * g0 →
    a1 = (gv * (walked cm G cA.queries fld1 g1 (walked cm RA 0 fld1 g1 0 id q * x) igv q * g1 +
      ∏ b ∈ range (cA.n + 1), ((if b < cA.n then q b else x) + z1 ^ 2 ^ (cA.n + 1 - 1 - b))) + v1) * g1 →
    a2 = gv * (walked cm RB 0 fld2 g2 0 igv q * g2) * g2 →
    (R.w A * (1 + B cA.n) + G.w B * zj * B cA.n) * gv =
      after ms2 (after ms1 (after ms0 (R.h + a0) + (a1 + zj * G.h)) + a2) →
    (afterQueries cm RB none zC fld2 g2).2 ptC * gv = after ms2 (afterQueries cm RB none zC fld2 g2).1 := by
  intro B A RA RB hq hx hi hd p0 p1 p2 ha0 ha1 ha2 hf
  have eB : ∀ b < cA.n, B b = A b := fun b hb => by simp only [A, Open.mix, if_pos hb]
  have eC : ∀ b < cB.n, ptC b = A b := fun b hb => by
    rw [← eB b (hb.trans_le hs)]; simp only [B, Open.mix, if_pos hb]
  have qB : ∀ b < cA.n, B b * q b = 1 + B b := fun b hb => by rw [eB b hb]; exact hq b (hb.trans_le hm)
  have qC : ∀ b < cB.n, ptC b * q b = 1 + ptC b := fun b hb => by
    rw [eC b hb]; exact hq b ((hb.trans_le hs).trans_le hm)
  have PB : ∏ b ∈ range cA.n, B b = ∏ b ∈ range cA.n, A b := prod_congr rfl fun b hb => eB b (mem_range.1 hb)
  have PC : ∏ b ∈ range cB.n, ptC b = ∏ b ∈ range cB.n, A b :=
    prod_congr rfl fun b hb => eC b (mem_range.1 hb)
  have w0 := walked_first cm R 0 fld0 g0 id q
  have wA := walked_first cm RA G.code.queries fld1 g1 id q
  have w1 := walked_last cm G cA.queries fld1 g1 (walked cm RA 0 fld1 g1 0 id q * x) igv q
  have wB := walked_first cm RB 0 fld2 g2 igv q
  have r0 := rowsTerm_split cm R.code R.code.queries 0 fld0 g0 A q hq
  have rA := rowsTerm_split cm cA (cA.queries + G.code.queries) 0 fld1 g1 B q qB
  have r1 := rowsTerm_split cm G.code (cA.queries + G.code.queries) cA.queries fld1 g1 B q (hA ▸ qB)
  have rB := rowsTerm_split cm cB cB.queries 0 fld2 g2 ptC q qC
  have o0 := prod_split R.code.n A q (fun b => z0 ^ 2 ^ (R.code.n - 1 - b)) hq
  have o1 := prod_split (cA.n + 1) B (fun b => if b < cA.n then q b else x)
    (fun b => z1 ^ 2 ^ (cA.n + 1 - 1 - b)) fun b hb => by
      split_ifs with h
      · exact qB b h
      · rw [show b = cA.n by omega, hx]
  rw [prod_range_succ B, PB] at o1
  rw [← hA, PB] at r1
  rw [PB] at rA
  rw [PC] at rB
  have key := last_equation two ms0 ms1 ms2 R.h G.h zj v0 v1 g0 g1 gv x (B cA.n) (R.w A) (G.w B)
    (rowsClaim R R.code.queries 0 fld0 g0) (rowsClaim RA (cA.queries + G.code.queries) 0 fld1 g1)
    (rowsClaim G (cA.queries + G.code.queries) cA.queries fld1 g1) (rowsClaim RB cB.queries 0 fld2 g2)
    (terms cm R.code R.code.queries 0 fld0 g0 q) (terms cm cA (cA.queries + G.code.queries) 0 fld1 g1 q)
    (terms cm G.code (cA.queries + G.code.queries) cA.queries fld1 g1 q) (terms cm cB cB.queries 0 fld2 g2 q)
    (∏ b ∈ range R.code.n, (q b + z0 ^ 2 ^ (R.code.n - 1 - b)))
    (∏ b ∈ range (cA.n + 1), ((if b < cA.n then q b else x) + z1 ^ 2 ^ (cA.n + 1 - 1 - b)))
    a0 a1 a2 _ _ _ hx p0 p1 p2
    (by rw [ha0]; simp only [add_zero] at w0
        linear_combination gv * x * w0 + rowsClaim R R.code.queries 0 fld0 g0 * hd)
    (by rw [ha1]
        change _ = terms cm cA (cA.queries + G.code.queries) 0 fld1 g1 q +
          id * rowsClaim RA (cA.queries + G.code.queries) 0 fld1 g1 at wA
        linear_combination gv * w1 + gv * x * wA +
          rowsClaim RA (cA.queries + G.code.queries) 0 fld1 g1 * hd +
          rowsClaim G (cA.queries + G.code.queries) cA.queries fld1 g1 * hi)
    (by rw [ha2]
        change g2 ^ 2 * _ = terms cm cB cB.queries 0 fld2 g2 q + igv * rowsClaim RB cB.queries 0 fld2 g2 at wB
        linear_combination gv * wB + rowsClaim RB cB.queries 0 fld2 g2 * hi) hf
  change ((1 + B cA.n) * (R.w A + rowsTerm cm R.code R.code.queries 0 fld0 g0 A + oodTerm R.code.n z0 g0 A +
      rowsTerm cm cA (cA.queries + G.code.queries) 0 fld1 g1 B) +
      B cA.n * (zj * G.w B + rowsTerm cm G.code (cA.queries + G.code.queries) cA.queries fld1 g1 B) +
      oodTerm (cA.n + 1) z1 g1 B + rowsTerm cm cB cB.queries 0 fld2 g2 ptC) * gv = _
  rw [oodTerm, oodTerm, o0, o1, r0, rA, r1, rB]
  exact key

end Aggregate.Iop.Fidelity.Opening
