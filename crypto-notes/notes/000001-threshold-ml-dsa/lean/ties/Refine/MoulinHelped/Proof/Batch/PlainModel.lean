import Refine.MoulinHelped.Proof.Batch.Opens
open Moulin Moulin.Proof.Nonce MoulinHelped
/-! # The program of a plain batch, round by round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] (r : Row) (kept e : ℕ → S) (K : ℕ) (live : ℕ → ℕ)

/-- Half of a weighted sum of the first fourteen signs, and the count of ones among the next seven, at coordinate g. -/
def halfSum (w : Fin 14 → ℤ) (g : ℕ) : S := (2 : Fp)⁻¹ • ∑ i, (w i : Fp) • e (11264 * i + g)
def counted7 (g : ℕ) : S := ∑ i ∈ Ico 14 21, bit (e (11264 * i + g))
/-- The signs of block b, its candidates, and the candidate of attempt i. -/
def signsOf (b : ℕ) : ℕ → S := after (247808 * b) e
def cxOf (i : ℕ) : ℕ → S := after (2816 * live i) kept
def blockCx (b g : ℕ) : S := cxOf kept live (4 * b + g / 2816) (g % 2816)
def coinBits (i j : ℕ) : S := bit (e (61952 * K + 764 * i + j))
/-- The claims of the nonces in rounds 4, 5 and 6. -/
def madeClaims : List (Relation S) := (List.range (K / 4)).flatMap fun b =>
  claimList (some false) 11264 [(halfSum (signsOf e b) V, counted7 (signsOf e b))] 0
def mixedOf (e : ℕ → S) (made : ℕ → S) (g : ℕ) : S := ∑ h, (Hd (.ofNat _ g) h : Fp) • (halfSum e M h + made h)
def blockTell (made : ℕ → S) (b : ℕ) : Program S (ℕ → Fp) :=
  reveal 11264 [(after (11264 * 21) (signsOf e b), mixedOf (signsOf e b) made)] (-blockCx kept live b)
def nonceClaims (made : ℕ → ℕ → S) : List (Relation S) := (List.range (K / 4)).flatMap fun b =>
  claimList none 11264 [(after (11264 * 21) (signsOf e b), mixedOf (signsOf e b) (made b))] (-blockCx kept live b)
def shownIn (y : ℕ → ℕ → Fp) (i : ℕ) : ℕ → Fp := below 2816 (after (2816 * (i % 4)) (y (i / 4)))
def nonceOf (y : ℕ → ℕ → Fp) (i : ℕ) : ℕ → S := below 2816 fun g => cxOf kept live i g + shownIn y i g • (1 : S)
def corrPairs (y : ℕ → ℕ → Fp) (i : ℕ) : Pairs S := (List.range 11).map fun b =>
  (fun k => scaleOf r b • slot (nonceOf kept live y i) b k, fun k => slot (after (5632 * K) kept) b (255 - k))
def corrClaims (y : ℕ → ℕ → Fp) : List (Relation S) := (List.range K).flatMap fun i => claimList (some true) 256 (corrPairs r kept K live y i) 0
/-- Pieces of m results. -/
def heldBy (n m : ℕ) (z : List (Fp × S)) (i : ℕ) : ℕ → S := if i < n then heldOf ((z.drop (m * i)).take m) else 0
def shownBy (n m : ℕ) (z : List (Fp × S)) (i : ℕ) : ℕ → Fp := if i < n then shownOf ((z.drop (m * i)).take m) else 0

abbrev Nonces (S : Type) := (ℕ → ℕ → Fp) × (ℕ → ℕ → S) × (ℕ → ℕ → S)
def nonces6 (y : ℕ → ℕ → Fp) : Program S (Nonces S) :=
  all K (fun i => maskedOpen true 256 (corrPairs r kept K live y i) 0) >>= fun u => pure (shownIn y, nonceOf kept live y, u)
def nonces5 (made : ℕ → ℕ → S) : Program S (Nonces S) := all (K / 4) (fun b => blockTell kept e live (made b) b) >>= nonces6 r kept K live
def nonces4 : Program S (Nonces S) :=
  all (K / 4) (fun b => nonceBlock (signsOf e b) (blockCx kept live b)) >>= nonces6 r kept K live
def outsOf (x : Nonces S) (coin : ℕ → Option (ℕ → S)) : Outputs S := ⟨fun i => (coin i).map fun _ => x.1 i, fun
  | .keyMask => below 2816 (after (5632 * K) kept) | .nonce i => (coin i).elim 0 fun _ => x.2.1 i | .cross i => (coin i).elim 0 fun _ => x.2.2 i
  | .noise i => (coin i).getD 0 | .macKeys => below (4 + 1284 * K) (after (6130 * K + 2816) kept) | _ => 0⟩
/-- The nonces beside the coins. -/
def beside (p : Program S (Nonces S)) (c : Program S (ℕ → Option (ℕ → S))) : Program S (Outputs S) :=
  p.par c >>= fun x => pure (outsOf kept K x.1 x.2)
theorem batching_eq : batchProgram r kept e K live = beside kept K (nonces4 r kept e K live) (noiseAndMasks K (coinBits e K)) := rfl

variable {K}
theorem madeClaims_length : (madeClaims e K).length = 11264 * (K / 4) := length_flatMap_same fun _ _ => by simp
theorem nonceClaims_length (made) : (nonceClaims kept e K live made).length = 11264 * (K / 4) := length_flatMap_same fun _ _ => by simp
theorem corrClaims_length (y) : (corrClaims r kept K live y).length = 256 * K := length_flatMap_same fun _ _ => by simp
theorem opens_nonces4 (hK : 4 ≤ K) : Unrolls (nonces4 r kept e K live) (madeClaims e K) fun z =>
    nonces5 r kept e K live (heldBy (K / 4) 11264 z) := by
  have h := opens_all_same (m := 11264) (n := K / 4) (by omega) (p := fun b => nonceBlock (signsOf e b) (blockCx kept live b))
    (k := fun b z => blockTell kept e live (heldOf z) b)
    (fun b _ => (opens_times 11264 (halfSum (signsOf e b) V) (counted7 (signsOf e b))).bind _) fun _ _ => claimList_length ..
  refine (h.bind _).congr fun z _ => ?_
  unfold nonces5
  exact congrArg (· >>= nonces6 r kept K live) (all_congr fun b hb => by simp only [heldBy, if_pos hb])
theorem opens_nonces5 (hK : 4 ≤ K) (made) : Unrolls (nonces5 r kept e K live made) (nonceClaims kept e K live made) fun z =>
    nonces6 r kept K live (shownBy (K / 4) 11264 z) := by
  have h := opens_all_same (m := 11264) (n := K / 4) (by omega) (p := fun b => blockTell kept e live (made b) b)
    (fun b _ => opens_tell 11264 _ _) fun _ _ => claimList_length ..
  refine (h.bind _).congr fun z _ => ?_
  rw [all_pure]; rfl
theorem opens_nonces6 (hK : 4 ≤ K) (y) : Unrolls (nonces6 r kept K live y) (corrClaims r kept K live y) fun z =>
    pure (shownIn y, nonceOf kept live y, heldBy K 256 z) := by
  have h := opens_all_same (m := 256) (n := K) (by omega) (p := fun i => maskedOpen true 256 (corrPairs r kept K live y i) 0)
    (fun i _ => opens_masked true 256 _ _) fun _ _ => claimList_length ..
  refine (h.bind _).congr fun z _ => ?_
  rw [all_pure]; rfl
variable {p : Program S (Nonces S)} {c : Program S (ℕ → Option (ℕ → S))} {a a' : List (Relation S)} {f g}
theorem opens_beside (h : Unrolls p a f) (h' : Unrolls c a' g) :
    Unrolls (beside kept K p c) (a ++ a') fun z => beside kept K (f (z.take a.length)) (g (z.drop a.length)) := (h.par h').bind _
theorem opens_beside_pure (x : Nonces S) (h' : Unrolls c a' g) :
    Unrolls (beside kept K (pure x) c) a' fun z => beside kept K (pure x) (g z) := (h'.pure_par x).bind _
theorem beside_pure (x : Nonces S) (y) : beside kept K (pure x) (pure y) = pure (outsOf kept K x y) := rfl
theorem beside_fail (x : Nonces S) : beside kept K (pure x) .fail = .fail := rfl
end Refine.Helped
