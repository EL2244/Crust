import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Task
open Moulin
noncomputable section
namespace MoulinMajority
open Finset Shared.Games Moulin.Proof
variable {S : Type}

def needC (p : Prop) [Decidable p] : Program S Unit := if p then pure () else .fail
theorem need_eq (p : Prop) [Decidable p] : (need p : Program S Unit) = needC p := by
  unfold need needC; by_cases h : p <;> simp [h]

variable [AddCommGroup S] [Module Fp S] [One S]
def Num.segmentsC (x : Num S) (k : ℕ) : List (S × S) := (List.range x.g).reverse.map fun i =>
  let on (f : ℕ → Bool) := onDigit (fun d => if f d then 1 else 0) (x.bits (2 * i)) (x.bits (2 * i + 1)) (x.pairs i)
  (on fun d => decide (d < k / 4 ^ i % 4), on fun d => decide (d = k / 4 ^ i % 4))
theorem segments_eq (x : Num S) (k : ℕ) : x.segments k = x.segmentsC k := by
  simp only [Num.segments, Num.segmentsC, decide_eq_true_eq]
  congr!
def Num.lessC (x : Num S) (k : ℕ) : Program S S := (fun l => (l.headD 0).1) <$> mergeRounds 5 (x.segmentsC k)
theorem less_eq (x : Num S) (k : ℕ) : x.less k = x.lessC k := by
  unfold Num.less Num.lessC; rw [segments_eq]

def goodC (n : ℕ) (lt : ℕ → S) : Program S (ℕ → Fp) := do
  let y ← reveal n [] lt; needC (∀ i < n, y i = 0 ∨ y i = 1); pure y
omit [Module Fp S] [One S] in
theorem good_eq (n : ℕ) (lt : ℕ → S) : revealBits n lt = goodC n lt := by
  unfold revealBits goodC; simp only [need_eq]

def coinsC (K : ℕ) (b : ℕ → ℕ → S) : Program S (ℕ → Option (ℕ → S)) := do
  let p ← all K fun i => paired 320 fun j => b i (if j < 552 then j else j + 124)
  let gate (k : ℕ) : Num S := ⟨22, after (676 + 44 * (k % 2)) (b (k / 2)), after (276 + 22 * (k % 2)) (p (k / 2))⟩
  let test (n : ℕ) := let i := n / 15; let u := n % 15
    if u < 13 then Num.lessC ⟨23, after (46 * min u 11) (b i), after (23 * min u 11) (p i)⟩ (th (.ofNat 13 u))
    else (gate (2 * i + u - 13)).lessC P
  let (lt, hot) ← (all (15 * K) test).par (all (2 * K) fun k => (gate k).oneHot)
  let gn (i : ℕ) : S := ∑ u ∈ range 13, (2 : Fp) ^ (31 + min u 11) • lt (15 * i + u) +
    ∑ j ∈ range 124, (2 : Fp) ^ (j % 31) • b i (552 + j)
  let (y, tied) ← (goodC (2 * K) fun k => lt (15 * (k / 2) + 13 + k % 2)).par
    (all (2 * K) fun k => maskedOpen true 121 [] fun | 0 => gn (k / 2) + (gate k).val | j + 1 => hot k j)
  pure fun i => if i < K then ([2 * i, 2 * i + 1].find? (y · = 1)).map tied else none

theorem coins_eq (K : ℕ) (b : ℕ → ℕ → S) : noiseAndMasks K b = coinsC K b := by
  unfold noiseAndMasks coinsC; simp only [good_eq, less_eq]; rfl

def batchingC (r : Row) (kept e : ℕ → S) (K : ℕ) (live : ℕ → ℕ) : Program S (Outputs S) := do
  let cx (i : ℕ) := after (2816 * live i) kept; let m := after (5632 * K) kept
  let tries : Program S _ := do
    let y ← all (K / 4) fun b => nonceBlock (after (247808 * b) e) fun g => cx (4 * b + g / 2816) (g % 2816)
    let shown (i : ℕ) := below 2816 (after (2816 * (i % 4)) (y (i / 4)))
    let nx (i : ℕ) := below 2816 fun g => cx i g + shown i g • (1 : S)
    let u ← all K fun i => maskedOpen true 256
      ((List.range 11).map fun b => (fun k => scaleOf r b • slot (nx i) b k, fun k => slot m b (255 - k))) 0
    pure (shown, nx, u)
  let ((shown, nx, u), coin) ← tries.par (coinsC K fun i j => bit (e (61952 * K + 764 * i + j)))
  pure ⟨fun i => (coin i).map fun _ => shown i, fun
    | .keyMask => below 2816 m | .nonce i => (coin i).elim 0 fun _ => nx i | .cross i => (coin i).elim 0 fun _ => u i
    | .noise i => (coin i).getD 0 | _ => 0⟩
theorem batching_eq (r : Row) (kept e : ℕ → S) (K : ℕ) (live : ℕ → ℕ) :
    batchProgram r kept e K live = batchingC r kept e K live := by
  unfold batchProgram batchingC; simp only [coins_eq]; rfl

def keyTestC (r : Row) (c : ℕ → Num S) (x : ℕ → S) : Program S (ℕ → S) := do
  let o ← reveal 2 [] fun i => x i + (c i).val
  let cap (i : ℕ) : ℕ := if i = 0 then r.cap0 else r.cap1
  let l ← all 4 fun n => (fun l j => l.getD j 0) <$> mergeRounds 4 ((c (n / 2)).segmentsC
    (if n % 2 = 0 then (o (n / 2)).val + 1 else (o (n / 2) - cap (n / 2)).val))
  maskedOpen true 2 [(fun i => (l (2 * i) 0).2, fun i => (l (2 * i) 1).1), (fun i => -(l (2 * i + 1) 0).2, fun i => (l (2 * i + 1) 1).1)]
    fun i => (l (2 * i) 0).1 - (l (2 * i + 1) 0).1 + if (o i).val < cap i then 1 else 0
theorem keyTest_eq (r : Row) (c : ℕ → Num S) (x : ℕ → S) : keyTest r c x = keyTestC r c x := by
  unfold keyTest keyTestC; simp only [segments_eq]

def tritsC (n : ℕ) (a : ℕ → S) : Program S (ℕ → S) := do
  let sq ← mulShared n a a
  let y ← reveal n [(a, sq)] 0
  needC (∀ i < n, y i ≠ 0)
  pure <| below n fun i => (omega - omega ^ 2)⁻¹ • ((cubeRoot (y i))⁻¹ • a i - (cubeRoot (y i))⁻¹ ^ 2 • sq i)
omit [One S] in
theorem trits_eq (n : ℕ) (a : ℕ → S) : trits n a = tritsC n a := by
  unfold trits tritsC; simp only [need_eq]
def makingC (r : Row) (kept e : ℕ → S) : Program S (Outputs S) := do
  let b (i : ℕ) := bit (e i)
  let keyed : Program S _ := do
    let t ← tritsC 5632 (after 33 kept)
    let s (i : ℕ) : S := (3 : Fp) • t (2 * i) + t (2 * i + 1)
    (maskedOpen true 4352 [] fun i => if i < 2816 then s i else ∑ j ∈ range 20, (2 : Fp) ^ j • b (20 * (i - 2816) + j)).par (gram r s)
  let gates : Program S (ℕ → (ℕ → S) × Fp) := all 6 fun c => do
    let p ← paired 22 (after (30720 + 44 * c) b)
    let lt ← Num.lessC ⟨22, after (30720 + 44 * c) b, p⟩ P
    pure (p, (← goodC 1 fun _ => lt) 0)
  let ((tied, gm, x1), gates) ← keyed.par gates
  let found := (List.range 6).filter fun c => (gates c).2 = 1
  needC (2 ≤ found.length)
  let bits ← keyTestC r (fun i => let c := found.getD i 0; ⟨22, after (30720 + 44 * c) b, (gates c).1⟩)
    fun i => if i = 0 then ((r.sc1 : Fp) ^ 2)⁻¹ • gm 0 else x1
  pure ⟨fun _ => none, fun
    | .key => fun i => if i < 2816 then tied i else gm (i - 2816) | .quotient => after 2816 tied | .testBits => bits
    | .tieMask => below 21 kept | .seedCoin => below 12 (after 21 kept) | _ => 0⟩
attribute [local irreducible] tritsC in
theorem making_eq (r : Row) (kept e : ℕ → S) : keygenProgram r kept e = makingC r kept e := by
  unfold keygenProgram makingC; simp only [good_eq, need_eq, less_eq, keyTest_eq, trits_eq]; rfl
end MoulinMajority
