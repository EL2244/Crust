import Refine.MoulinMajorityFull.Proof.CircuitAt
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog
variable {α : Type} {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog}

def sideBySide [Zero α] (l : List (Program Fp α)) : Program Fp (ℕ → α) := (fun l i => l.getD i 0) <$> beside l
def testsOf (n : ℕ) (L : List (List (Fp × Fp))) : Program Fp (ℕ → Fp) :=
  sideBySide ((L.map (mergeRounds n)).map ((fun l => (l.headD 0).1) <$> ·))
def coinTests (K : ℕ) (b p : ℕ → ℕ → Fp) : List (List (Fp × Fp)) := (List.range K).flatMap fun i => (List.range 15).map (coinSeg (b i) (p i))
def coinHots (K : ℕ) (b p : ℕ → ℕ → Fp) : List (Program Fp (ℕ → Fp)) :=
  (List.range K).flatMap fun i => [(coinGate (b i) (p i) 0).oneHot, (coinGate (b i) (p i) 1).oneHot]
def coinTie (b p : ℕ → ℕ → Fp) (lt : ℕ → Fp) (hot : ℕ → ℕ → Fp) (k : ℕ) : ℕ → Fp
  | 0 => coinGn (b (k / 2)) (after (15 * (k / 2)) lt) + (coinGate (b (k / 2)) (p (k / 2)) (k % 2)).val
  | j + 1 => hot k j
def coinsLast (K : ℕ) (b p : ℕ → ℕ → Fp) (lt : ℕ → Fp) (hot : ℕ → ℕ → Fp) : Program Fp (ℕ → Option (ℕ → Fp)) :=
  (revealBits (2 * K) fun k => lt (15 * (k / 2) + 13 + k % 2)).par (all (2 * K) fun k => maskedOpen true 121 [] (coinTie b p lt hot k)) >>= fun z =>
    pure fun i => if i < K then ([2 * i, 2 * i + 1].find? (z.1 · = 1)).map z.2 else none
theorem range_mul (n K : ℕ) (f : ℕ → α) :
    (List.range (n * K)).map f = (List.range K).flatMap fun i => (List.range n).map fun u => f (n * i + u) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Nat.mul_succ, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append]; simp [Function.comp_def]
theorem coins_eq (K : ℕ) (b : ℕ → ℕ → Fp) : noiseAndMasks K b = all K (fun i => MoulinMajority.paired 320 fun j => b i (pastNoise j)) >>= fun p =>
    (testsOf 5 (coinTests K b p)).par (sideBySide (coinHots K b p)) >>= fun z => coinsLast K b p z.1 z.2 := by
  unfold noiseAndMasks
  refine congrArg _ (funext fun p => ?_)
  dsimp only
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (funext fun z => ?_)
  · rw [all_eq, testsOf, sideBySide, range_mul, coinTests, List.map_map, List.map_flatMap]
    refine congrArg _ (congrArg _ (List.flatMap_congr fun i _ => ?_))
    rw [List.map_map]
    refine List.map_congr_left fun u hu => ?_
    have hu := List.mem_range.1 hu
    have e1 : (15 * i + u) / 15 = i := by omega
    have e2 : (15 * i + u) % 15 = u := by omega
    simp only [e1, e2, Function.comp, coinSeg]
    split
    · rfl
    · rw [show (2 * i + u - 13) % 2 = u - 13 by omega, show (2 * i + u - 13) / 2 = i by omega]; rfl
  · rw [all_eq, sideBySide, range_mul, coinHots]
    refine congrArg _ (congrArg _ (List.flatMap_congr fun i _ => ?_))
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      show (2 * i + 0) % 2 = 0 by omega, show (2 * i + 0) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
    rfl
  · refine congrArg₂ _ (congrArg _ (congrArg (all (2 * K) ·) (funext fun k => congrArg _ (funext fun j => ?_)))) rfl
    cases j <;> rfl
theorem steps_side [Zero α] {l l' : List (Program Fp α)} (h : Steps pts ys m m' l l') : Steps pts ys m m' [sideBySide l] [sideBySide l'] :=
  h.beside.map_one _
theorem steps_tests {n : ℕ} {L L' : List (List (Fp × Fp))} (h : Steps pts ys m m' (L.map (mergeRounds (n + 1))) (L'.map (mergeRounds n))) :
    Steps pts ys m m' [testsOf (n + 1) L] [testsOf n L'] := steps_side (h.map _)
theorem side_done [Zero α] (l : List α) : sideBySide (l.map done) = done fun i => l.getD i 0 := by rw [sideBySide, beside_done]; rfl
theorem side_sends [Zero α] {l : List (Program Fp α)} (h : ∀ p ∈ l, p.Live) (e : ∃ p ∈ l, p.Flies) : (sideBySide l).Flies :=
  (flies_map ..).2 ((live_beside h).2.2.1 e)
theorem tests_done (L : List (List (Fp × Fp))) : testsOf 0 L = done (resultOf L) := by
  rw [testsOf, List.map_map, show (((fun l : List (Fp × Fp) => (l.headD 0).1) <$> ·) ∘ mergeRounds 0) = done ∘ fun l => (l.headD 0).1 from rfl,
    ← List.map_map, side_done]
  refine congrArg _ (funext fun u => ?_)
  simp only [resultOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[u]? <;> rfl
theorem tests_sends {n : ℕ} {L : List (List (Fp × Fp))} (e : ∃ l ∈ L, 2 ≤ l.length) : (testsOf (n + 1) L).Flies := by
  obtain ⟨l, hl, e⟩ := e
  refine side_sends (fun p hp => ?_) ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hl), (flies_map ..).2 ?_⟩
  · simp only [List.mem_map] at hp
    obtain ⟨_, ⟨k, -, rfl⟩, rfl⟩ := hp
    exact (live_map ..).2 (rounds_facts n k).1
  · exact (((round_facts l).2.2.1.resolve_right fun h => by omega).bind _).1
theorem getD_parts {K n i u : ℕ} {f : ℕ → List α} (h : ∀ i < K, (f i).length = n) (hi : i < K) (hu : u < n) (d : α) :
    ((List.range K).flatMap f).getD (n * i + u) d = (f i).getD u d := by
  induction K with
  | zero => omega
  | succ K ih =>
    have len : ((List.range K).flatMap f).length = n * K := by
      rw [List.length_flatMap, List.map_congr_left (g := fun _ => n) fun j hj => h j (by have := List.mem_range.1 hj; omega)]; simp [mul_comm]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · rw [List.getD_append _ _ _ _ (len ▸ block_lt c hu), ih (fun j hj => h j (by omega)) c]
    · rw [List.getD_append_right _ _ _ _ (by omega), len]; simp
theorem steps_good {K : ℕ} {lt : ℕ → Fp} (h : Boards pts ys m m' ((List.range K).flatMap fun i => lanesOf none 2 0 0 0 fun k => lt (2 * i + k))) :
    Steps pts ys m m' [revealBits (2 * K) lt] [let y := below (2 * K) (after m.count ys)
      need (∀ i < 2 * K, y i = 0 ∨ y i = 1) >>= fun _ => pure y] :=
  (h.tell (P := []) (by rw [range_mul]; rfl)).bind trivial _
end Refine.MoulinMajorityFull.Circ
