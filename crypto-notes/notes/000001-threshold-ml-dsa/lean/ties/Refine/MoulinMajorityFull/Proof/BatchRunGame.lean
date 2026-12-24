import Refine.MoulinMajorityFull.Proof.BatchCrossAll
import Refine.MoulinMajorityFull.Proof.BatchFirst
import Refine.MoulinMajorityFull.Proof.BatchRounds
import Refine.MoulinMajorityFull.Proof.BatchRunGameBase
import Refine.MoulinMajorityFull.Proof.BatchTiesAll
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m₁ m₂ m₃ : Prog} {r : Row} {e : ℕ → Fp} {K : ℕ} {live : ℕ → ℕ}
variable {made p y : ℕ → ℕ → Fp} {L L' : ℕ → List (List (Fp × Fp))} {s s' : ℕ → ℕ → ℕ → Fp} {x : Tried}
theorem coins_sends5 (hK : 0 < K) {n T} : ((testsOf n T).par (sideBySide (coinHots K (coinBits e K) p))).Flies :=
  have f := side_rows (K := K) (f := fun i => [(coinGate (coinBits e K i) (p i) 0).oneHot, (coinGate (coinBits e K i) (p i) 1).oneHot]) hK fun i =>
    ⟨nofun, by simp [hot_sends]⟩
  flies_par (tests_live _) f.live (.inr f)
theorem coins_sends6 (hK : 0 < K) {n T} : ((testsOf n T).par (sideBySide (hotsAfter K s))).Flies :=
  have f := side_rows (K := K) (f := fun i => [hotAfter (s i 0), hotAfter (s i 1)]) hK fun i => ⟨nofun, by simp [hotAfter_sends]⟩
  flies_par (tests_live _) f.live (.inr f)
theorem coins_sends_late {n} (two : ∃ i < K, ∃ l ∈ L i, 2 ≤ l.length) : ((testsOf (n + 1) (rows K L)).par (sideBySide (hotsDone K s))).Flies := by
  obtain ⟨i, hi, l, hl, u⟩ := two
  obtain ⟨hot, eh, -⟩ := hots_done (K := K) s
  have f := tests_sends (n := n) (L := rows K L) ⟨l, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hl⟩, u⟩
  rw [eh]; exact flies_par f.live trivial (.inl f)
theorem all_live {α} [Zero α] {n} {f : ℕ → Program Fp α} (h : ∀ i, (f i).Live) : (all n f).Live :=
  side_live fun p hp => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp; exact h i
theorem last_sends {b lt hot} : (coinsLast K b p lt hot).Flies :=
  ((flies_par (p := revealBits _ _) trivial (all_live fun _ => by trivial) (.inl trivial)).bind _).1
theorem coins_zero : ∃ hot, coinsAt e K p 0 (rows K L) (hotsDone K s) = coinsLast K (coinBits e K) p (resultOf (rows K L)) hot ∧
    ∀ k < 2 * K, hot k = hotEnd (s (k / 2) (k % 2)) := by
  obtain ⟨hot, eh, q⟩ := hots_done (K := K) s
  exact ⟨hot, by rw [coinsAt, tests_done, eh]; rfl, q⟩
theorem sends5 {kept : ℕ → Fp} (hK : 0 < K / 4) : (stage5 r kept e K live made p).Flies :=
  stage_sends ((all_first hK _ fun _ => by trivial).1.bind _).1.live ((coins_sends5 (by omega)).bind _).1
theorem sends6 {kept : ℕ → Fp} (hK : 0 < K) : (stage6 r kept e K live p y L s).Flies :=
  stage_sends ((all_first hK _ fun _ => by trivial).1.bind _).1.live ((coins_sends6 hK).bind _).1
theorem sends_late {kept : ℕ → Fp} {n : ℕ} (two : ∃ i < K, ∃ l ∈ L i, 2 ≤ l.length) : (stageLate kept e K p x (n + 1) L s).Flies :=
  stage_sends trivial ((coins_sends_late two).bind _).1
theorem sends10 {kept : ℕ → Fp} : (stageLate kept e K p x 0 L s).Flies := by
  obtain ⟨hot, eh, -⟩ := coins_zero (e := e) (K := K) (p := p) (L := L) (s := s)
  exact stage_sends trivial (eh ▸ last_sends)
theorem slot_congr {x x' : ℕ → Fp} (h : ∀ g < 2816, x g = x' g) (k : ℕ) {b : ℕ} (hb : b < 11) : slot x b k = slot x' b k := by
  unfold slot
  rw [show (fun i : Fin 256 => x (256 * b + i)) = fun i : Fin 256 => x' (256 * b + i) from funext fun i => h _ (by have := i.isLt; omega)]
theorem rows_rounds (n : ℕ) (L : ℕ → List (List (Fp × Fp))) : ((List.range K).flatMap fun i => (L i).map (mergeRounds n)) = (rows K L).map (mergeRounds n) := by
  rw [rows, List.map_flatMap]
theorem steps5 (hK : 0 < K / 4)
    (h₁ : Boards pts ys m m₁ (((List.range (K / 4)).map fun b => (blockEnd (after (247808 * b) e) (made b)
      (fun i => liveAt (pts true) live (11264 * b + i)) : Program Fp (ℕ → Fp))).flatMap Program.first))
    (h₂ : Steps pts ys m₁ m₂ ((List.range K).flatMap fun i => ((List.range 15).map (coinSeg (coinBits e K i) (p i))).map (mergeRounds 5))
      ((List.range K).flatMap fun i => (L i).map (mergeRounds 4)))
    (h₃ : Steps pts ys m₂ m₃ ((List.range K).flatMap fun i => [(coinGate (coinBits e K i) (p i) 0).oneHot, (coinGate (coinBits e K i) (p i) 1).oneHot])
      ((List.range K).flatMap fun i => [hotAfter (s i 0), hotAfter (s i 1)])) :
    Steps pts ys m m₃ [stage5 r (pts true) e K live made p] [stage6 r (pts true) e K live p (shownAt ys m.count (K / 4) 11264) L s] := by
  rw [rows_rounds 5, rows_rounds] at h₂
  exact steps_stage ((steps_tells h₁).bind (all_first hK _ fun _ => by trivial).1 _)
    (steps_coins (steps_tests h₂) (steps_side h₃) (coins_sends5 (by omega))) ((coins_sends5 (by omega)).bind _).1
theorem steps6 {c : ℕ} {xb : ℕ → Ys → ℕ → Fp} {xm : Ys → ℕ → Fp} (hK : 0 < K) (h4 : K % 4 = 0)
    (hb : ∀ b < K / 4, ∀ i < 11264, xb b ys i = liveAt (pts true) live (11264 * b + i) + ys (c + 11264 * b + i))
    (hm : ∀ k < 256, ∀ b < 11, xm ys (11 * k + b) = slot (after (5632 * K) (pts true)) b (255 - k))
    (h₁ : Steps pts ys m m₁ ((List.range K).map fun i => maskedOpen true 256 (crossPairs r xb xm ys i) 0)
      ((List.range K).map fun i => .done (below 256 fun t => pts true (m.taken true + 256 * i + t) + ys (m.count + 256 * i + t))))
    (h₂ : Steps pts ys m₁ m₂ ((List.range K).flatMap fun i => (L i).map (mergeRounds 4)) ((List.range K).flatMap fun i => (L' i).map (mergeRounds 3)))
    (h₃ : Steps pts ys m₂ m₃ ((List.range K).flatMap fun i => [hotAfter (s i 0), hotAfter (s i 1)])
      ((List.range K).flatMap fun i => [.done (hotEnd (s' i 0)), .done (hotEnd (s' i 1))])) :
    let y := shownAt ys c (K / 4) 11264
    Steps pts ys m m₃ [stage6 r (pts true) e K live p y L s]
      [stageLate (pts true) e K p (shownOf y, nxOf (pts true) live y, keptAt pts ys (m.taken true) m.count K 256) 3 L' s'] := by
  intro y
  rw [rows_rounds, rows_rounds] at h₂
  have a := steps_all h₁
  rw [all_done, all_congr (g := fun i => maskedOpen true 256 ((List.range 11).map fun b => (fun k => scaleOf r b • slot (nxOf (pts true) live y i) b k,
    fun k => slot (after (5632 * K) (pts true)) b (255 - k))) 0) fun i hi => masked_pairs (fun k hk => ?_) fun _ _ => rfl] at a
  · exact steps_stage (a.bind (all_first hK _ fun _ => by trivial).1 _) (steps_coins (steps_tests h₂) (steps_side h₃) (coins_sends6 hK))
      ((coins_sends6 hK).bind _).1
  rw [crossPairs, List.map_map, List.map_map]
  refine List.map_congr_left fun b mb => ?_
  have mb := List.mem_range.1 mb
  simp only [Function.comp, hm k hk b mb]
  refine Prod.ext (congrArg (scaleOf r b • ·) (slot_congr (fun g g1 => ?_) k mb)) rfl
  rw [hb _ (by omega) _ (by omega), liveAt, show (11264 * (i / 4) + (2816 * (i % 4) + g)) / 2816 = i by omega,
    show (11264 * (i / 4) + (2816 * (i % 4) + g)) % 2816 = g by omega]
  simp only [nxOf, shownOf, y, shownAt, below, after, if_pos g1, if_pos (show i / 4 < K / 4 by omega),
    if_pos (show 2816 * (i % 4) + g < 11264 by omega), smul_eq_mul, mul_one]
theorem steps_late {kept : ℕ → Fp} {n : ℕ} (two : ∃ i < K, ∃ l ∈ L i, 2 ≤ l.length)
    (h : Steps pts ys m m₁ ((List.range K).flatMap fun i => (L i).map (mergeRounds (n + 1))) ((List.range K).flatMap fun i => (L' i).map (mergeRounds n))) :
    Steps pts ys m m₁ [stageLate kept e K p x (n + 1) L s] [stageLate kept e K p x n L' s] := by
  rw [rows_rounds, rows_rounds] at h
  obtain ⟨hot, eh, -⟩ := hots_done (K := K) s
  refine steps_stage ((boards_nil m).steps_done x) (steps_coins (steps_tests h) ?_ (coins_sends_late two)) ((coins_sends_late two).bind _).1
  rw [eh]; exact (boards_nil m₁).steps_done hot
theorem steps10 {kept : ℕ → Fp} {P : ℕ → Ys → ℕ → Fp} {M : ℕ → Ys → List (List (Fp × Fp))} {S : ℕ → ℕ → Ys → ℕ → Fp}
    (len : ∀ i < K, (M i ys).length = 15)
    (h₁ : Boards pts ys m m₁ ((List.range K).flatMap fun i => lanesOf none 2 0 0 0 fun k => resultOf (M i ys) (13 + k)))
    (h₂ : Steps pts ys m₁ m₂ ((List.range (2 * K)).map (tieProg (coinBits e K) P M S ys)) ((List.range (2 * K)).map (tieDone pts m₁ ys))) :
    Steps pts ys m m₂ [stageLate kept e K (P · ys) x 0 (M · ys) fun i k => S i k ys]
      [stageEnd kept K x (below (2 * K) (after m.count ys)) (keptAt pts ys (m₁.taken true) m₁.count (2 * K) 121)] := by
  obtain ⟨hot, eh, q⟩ := coins_zero (e := e) (K := K) (p := (P · ys)) (L := (M · ys)) (s := fun i k => S i k ys)
  have res (i) (hi : i < K) (u) (hu : u < 15) : resultOf (rows K (M · ys)) (15 * i + u) = resultOf (M i ys) u := by
    rw [resultOf, rows, getD_parts len hi hu]; rfl
  have g := steps_good (K := K) (lt := fun k => resultOf (rows K (M · ys)) (15 * (k / 2) + 13 + k % 2)) (pts := pts) (ys := ys) (m := m) (m' := m₁) (by
    rw [flatMap_range_congr K _ (fun i => lanesOf none 2 0 0 0 fun k => resultOf (M i ys) (13 + k)) fun i hi => ?_]
    · exact h₁
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.1 hk
    beta_reduce
    rw [show (2 * i + k) / 2 = i by omega, show (2 * i + k) % 2 = k by omega, add_assoc, res i hi _ (by omega)])
  have a := steps_all h₂
  rw [show tieDone pts m₁ ys = fun j => done (below 121 fun t => pts true (m₁.taken true + 121 * j + t) + ys (m₁.count + 121 * j + t)) from rfl, all_done,
    all_congr (f := tieProg (coinBits e K) P M S ys) (g := fun k => maskedOpen true 121 [] (coinTie (coinBits e K) (P · ys) (resultOf (rows K (M · ys))) hot k)) fun k hk =>
      masked_pairs (fun _ _ => rfl) fun j _ => ?_] at a
  · have f : (coinsLast K (coinBits e K) (P · ys) (resultOf (rows K (M · ys))) hot).Flies := last_sends
    have := steps_stage (kept := kept) (K := K) ((boards_nil m).steps_done x)
      ((g.par a).bind (flies_par trivial (all_live fun _ => by trivial) (.inl trivial))
        fun z => pure fun i => if i < K then ([2 * i, 2 * i + 1].find? (z.1 · = 1)).map z.2 else none) f
    rw [stageLate, eh]
    convert this using 2
    · rfl
    unfold stageEnd need
    dsimp only
    split_ifs <;> rfl
  cases j with
  | succ j => simp only [tieVals, coinTie, q k hk]
  | zero =>
    simp only [tieVals, coinTie, coinGn, after]
    rw [sum_congr rfl fun u hu => by rw [← res (k / 2) (by omega) u (by have := mem_range.1 hu; omega)]]
theorem rounds_shown {G : Setup} (S₀ : Finset (Party G)) (k : KeyInfo) (K : ℕ) {j : ℕ} (hj : j < 6) : let t : MoulinMajority.Task G := .batch S₀ k K
    t.rounds.getD (5 + j - 1) [] = [.sum t.dealers [(false, [3168, 629, 75, 30, 15, 244].getD j 0 * K)]] := by
  interval_cases j <;> rfl
def lens2 : List ℕ := List.replicate 13 12 ++ List.replicate 2 11
def halve (l : List ℕ) : List ℕ := l.map fun n => (n + 1) / 2
theorem sizes : sizeOf lens2 = 163 ∧ sizeOf (halve lens2) = 75 ∧ sizeOf (halve (halve lens2)) = 30 ∧ sizeOf (halve (halve (halve lens2))) = 15 ∧
    halve (halve (halve (halve lens2))) = List.replicate 15 1 := by decide
end Refine.MoulinMajorityFull.Batch
