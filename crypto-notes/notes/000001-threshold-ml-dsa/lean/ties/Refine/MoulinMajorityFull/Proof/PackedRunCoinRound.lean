import Refine.MoulinMajorityFull.Proof.CircuitCoin
import Refine.MoulinMajorityFull.Proof.CircuitSets
import Refine.MoulinMajorityFull.Proof.PackedGivenCalls
import Refine.MoulinMajorityFull.Proof.PackedRunCoinBlind
import Refine.MoulinMajorityFull.Proof.PackedRunCoinEach
import Refine.MoulinMajorityFull.Proof.SteerBase
import Rust.MoulinMajorityFull.Funs.Batch
open Moulin MoulinMajority
open moulin_majority_full.circuit moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m m' : Prog} {n k : ℕ} {x : circuit.Coin} {b : ℕ → Fp} {p : Ys → ℕ → Fp}
  {L : Ys → List (List (Fp × Fp))} {s : ℕ → Ys → ℕ → Fp}

structure CoinDue (n : ℕ) (m : Prog) (x : circuit.Coin) (b : ℕ → Fp) (p : Ys → ℕ → Fp) (L : Ys → List (List (Fp × Fp)))
    (s : ℕ → Ys → ℕ → Fp) : Prop where
  bits : ∃ B, CoinBits m x B b
  pairs : ∃ Q, CoinPairs m x Q p
  segs : if n = 6 then segsOf x.comparisons = [] else (segsOf x.comparisons).map (·.length) = lensAt (n - 7) ∧
    ∀ ys, m.SegsAt ys (segsOf x.comparisons) (L ys)
  sets : n ≠ 6 → CoinSets m x (if n = 7 then made1 else made2) s
theorem CoinAt.grows (h : CoinAt n m x b p L s) (g : m.Grows m' k) : CoinAt n m' x b p L s := by
  obtain ⟨B, hB⟩ := h.bits
  obtain ⟨Q, hQ, w⟩ := h.pairs
  refine ⟨⟨B, hB.grows g⟩, ⟨Q, hQ.grows g, hQ.has.ready g w⟩, ?_, fun e => ⟨fun k hk => ((h.sets e).1 k hk).grows g,
    fun k hk => ((h.sets e).2 k hk).grows ((h.sets e).1 k hk) g⟩⟩
  have := h.segs
  split
  · next e => rwa [if_pos e] at this
  · next e => rw [if_neg e] at this; exact ⟨this.1, fun ys => (this.2.1 ys).grows g, this.2.2.grows g⟩
def sizeAt (n : ℕ) : ℕ := [328, 163, 75, 30, 15].getD (n - 6) 0
def listsIn (n : ℕ) (b p : ℕ → Fp) (L : List (List (Fp × Fp))) : List (List (Fp × Fp)) :=
  if n = 6 then (List.range 15).map (coinSeg b p) else L
def Rounded (n : ℕ) (x : circuit.Coin) (m : Prog) (x' : circuit.Coin) (L' : Ys → List (List (Fp × Fp))) : Prop :=
  x' = { x with comparisons := x'.comparisons } ∧ (segsOf x'.comparisons).map (·.length) = lensAt (n - 6) ∧
    ∀ ys, m.SegsAt ys (segsOf x'.comparisons) (L' ys)
theorem one_round (h : Is c m) (f : m.Fine pts) (h6 : 6 ≤ n) (h10 : n ≤ 10) (hx : CoinAt n m x b p L s) {r : Usize} (hr : r.val + 5 = n)
    (t : m.PreTake false (sizeAt n)) (fit : m.Fits 2163) (hc : m.Spare 328) :
    Coin.level x c r ⦃ z => ∃ m' L', Went pts c m z.2 m' 2163 ∧ Moves m m' (sizeAt n) (sizeAt n) (sizeAt n) ∧
      Rounded n x m' z.1 L' ∧ ∀ ys, Steps pts ys m m' ((listsIn n b (p ys) (L ys)).map (mergeRounds (10 - n + 1))) ((L' ys).map (mergeRounds (10 - n))) ⦄ := by
  have sg := hx.segs
  by_cases e : n = 6
  · subst e
    obtain ⟨B, hB⟩ := hx.bits
    obtain ⟨Q, hQ, w⟩ := hx.pairs
    obtain rfl : r = 1#usize := by scalar_tac
    refine spec_mono (coin_round1_spec h f hB hQ w sg t fit hc) ?_
    rintro ⟨x', c'⟩ ⟨m', a1, a2, a3, a4, K', a5⟩
    exact ⟨m', K', a1, a2, ⟨a3, a4, fun ys => (a5 ys).1⟩, fun ys => (a5 ys).2 _⟩
  rw [if_neg e] at sg
  have sz : roundSize (segsOf x.comparisons) = sizeAt n ∧ roundRoom (segsOf x.comparisons) ≤ 2163 ∧ sizeAt n ≤ 328 := by
    have a : roundSize (segsOf x.comparisons) = ((lensAt (n - 7)).map joinCount).sum := by rw [roundSize, ← sg.1, List.map_map]; rfl
    have b : ((segsOf x.comparisons).map (·.length / 2)).sum = ((lensAt (n - 7)).map (· / 2)).sum := by rw [← sg.1, List.map_map]; rfl
    rw [roundRoom, a, b]
    obtain rfl | rfl | rfl | rfl : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    all_goals decide
  refine spec_mono (coin_round_spec h f r (by omega) sg.2.1 sg.2.2 (sz.1 ▸ t) (fit.mono sz.2.1) (sz.1 ▸ hc.mono sz.2.2)) ?_
  rintro ⟨x', c'⟩ ⟨m', a1, a2, a3, a4, K', a5⟩
  refine ⟨m', K', a1.mono sz.2.1, sz.1 ▸ a2, ⟨a3, ?_, fun ys => (a5 ys).1⟩, fun ys => by rw [listsIn, if_neg e]; exact (a5 ys).2 _⟩
  rw [a4, show n - 6 = n - 7 + 1 by omega, lensAt, ← sg.1, List.map_map]; rfl
def joinsAt (n : ℕ) : ℕ := if n = 6 then 24 else 210
def hotIn (n : ℕ) (b p : ℕ → Fp) (s : ℕ → ℕ → Fp) : List (MoulinMajority.Program Fp (ℕ → Fp)) :=
  if n = 6 then [(coinGate b p 0).oneHot, (coinGate b p 1).oneHot] else if n = 7 then [hotAfter (s 0), hotAfter (s 1)]
  else [.done (hotEnd (s 0)), .done (hotEnd (s 1))]
theorem one_joins (h : Is c m) (f : m.Fine pts) (h6 : n = 6 ∨ n = 7) {x₀ : circuit.Coin} (hx : CoinAt n m x₀ b p L s)
    (e : x = { x₀ with comparisons := x.comparisons }) {r : Usize} (hr : r.val + 5 = n)
    (t : m.PreTake false (joinsAt n)) (fit : m.Fits 840) (hc : m.Spare 210) :
    circuit.Coin.joins x c r ⦃ z => ∃ m' s', Went pts c m z.2 m' 840 ∧ Moves m m' (joinsAt n) (joinsAt n) (joinsAt n) ∧
      (z.1 = { x with sets := z.1.sets } ∧ CoinSets m' z.1 (if n = 6 then made1 else made2) s') ∧
      ∀ ys, Steps pts ys m m' (hotIn n b (p ys) (s · ys)) (hotIn (n + 1) b (p ys) (s' · ys)) ⦄ := by
  rcases h6 with rfl | rfl
  · obtain ⟨B, hB⟩ := hx.bits
    obtain ⟨Q, hQ, w⟩ := hx.pairs
    obtain rfl : r = 1#usize := by scalar_tac
    have hB' : CoinBits m x B b := by rw [e]; exact ⟨hB.numbers, hB.noise, hB.candidates, hB.has, hB.ready⟩
    have hQ' : CoinPairs m x Q p := by rw [e]; exact ⟨hQ.parts, hQ.has⟩
    refine spec_mono (joins1_spec h f hB' hQ' w t
      (fit.mono (by omega)) (hc.mono (by omega))) ?_
    rintro ⟨x', c'⟩ ⟨m', s', a1, a2, a3, a4, a5⟩
    exact ⟨m', s', a1.mono (by omega), a2, ⟨a3, a4⟩, a5⟩
  · obtain rfl : r = 2#usize := by scalar_tac
    have := hx.sets (by omega)
    refine spec_mono (joins2_spec (x := x) (s := s) h f (e ▸ this.1) (e ▸ this.2) t fit hc) ?_
    rintro ⟨x', c'⟩ ⟨m', s', a1, a2, a3, a4, a5⟩
    exact ⟨m', s', a1, a2, ⟨a3, a4⟩, a5⟩

variable {K : ℕ} {B : ℕ → ℕ → Fp} {P : ℕ → ℕ → Fp} {M : ℕ → List (List (Fp × Fp))} {Z : ℕ → ℕ → ℕ → Fp}
theorem coinsLeft_eq (h6 : 6 ≤ n) : coinsLeft K n B P M Z =
    coinsOn K B P (11 - n) (rowsOf K fun i => listsIn n (B i) (P i) (M i)) (rowsOf K fun i => hotIn n (B i) (P i) (Z i)) := by
  unfold coinsLeft listsIn hotIn
  split_ifs with a b <;> first | (subst a; rfl) | (subst b; rfl) | rfl
theorem rows_map {α β : Type} (g : α → β) (f : ℕ → List α) : (rowsOf K fun i => (f i).map g) = (rowsOf K f).map g := by
  rw [rowsOf, rowsOf, List.map_flatMap]
theorem hots_live : ∀ q ∈ rowsOf K fun i => hotIn n (B i) (P i) (Z i), q.Live ∧ Blind q := fun q hq => by
  obtain ⟨i, -, u⟩ := List.mem_flatMap.1 hq
  unfold hotIn at u
  split_ifs at u <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at u <;> rcases u with rfl | rfl <;>
    first | exact ⟨(hot_sends _).live, blind_hot _⟩ | exact ⟨(hotAfter_sends _).live, blind_hotAfter _⟩ | exact ⟨trivial, blind_done _⟩
theorem left_sends (hK : 0 < K) (h6 : 6 ≤ n) (h10 : n ≤ 10) (hM : n ≠ 6 → (M 0).map (·.length) = lensAt (n - 7)) :
    ((testsOf (10 - n + 1) (rowsOf K fun i => listsIn n (B i) (P i) (M i))).par
      (sideBySide (rowsOf K fun i => hotIn n (B i) (P i) (Z i)))).Flies := by
  refine flies_par (tests_live _) (side_live fun q hq => (hots_live q hq).1) ?_
  by_cases e : n = 6
  · subst e
    exact .inr (side_rows hK fun i => ⟨nofun, by simp [hotIn, hot_sends]⟩)
  obtain ⟨l, hl, u⟩ : ∃ l ∈ M 0, 2 ≤ l.length := by
    have : ∃ a ∈ lensAt (n - 7), 2 ≤ a := by
      obtain rfl | rfl | rfl | rfl : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
      all_goals decide
    rw [← hM e] at this
    obtain ⟨a, ha, u⟩ := this
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact ⟨l, hl, u⟩
  exact .inl (tests_sends ⟨l, List.mem_flatMap.2 ⟨0, List.mem_range.2 hK, by rw [listsIn, if_neg e]; exact hl⟩, u⟩)

theorem round_core (h : Is c m) (f : m.Fine pts) (h6 : 6 ≤ n) (h10 : n ≤ 10) (cs : Slice circuit.Coin) (hK : 0 < cs.val.length ∧ cs.val.length ≤ 16)
    {b : ℕ → ℕ → Fp} {p : ℕ → Ys → ℕ → Fp} {L : ℕ → Ys → List (List (Fp × Fp))} {s : ℕ → ℕ → Ys → ℕ → Fp}
    (hx : ∀ i (hi : i < cs.val.length), CoinAt n m cs.val[i] (b i) (p i) (L i) (s i)) {r : Usize} (hr : r.val + 5 = n) {a : ℕ}
    (ha : a = (sizeAt n + if n ≤ 7 then joinsAt n else 0) * cs.val.length) (t : m.PreTake false a) (fit : m.Fits (2 ^ 20))
    (hc : m.Spare (2 ^ 20)) :
    level c cs r ⦃ z => ∃ m', ∃ (L' : ℕ → Ys → List (List (Fp × Fp))) (s' : ℕ → ℕ → Ys → ℕ → Fp), Went pts c m z.1 m' (2 ^ 20) ∧ m.Takes m' a ∧ z.2.val.length = cs.val.length ∧
      (∀ i (hi : i < z.2.val.length), CoinDue (n + 1) m' z.2.val[i] (b i) (p i) (L' i) (s' i)) ∧
      ∀ ys, Blind (coinsLeft cs.val.length n b (p · ys) (L · ys) fun i k => s i k ys) ∧
        Steps pts ys m m' [coinsLeft cs.val.length n b (p · ys) (L · ys) fun i k => s i k ys]
          [coinsLeft cs.val.length (n + 1) b (p · ys) (L' · ys) fun i k => s' i k ys] ⦄ := by
  have sz : sizeAt n ≤ 328 ∧ joinsAt n ≤ 210 := by
    unfold joinsAt; refine ⟨?_, by split <;> omega⟩
    interval_cases n <;> decide
  have fl (ys : Ys) := left_sends (B := b) (P := (p · ys)) (M := (L · ys)) (Z := fun i k => s i k ys) hK.1 h6 h10 fun e => by
    have := (hx 0 hK.1).segs
    rw [if_neg e] at this
    rw [← this.1]
    exact List.ext_getElem (by simp [(this.2.1 ys).length_eq]) fun j h1 h2 => by
      simpa using (List.forall₂_iff_get.1 (this.2.1 ys)).2 j (by simpa using h2) (by simpa using h1) |>.length
  have bl (ys : Ys) : Blind (coinsLeft cs.val.length n b (p · ys) (L · ys) fun i k => s i k ys) := by
    rw [coinsLeft_eq h6, show 11 - n = 10 - n + 1 by omega]
    exact ((blind_tests _).par (blind_side fun q hq => (hots_live q hq).2)).sends (fl ys) _
  have due {m₁ m₂ : Prog} {k} {i} (hi : i < cs.val.length) {y y' : circuit.Coin} {L' s'} (g₁ : m.Grows m₁ k) {k'} (g₂ : m₁.Grows m₂ k')
      (hy : Rounded n cs.val[i] m₁ y L') (e : y' = { y with sets := y'.sets }) (hs : CoinSets m₂ y' (if n = 6 then made1 else made2) s') :
      CoinDue (n + 1) m₂ y' (b i) (p i) L' s' := by
    obtain ⟨B, hB⟩ := ((hx i hi).grows (g₁.trans g₂)).bits
    obtain ⟨Q, hQ, -⟩ := ((hx i hi).grows (g₁.trans g₂)).pairs
    refine ⟨⟨B, ?_⟩, ⟨Q, ?_⟩, ?_, fun _ => by simpa using hs⟩
    · rw [e, hy.1]; exact ⟨hB.numbers, hB.noise, hB.candidates, hB.has, hB.ready⟩
    · rw [e, hy.1]; exact ⟨hQ.parts, hQ.has⟩
    · rw [if_neg (by omega), e]; exact ⟨hy.2.1, fun ys => (hy.2.2 ys).grows g₂⟩
  have fin {m₁ m₂ : Prog} {L' : ℕ → Ys → List (List (Fp × Fp))} {s' : ℕ → ℕ → Ys → ℕ → Fp} (ys : Ys)
      (a1 : Steps pts ys m m₁ (rowsOf cs.val.length fun i => (listsIn n (b i) (p i ys) (L i ys)).map (mergeRounds (10 - n + 1)))
        (rowsOf cs.val.length fun i => (L' i ys).map (mergeRounds (10 - n))))
      (a2 : Steps pts ys m₁ m₂ [sideBySide (rowsOf cs.val.length fun i => hotIn n (b i) (p i ys) (s i · ys))]
        [sideBySide (rowsOf cs.val.length fun i => hotIn (n + 1) (b i) (p i ys) (s' i · ys))]) :
      Steps pts ys m m₂ [coinsLeft cs.val.length n b (p · ys) (L · ys) fun i k => s i k ys]
        [coinsLeft cs.val.length (n + 1) b (p · ys) (L' · ys) fun i k => s' i k ys] := by
    rw [rows_map, rows_map] at a1
    rw [coinsLeft_eq h6, coinsLeft_eq (by omega), show 11 - n = 10 - n + 1 by omega, show 11 - (n + 1) = 10 - n by omega]
    simp only [listsIn, if_neg (show n + 1 ≠ 6 by omega)]
    exact ((steps_tests a1).par a2).bind (fl ys) _
  have tk : m.taken false + a ≤ m.dealt false := t
  unfold level level_loop0 level_loop1
  refine spec_bind (each_coin (D := Ys → List (List (Fp × Fp))) id (fun _ c => c) (fun _ _ => rfl) (fun _ _ _ => rfl) c rfl
    (fun x c => Coin.level x c r) _ (fun _ _ _ _ _ e => by
      show level_loop0.body _ _ _ _ = _
      unfold level_loop0.body; simp only [e, bind_tc_ok]; rfl)
    (fun _ _ _ e => by
      show level_loop0.body _ _ _ _ = _
      unfold level_loop0.body; simp only [e, bind_tc_ok]; rfl) h f cs (sizeAt n) (sizeAt n) (sizeAt n) 2163
    (fun m i x d => ∀ hi : i < cs.val.length, Rounded n cs.val[i] m x d)
    (fun _ _ _ _ _ _ h g hi => ⟨(h hi).1, (h hi).2.1, fun ys => ((h hi).2.2 ys).grows g⟩)
    (fun i ys => (listsIn n (b i) (p i ys) (L i ys)).map (mergeRounds (10 - n + 1))) (fun d ys => (d ys).map (mergeRounds (10 - n)))
    (fun _ _ => True) trivial fun i hi c1 m1 _ w mv => ?_) ?_
  · have e1 : sizeAt n * i + sizeAt n ≤ a := by
      rw [ha, add_mul, ← Nat.mul_succ]; exact (Nat.mul_le_mul_left _ hi).trans (Nat.le_add_right _ _)
    have e2 : sizeAt n * i ≤ 328 * 16 := Nat.mul_le_mul sz.1 (by omega)
    refine spec_mono (one_round w.is w.fine h6 h10 ((hx i hi).grows w.grows) hr (by unfold PreTake; rw [mv.1, w.grows.same.2.2.1]; omega)
      (Fits.after (fit.mono (by omega)) w.grows) ⟨by have := hc.1; rw [mv.2.2.1]; omega, by have := hc.2; rw [mv.2.2.2]; omega⟩) ?_
    rintro z ⟨m', L', a1, a2, a3, a4⟩
    exact ⟨trivial, m', L', a1, a2, fun _ => a3, a4⟩
  rintro ⟨c1, cs1⟩ ⟨-, m1, L', w1, mv1, l1, d1, st1⟩
  dsimp only [id] at w1 l1 d1 ⊢
  split
  · next hr3 =>
    have h7 : n ≤ 7 := by scalar_tac
    rw [if_pos h7] at ha
    refine spec_mono (each_coin (D := ℕ → Ys → ℕ → Fp) id (fun _ c => c) (fun _ _ => rfl) (fun _ _ _ => rfl) c1 rfl
      (fun x c => circuit.Coin.joins x c r) _ (fun _ _ _ _ _ e => by
        show level_loop1.body _ _ _ _ = _
        unfold level_loop1.body; simp only [e, bind_tc_ok]; rfl)
      (fun _ _ _ e => by
        show level_loop1.body _ _ _ _ = _
        unfold level_loop1.body; simp only [e, bind_tc_ok]; rfl) w1.is w1.fine cs1 (joinsAt n) (joinsAt n) (joinsAt n) 840
      (fun m i x d => ∀ hi : i < cs1.val.length, x = { cs1.val[i] with sets := x.sets } ∧ CoinSets m x (if n = 6 then made1 else made2) d)
      (fun _ _ _ _ _ _ h g hi => ⟨(h hi).1, fun k hk => ((h hi).2 k hk).grows g⟩)
      (fun i ys => hotIn n (b i) (p i ys) (s i · ys)) (fun d ys => hotIn (n + 1) 0 0 (d · ys)) (fun _ _ => True) trivial
      fun i hi c2 m2 _ w mv => ?_) ?_
    · have hi' : i < cs.val.length := l1 ▸ hi
      have e1 : sizeAt n * cs.val.length + (joinsAt n * i + joinsAt n) ≤ a := by
        rw [ha, add_mul, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi') _
      have e2 : sizeAt n * cs.val.length ≤ 328 * 16 := Nat.mul_le_mul sz.1 (by omega)
      have e3 : joinsAt n * i ≤ 210 * 16 := Nat.mul_le_mul sz.2 (by omega)
      have g := w1.grows.trans w.grows
      refine spec_mono (one_joins w.is w.fine (by omega) ((hx i hi').grows g) (d1 i hi hi').1 hr
        (by unfold PreTake; rw [mv.1, mv1.1, g.same.2.2.1]; omega) (Fits.after (fit.mono (by omega)) g)
        ⟨by have := hc.1; rw [mv.2.2.1, mv1.2.2.1]; omega, by have := hc.2; rw [mv.2.2.2, mv1.2.2.2]; omega⟩) ?_
      rintro z ⟨m', s', a1, a2, a3, a4⟩
      refine ⟨trivial, m', s', a1, a2, fun _ => a3, fun ys => ?_⟩
      simpa only [hotIn, if_neg (show n + 1 ≠ 6 by omega)] using a4 ys
    rintro ⟨c2, cs2⟩ ⟨-, m2, s', w2, mv2, l2, d2, st2⟩
    dsimp only [id] at w2 l2 d2
    rw [l1] at w2 mv2 st2 l2
    refine ⟨m2, L', s', (w1.trans w2).mono (by omega), ⟨by rw [mv2.1, mv1.1, ha]; ring, mv2.2.1.trans mv1.2.1, by rw [mv2.2.2.1, mv1.2.2.1, ha]; ring,
      by rw [mv2.2.2.2, mv1.2.2.2, ha]; ring⟩, l2, fun i hi => ?_, fun ys => ⟨bl ys, fin ys (st1 ys) ?_⟩⟩
    · have hi' : i < cs.val.length := l2 ▸ hi
      have hi1 : i < cs1.val.length := l1 ▸ hi'
      exact due hi' w1.grows w2.grows (d1 i hi1 hi') (d2 i hi hi1).1 (d2 i hi hi1).2
    · simpa only [hotIn, if_neg (show n + 1 ≠ 6 by omega)] using steps_side (st2 ys)
  · next hr3 =>
    have h7 : ¬ n ≤ 7 := by scalar_tac
    rw [if_neg h7, add_zero] at ha
    refine (spec_ok _).2 ⟨m1, L', s, w1.mono (by omega), ha ▸ mv1, l1, fun i hi => ?_, fun ys => ⟨bl ys, fin ys (st1 ys) ?_⟩⟩
    · have hi' : i < cs.val.length := l1 ▸ hi
      refine due hi' w1.grows (.refl m1 0) (d1 i hi hi') rfl ?_
      have := (((hx i hi').grows w1.grows).sets (by omega)).1
      rw [if_neg (by omega)] at this ⊢
      rw [(d1 i hi hi').1]; exact this
    · simp only [hotIn, if_neg (show n + 1 ≠ 6 by omega), if_neg (show n + 1 ≠ 7 by omega), if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega)]
      rw [show (rowsOf cs.val.length fun i => [(Program.done (hotEnd (s i 0 ys)) : MoulinMajority.Program Fp (ℕ → Fp)), .done (hotEnd (s i 1 ys))]) =
        (rowsOf cs.val.length fun i => [hotEnd (s i 0 ys), hotEnd (s i 1 ys)]).map .done from (rows_map _ _).symm ▸ rfl, side_done]
      exact Boards.steps_done ⟨by simp, rfl⟩ _
end Refine.MoulinMajorityFull.PackedRun
