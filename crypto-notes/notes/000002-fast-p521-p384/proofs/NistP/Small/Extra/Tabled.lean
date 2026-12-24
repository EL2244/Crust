import NistP.Small.Extra.Given
/-! # A group of claims: its tables -/
namespace NistP.Small.Batch
open Classical NistP.SmallBase Expect Expect.Batch Finset
open NistP.SmallBase.Trace (real RTree)
variable [Routines] {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ} {c : Case} {x : ℕ → ℕ} {z : ℕ → Bytes}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R
set_option exponentiation.threshold 600

/-- The number of teeth, with those that fill the last run of HEADS -/
def teeth (K : Consts) (c : Case) : ℕ := 7 * Batch.side K * ((c.all + Batch.side K - 1) / Batch.side K)

theorem listed_at {l : List (C.F × C.F)} {j} (hj : j < l.length) : (listed l).getD (2 * j) [0] = [l[j].1.val] ∧ (listed l).getD (2 * j + 1) [0] = [l[j].2.val] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih => cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j => exact ih (j := j) (by simpa using hj)
theorem listed_append (a b : List (C.F × C.F)) : listed (a ++ b) = listed a ++ listed b := List.flatMap_append
theorem on_iff {a b : C.F} : b ^ 2 = Curve.rhs a ↔ ∃ P : C.Point, IsAff P a b :=
  ⟨fun h => C.exists_isAff_of_eqn h, fun ⟨_, h, _⟩ => (short_equation_iff _ _).1 h.1⟩
theorem entryAt_add (T : ℕ → C.Point) (t e : ℕ) : entryAt (fun q => T (7 * t + q)) e = entryAt T (64 * t + e) := by
  simp only [entryAt, Nat.mul_add_div (show 0 < 64 by decide), Nat.mul_add_mod, mul_add, add_assoc]

theorem tooth_ok (g : Given C ι c x z) (ok : ∀ i < c.count, Ranged C c x i) (q) : ∀ b < 2, Num C ι (c.tooth q + b) (x (c.tooth q + b)) ∧ x (c.tooth q + b) < C.p := by
  have claim (i) (hi : i < c.count) (a) (ha : a < 4) : Num C ι (c.source i a) (x (c.source i a)) ∧ x (c.source i a) < C.p := ⟨g.claims i hi a (by omega), (ok i hi).1 a ha⟩
  have spare (v) (hv : v < 8) : ∀ b < 2, Num C ι (4002 + 6 * v + b) (x (4002 + 6 * v + b)) ∧ x (4002 + 6 * v + b) < C.p := fun b hb => by
    refine ⟨by simpa only [show 4000 + 6 * v + (2 + b) = 4002 + 6 * v + b by omega] using g.spares v hv (2 + b) (by omega) (by omega), ?_⟩
    obtain ⟨P, a⟩ : ∃ P : C.Point, At x (4002 + 6 * v) P := by
      by_cases e : v = 0
      exacts [⟨_, by rw [e]; exact g.base⟩, ⟨_, (g.spare v hv e).2.2⟩]
    interval_cases b
    exacts [a.1, a.2.1]
  intro b hb
  unfold Case.tooth
  split_ifs with h1 h2 h3
  · by_cases h : q - 7 * c.rows < c.count
    · have := claim _ h (2 + b) (by omega)
      rwa [show c.source (q - 7 * c.rows) (2 + b) = c.source (q - 7 * c.rows) 2 + b by simp only [Case.source, if_pos h, show ¬ 2 + b < 2 by omega, lt_irrefl, if_false]; omega] at this
    · rw [show c.source (q - 7 * c.rows) 2 = 4002 + 6 * ((q - 7 * c.rows) % 7 + 1) by simp only [Case.source, if_neg h]; omega]
      exact spare _ (by omega) b hb
  · exact spare 0 (by decide) b hb
  · have lt : c.key.idxOf q < c.count := List.idxOf_lt_length_of_mem (g.keys.2 q h3 h2)
    have e : c.keyOf (c.key.idxOf q) = q := by rw [Case.keyOf, List.getD_eq_getElem _ _ lt]; exact List.getElem_idxOf lt
    have := claim _ lt b (by omega)
    rwa [Case.source, if_pos lt, if_pos hb, e] at this
  · exact spare _ (by omega) b hb

variable (k : K.Of C R)
include k

theorem strips_real (hg : Batch.side K ∈ [3, 4]) (hk : 64 * Batch.side K ≤ 3 * strip K) {v hs : List (C.F × C.F)} (lv : v.length = 1) (n : hs.length = 12 * Batch.side K) {N} (fN : Fine C R N) (off : List ℕ) (met : C.F) (L : List (C.F × C.F)) :
    ∀ j, strip K * j < 64 * Batch.side K + strip K → ∃ (N' : Needs (List ℕ)) (met' : C.F) (M : List (C.F × C.F)), (List.range j).foldl (makeStrip (S) K ([0] :: listed (v ++ hs))) (N, off, [met.val], listed L) = (N', off, [ZMod.val met'], listed (L ++ M)) ∧ Fine C R N' ∧
      M.length = min (strip K * j) (64 * Batch.side K) ∧ (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Headed (Batch.side K) T hs → Plain (entryAt T) M.length M)
  | 0, _ => ⟨N, met, [], by simp, fN, by simp, fun z => ⟨z, fun _ _ => ⟨rfl, nofun⟩⟩⟩
  | j + 1, h => by
    have le : strip K * j < 64 * Batch.side K := by rw [Nat.mul_add_one] at h; omega
    obtain ⟨N', m, M, e, f', l, s⟩ := strips_real hg hk lv n fN off met L j (by omega)
    have j3 : j < 3 := Nat.lt_of_mul_lt_mul_left (a := strip K) (by omega)
    rw [min_eq_left le.le] at l
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 lv
    obtain ⟨⟨w, u, a, b, r⟩, nd⟩ := ran (ι := laid [(31, [m.val])] fun h => if h < 1000 then [0] else if h < 2000 then kept (S) ([0] :: listed ([p] ++ hs)) (3 + (h - 1000)) else [0]) k (4 + j)
      (Q := fun r => ∃ (w : C.F) (u : List (C.F × C.F)), u.length = min (strip K) (64 * Batch.side K - strip K * j) ∧
        (∀ T, Headed (Batch.side K) T hs → w ≠ 0 → Plain (fun i => entryAt T (strip K * j + i)) (min (strip K) (64 * Batch.side K - strip K * j)) u) ∧ r = [0] :: [(m * w).val] :: listed u)
      (fun r t => by
        have P : Pairs (laid [(31, [m.val])] fun h => if h < 1000 then [0] else if h < 2000 then kept (S) ([0] :: listed ([p] ++ hs)) (3 + (h - 1000)) else [0]) 1000 hs := fun i hi => by
          have : i < 48 := by simp at hg; omega
          have at' (b) (hb : b < 2) : laid [(31, [m.val])] (fun h => if h < 1000 then [0] else if h < 2000 then kept (S) ([0] :: listed ([p] ++ hs)) (3 + (h - 1000)) else [0]) (1000 + 2 * i + b) = (listed hs).getD (2 * i + b) [0] := by
            rw [laid, List.lookup_cons, show (1000 + 2 * i + b == 31) = false by simp; omega]
            simp only [List.lookup_nil, Option.getD_none, if_neg (show ¬ 1000 + 2 * i + b < 1000 by omega), if_pos (show 1000 + 2 * i + b < 2000 by omega), show 3 + (1000 + 2 * i + b - 1000) = 2 * i + b + 3 by omega]
            rfl
          exact ⟨(at' 0 (by decide)).trans (listed_at hi).1, (at' 1 (by decide)).trans (listed_at hi).2⟩
        interval_cases j <;> exact t m hs hg le rfl n P) nofun
    refine ⟨N' ++ _, m * w, M ++ u, ?_, List.forall_mem_append.2 ⟨f', nd⟩, by rw [List.length_append, l, a, Nat.mul_add_one]; omega, fun z => ⟨(s (left_ne_zero_of_mul z)).1, fun T hT => ⟨rfl, fun i hi => ?_⟩⟩⟩
    · rw [List.range_succ, List.foldl_append, e, List.foldl_cons, List.foldl_nil, makeStrip]
      dsimp only
      erw [r]
      rw [← List.append_assoc, listed_append _ u]; rfl
    · rw [List.getElem_append]
      split <;> rename_i c
      · exact ((s (left_ne_zero_of_mul z)).2 T hT).2 i c
      · have := (b T hT (right_ne_zero_of_mul z)).2 (i - M.length) (by rw [List.length_append] at hi; omega)
        beta_reduce at this
        rwa [show strip K * j + (i - M.length) = i by omega] at this

theorem batches_real (g : Given C ι c x z) (ok : ∀ i < c.count, Ranged C c x i) {N} (fN : Fine C R N) : ∀ b, Batch.side K * b < c.all + Batch.side K →
    ∃ (N' : Needs (List ℕ)) (off met : C.F) (L : List (C.F × C.F)), (List.range b).foldl (makeTables (S) K c) (N, [(0 : C.F).val], [(1 : C.F).val], []) = (N', [ZMod.val off], [ZMod.val met], listed L) ∧ Fine C R N' ∧
      (off = 0 ↔ ∀ q < 7 * Batch.side K * b, ∃ P : C.Point, At x (c.tooth q) P) ∧ 64 * min (Batch.side K * b) c.all ≤ L.length ∧ L.length ≤ 64 * (Batch.side K * b) ∧
      ∀ T : ℕ → C.Point, (∀ q < 7 * Batch.side K * b, At x (c.tooth q) (T q)) → met ≠ 0 → Plain (entryAt T) L.length L
  | 0, _ => ⟨N, 0, 1, [], rfl, fN, by simp, by simp, by simp, fun _ _ _ => ⟨rfl, nofun⟩⟩
  | b + 1, h => by
    have sk : Batch.side K = 3 ∧ strip K = 96 ∨ Batch.side K = 4 ∧ strip K = 88 := by
      rw [Batch.side, strip, k.bits]; rcases g.curve with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide
    have hg : Batch.side K ∈ [3, 4] := by rcases sk with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
    have le : Batch.side K * b < c.all := by rw [Nat.mul_add_one] at h; omega
    obtain ⟨N', off, met, L, e, f', o, l1, l2, s⟩ := batches_real g ok fN b (by omega)
    have l : L.length = 64 * (Batch.side K * b) := by omega
    let y (j : ℕ) := x (c.tooth (7 * Batch.side K * b + j / 2) + j % 2)
    have yy (j) : (coords C y (7 * Batch.side K))[j]? = if j < 7 * Batch.side K then some ((x (c.tooth (7 * Batch.side K * b + j)) : C.F), (x (c.tooth (7 * Batch.side K * b + j) + 1) : C.F)) else none := by
      simp only [coords, List.getElem?_map, y, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
      split <;> rename_i c
      · simp [List.getElem?_range c, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
      · rw [List.getElem?_eq_none (by simpa using c)]; rfl
    have ly : (coords C y (7 * Batch.side K)).length = 7 * Batch.side K := by simp [coords]
    have yi (j) (hj : j < (coords C y (7 * Batch.side K)).length) : (coords C y (7 * Batch.side K))[j] = ((x (c.tooth (7 * Batch.side K * b + j)) : C.F), (x (c.tooth (7 * Batch.side K * b + j) + 1) : C.F)) := by
      have := yy j
      rw [List.getElem?_eq_getElem hj, if_pos (ly ▸ hj)] at this
      exact Option.some.inj this
    obtain ⟨⟨off', w, hs, n, o', t, r⟩, nd⟩ := ran (ι := laid [(13, [K.b]), (30, [off.val]), (31, [met.val])] fun h => if h < 1000 then ι (c.tooth (7 * Batch.side K * b + (h - 100) / 2) + (h - 100) % 2) else if h < 2000 then [0] else [0]) k 3
      (Q := fun r => ∃ (off' w : C.F) (hs : List (C.F × C.F)), hs.length = 12 * Batch.side K ∧ (off' = 0 ↔ off = 0 ∧ ∀ p ∈ coords C y (7 * Batch.side K), p.2 ^ 2 = Curve.rhs p.1) ∧
        (∀ T, Plain T (7 * Batch.side K) (coords C y (7 * Batch.side K)) → w ≠ 0 → Headed (Batch.side K) T hs) ∧ r = [0] :: listed ((off', met * w) :: hs))
      (fun r t => t y (off, met) hg (fun j hj => by
          have : j < 56 := by change j < 14 * Batch.side K at hj; omega
          rw [laid, List.lookup_eq_none_iff.2 (by simp; omega), Option.getD_none, if_pos (by omega), Nat.add_sub_cancel_left]
          exact (tooth_ok g ok _ _ (Nat.mod_lt _ (by decide))).1) (fun j _ => (tooth_ok g ok _ _ (Nat.mod_lt _ (by decide))).2) rfl ⟨rfl, rfl⟩) nofun
    obtain ⟨N'', met', M, e', f'', lM, s'⟩ := strips_real (ι := ι) k hg (by omega) (v := [(off', met * w)]) rfl n (N := N' ++ _) (List.forall_mem_append.2 ⟨f', nd⟩) [off'.val] (met * w) L
      ((64 * min (Batch.side K) (c.all - Batch.side K * b) + strip K - 1) / strip K) (by rcases sk with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] <;> omega)
    have lM' : 64 * min (Batch.side K) (c.all - Batch.side K * b) ≤ M.length ∧ M.length ≤ 64 * Batch.side K := by rw [lM]; rcases sk with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] <;> omega
    have split (P : ℕ → Prop) : (∀ q < 7 * Batch.side K * (b + 1), P q) ↔ (∀ q < 7 * Batch.side K * b, P q) ∧ ∀ j < 7 * Batch.side K, P (7 * Batch.side K * b + j) := by
      rw [Nat.mul_add_one]
      exact ⟨fun h => ⟨fun q hq => h q (by omega), fun j hj => h _ (by omega)⟩, fun h q hq => if c : q < 7 * Batch.side K * b then h.1 q c else by
        simpa only [Nat.add_sub_cancel' (not_lt.1 c)] using h.2 (q - 7 * Batch.side K * b) (by omega)⟩
    refine ⟨N'', off', met', L ++ M, ?_, f'', ?_, by rw [List.length_append, l, Nat.mul_add_one]; omega, by rw [List.length_append, l, Nat.mul_add_one]; omega, fun T hT z => ⟨rfl, fun i hi => ?_⟩⟩
    · rw [List.range_succ, List.foldl_append, e, List.foldl_cons, List.foldl_nil, makeTables, ← e']
      dsimp only
      erw [r]
      rfl
    · rw [o', o, split]
      refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h p hp => ?_⟩
      · obtain ⟨P, a⟩ := on_iff.1 (h _ (List.getElem_mem (ly ▸ hj)))
        rw [yi] at a
        exact ⟨P, (tooth_ok g ok _ 0 (by decide)).2, (tooth_ok g ok _ 1 (by decide)).2, a⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨P, a⟩ := h j (ly ▸ hj)
        rw [yi]; exact on_iff.2 ⟨P, a.2.2⟩
    · obtain ⟨z1, s'⟩ := s' z
      obtain ⟨h1, h2⟩ := (split fun q => At x (c.tooth q) (T q)).1 hT
      rw [List.getElem_append]
      split <;> rename_i d
      · exact (s T h1 (left_ne_zero_of_mul z1)).2 i d
      · have := (s' _ (t (fun q => T (7 * (Batch.side K * b) + q)) ⟨ly, fun j hj => by rw [yi, ← mul_assoc]; exact (h2 j (ly ▸ hj)).2.2⟩ (right_ne_zero_of_mul z1))).2 (i - L.length) (by rw [List.length_append] at hi; omega)
        rwa [entryAt_add, show 64 * (Batch.side K * b) + (i - L.length) = i by omega] at this

omit k in
theorem tabled_real (k : K.Of C R) (g : Given C ι c x z) (ok : ∀ i < c.count, Ranged C c x i) : Fine C R (tabled (S) K c).1 ∧ ∃ (off met : C.F) (tab : ℕ → List (C.F × C.F)),
    (tabled (S) K c).2.1 = [off.val] ∧ (tabled (S) K c).2.2.1 = [met.val] ∧ (off = 0 ↔ ∀ q < teeth K c, ∃ P : C.Point, At x (c.tooth q) P) ∧
    (∀ t < c.all, (tab t).length = 64 ∧ (Batch.halved (S) c (tabled (S) K c).2.2.2).getD t ([0], [0]) = ((tab t).map (·.1.val), (tab t).map (·.2.val))) ∧
    ∀ T : ℕ → C.Point, (∀ q < teeth K c, At x (c.tooth q) (T q)) → met ≠ 0 → ∀ t < c.all, Plain (tableF (fun v => T (7 * t + v)) (T (7 * t + 6)) 6) 64 (tab t) := by
  have sk : Batch.side K = 3 ∨ Batch.side K = 4 := by rw [Batch.side, k.bits]; rcases g.curve with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide
  obtain ⟨r, nd⟩ := ran (ι := laid [] fun h => if h < 1000 then [0] else if h < 2000 then [0] else [0]) k 2 (Q := (· = [0] :: listed (C := C) [(0, 1), (0, 1), (1, 1)])) (fun _ t => t) nofun
  obtain ⟨N, off, met, L, e, f', o, l, -, s⟩ := batches_real k g ok nd ((c.all + Batch.side K - 1) / Batch.side K) (by rcases sk with a | a <;> rw [a] <;> omega)
  have eq : tabled (S) K c = (N, [off.val], [met.val], listed L) := by
    rw [← e, tabled]; erw [r]; rfl
  rw [min_eq_right (by rcases sk with a | a <;> rw [a] <;> omega)] at l
  have len (t) (ht : t < c.all) : ((L.drop (64 * t)).take 64).length = 64 := by simp; omega
  rw [eq]
  refine ⟨f', off, met, fun t => (L.drop (64 * t)).take 64, rfl, rfl, o, fun t ht => ⟨len t ht, ?_⟩, fun T hT z t ht => ⟨len t ht, fun i hi => ?_⟩⟩
  · have half (h : ℕ) (φ : C.F × C.F → ℕ) (H : ∀ j (hj : j < L.length), (listed L).getD (2 * j + h) [0] = [φ L[j]]) :
        f (S) "table" ((List.range 64).map fun e => nth (S) (listed L) (128 * t + 2 * e + h)) = ((L.drop (64 * t)).take 64).map φ := by
      rw [show (List.range 64).map (fun e => nth (S) (listed L) (128 * t + 2 * e + h)) = (((L.drop (64 * t)).take 64).map φ).map ([·]) from
        List.ext_getElem (by simp only [List.length_map, List.length_range, len t ht]) fun i hi _ => by
          have hi : i < 64 := by simpa using hi
          simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, nth_real]
          rw [← H _ (by omega)]; congr 1; omega]
      show List.flatten _ = _
      generalize List.map φ _ = w
      induction w <;> simp [*]
    rw [Batch.halved, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
    exact Prod.ext (half 0 _ fun j hj => (listed_at hj).1) (half 1 _ fun j hj => (listed_at hj).2)
  · have lt : i < 64 := len t ht ▸ hi
    have := (s T hT z).2 (64 * t + i) (by omega)
    rw [← entryAt_add, entryAt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt] at this
    simpa using this

end NistP.Small.Batch
