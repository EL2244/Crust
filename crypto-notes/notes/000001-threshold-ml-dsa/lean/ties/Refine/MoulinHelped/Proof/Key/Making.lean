import Refine.MoulinHelped.Proof.Rounds
open Moulin MoulinHelped
/-! # The program of key generation, round by round

Each stage is the rest of the program before one of the rounds 4 to 16, on the values that earlier rounds gave. Each lemma
names the claims of the round and the stage that follows. -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof
variable {S α : Type} [AddCommGroup S] [Module Fp S] [One S]

/-- Comparisons side by side with k rounds left, on the segments L, each followed by fin. -/
def compared [Zero α] (n : ℕ) (L : ℕ → List (S × S)) (k : ℕ) (fin : ℕ → List (S × S) → Program S α) : Program S (ℕ → α) :=
  all n fun c => mergeRounds k (L c) >>= fin c
/-- The claims of one round of n comparisons, and their segments after it. -/
def cmpClaims (n : ℕ) (L : ℕ → List (S × S)) : List (Relation S) := (List.range n).flatMap fun c => roundClaims (L c)
def cmpNext (L : ℕ → List (S × S)) (r : List S) (c : ℕ) : List (S × S) := roundNext (L c) (piece (fun j => (L j).length - 1) r c)
omit [Module Fp S] [One S] in
theorem opens_compared [Zero α] {n : ℕ} (hn : 0 < n) {L : ℕ → List (S × S)} (h : ∀ c < n, 2 ≤ (L c).length) (k : ℕ)
    (fin : ℕ → List (S × S) → Program S α) :
    Unrolls (compared n L (k + 1) fin) (cmpClaims n L) fun r => compared n (cmpNext L (r.map (·.2))) k fin := by
  have := opens_all hn fun c hc => (((opens_round (L c) (h c hc)).bind (mergeRounds k)).bind (fin c))
  refine this.congr fun r _ => all_congr fun c _ => ?_
  simp only [fl_pure_bind, cmpNext, roundClaims_length, roundCount, piece, List.map_take, List.map_drop]
omit [Module Fp S] [One S] in
theorem cmpClaims_length {n m : ℕ} {L : ℕ → List (S × S)} (h : ∀ c < n, (L c).length = m) : (cmpClaims n L).length = n * (m - 1) := by
  induction n with
  | zero => simp [cmpClaims]
  | succ n ih =>
    have := ih fun c hc => h c (by omega)
    rw [cmpClaims] at this ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, this]
    simp [roundClaims_length, roundCount, h n (by omega), Nat.succ_mul]
omit [Module Fp S] [One S] in
theorem cmpNext_length (L : ℕ → List (S × S)) (r : List S) (c : ℕ) : (cmpNext L r c).length = (L c).length - (L c).length / 2 :=
  roundNext_length ..
theorem segments_length (x : MoulinHelped.Num S) (k : ℕ) : (x.segments k).length = x.g := by simp [Num.segments]

namespace Key
variable (r : Row) (kept e : ℕ → S)
/-- The bits of the signs, the bits of candidate c, and the values whose cubes open. -/
def bitAt (i : ℕ) : S := bit (e i)
def cand (c : ℕ) : ℕ → S := after (30720 + 44 * c) (bitAt e)
def base : ℕ → S := after 33 kept
/-- The key from the squares sq and the opened cubes y. -/
def trit (sq : ℕ → S) (y : ℕ → Fp) : ℕ → S :=
  below 5632 fun i => (omega - omega ^ 2)⁻¹ • ((cubeRoot (y i))⁻¹ • base kept i - (cubeRoot (y i))⁻¹ ^ 2 • sq i)
def keyOf (sq : ℕ → S) (y : ℕ → Fp) (i : ℕ) : S := (3 : Fp) • trit kept sq y (2 * i) + trit kept sq y (2 * i + 1)
/-- The values tied in round 6, and the products that give the slots of the autocorrelation. -/
def tiedVal (s : ℕ → S) (i : ℕ) : S := if i < 2816 then s i else ∑ j ∈ range 20, (2 : Fp) ^ j • bitAt e (20 * (i - 2816) + j)
def gramPairs (s : ℕ → S) : Pairs S := (List.range 11).map fun b => (fun k => scaleOf r b ^ 2 • slot s b k, fun k => slot s b (255 - k))
/-- The autocorrelation by coefficient from its first 128 slots, and the products whose sum the key test bounds. -/
def gramOf (half : ℕ → S) : ℕ → S := below 128 fun i => intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)
def low (gm : ℕ → S) (i : ℕ) : S := ((r.sc1 : Fp) ^ 2)⁻¹ • gm i
def squarePairs (gm : ℕ → S) : Pairs S := (List.range 127).map fun i => (fun _ => low r gm (i + 1), fun _ => low r gm (i + 1))
/-- What the key's own steps leave: the tied values, the autocorrelation and the sum of squares. -/
abbrev Made (S : Type) := (ℕ → S) × (ℕ → S) × S
def outs (x : Made S) (bits : ℕ → S) : Outputs S := ⟨fun _ => none, fun
  | .key => fun i => if i < 2816 then x.1 i else x.2.1 (i - 2816) | .quotient => after 2816 x.1 | .testBits => bits
  | .tieMask => below 21 kept | .seedCoin => below 12 (after 21 kept) | .macKeys => below 2968 (after 10147 kept)
  | .tagTest => below 56 (after 13115 kept) | _ => 0⟩
def tested (x : Made S) (i : ℕ) : S := if i = 0 then low r x.2.1 0 else x.2.2
def capOf (i : ℕ) : ℕ := if i = 0 then r.cap0 else r.cap1
/-- The number of candidate c with its pair products. -/
def num (p : ℕ → ℕ → S) (c : ℕ) : MoulinHelped.Num S := ⟨22, cand e c, p c⟩
def bound (o : ℕ → Fp) (n : ℕ) : ℕ := if n % 2 = 0 then (o (n / 2)).val + 1 else (o (n / 2) - capOf r (n / 2)).val
def capPairs (l : ℕ → List (S × S)) : Pairs S :=
  [(fun i => ((l (2 * i)).getD 0 0).2, fun i => ((l (2 * i)).getD 1 0).1),
   (fun i => -((l (2 * i + 1)).getD 0 0).2, fun i => ((l (2 * i + 1)).getD 1 0).1)]
def capVal (l : ℕ → List (S × S)) (o : ℕ → Fp) (i : ℕ) : S :=
  ((l (2 * i)).getD 0 0).1 - ((l (2 * i + 1)).getD 0 0).1 + if (o i).val < capOf r i then 1 else 0

/-- Rounds 12 to 16, with k rounds of comparisons left. -/
def late (x : Made S) (o : ℕ → Fp) (L : ℕ → List (S × S)) (k : ℕ) : Program S (Outputs S) :=
  compared 4 L k (fun _ l => pure fun j => l.getD j 0) >>= fun l =>
    maskedOpen true 2 [(fun i => (l (2 * i) 0).2, fun i => (l (2 * i) 1).1), (fun i => -(l (2 * i + 1) 0).2, fun i => (l (2 * i + 1) 1).1)]
      (fun i => (l (2 * i) 0).1 - (l (2 * i + 1) 0).1 + if (o i).val < capOf r i then 1 else 0) >>= fun bits => pure (outs kept x bits)
/-- Round 11, on the two good candidates. -/
def eleven (x : Made S) (p : ℕ → ℕ → S) (good : ℕ → ℕ) : Program S (Outputs S) :=
  keyTest r (fun i => num e p (good i)) (tested r x) >>= fun bits => pure (outs kept x bits)
def closing (x : Made S × (ℕ → (ℕ → S) × Fp)) : Program S (Outputs S) :=
  let found := (List.range 6).filter fun c => (x.2 c).2 = 1
  need (2 ≤ found.length) >>= fun _ => eleven r kept e x.1 (fun c => (x.2 c).1) fun i => found.getD i 0
/-- The tests of the candidates against P, with k rounds left. -/
def gates (p : ℕ → ℕ → S) (L : ℕ → List (S × S)) (k : ℕ) : Program S (ℕ → (ℕ → S) × Fp) :=
  compared 6 L k fun c l => revealBits 1 (fun _ => (l.headD 0).1) >>= fun y => pure (p c, y 0)
/-- Rounds 8 to 10. -/
def middle (x : Made S) (p : ℕ → ℕ → S) (L : ℕ → List (S × S)) (k : ℕ) : Program S (Outputs S) :=
  gates p L k >>= fun g => closing r kept e (x, g)
def seven (tied gm : ℕ → S) (p : ℕ → ℕ → S) (L : ℕ → List (S × S)) : Program S (Outputs S) :=
  (maskedOpen false 1 (squarePairs r gm) 0 >>= fun z => pure (tied, gm, z 0)).par (gates p L 3) >>= closing r kept e
def six (s : ℕ → S) (p : ℕ → ℕ → S) (L : ℕ → List (S × S)) : Program S (Outputs S) :=
  ((maskedOpen true 4352 [] (tiedVal e s)).par (MoulinHelped.gram r s)).par (gates p L 4) >>= closing r kept e
def five (sq : ℕ → S) (p : ℕ → ℕ → S) : Program S (Outputs S) :=
  (reveal 5632 [(base kept, sq)] 0 >>= fun y => need (∀ i < 5632, y i ≠ 0) >>= fun _ =>
    (maskedOpen true 4352 [] (tiedVal e (keyOf kept sq y))).par (MoulinHelped.gram r (keyOf kept sq y))).par
    (gates p (fun c => (num e p c).segments Moulin.P) 5) >>= closing r kept e

/-- The pair products of candidate c among the answers of round 4. -/
def pairsOf (a : List (Fp × S)) (c : ℕ) : ℕ → S := heldOf (piece (fun _ => 22) (a.drop 5632) c)
def pairClaims : List (Relation S) := (List.range 6).flatMap fun c =>
  claimList (some false) 22 [(fun i => cand e c (2 * i + 1), fun i => cand e c (2 * i))] 0
theorem opens_four : Unrolls (keygenProgram r kept e) (claimList (some false) 5632 [(base kept, base kept)] 0 ++ pairClaims e) fun a =>
    five r kept e (heldOf (a.take 5632)) (pairsOf a) := by
  have k := (opens_times 5632 (base kept) (base kept)).bind fun sq => reveal 5632 [(base kept, sq)] 0 >>= fun y =>
    need (∀ i < 5632, y i ≠ 0) >>= fun _ => (maskedOpen true 4352 [] (tiedVal e (keyOf kept sq y))).par (MoulinHelped.gram r (keyOf kept sq y))
  have g := opens_all (n := 6) (by omega) fun c _ =>
    (opens_times 22 (fun i => cand e c (2 * i + 1)) fun i => cand e c (2 * i)).bind fun p =>
      Num.less ⟨22, cand e c, p⟩ Moulin.P >>= fun lt => revealBits 1 (fun _ => lt) >>= fun y => pure (p, y 0)
  have := (k.par g).bind (closing r kept e)
  have tr {P Q : Program S (Outputs S)} {c f} (h : Unrolls Q c f) (e : P = Q) : Unrolls P c f := e ▸ h
  refine (tr this ?_).congr fun a _ => ?_
  · unfold keygenProgram trits
    simp only [fl_bind_assoc, fl_pure_bind]
    rfl
  · simp only [fl_pure_bind, claimList_length, five, gates, compared, Num.less, fl_map_bind]
    rfl
theorem opens_five (sq : ℕ → S) (p : ℕ → ℕ → S) : Unrolls (five r kept e sq p)
    (claimList none 5632 [(base kept, sq)] 0 ++ cmpClaims 6 fun c => (num e p c).segments Moulin.P) fun a =>
    if ∀ i < 5632, shownOf (a.take 5632) i ≠ 0 then
      six r kept e (keyOf kept sq (shownOf (a.take 5632))) p (cmpNext (fun c => (num e p c).segments Moulin.P) ((a.drop 5632).map (·.2)))
    else .fail := by
  refine ((((opens_tell 5632 _ _).bind _).par (opens_compared (by omega) (fun c _ => by simp [segments_length, num]) 4 _)).bind _).congr
    fun a _ => ?_
  simp only [fl_pure_bind, claimList_length, need]
  split_ifs
  · rfl
  · rw [fl_fail_bind, fail_par]; rfl
theorem opens_six (s : ℕ → S) (p : ℕ → ℕ → S) {L : ℕ → List (S × S)} (h : ∀ c < 6, 2 ≤ (L c).length) : Unrolls (six r kept e s p L)
    ((claimList true 4352 [] (tiedVal e s) ++ claimList true 128 (gramPairs r s) 0) ++ cmpClaims 6 L) fun a =>
    seven r kept e (heldOf (a.take 4352)) (gramOf (heldOf ((a.take 4480).drop 4352))) p (cmpNext L ((a.drop 4480).map (·.2))) := by
  have g : Unrolls (MoulinHelped.gram r s) _ _ := (opens_masked true 128 (gramPairs r s) 0).bind fun half =>
    maskedOpen false 1 (squarePairs r (gramOf half)) 0 >>= fun z => pure (gramOf half, z 0)
  refine ((((opens_masked true 4352 [] _).par g).par (opens_compared (by omega) h 3 _)).bind _).congr fun a _ => ?_
  simp only [fl_pure_bind, claimList_length, List.length_append, pure_par, List.take_take, seven, fl_map_of_bind, fl_map_pure]
  rfl
theorem opens_seven (tied gm : ℕ → S) (p : ℕ → ℕ → S) {L : ℕ → List (S × S)} (h : ∀ c < 6, 2 ≤ (L c).length) :
    Unrolls (seven r kept e tied gm p L) (claimList false 1 (squarePairs r gm) 0 ++ cmpClaims 6 L) fun a =>
    middle r kept e (tied, gm, heldOf a 0) p (cmpNext L ((a.drop 1).map (·.2))) 2 := by
  refine ((((opens_masked false 1 _ _).bind _).par (opens_compared (by omega) h 2 _)).bind _).congr fun a l => ?_
  simp only [fl_pure_bind, claimList_length, pure_par, fl_map_bind, middle]
  obtain ⟨x, a, rfl⟩ : ∃ x a', a = x :: a' := match a, l with
    | x :: a', _ => ⟨x, a', rfl⟩ | [], l => by simp at l; omega
  rfl
theorem opens_middle (x : Made S) (p : ℕ → ℕ → S) {L : ℕ → List (S × S)} (h : ∀ c < 6, 2 ≤ (L c).length) (k : ℕ) :
    Unrolls (middle r kept e x p L (k + 1)) (cmpClaims 6 L) fun a => middle r kept e x p (cmpNext L (a.map (·.2))) k :=
  (opens_compared (by omega) h k _).bind _
/-- The candidates that the answers of round 10 show to lie below P. -/
def found (y : ℕ → Fp) : List ℕ := (List.range 6).filter fun c => y c = 1
theorem opens_ten (x : Made S) (p : ℕ → ℕ → S) (L : ℕ → List (S × S)) :
    Unrolls (middle r kept e x p L 0) (claimList none 6 [] fun c => ((L c).headD 0).1) fun a =>
    if (∀ c < 6, shownOf a c = 0 ∨ shownOf a c = 1) ∧ 2 ≤ (found (shownOf a)).length then
      eleven r kept e x p fun i => (found (shownOf a)).getD i 0 else .fail := by
  have g := opens_all (n := 6) (by omega) fun c _ => ((opens_tell 1 [] fun _ => ((L c).headD 0).1).bind fun y =>
    need (∀ i < 1, y i = 0 ∨ y i = 1) >>= fun _ => pure y).bind fun y => pure (p c, y 0)
  refine ((g.bind fun g => closing r kept e (x, g)).of_eq rfl).congr fun a l => ?_
  have l : a.length = 6 := l
  have e1 : ∀ c < 6, shownOf (piece (fun j => (claimList none 1 ([] : Pairs S) fun _ => ((L j).headD 0).1).length) a c) 0 = shownOf a c := by
    intro c hc
    simp [piece, shownOf, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [all_congr (q := fun c => if shownOf a c = 0 ∨ shownOf a c = 1 then pure (p c, shownOf a c) else .fail) fun c hc => by
    simp only [fl_pure_bind, need, Nat.lt_one_iff, forall_eq, e1 c hc]; split_ifs
    · simp only [fl_pure_bind, e1 c hc]
    · rfl, all_need]
  by_cases h : ∀ c < 6, shownOf a c = 0 ∨ shownOf a c = 1
  · have f : ((List.range 6).filter fun c => (if c < 6 then (p c, shownOf a c) else 0).2 = 1) = found (shownOf a) :=
      List.filter_congr fun c hc => by rw [if_pos (List.mem_range.1 hc)]
    rw [if_pos h, fl_pure_bind, closing, need]
    simp only [f]
    by_cases h2 : 2 ≤ (found (shownOf a)).length
    · rw [if_pos h2, if_pos ⟨h, h2⟩, fl_pure_bind, eleven, eleven]
      congr 2
      funext i
      by_cases hi : i < (found (shownOf a)).length
      · have : (found (shownOf a)).getD i 0 < 6 := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hi)).1
        simp only [num, if_pos this]
      · simp only [num, List.getD_eq_default _ _ (not_lt.1 hi), if_pos (show 0 < 6 by omega)]
    · rw [if_neg h2, if_neg fun u => h2 u.2]; rfl
  · rw [if_neg h, if_neg fun u => h u.1]; rfl
theorem opens_eleven (x : Made S) (p : ℕ → ℕ → S) (good : ℕ → ℕ) :
    Unrolls (eleven r kept e x p good) (claimList none 2 [] fun i => tested r x i + (num e p (good i)).val) fun a =>
    late r kept x (shownOf a) (fun n => (num e p (good (n / 2))).segments (bound r (shownOf a) n)) 4 := by
  refine (((opens_tell 2 [] _).bind _).bind _).congr fun a _ => ?_
  simp only [fl_pure_bind, late, fl_bind_assoc]
  rfl
omit [Module Fp S] in
theorem opens_late (x : Made S) (o : ℕ → Fp) {L : ℕ → List (S × S)} (h : ∀ c < 4, 2 ≤ (L c).length) (k : ℕ) :
    Unrolls (late r kept x o L (k + 1)) (cmpClaims 4 L) fun a => late r kept x o (cmpNext L (a.map (·.2))) k :=
  (opens_compared (by omega) h k _).bind _
theorem opens_sixteen (x : Made S) (o : ℕ → Fp) (L : ℕ → List (S × S)) :
    Unrolls (late r kept x o L 0) (claimList true 2 (capPairs L) (capVal r L o)) fun a => pure (outs kept x (heldOf a)) := by
  rw [late, compared, show (fun c => mergeRounds 0 (L c) >>= fun l => (pure fun j => l.getD j 0 : Program S _)) =
    fun c => pure fun j => (L c).getD j 0 from rfl, all_pure, fl_pure_bind]
  exact ((opens_masked true 2 _ _).bind _).of_eq rfl
end Key
end Refine.Helped
