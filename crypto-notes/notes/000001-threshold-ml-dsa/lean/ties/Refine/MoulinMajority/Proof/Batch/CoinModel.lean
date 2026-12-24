import Refine.MoulinMajority.Proof.Batch.Opens
open Moulin MoulinMajority
/-! # The program of the coins, round by round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S]

/-- The pairs of sets whose products a stage multiplies, and those of step s. -/
def joinSets (stage : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let part (a : ℕ) := (List.range 128).filter fun x => 0 < x ∧ x &&& a = x
  stage.flatMap fun s => (part s.1).product (part s.2)
def stageSets (s : ℕ) : List (ℕ × ℕ) := if s = 1 then joinSets [(96, 24), (6, 1)] else if s = 2 then joinSets [(120, 7)] else []
def joinClaims (sets : List (ℕ × ℕ)) (m : ℕ → S) : List (Relation S) := sets.map fun s => timesClaim (m s.1) (m s.2)
def joinedBy (sets : List (ℕ × ℕ)) (m p : ℕ → S) : ℕ → S := fun x => (sets.findIdx? fun s => s.1 ||| s.2 = x).elim (m x) p
def oneHot (m : ℕ → S) (j : ℕ) : S := ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ Nonce.pop (s ^^^ j) 7 • m s
/-- The products of sets of top bits that a candidate has before the first join. -/
def firstSets (x : MoulinMajority.Num S) (s : ℕ) : S := if s = 0 then 1 else if s = 6 then x.pairs 19 else if s = 24 then x.pairs 20
  else if s = 96 then x.pairs 21 else x.bits (37 + s.log2)
def hotFrom (s : ℕ) (m : ℕ → S) : Program S (ℕ → S) :=
  if s = 1 then (monomials [(96, 24), (6, 1)] m >>= monomials [(120, 7)]) >>= fun m => pure (oneHot m)
  else if s = 2 then monomials [(120, 7)] m >>= fun m => pure (oneHot m) else pure (oneHot m)
theorem hot_eq (x : MoulinMajority.Num S) : x.oneHot = hotFrom 1 (firstSets x) := rfl
theorem opens_join (stage : List (ℕ × ℕ)) (m : ℕ → S) :
    Unrolls (monomials stage m) (joinClaims (joinSets stage) m) fun r => pure (joinedBy (joinSets stage) m (heldOf r)) := by
  refine ((opens_times (joinSets stage).length (fun i => m ((joinSets stage).getD i 0).1) fun i => m ((joinSets stage).getD i 0).2).bind _).of_eq ?_
  refine List.ext_getElem (by simp [joinClaims]) fun i h1 h2 => ?_
  have : i < (joinSets stage).length := by simpa [joinClaims] using h2
  simp [claimList, joinClaims, timesClaim, List.getD_eq_getElem?_getD, this]
theorem opens_hot {s : ℕ} (hs : s = 1 ∨ s = 2) (m : ℕ → S) :
    Unrolls (hotFrom s m) (joinClaims (stageSets s) m) fun r => hotFrom (s + 1) (joinedBy (stageSets s) m (heldOf r)) := by
  rcases hs with rfl | rfl
  · exact ((opens_join _ m).bind _).bind _
  · exact (opens_join _ m).bind _

variable (K : ℕ) (b : ℕ → ℕ → S)
/-- The bits of coin i whose neighbours are multiplied, and the claims of the first step. -/
def pairBits (i j : ℕ) : S := b i (if j < 552 then j else j + 124)
def coinPairClaims : List (Relation S) := (List.range K).flatMap fun i =>
  claimList (some false) 320 [(fun j => pairBits b i (2 * j + 1), fun j => pairBits b i (2 * j))] 0
def pairsOf (r : List (Fp × S)) (i : ℕ) : ℕ → S := if i < K then heldOf ((r.drop (320 * i)).take 320) else 0
/-- Candidate k, and the segments of comparison n, on the pair products p. -/
def gateOf (p : ℕ → ℕ → S) (k : ℕ) : MoulinMajority.Num S := ⟨22, after (676 + 44 * (k % 2)) (b (k / 2)), after (276 + 22 * (k % 2)) (p (k / 2))⟩
def testOf (p : ℕ → ℕ → S) (n : ℕ) : List (S × S) := let i := n / 15; let u := n % 15
  if u < 13 then Num.segments ⟨23, after (46 * min u 11) (b i), after (23 * min u 11) (p i)⟩ (th (.ofNat 13 u))
  else (gateOf b p (2 * i + u - 13)).segments Moulin.P
/-- The values that candidate k ties to kept masks: the noise plus the mask, and the bits of its cell. -/
def tiedOf (lt : ℕ → S) (hot : ℕ → ℕ → S) (k : ℕ) : ℕ → S
  | 0 => (∑ u ∈ range 13, (2 : Fp) ^ (31 + min u 11) • lt (15 * (k / 2) + u) + ∑ j ∈ range 124, (2 : Fp) ^ (j % 31) • b (k / 2) (552 + j)) +
      (gateOf b 0 k).val
  | j + 1 => hot k j
def coinEnd (lt : ℕ → S) (hot : ℕ → ℕ → S) : Program S (ℕ → Option (ℕ → S)) :=
  ((revealBits (2 * K) fun k => lt (15 * (k / 2) + 13 + k % 2)).par (all (2 * K) fun k => maskedOpen true 121 [] (tiedOf b lt hot k))) >>= fun x =>
    pure fun i => if i < K then ([2 * i, 2 * i + 1].find? (x.1 · = 1)).map x.2 else none
def lessOf (l : List (S × S)) : S := (l.headD 0).1
/-- The coins before step s, from 1 to 6, on the segments L and the products M of sets of top bits. -/
def coinMid (s : ℕ) (L : List (List (S × S))) (M : ℕ → ℕ → S) : Program S (ℕ → Option (ℕ → S)) :=
  (((fun l i => l.getD i 0) <$> sideBy (L.map fun l => lessOf <$> mergeRounds (6 - s) l)).par (all (2 * K) fun k => hotFrom s (M k))) >>= fun x =>
    coinEnd K b x.1 x.2
theorem coinPairClaims_length : (coinPairClaims K b).length = 320 * K := length_flatMap_same fun _ _ => by simp
theorem testOf_length (p : ℕ → ℕ → S) (n : ℕ) : (testOf b p n).length = if n % 15 < 13 then 23 else 22 := by
  unfold testOf; dsimp only; split <;> simp [Num.segments, gateOf]
variable {K}
theorem opens_coins (hK : 0 < K) : Unrolls (noiseAndMasks K b) (coinPairClaims K b) fun r =>
    coinMid K b 1 ((List.range (15 * K)).map (testOf b (pairsOf K r))) fun k => firstSets (gateOf b (pairsOf K r) k) := by
  have h := opens_all_same (m := 320) hK (p := fun i => MoulinMajority.paired 320 fun j => b i (if j < 552 then j else j + 124))
    (fun i _ => opens_times 320 _ _) (fun _ _ => claimList_length ..)
  refine (h.bind _).congr fun r _ => ?_
  rw [all_pure, fl_pure_bind]
  show (all (15 * K) _).par (all (2 * K) _) >>= _ = _
  rw [coinMid, all_eq (15 * K), List.map_map]
  congr 4
  refine List.map_congr_left fun n _ => ?_
  simp only [Function.comp, testOf]
  split <;> rfl
/-- The products that a candidate holds before the first join: its seven top bits, three pair products, and zeros. -/
def Based (s : ℕ) : Prop := s = 0 ∨ s = 6 ∨ s = 24 ∨ s = 96 ∨ s = 2 ^ s.log2
instance : DecidablePred Based := fun s => by unfold Based; infer_instance
def startSets (x : MoulinMajority.Num S) (s : ℕ) : S := if Based s then firstSets x s else 0
theorem times_congr {n : ℕ} {x y x' y' : ℕ → S} (hx : ∀ i < n, x i = x' i) (hy : ∀ i < n, y i = y' i) : mulShared n x y = mulShared n x' y' := by
  have e : claimList (some false) n [(x, y)] 0 = claimList (some false) n [(x', y')] 0 := List.map_congr_left fun i hi => by
    simp only [List.map_singleton, hx i (List.mem_range.1 hi), hy i (List.mem_range.1 hi)]
  exact congrArg (fun c => (fun r i => (r i).2) <$> Program.step c fun r => Program.done fun i => r.getD i 0) e
theorem join_congr (stage : List (ℕ × ℕ)) {m m' : ℕ → S} (P : ℕ → Prop) (h : ∀ s, P s → m s = m' s)
    (hs : ∀ i < (joinSets stage).length, P ((joinSets stage).getD i 0).1 ∧ P ((joinSets stage).getD i 0).2)
    {β : Type} {f : (ℕ → S) → Program S β} (hf : ∀ p, f (joinedBy (joinSets stage) m p) = f (joinedBy (joinSets stage) m' p)) :
    monomials stage m >>= f = monomials stage m' >>= f := by
  have e : ∀ m : ℕ → S, monomials stage m >>= f = mulShared (joinSets stage).length (fun i => m ((joinSets stage).getD i 0).1)
      (fun i => m ((joinSets stage).getD i 0).2) >>= fun p => f (joinedBy (joinSets stage) m p) := fun m => fl_bind_assoc _ _ _
  rw [e, e, times_congr (fun i hi => h _ (hs i hi).1) fun i hi => h _ (hs i hi).2]
  exact congrArg _ (funext hf)
theorem joinedBy_congr (sets : List (ℕ × ℕ)) {m m' : ℕ → S} (p : ℕ → S) {s : ℕ}
    (h : (sets.findIdx? fun x => x.1 ||| x.2 = s) = none → m s = m' s) : joinedBy sets m p s = joinedBy sets m' p s := by
  unfold joinedBy
  cases e : sets.findIdx? fun x => x.1 ||| x.2 = s
  · exact h e
  · rfl
theorem hot_start (x : MoulinMajority.Num S) : hotFrom 1 (firstSets x) = hotFrom 1 (startSets x) := by
  let Q (s : ℕ) : Prop := ((joinSets [(96, 24), (6, 1)]).findIdx? fun x => x.1 ||| x.2 = s) = none → Based s
  have b : ∀ s, Based s → firstSets x s = startSets x s := fun s h => (if_pos h).symm
  show (_ >>= _) >>= _ = (_ >>= _) >>= _
  rw [fl_bind_assoc, fl_bind_assoc]
  refine join_congr _ Based b (by decide +kernel) fun p => ?_
  have q : ∀ s, Q s → joinedBy (joinSets [(96, 24), (6, 1)]) (firstSets x) p s = joinedBy (joinSets [(96, 24), (6, 1)]) (startSets x) p s :=
    fun s h => joinedBy_congr _ p fun e => b s (h e)
  refine join_congr _ Q q (by decide +kernel) fun p' => congrArg pure (funext fun j => sum_congr rfl fun s hs => ?_)
  have all : ∀ s < 128, ((joinSets [(120, 7)]).findIdx? fun x => x.1 ||| x.2 = s) = none → Q s := by decide +kernel
  rw [joinedBy_congr _ p' fun e => q s (all s (mem_range.1 (mem_filter.1 hs).1) e)]
theorem opens_coins' (hK : 0 < K) : Unrolls (noiseAndMasks K b) (coinPairClaims K b) fun r =>
    coinMid K b 1 ((List.range (15 * K)).map (testOf b (pairsOf K r))) fun k => startSets (gateOf b (pairsOf K r) k) :=
  (opens_coins b hK).congr fun r _ => by simp only [coinMid, hot_start]
/-- The claims of step s, and the state after it. -/
def midClaims (K s : ℕ) (L : List (List (S × S))) (M : ℕ → ℕ → S) : List (Relation S) :=
  L.flatMap roundClaims ++ (List.range (2 * K)).flatMap fun k => joinClaims (stageSets s) (M k)
def setsAfter (s first : ℕ) (M : ℕ → ℕ → S) (r : List (Fp × S)) (k : ℕ) : ℕ → S :=
  joinedBy (stageSets s) (M k) (heldOf (((r.drop first).drop ((stageSets s).length * k)).take (stageSets s).length))
theorem opens_mid (hK : 0 < K) {s : ℕ} (h1 : 1 ≤ s) (h5 : s ≤ 5) {L : List (List (S × S))} (hL : L ≠ []) (h2 : ∀ l ∈ L, 2 ≤ l.length)
    (M : ℕ → ℕ → S) : Unrolls (coinMid K b s L M) (midClaims K s L M) fun r => let first := (L.flatMap roundClaims).length
      coinMid K b (s + 1) (joinAll L ((r.take first).map (·.2))) (setsAfter s first M r) := by
  have ht := (opens_tests (n := 5 - s) hL h2 lessOf).map fun (l : List S) i => l.getD i 0
  rw [show 5 - s + 1 = 6 - s by omega] at ht
  by_cases hs : s = 1 ∨ s = 2
  · have hh := opens_all_same (m := (stageSets s).length) (n := 2 * K) (by omega) (fun k _ => opens_hot hs (M k))
      fun _ _ => by simp [joinClaims]
    refine ((ht.par hh).bind _).congr fun r _ => ?_
    simp only [coinMid, show 6 - (s + 1) = 5 - s by omega, setsAfter]
  · have e : ∀ t, ¬ (t = 1 ∨ t = 2) → ∀ m : ℕ → S, hotFrom t m = pure (oneHot m) := fun t ht m => by
      rw [hotFrom, if_neg (by omega), if_neg (by omega)]
    have e0 : stageSets s = [] := by rw [stageSets, if_neg (by omega), if_neg (by omega)]
    unfold coinMid
    simp only [e s hs, e (s + 1) (by omega), all_pure]
    refine (((ht.par_pure _).bind _).of_eq (by simp [midClaims, e0, joinClaims])).congr fun r hr => ?_
    have hr' : r.length = (L.flatMap roundClaims).length := by simpa [midClaims, e0, joinClaims] using hr
    simp only [show 6 - (s + 1) = 5 - s by omega, List.take_of_length_le hr'.le, setsAfter, e0]
    rfl
theorem mid_six (L : List (List (S × S))) (M : ℕ → ℕ → S) : coinMid K b 6 L M =
    coinEnd K b (fun i => (L.map lessOf).getD i 0) fun k => if k < 2 * K then oneHot (M k) else 0 := by
  have e : ∀ m : ℕ → S, hotFrom 6 m = pure (oneHot m) := fun _ => rfl
  have e' : ∀ l : List (S × S), lessOf <$> mergeRounds (6 - 6) l = pure (lessOf l) := fun _ => rfl
  simp only [coinMid, e, e', all_pure, sideBy_pure]
  rfl
/-- The claims of the last step, and what the coins give on its results. -/
def endClaims (K : ℕ) (lt : ℕ → S) (hot : ℕ → ℕ → S) : List (Relation S) :=
  claimList none (2 * K) [] (fun k => lt (15 * (k / 2) + 13 + k % 2)) ++
    (List.range (2 * K)).flatMap fun k => claimList (some true) 121 [] (tiedOf b lt hot k)
def coinsOf (K : ℕ) (r : List (Fp × S)) (i : ℕ) : Option (ℕ → S) :=
  if i < K then ([2 * i, 2 * i + 1].find? (shownOf r · = 1)).map fun k => heldOf (((r.drop (2 * K)).drop (121 * k)).take 121) else none
theorem opens_end (hK : 0 < K) (lt : ℕ → S) (hot : ℕ → ℕ → S) : Unrolls (coinEnd K b lt hot) (endClaims b K lt hot) fun r =>
    if ∀ i < 2 * K, shownOf r i = 0 ∨ shownOf r i = 1 then pure (coinsOf K r) else .fail := by
  have hg := (opens_tell (2 * K) [] fun k => lt (15 * (k / 2) + 13 + k % 2)).bind
    fun y => need (S := S) (∀ i < 2 * K, y i = 0 ∨ y i = 1) >>= fun _ => pure y
  have hm := opens_all_same (m := 121) (n := 2 * K) (by omega) (fun k _ => opens_masked true 121 [] (tiedOf b lt hot k))
    fun _ _ => claimList_length ..
  refine ((hg.par hm).bind _).congr fun r _ => ?_
  have e : ∀ i < 2 * K, shownOf (r.take (2 * K)) i = shownOf r i := fun i hi => shownOf_take r _ i hi
  simp only [claimList_length, fl_pure_bind, all_pure, need]
  by_cases h : ∀ i < 2 * K, shownOf r i = 0 ∨ shownOf r i = 1
  · rw [if_pos h, if_pos fun i hi => e i hi ▸ h i hi, fl_pure_bind, pure_par_pure, fl_pure_bind]
    refine congrArg pure (funext fun i => ?_)
    unfold coinsOf
    split
    · rename_i hi
      simp only [List.find?_cons, List.find?_nil, e (2 * i) (by omega), e (2 * i + 1) (by omega)]
      split
      · simp [show 2 * i < 2 * K by omega]
      · split <;> simp [show 2 * i + 1 < 2 * K by omega]
    · rfl
  · rw [if_neg h, if_neg fun h' => h fun i hi => e i hi ▸ h' i hi, fl_fail_bind, fail_par, fl_fail_bind]
end Refine.Moulin
