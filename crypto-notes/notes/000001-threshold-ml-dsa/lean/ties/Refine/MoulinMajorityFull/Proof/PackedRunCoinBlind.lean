import Refine.MoulinMajorityFull.Proof.PackedRunCoinDefs
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Classical Finset Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {α β : Type} {n K : ℕ}

def Blind (p : Program Fp α) : Prop :=
  (∀ r r' : List (Fp × Fp), r.map (·.2) = r'.map (·.2) → p.next r = p.next r') ∧ ∀ c ∈ p.first, c.pairs ≠ []
theorem blind_done (a : α) : Blind (done a : Program Fp α) := ⟨fun _ _ _ => rfl, nofun⟩
theorem Blind.map {p : Program Fp α} (h : Blind p) (g : α → β) : Blind (g <$> p) :=
  ⟨fun r r' e => by rw [next_map, next_map, h.1 r r' e], by rw [first_map]; exact h.2⟩
theorem Blind.bind {p : Program Fp α} (h : Blind p) {f : α → Program Fp β} (hf : ∀ a, p = done a → Blind (f a)) : Blind (p >>= f) := by
  cases p with
  | done a => exact hf a rfl
  | fail => exact ⟨fun _ _ _ => rfl, nofun⟩
  | step c k => exact ⟨fun r r' e => congrArg (· >>= f) (h.1 r r' e), h.2⟩
theorem Blind.sends {p : Program Fp α} (h : Blind p) (e : p.Flies) (f : α → Program Fp β) : Blind (p >>= f) :=
  h.bind fun a ha => by subst ha; exact e.elim
theorem Blind.par {p : Program Fp α} {q : Program Fp β} (h : Blind p) (h' : Blind q) : Blind (p.par q) := by
  cases p with
  | done a => exact h'.map _
  | fail => cases q <;> exact ⟨fun _ _ _ => rfl, nofun⟩
  | step c k =>
    cases q with
    | done b => rw [par_done]; exact h.map _
    | fail => exact ⟨fun _ _ _ => rfl, nofun⟩
    | step c' k' =>
      refine ⟨fun r r' e => ?_, fun x hx => (List.mem_append.1 hx).elim (h.2 x) (h'.2 x)⟩
      have a := h.1 (r.take c.length) (r'.take c.length) (by rw [List.map_take, List.map_take, e])
      have b := h'.1 (r.drop c.length) (r'.drop c.length) (by rw [List.map_drop, List.map_drop, e])
      exact congrArg₂ Program.par a b
theorem blind_times (n : ℕ) (x y : ℕ → Fp) : Blind (mulShared n x y) := by
  refine ⟨fun r r' e => congrArg done (funext fun i => ?_), fun c hc => ?_⟩
  · have := congrArg (·[i]?) e
    simp only [List.getElem?_map] at this
    show (r.getD i 0).2 = (r'.getD i 0).2
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    cases h : r[i]? <;> cases h' : r'[i]? <;> simp_all
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc; simp
theorem blind_beside {l : List (Program Fp α)} (h : ∀ p ∈ l, Blind p) : Blind (beside l) := by
  induction l with
  | nil => exact blind_done _
  | cons p l ih => exact ((h p (.head _)).par (ih fun q hq => h q (.tail _ hq))).map _
theorem blind_side [Zero α] {l : List (Program Fp α)} (h : ∀ p ∈ l, Blind p) : Blind (sideBySide l) := (blind_beside h).map _
theorem blind_round : ∀ l : List (Fp × Fp), Blind (mergeRound l)
  | [] => blind_done _
  | [_] => blind_done _
  | _ :: _ :: l => by rw [mergeRound]; exact ((blind_times _ _ _).par (blind_round l)).map _
theorem blind_rounds : ∀ (n : ℕ) (l : List (Fp × Fp)), Blind (mergeRounds n l)
  | 0, _ => blind_done _
  | n + 1, l => (blind_round l).bind fun a _ => blind_rounds n a
theorem blind_tests (L : List (List (Fp × Fp))) : Blind (testsOf n L) := blind_side fun p hp => by
  simp only [List.mem_map] at hp
  obtain ⟨_, ⟨k, -, rfl⟩, rfl⟩ := hp
  exact (blind_rounds n k).map _
theorem blind_join (s : List (ℕ × ℕ)) (m : ℕ → Fp) : Blind (monomials s m) := by
  rw [join_eq]; exact (blind_times _ _ _).sends trivial _
theorem hot_sends (x : MoulinMajority.Num Fp) : x.oneHot.Flies := by rw [hot_eq]; exact (((join_facts _ _).1.bind _).1.bind _).1
theorem hotAfter_sends (s : ℕ → Fp) : (hotAfter s).Flies := ((join_facts _ _).1.bind _).1
theorem blind_hot (x : MoulinMajority.Num Fp) : Blind x.oneHot := by
  rw [hot_eq]; exact ((blind_join _ _).sends (join_facts _ _).1 _).sends ((join_facts _ _).1.bind _).1 _
theorem blind_hotAfter (s : ℕ → Fp) : Blind (hotAfter s) := (blind_join _ _).sends (join_facts _ _).1 _

theorem tests_live (L : List (List (Fp × Fp))) : (testsOf n L).Live := by
  refine (live_map ..).2 (live_beside fun p hp => ?_).1
  simp only [List.mem_map] at hp
  obtain ⟨_, ⟨k, -, rfl⟩, rfl⟩ := hp
  refine (live_map ..).2 ?_
  cases n with
  | zero => trivial
  | succ n => exact (rounds_facts n k).1
theorem side_live [Zero α] {l : List (Program Fp α)} (h : ∀ p ∈ l, p.Live) : (sideBySide l).Live := (live_map ..).2 (live_beside h).1
theorem side_rows [Zero α] {f : ℕ → List (Program Fp α)} (hK : 0 < K) (h : ∀ i, f i ≠ [] ∧ ∀ p ∈ f i, p.Flies) :
    (sideBySide (rowsOf K f)).Flies := by
  refine side_sends (fun p hp => ?_) ?_
  · obtain ⟨i, -, u⟩ := List.mem_flatMap.1 hp; exact ((h i).2 p u).live
  · obtain ⟨p, u⟩ := List.exists_mem_of_ne_nil _ (h 0).1
    exact ⟨p, List.mem_flatMap.2 ⟨0, List.mem_range.2 hK, u⟩, (h 0).2 p u⟩

theorem all_congr [Zero α] {f g : ℕ → Program Fp α} (h : ∀ i < n, f i = g i) : all n f = all n g := by
  rw [all_eq, all_eq, List.map_congr_left fun i hi => h i (List.mem_range.1 hi)]
theorem masked_congr {b : Bool} {P P' : Pairs Fp} {v v' : ℕ → Fp}
    (h : ∀ k < n, (P.map fun x => (x.1 k, x.2 k)) = P'.map fun x => (x.1 k, x.2 k)) (h' : ∀ k < n, v k = v' k) :
    maskedOpen b n P v = maskedOpen b n P' v' := by
  unfold maskedOpen openRelations
  rw [List.map_congr_left fun k hk => by rw [h k (List.mem_range.1 hk), h' k (List.mem_range.1 hk)]]
theorem times_congr {x y x' y' : ℕ → Fp} (h : ∀ k < n, x k = x' k ∧ y k = y' k) : mulShared n x y = mulShared n x' y' :=
  masked_congr (fun k hk => by simp [(h k hk).1, (h k hk).2]) fun _ _ => rfl
theorem join_congr {s : List (ℕ × ℕ)} {D} (hs : Reads D (setsOf s)) {m m' : ℕ → Fp} (h : ∀ x < 128, m x = m' x)
    {f f' : (ℕ → Fp) → Program Fp β} (hf : ∀ a a' : ℕ → Fp, (∀ x < 128, a x = a' x) → f a = f' a') :
    (monomials s m >>= f) = (monomials s m' >>= f') := by
  rw [join_eq, join_eq, times_congr (x' := fun i => m' ((setsOf s).getD i 0).1) (y' := fun i => m' ((setsOf s).getD i 0).2) fun k hk => by
    have := hs.1 _ (List.getElem_mem hk)
    rw [List.getD_eq_getElem _ _ hk]
    exact ⟨h _ this.2.2.1, h _ this.2.2.2.1⟩]
  generalize (mulShared _ _ _ : Program Fp (ℕ → Fp)) = w
  have e (g : (ℕ → Fp) → ℕ → Fp) (f : (ℕ → Fp) → Program Fp β) : ((w >>= fun p => pure (g p)) >>= f) = w >>= fun p => f (g p) := by
    induction w with
    | done a => rfl
    | fail => rfl
    | step c k ih => rw [bind_step', bind_step', bind_step']; congr 1; funext r; exact ih r
  rw [e, e]
  refine congrArg _ (funext fun r => hf _ _ fun x hx => ?_)
  unfold joinEnd
  cases (setsOf s).findIdx? fun s => union s = x <;> simp [h x hx]
variable {b b' p : ℕ → Fp}
theorem hot_congr (h : ∀ j < 764, b j = b' j) {k : ℕ} (hk : k < 2) : (coinGate b p k).oneHot = (coinGate b' p k).oneHot := by
  have e (x : MoulinMajority.Num Fp) : x.oneHot = monomials stage1 x.single >>= fun m => monomials stage2 m >>= fun m => pure (hotEnd m) := by
    rw [hot_eq, (join_facts stage1 x.single).1.eq]; rfl
  rw [e, e]
  refine join_congr reads1.1 (fun x hx => ?_) fun a a' ha => join_congr reads2.1 ha fun c c' hc => congrArg done (funext fun j => ?_)
  · unfold Num.single
    have : x.log2 < 7 := by
      rcases Nat.eq_zero_or_pos x with rfl | h0
      · decide
      · exact (Nat.log2_lt (by omega)).2 hx
    simp only [coinGate, after, h (676 + 44 * k + (37 + x.log2)) (by omega)]
  · exact Finset.sum_congr rfl fun s hs => by rw [hc s (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)]
theorem seg_congr (h : ∀ j < 764, b j = b' j) {u : ℕ} (hu : u < 15) : coinSeg b p u = coinSeg b' p u := by
  unfold coinSeg
  split <;> refine List.map_congr_left fun i hi => ?_
  · have : i < 23 := List.mem_range.1 (List.mem_reverse.1 hi)
    have : min u 11 ≤ 11 := min_le_right _ _
    simp only [coinNum, after, h (46 * min u 11 + (2 * i + 1)) (by omega), h (46 * min u 11 + 2 * i) (by omega)]
  · have : i < 22 := List.mem_range.1 (List.mem_reverse.1 hi)
    simp only [coinGate, after, h (676 + 44 * (u - 13) + (2 * i + 1)) (by omega), h (676 + 44 * (u - 13) + 2 * i) (by omega)]
theorem last_congr {b b' p p' : ℕ → ℕ → Fp} {lt hot} (h : ∀ i < K, (∀ j < 764, b i j = b' i j) ∧ p i = p' i) :
    coinsLast K b p lt hot = coinsLast K b' p' lt hot := by
  unfold coinsLast
  rw [all_congr fun k hk => masked_congr (P' := []) (v' := coinTie b' p' lt hot k) (fun _ _ => rfl) fun j _ => ?_]
  cases j with
  | succ j => rfl
  | zero =>
    obtain ⟨h1, h2⟩ := h (k / 2) (by omega)
    have := Nat.mod_lt k (show 0 < 2 by omega)
    simp only [coinTie, coinGn, h2, coinGate, Num.val, after]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · exact Finset.sum_congr rfl fun j hj => by rw [h1 _ (by have := Finset.mem_range.1 hj; omega)]
    · exact Finset.sum_congr rfl fun j hj => by rw [h1 _ (by have := Finset.mem_range.1 hj; omega)]
theorem first_congr {b b' p p' : ℕ → ℕ → Fp} (h : ∀ i < K, (∀ j < 764, b i j = b' i j) ∧ p i = p' i) :
    coinsOn K b p 5 (coinTests K b p) (coinHots K b p) = coinsOn K b' p' 5 (coinTests K b' p') (coinHots K b' p') := by
  have t : coinTests K b p = coinTests K b' p' := List.flatMap_congr fun i hi => by
    obtain ⟨h1, h2⟩ := h i (List.mem_range.1 hi)
    rw [h2]; exact List.map_congr_left fun u hu => seg_congr h1 (List.mem_range.1 hu)
  have g : coinHots K b p = coinHots K b' p' := List.flatMap_congr fun i hi => by
    obtain ⟨h1, h2⟩ := h i (List.mem_range.1 hi)
    rw [h2, hot_congr h1 (show 0 < 2 by omega), hot_congr h1 (show 1 < 2 by omega)]
  rw [t, g, coinsOn, coinsOn]
  exact congrArg _ (funext fun z => last_congr h)
theorem coins_congr {b b' : ℕ → ℕ → Fp} (h : ∀ i < K, ∀ j < 764, b i j = b' i j) : noiseAndMasks K b = noiseAndMasks K b' := by
  rw [Circ.coins_eq, Circ.coins_eq, all_congr (f := fun i => MoulinMajority.paired 320 fun j => b i (pastNoise j)) (g := fun i => MoulinMajority.paired 320 fun j => b' i (pastNoise j)) fun i hi =>
    times_congr fun k hk => ⟨h i hi _ (by unfold pastNoise; split <;> omega), h i hi _ (by unfold pastNoise; split <;> omega)⟩]
  exact congrArg _ (funext fun p => first_congr fun i hi => ⟨h i hi, rfl⟩)
end Refine.MoulinMajorityFull.PackedRun
