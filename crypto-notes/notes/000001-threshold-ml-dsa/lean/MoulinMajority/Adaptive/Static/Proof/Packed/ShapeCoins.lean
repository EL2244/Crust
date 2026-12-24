-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapeCoins`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeProf
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchUses
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof

theorem flatMap_replicate (L : List ℕ) (a : ℕ → ℕ) (x : Option Bool) :
    L.flatMap (fun i => List.replicate (a i) x) = List.replicate (L.map a).sum x := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [List.flatMap_cons, ih, List.replicate_append_replicate]
theorem sumProf_rep {L : List ℕ} {F : ℕ → ℕ → List (Option Bool) × ℕ} {x : Option Bool} {a : ℕ → ℕ} {e j : ℕ}
    (h : ∀ i ∈ L, F i j = (List.replicate (a i) x, e * a i)) :
    sumProf L F j = (List.replicate (L.map a).sum x, e * (L.map a).sum) := by
  have e1 : (L.flatMap fun i => (F i j).1) = L.flatMap fun i => List.replicate (a i) x := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.flatMap_cons]
      rw [h i (by simp), ih fun k hk => h k (by simp [hk])]
  have e2 : (L.map fun i => (F i j).2) = L.map fun i => e * a i := List.map_congr_left fun i hi => by rw [h i hi]
  simp only [sumProf]
  rw [e1, e2, flatMap_replicate, List.sum_map_mul_left]

theorem prof_masked {kept : Bool} {n : ℕ} {p : Pairs Affine} {v : ℕ → Affine} :
    (maskedOpen kept n p v).Prof (fun o => o.isSome) 1 (oneProf (List.replicate n (some kept), n * p.length)) := by
  unfold maskedOpen
  rw [Program.prof_map_iff]
  exact prof_claims fun _ => rfl
theorem prof_times {n : ℕ} {x y : ℕ → Affine} :
    (mulShared n x y).Prof (fun o => o.isSome) 1 (oneProf (List.replicate n (some false), n)) :=
  prof_masked.mono (fun j _ => by simp [oneProf]) fun _ h => h
theorem prof_paired {g : ℕ} {b : ℕ → Affine} :
    (paired g b).Prof (fun o => o.isSome) 1 (oneProf (List.replicate g (some false), g)) := prof_times
theorem prof_good {n : ℕ} {lt : ℕ → Affine} : (revealBits n lt).Prof (fun _ => True) 1 (oneProf (List.replicate n none, 0)) := by
  have ht : (reveal n [] lt).Prof (fun o => o.isSome) 1 (oneProf (List.replicate n none, 0)) := by
    unfold reveal
    rw [Program.prof_map_iff]
    exact (prof_claims fun _ => rfl).mono (fun j _ => by simp [oneProf]) fun _ h => h
  have := ht.bind (s₂ := 0) (Q := fun _ => True) (f := fun y : ℕ → Moulin.Fp =>
      (need (∀ i < n, y i = 0 ∨ y i = 1) : Program Affine Unit).bind fun _ => pure y)
    (fun y _ => by unfold need; split <;> trivial) (fun h => by simp at h)
  exact this

theorem quiet_round_one (l : List (Affine × Affine)) :
    Quiet (if l.length < 2 then 0 else 1) (oneProf (List.replicate (l.length - 1) (some false), l.length - 1)) := by
  intro j hj
  split_ifs at hj with e
  · unfold oneProf
    split_ifs
    · rw [show l.length - 1 = 0 by omega]; rfl
    · rfl
  · exact quiet_one _ j hj
theorem prof_round : ∀ l : List (Affine × Affine), (mergeRound l).Prof (fun o => ∃ l', o = some l' ∧ l'.length = (l.length + 1) / 2)
    (if l.length < 2 then 0 else 1) (oneProf (List.replicate (l.length - 1) (some false), l.length - 1))
  | [] => ⟨[], rfl, rfl⟩
  | [x] => ⟨[x], rfl, by simp⟩
  | x :: y :: l => by
    obtain ⟨c, hc, hcl⟩ : ∃ c, (if l = [] then 1 else 2) = c ∧ c + (l.length - 1) = l.length + 1 := by
      by_cases e : l = []
      · exact ⟨1, by simp [e], by simp [e]⟩
      · exact ⟨2, by simp [e], by have := List.length_pos_iff.2 e; omega⟩
    have hp := (prof_times (n := c) (x := fun _ => x.2) (y := fun i => if i = 0 then y.1 else y.2)).par (prof_round l)
      (quiet_one _) (quiet_round_one l) (fun h => by split_ifs at h <;> omega) (fun _ h => by
        obtain ⟨l', e, -⟩ := h; cases e)
    rw [mergeRound, hc, Program.prof_map_iff]
    rw [show max 1 (if l.length < 2 then 0 else 1) = 1 by split_ifs <;> rfl] at hp
    rw [show (if (x :: y :: l).length < 2 then 0 else 1) = 1 by simp]
    refine hp.mono (fun j hj => ?_) fun o ho => ?_
    · obtain rfl : j = 0 := by omega
      simp only [joinProf, oneProf, if_true, List.replicate_append_replicate, List.length_cons]
      rw [hcl]; simp
    · cases o with
      | none =>
        rcases ho with ho | ⟨l', e, -⟩
        · simp at ho
        · cases e
      | some z =>
        obtain ⟨-, l', e, hl'⟩ := ho
        cases e
        refine ⟨_, rfl, ?_⟩
        simp only [List.length_cons, hl']
        omega
theorem prof_rounds : ∀ (r : ℕ) (l : List (Affine × Affine)), (∀ j < r, 2 ≤ lenAfter j l.length) →
    (mergeRounds r l).Prof (fun o => ∃ l', o = some l' ∧ l'.length = lenAfter r l.length) r
      (fun j => if j < r then (List.replicate (lenAfter j l.length - 1) (some false), lenAfter j l.length - 1) else ([], 0))
  | 0, l, _ => ⟨l, rfl, rfl⟩
  | r + 1, l, h => by
    have h0 : 2 ≤ l.length := h 0 (by omega)
    have hr := prof_round l
    rw [if_neg (by omega)] at hr
    have := Program.Prof.bind (s₁ := 1) (s₂ := r) (f := mergeRounds r) (Q := fun o => ∃ l', o = some l' ∧ l'.length = lenAfter (r + 1) l.length)
      (F := fun j => if j < r + 1 then (List.replicate (lenAfter j l.length - 1) (some false), lenAfter j l.length - 1) else ([], 0))
      (hr.mono (fun j hj => by obtain rfl : j = 0 := by omega
                               simp [oneProf, lenAfter]) fun o ho => ho)
      (fun a ha => by
        obtain ⟨l', e, hl'⟩ := ha
        rw [← Option.some.inj e] at hl'
        have ih := prof_rounds r a fun j hj => by
          have := h (j + 1) (by omega)
          rwa [lenAfter, ← hl'] at this
        refine ih.mono (fun j hj => ?_) fun o ho => ?_
        · simp only [show j + 1 < r + 1 by omega, hj, if_true, lenAfter, hl']
        · obtain ⟨l'', e', hl''⟩ := ho
          exact ⟨l'', e', by rw [hl'', hl']; rfl⟩)
      (fun ⟨l', e, _⟩ => by cases e)
    rw [show 1 + r = r + 1 by omega] at this
    exact this
theorem prof_less (x : Num Affine) (k : ℕ) (h : ∀ j < 5, 2 ≤ lenAfter j x.g) :
    (x.less k).Prof (fun o => o.isSome) 5
      (fun j => if j < 5 then (List.replicate (lenAfter j x.g - 1) (some false), lenAfter j x.g - 1) else ([], 0)) := by
  have hl : (x.segments k).length = x.g := by simp [Num.segments]
  unfold Num.less
  rw [Program.prof_map_iff]
  have := prof_rounds 5 (x.segments k) (by rw [hl]; exact h)
  rw [hl] at this
  exact this.mono (fun _ _ => rfl) fun o ho => by obtain ⟨l', rfl, -⟩ := ho; rfl

def hotProf (j : ℕ) : List (Option Bool) × ℕ :=
  if j = 0 then (List.replicate 12 (some false), 12) else if j = 1 then (List.replicate 105 (some false), 105) else ([], 0)
theorem prof_join (stage : List (ℕ × ℕ)) (m : ℕ → Affine) {n : ℕ}
    (hn : (stage.flatMap fun s => ((List.range 128).filter fun x => 0 < x ∧ x &&& s.1 = x).product
      ((List.range 128).filter fun x => 0 < x ∧ x &&& s.2 = x)).length = n) :
    (monomials stage m).Prof (fun o => o.isSome) 1 (oneProf (List.replicate n (some false), n)) := by
  unfold monomials
  dsimp only
  subst hn
  exact prof_times.bind (s₂ := 0) (fun p _ => rfl) (fun h => by simp at h)
theorem prof_hot (x : Num Affine) : x.oneHot.Prof (fun o => o.isSome) 2 hotProf := by
  unfold Num.oneHot
  dsimp only
  refine Program.Prof.bind (s₁ := 2) (s₂ := 0) (P := fun o => o.isSome) ?_ (fun m _ => rfl) (fun h => by simp at h)
  refine Program.Prof.bind (s₁ := 1) (s₂ := 1) (P := fun o => o.isSome)
    ((prof_join _ _ Prog.join_one).mono (fun j hj => ?_) fun _ h => h)
    (fun m _ => (prof_join _ _ Prog.join_two).mono (fun j hj => ?_) fun _ h => h) (fun h => by simp at h)
  · obtain rfl : j = 0 := by omega
    rfl
  · obtain rfl : j = 0 := by omega
    rfl
def testCost (u j : ℕ) : ℕ := if j < 5 then lenAfter j (if u < 13 then 23 else 22) - 1 else 0
def hotCost (j : ℕ) : ℕ := if j = 0 then 12 else if j = 1 then 105 else 0
theorem hotProf_eq (j : ℕ) : hotProf j = (List.replicate (hotCost j) (some false), 1 * hotCost j) := by
  unfold hotProf hotCost
  split_ifs <;> simp

theorem testCost_sum (j : ℕ) (hj : j < 5) :
    ((List.range 15).map fun u => testCost u j).sum = [328, 163, 75, 30, 15].getD j 0 := by
  interval_cases j <;> decide

theorem prof_test (x : Num Affine) (k u : ℕ) (hx : x.g = if u < 13 then 23 else 22) :
    (x.less k).Prof (fun o => o.isSome) 5 fun j => (List.replicate (testCost u j) (some false), 1 * testCost u j) := by
  have hg : ∀ j < 5, 2 ≤ lenAfter j x.g := by
    rw [hx]
    split_ifs
    · decide
    · decide
  refine (prof_less x k hg).mono (fun j hj => ?_) fun _ h => h
  simp only [testCost, hj, if_true, one_mul, hx]

theorem prof_middle (K : ℕ) (hK : 0 < K) (test : ℕ → Program Affine Affine) (hot : ℕ → Program Affine (ℕ → Affine))
    (ht : ∀ n, (test n).Prof (fun o => o.isSome) 5 fun j => (List.replicate (testCost (n % 15) j) (some false),
      1 * testCost (n % 15) j))
    (hh : ∀ k, (hot k).Prof (fun o => o.isSome) 2 hotProf) :
    ((all (15 * K) test).par (all (2 * K) hot)).Prof (bothOf (fun o => o.isSome) (fun o => o.isSome)) 5
      fun j => coinProf K (j + 1) := by
  refine (Program.Prof.par
    (prof_all (n := 15 * K) (s := 5) (P := fun _ o => o.isSome)
      (F := fun n j => (List.replicate (testCost (n % 15) j) (some false), 1 * testCost (n % 15) j)) (by omega)
      (fun n _ => ht n) (fun n _ j hj => by simp [testCost, show ¬ j < 5 by omega]) (fun _ _ => by simp))
    (prof_all (n := 2 * K) (s := 2) (P := fun _ o => o.isSome) (F := fun _ => hotProf) (by omega)
      (fun k _ => hh k) (fun k _ j hj => by simp [hotProf, show j ≠ 0 by omega, show j ≠ 1 by omega])
      (fun _ _ => by simp))
    (quiet_sum fun n _ j hj => by simp [testCost, show ¬ j < 5 by omega])
    (quiet_sum fun k _ j hj => by simp [hotProf, show j ≠ 0 by omega, show j ≠ 1 by omega]) (by omega)
    (fun _ h => by simp at h)).mono (fun j hj => ?_) fun _ h => h
  have hj5 : j < 5 := hj
  clear hj
  simp only [joinProf]
  rw [sumProf_rep (a := fun n => testCost (n % 15) j) (e := 1) (fun n _ => rfl),
    sumProf_rep (a := fun _ => hotCost j) (e := 1) (fun k _ => hotProf_eq j), Prog.sum_periodic (fun u => testCost u j) K,
    List.replicate_append_replicate]
  simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, one_mul]
  rw [testCost_sum j hj5]
  interval_cases j <;> simp [coinProf, coinCount, hotCost] <;> ring

theorem prof_final (K : ℕ) (hK : 0 < K) (lt : ℕ → Affine) (v : ℕ → ℕ → Affine) :
    ((revealBits (2 * K) lt).par (all (2 * K) fun k => maskedOpen true 121 [] (v k))).Prof
      (bothOf (fun _ => True) (fun o => o.isSome)) 1 fun j => coinProf K (j + 6) := by
  refine (prof_good.par
    (prof_all (n := 2 * K) (s := 1) (P := fun _ o => o.isSome)
      (F := fun _ => oneProf (List.replicate 121 (some true), 121 * 0)) (by omega)
      (fun k _ => (prof_masked (kept := true) (n := 121) (p := [])).mono (fun _ _ => rfl) fun _ h => h)
      (fun _ _ => quiet_one _) (fun _ _ => by simp))
    (quiet_one _) (quiet_sum fun _ _ => quiet_one _) (by omega) (by omega)).mono (fun j hj => ?_) fun _ h => h
  obtain rfl : j = 0 := by omega
  simp only [joinProf]
  rw [sumProf_rep (a := fun _ => 121) (e := 0) (x := some true)
    (fun k _ => by simp only [oneProf, if_true, Nat.mul_zero, Nat.zero_mul])]
  simp [coinProf, oneProf, List.map_const', List.sum_replicate]
  ring

set_option maxHeartbeats 1000000 in
theorem Packed.coins_prof : CoinsProf := by
  intro K hK b
  unfold noiseAndMasks
  refine Program.Prof.bind (s₁ := 1) (s₂ := 6) (P := fun o => o.isSome) ?_ (fun p _ => ?_) (fun h => by simp at h)
  · refine (prof_all (P := fun _ o => o.isSome) (F := fun _ => oneProf (List.replicate 320 (some false), 320)) hK
      (fun i _ => prof_paired) (fun i _ => quiet_one _) (fun i _ => by simp)).mono (fun j hj => ?_) fun _ h => h
    obtain rfl : j = 0 := by omega
    rw [sumProf_rep (a := fun _ => 320) (e := 1) (x := some false) (fun i _ => by simp only [oneProf, if_true, one_mul])]
    simp [coinProf, coinCount, List.map_const', List.sum_replicate, mul_comm]
  dsimp only
  refine Program.Prof.bind (s₁ := 5) (s₂ := 1) (P := bothOf (fun o => o.isSome) (fun o => o.isSome))
    (prof_middle K hK _ _ (fun n => ?_) (fun k => prof_hot _)) (fun z _ => ?_) (fun h => by simp [bothOf] at h)
  · split
    · exact prof_test _ _ _ (by simp [*])
    · exact prof_test _ _ _ (by simp [*])
  obtain ⟨lt, hot⟩ := z
  dsimp only
  refine Program.Prof.bind (s₁ := 1) (s₂ := 0) (P := bothOf (fun _ => True) (fun o => o.isSome))
    (prof_final K hK _ _) (fun z _ => ?_) (fun _ => ⟨rfl, trivial⟩)
  obtain ⟨y, tied⟩ := z
  exact trivial
end MoulinMajority.Adaptive
