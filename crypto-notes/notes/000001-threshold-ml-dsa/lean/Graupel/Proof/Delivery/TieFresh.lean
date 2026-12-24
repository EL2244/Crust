import Graupel.Proof.Delivery.TieFreshBase
import Graupel.Proof.Delivery.TiePlan
open Common.Hop Graupel.Proof Graupel.Reshare
/-! # Graupel: the short program makes its calls at new points

The short program is followed call by call. Each point that it asks is new, except for collisions among
the names of the blocks, the digests that make μ and the commitment hashes of the 16 challenges. So its answers have the
law of independent draws, which is the law that drawn reads. -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Common (avg avg_pure lazy lazyT lazy_bind lazy_ask_none lazyT_ret)
open scoped ENNReal

/-! ## The points of the short program -/
/-- The kind of a point, in the order in which the short program first asks points of that kind. -/
def kindOf : Calls → ℕ
  | .inr (.expandA _) | .inr (.halvesSk _) | .inr (.halvesOk _) => 0
  | .inl (_, .coins _ _ .coinOpener _) => 1
  | .inr (.coinCommit ..) => 2
  | .inr (.coin ..) => 3
  | .inr (.blockId ..) => 4
  | .inr (.streams _) => 5
  | .inl (_, .coins _ _ .wideNoise _) => 6
  | .inl (_, .coins _ _ .narrowNoise _) => 7
  | .inl (_, .pad _ _ .w _) => 8
  | .inr (.H _) => 9
  | _ => 10
/-- The table holds no point of kind s or later. -/
def Clean (s : ℕ) (T : Tab Calls.Ans) : Prop := ∀ z, s ≤ kindOf z → T z = none
theorem Clean.next {s : ℕ} {T T' : Tab Calls.Ans} (h : Clean s T) (same : ∀ z, ¬ kindOf z = s → T' z = T z) :
    Clean (s + 1) T' := fun z hz => (same z (by omega)).trans (h z (by omega))
theorem Clean.drawn {s : ℕ} {T T' : Tab Calls.Ans} {P : Calls → Prop} (h : Clean s T) (kind : ∀ z, P z → kindOf z = s)
    (same : ∀ z, ¬ P z → T' z = T z) : Clean (s + 1) T' :=
  h.next fun z hz => same z fun p => hz (kind z p)

/-- One value of a uniform draw. -/
theorem avg_unif_eq {β : Type} [Fintype β] [Nonempty β] (c : β) :
    avg (unif β) (fun b => if b = c then 1 else 0) = ((Fintype.card β : ℝ≥0∞))⁻¹ := by
  rw [avg, tsum_eq_single c fun b hb => by simp [hb]]
  simp [PMF.uniformOfFintype_apply]

/-! ## Lengths and single values of hash outputs -/
theorem length_take' {m : ℕ} (hm : m ≤ 256) (o : Out) : (take m o).length = m := by
  rw [take, List.length_take, List.length_ofFn, min_eq_left hm]
theorem w1Encode_inj : Injective w1Encode := fun w w' h => funext fun i => ZMod.val_injective _
  (congrFun (bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt (w i)) (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))) i)
/-- m bytes of a uniform output take a given value with chance at most 256 ^ -m. -/
theorem take_eq_le {m : ℕ} (hm : m ≤ 256) (c : Bytes) :
    avg (unif Out) (fun o => if take m o = c then 1 else 0) ≤ (256⁻¹ : ℝ≥0∞) ^ m := by
  let cv (l : Fin 256) : Fin 256 := c.getD l.val 0
  have imp (o : Out) (h : take m o = c) (l : Fin 256) (hl : l.val < m) : o l = cv l := by
    have hl' : l.val < (List.ofFn o).length := by rw [List.length_ofFn]; exact l.2
    show o l = c.getD l.val 0
    rw [← h, take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl, List.getElem?_ofFn]
    simp
  have ind {X : Type} (p : PMF X) (E : X → Prop) [DecidablePred E] : avg p (fun o => if E o then 1 else 0) = Range.chance p E := by
    rw [Range.chance, PMF.toOuterMeasure_apply, avg]
    exact tsum_congr fun o => by by_cases h : E o <;> simp [h, Set.indicator]
  have one (l : Fin 256) : Range.chance (unif (Fin 256)) (fun x => l.val < m → x = cv l) =
      if l.val < m then 256⁻¹ else 1 := by
    by_cases hl : l.val < m
    · rw [if_pos hl, ← ind]
      simp only [hl, true_implies]
      rw [show (256⁻¹ : ℝ≥0∞) = ((Fintype.card (Fin 256) : ℕ) : ℝ≥0∞)⁻¹ by rw [Fintype.card_fin]; norm_num, ← avg_unif_eq (cv l)]
      exact congrArg _ (funext fun x => by split_ifs <;> simp_all)
    · rw [if_neg hl]
      exact Range.chance_eq_one _ fun x _ h => absurd h hl
  have e : unif Out = each 256 fun _ => unif (Fin 256) := (Weights.each_unif 256).symm
  calc avg (unif Out) (fun o => if take m o = c then 1 else 0)
      ≤ avg (unif Out) (fun o => if ∀ l : Fin 256, l.val < m → o l = cv l then 1 else 0) := avg_le_avg' fun o => by
        by_cases h : take m o = c
        · rw [if_pos h, if_pos (imp o h)]
        · rw [if_neg h]; exact zero_le
    _ = ∏ l : Fin 256, Range.chance (unif (Fin 256)) (fun x => l.val < m → x = cv l) := by
        rw [ind, e]; exact Range.chance_each 256 (fun _ => unif (Fin 256)) (fun l x => l.val < m → x = cv l)
    _ = ∏ l : Fin 256, (if l.val < m then (256⁻¹ : ℝ≥0∞) else 1) := Finset.prod_congr rfl fun l _ => one l
    _ ≤ (256⁻¹ : ℝ≥0∞) ^ m := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        refine pow_le_pow_of_le_one zero_le (by norm_num) ?_
        calc m = (Finset.univ.image fun i : Fin m => (Fin.castLE hm i : Fin 256)).card := by
              rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_univ, Fintype.card_fin]
          _ ≤ _ := Finset.card_le_card fun l hl => by
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
              simp [i.2]

/-! ## The stages -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- The part of drawn after the dealer's draws. -/
def after (t : Task) (a : Attempt) (κ : Keys) (co : Fin (T - 1) → RQ) : ℝ≥0∞ :=
  avg (unif (Fin 8 → Streams)) fun α => avg (unif (Party → Use.Coins .wideNoise)) fun u =>
  avg (unif (Party → Use.Coins .narrowNoise)) fun u' => avg (unif (Party → Party → Vec 6 Fq)) fun v => avg challengeDraw fun pick =>
    if E.Right κ ∧ Apart κ.table.A ∧ Good E t a κ.table (seedOf κ.sk) κ.s κ.Γ κ.table.A α
      (realShares F T N κ co t.signers (E.eval κ.table (α ⟨a.val / 7, by omega⟩)) a.position u u') (padSum t.signers v) pick
    then 1 else 0
/-- The collisions that the short program may meet: among the commitment hashes of the 16 challenges, and with the
public key. -/
def clashH : ℝ≥0∞ := (16 ^ 2 + 16) * (256⁻¹ : ℝ≥0∞) ^ 48
/-- The same, and the two digests that make μ. -/
def clashμ : ℝ≥0∞ := (256⁻¹ : ℝ≥0∞) ^ 64 + (2 * (256⁻¹ : ℝ≥0∞) ^ 64 + clashH)
/-- The same, and among the names of the eight blocks. -/
def clash : ℝ≥0∞ := 8 ^ 2 * (256⁻¹ : ℝ≥0∞) ^ 48 + clashμ
/-- One step at a new point, where the answers that fail P are given up. -/
theorem low_step {β : Type} {f : Prog Calls Calls.Ans β} {P : Calls → Prop} {d : PMF β} (h : Draws laws f P d)
    {T : Tab Calls.Ans} (new : ∀ z, P z → T z = none) {k : β → Prog Calls Calls.Ans Bool} {G e ε : ℝ≥0∞} (one : G ≤ 1)
    (Q : β → Prop) (rare : avg d (fun b => if Q b then 0 else 1) ≤ ε)
    (hk : ∀ v T', Q v → (∀ z, ¬ P z → T' z = T z) → G ≤ lazy laws (k v) T' true + e) :
    G ≤ lazy laws (f >>= k) T true + (ε + e) := by
  rw [add_comm ε e, ← add_assoc]
  refine (le_avg_ite d Q one).trans (add_le_add (h T new k _ e fun v T' same => ?_) rare)
  split_ifs with q
  exacts [hk v T' q same, zero_le]
/-- The digests that make μ, the 16 points and the 16 challenges are new points of the hash. -/
theorem hashes_low (pk : PK) (msg : Bytes) (pt : Bytes → Fin 16 → Bytes) (head : ∀ μ j, ∃ l, pt μ j = μ ++ l)
    (inj : ∀ μ, Injective (pt μ)) (X : (Fin 16 → Challenge) → Prop) [DecidablePred X] (T : Tab Calls.Ans)
    (new : ∀ x, T (Sum.inr (.H x)) = none) {G : ℝ≥0∞}
    (hG : G ≤ avg (each 16 fun _ => (unif Out).map sampleInBall) fun ch => if X ch then 1 else 0) :
    G ≤ lazy laws (digest (fun x => ora (.H x)) pk msg >>= fun μ => each 16 (fun j => ora (.H (pt μ j))) >>= fun h =>
      each 16 (fun j => sampleInBall <$> ora (.H (take 48 (h j)))) >>= fun ch => pure (decide (X ch))) T true +
      clashμ := by
  have one : G ≤ 1 := hG.trans (avg_le_one' _ fun _ => by split_ifs <;> simp)
  have dig (k : Bytes → Prog Calls Calls.Ans Bool) : digest (fun x => ora (.H x)) pk msg >>= k =
      ora (.H pk.encode) >>= fun o1 => ora (.H (take 64 o1 ++ msg)) >>= fun o2 => k (take 64 o2) := by
    show ((ora (.H pk.encode) >>= fun o1 => ora (.H (take 64 o1 ++ msg)) >>= fun o2 => pure (take 64 o2)) >>= k) = _
    rw [bind_assoc']
    refine congrArg _ (funext fun o1 => ?_)
    rw [bind_assoc']; rfl
  have call1 (x : Bytes) : Draws laws (ora (.H x)) (· = (Sum.inr (.H x) : Calls)) (unif Out) :=
    (draws_call (ν := laws) (Sum.inr (.H x) : Calls)).law (by rfl)
  have same {x y : Bytes} (e : (Sum.inr (.H x) : Calls) = Sum.inr (.H y)) : x = y := Oracle.H.inj (Sum.inr.inj e)
  have first (o : Out) (l : Bytes) : (take 64 o ++ l).take 64 = take 64 o := List.take_left' (length_take' (by norm_num) o)
  have long (o o' : Out) (l : Bytes) : take 48 o ≠ take 64 o' ++ l := fun e => by
    have := congrArg List.length e
    rw [List.length_append, length_take' (by norm_num), length_take' (by norm_num)] at this
    omega
  rw [dig, clashμ]
  refine low_step (call1 _) (fun z hz => hz ▸ new _) one (fun o => take 64 o ≠ pk.encode.take 64) ?_ fun o1 T1 g1 h1 => ?_
  · exact (avg_le_avg' fun o => by by_cases h : take 64 o = pk.encode.take 64 <;> simp [h]).trans
      (take_eq_le (by norm_num) (pk.encode.take 64))
  refine low_step (call1 _) (fun z hz => ?_) one (fun o => take 64 o ≠ take 64 o1 ∧ take 64 o ≠ pk.encode.take 64) ?_
    fun o2 T2 g2 h2 => ?_
  · subst hz
    exact (h1 _ fun e => g1 (by rw [← same e, first])).trans (new _)
  · rw [two_mul]
    refine le_trans (avg_le_avg' fun o => ?_) ((avg_add' _ _ _).trans_le
      (add_le_add (take_eq_le (by norm_num) (take 64 o1)) (take_eq_le (by norm_num) (pk.encode.take 64))))
    by_cases h : take 64 o = take 64 o1 <;> by_cases h' : take 64 o = pk.encode.take 64 <;> simp [h, h']
  have old (x : Bytes) (a : x ≠ take 64 o1 ++ msg) (b : x ≠ pk.encode) : T2 (Sum.inr (.H x)) = none :=
    (h2 _ fun e => a (same e)).trans ((h1 _ fun e => b (same e)).trans (new _))
  rw [← add_zero clashH]
  refine low_step ((draws_each (P := fun j z => z = (Sum.inr (.H (pt (take 64 o2) j)) : Calls)) (d := fun _ => unif Out)
      (fun j => call1 _) fun i j ne z hi hj => ne (inj _ (same (hi.symm.trans hj))))) (fun z hz => ?_) one
    (fun h => Injective (take 48 ∘ h) ∧ ∀ j, take 48 (h j) ≠ pk.encode) ?_ fun h T3 g3 h3 => ?_
  · obtain ⟨j, rfl⟩ := hz
    obtain ⟨l, e⟩ := head (take 64 o2) j
    rw [e]
    exact old _ (fun e' => g2.1 (by rw [← first o2 l, e', first])) fun e' => g2.2 (by rw [← first o2 l, e'])
  · refine le_trans (le_of_eq ?_) ((birthday' (unif Out) (take 48) pk.encode (256⁻¹ ^ 48) (fun c => ?_) 16).trans_eq ?_)
    · exact congrArg _ (funext fun v => by congr 1)
    · convert take_eq_le (m := 48) (by norm_num) c
    · rw [clashH]; norm_num
  refine hG.trans ((draws_each (P := fun j z => z = (Sum.inr (.H (take 48 (h j))) : Calls))
    (d := fun _ => (unif Out).map sampleInBall) (fun j => (call1 _).map sampleInBall)
    fun i j ne z hi hj => ne (g3.1 (same (hi.symm.trans hj)))) T3 (fun z hz => ?_) _ _ 0 fun ch T4 _ => ?_)
  · obtain ⟨j, rfl⟩ := hz
    refine (h3 _ ?_).trans (old _ (long _ _ _) (g3.2 j))
    rintro ⟨i, e⟩
    obtain ⟨l, e'⟩ := head (take 64 o2) i
    exact long _ _ l ((same e).trans e')
  · rw [add_zero]
    show _ ≤ PMF.pure (decide (X ch)) true
    split_ifs with x
    exacts [by simp [x], zero_le]
theorem short_low (t : Task) (msg : Bytes) (a : Attempt) (κ : Keys) (co : Fin (T - 1) → RQ) (u : Party → Seed)
    (T₀ : Tab Calls.Ans) (clean : Clean 1 T₀) :
    after F T N t a κ co ≤ lazy laws (short F T N t msg a κ co u) T₀ true + clash := by
  unfold short
  refine low_any laws (K := fun z => kindOf z = 1) ?_ fun o T1 h1 => ?_
  · exact only_each fun j => only_call rfl
  have c1 : Clean 2 T1 := clean.next h1
  refine low_any laws (K := fun z => kindOf z = 2) ?_ fun c T2 h2 => ?_
  · exact only_each fun j => only_call rfl
  have c2 : Clean 3 T2 := c1.next h2
  refine low_any laws (K := fun z => kindOf z = 3) ?_ fun coin T3 h3 => ?_
  · exact only_call rfl
  have c3 : Clean 4 T3 := c2.next h3
  -- the names of the blocks, and their streams
  have one : after F T N t a κ co ≤ 1 := by
    unfold after
    exact avg_le_one' _ fun _ => avg_le_one' _ fun _ => avg_le_one' _ fun _ => avg_le_one' _ fun _ =>
      avg_le_one' _ fun _ => by split_ifs <;> simp
  refine (le_avg_ite (unif (Fin 8 → Seed)) Injective one).trans ?_
  rw [clash, add_comm (8 ^ 2 * _) clashμ, ← add_assoc]
  refine add_le_add ?_ ?_
  swap
  · refine (le_of_eq ?_).trans ((birthday (unif Seed) id ((256⁻¹ : ℝ≥0∞) ^ 48) (fun c => ?_) 8).trans (le_of_eq ?_))
    · rw [← Weights.each_unif]; congr 1; funext v; by_cases h : Injective v <;> simp [h]
    · refine (le_of_eq (avg_unif_eq c)).trans (le_of_eq ?_)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]; rfl
    · norm_num
  have ids : Draws laws (each 8 fun b => ora (.blockId coin b)) (fun z => ∃ b, z = (Sum.inr (.blockId coin b) : Calls))
      (unif (Fin 8 → Seed)) := by
    refine (draws_each (P := fun b z => z = (Sum.inr (.blockId coin b) : Calls)) (d := fun _ => unif Seed)
      (fun b => (draws_call (ν := laws) (Sum.inr (.blockId coin b) : Calls)).law (by rfl)) fun i j ne z hi hj => ne ?_).law
      (Weights.each_unif 8)
    rw [hi] at hj; simpa using hj
  refine ids T3 (fun z ⟨b, hz⟩ => c3 z (by subst hz; exact Nat.le_of_eq rfl)) _ _ _ fun id T4 h4 => ?_
  have c4 : Clean 5 T4 := c3.drawn (fun z ⟨b, hz⟩ => by subst hz; rfl) h4
  by_cases inj : Injective id
  swap
  · rw [if_neg inj]; exact zero_le
  rw [if_pos inj]
  have streams : Draws laws (each 8 fun b => ora (.streams (id b))) (fun z => ∃ b, z = (Sum.inr (.streams (id b)) : Calls))
      (unif (Fin 8 → Streams)) := by
    refine (draws_each (P := fun b z => z = (Sum.inr (.streams (id b)) : Calls)) (d := fun _ => unif Streams)
      (fun b => (draws_call (ν := laws) (Sum.inr (.streams (id b)) : Calls)).law (by rfl)) fun i j ne z hi hj => ne (inj ?_)).law
      (Weights.each_unif 8)
    rw [hi] at hj; simpa using hj
  unfold after
  refine streams T4 (fun z ⟨b, hz⟩ => c4 z (by subst hz; exact Nat.le_of_eq rfl)) _ _ _ fun α T5 h5 => ?_
  have c5 : Clean 6 T5 := c4.drawn (fun z ⟨b, hz⟩ => by subst hz; rfl) h5
  -- the noise of both parts of the nonce, and the pads
  have wide : ∀ rid : Digest, Draws laws (each 128 fun j => rf j j (.coins j (u j) .wideNoise ⟨rid, a, 0⟩))
      (fun z => ∃ j, z = (Sum.inl (((j, j), PrfInput.coins j (u j) .wideNoise ⟨rid, a, 0⟩) : PrfCall) : Calls))
      (unif (Party → Use.Coins .wideNoise)) := fun rid =>
    (draws_each (P := fun j z => z = (Sum.inl (((j, j), PrfInput.coins j (u j) .wideNoise ⟨rid, a, 0⟩) : PrfCall) : Calls))
      (d := fun _ => unif (Use.Coins .wideNoise)) (fun j => (draws_call (ν := laws) _).law (by rfl))
      fun i j ne z hi hj => ne (by rw [hi] at hj; simp only [Sum.inl.injEq, Prod.mk.injEq] at hj; exact hj.1.1)).law
      (Weights.each_unif 128)
  have narrow : ∀ rid : Digest, Draws laws (each 128 fun j => rf j j (.coins j (u j) .narrowNoise ⟨rid, a, 0⟩))
      (fun z => ∃ j, z = (Sum.inl (((j, j), PrfInput.coins j (u j) .narrowNoise ⟨rid, a, 0⟩) : PrfCall) : Calls))
      (unif (Party → Use.Coins .narrowNoise)) := fun rid =>
    (draws_each (P := fun j z => z = (Sum.inl (((j, j), PrfInput.coins j (u j) .narrowNoise ⟨rid, a, 0⟩) : PrfCall) : Calls))
      (d := fun _ => unif (Use.Coins .narrowNoise)) (fun j => (draws_call (ν := laws) _).law (by rfl))
      fun i j ne z hi hj => ne (by rw [hi] at hj; simp only [Sum.inl.injEq, Prod.mk.injEq] at hj; exact hj.1.1)).law
      (Weights.each_unif 128)
  have pads : ∀ rid : Digest, Draws laws (each 128 fun i => each 128 fun j => rf i j (.pad i j .w ⟨rid, a, 0⟩))
      (fun z => ∃ i, ∃ j, z = (Sum.inl (((i, j), PrfInput.pad i j .w ⟨rid, a, 0⟩) : PrfCall) : Calls))
      (unif (Party → Party → Vec 6 Fq)) := fun rid => by
    refine (draws_each (P := fun i z => ∃ j, z = (Sum.inl (((i, j), PrfInput.pad i j .w ⟨rid, a, 0⟩) : PrfCall) : Calls))
      (d := fun _ => unif (Party → Vec 6 Fq)) (fun i => ?_) fun i i' ne z ⟨j, hi⟩ ⟨j', hj⟩ => ne ?_).law
      (Weights.each_unif 128)
    · exact (draws_each (P := fun j z => z = (Sum.inl (((i, j), PrfInput.pad i j .w ⟨rid, a, 0⟩) : PrfCall) : Calls))
        (d := fun _ => unif (Vec 6 Fq)) (fun j => (draws_call (ν := laws) _).law (by rfl))
        fun j j' ne z hi hj => ne (by rw [hi] at hj; simp only [Sum.inl.injEq, Prod.mk.injEq] at hj; exact hj.1.2)).law
        (Weights.each_unif 128)
    · rw [hi] at hj; simp only [Sum.inl.injEq, Prod.mk.injEq] at hj; exact hj.1.1
  refine (wide _) T5 (fun z ⟨j, hz⟩ => c5 z (by subst hz; exact Nat.le_of_eq rfl)) _ _ _ fun wd T6 h6 => ?_
  have c6 : Clean 7 T6 := c5.drawn (fun z ⟨j, hz⟩ => by subst hz; rfl) h6
  refine (narrow _) T6 (fun z ⟨j, hz⟩ => c6 z (by subst hz; exact Nat.le_of_eq rfl)) _ _ _ fun nw T7 h7 => ?_
  have c7 : Clean 8 T7 := c6.drawn (fun z ⟨j, hz⟩ => by subst hz; rfl) h7
  refine (pads _) T7 (fun z ⟨i, j, hz⟩ => c7 z (by subst hz; exact Nat.le_of_eq rfl)) _ _ _ fun v T8 h8 => ?_
  have c8 : Clean 9 T8 := c7.drawn (fun z ⟨i, j, hz⟩ => by subst hz; rfl) h8
  -- the right key and a matrix whose offsets give different points
  by_cases hra : E.Right κ ∧ Apart κ.table.A
  swap
  · exact le_trans (le_of_eq ((congrArg (avg challengeDraw) (funext fun pick => if_neg fun h => hra ⟨h.1, h.2.1⟩)).trans
      (avg_const' _ 0))) zero_le
  refine hashes_low _ msg _ (fun μ j => ⟨_, rfl⟩) (fun μ i j e => hra.2 _ (w1Encode_inj
    (List.append_cancel_left e))) _ T8 (fun x => c8 _ (Nat.le_of_eq rfl)) ?_
  rw [challengeDraw, avg_map']
  refine avg_le_avg' fun ch => ?_
  split_ifs with h h'
  exacts [le_rfl, absurd ⟨h.1, h.2.2⟩ h', zero_le, le_rfl]

/-! ## The dealer, the strings and the sum of the collisions -/
/-- A program on the random oracles alone does not see the random functions beside them. -/
theorem lazy_via_ora {α : Type} (p : Prog Oracle Oracle.Ans α) (T : Tab Calls.Ans) (T' : Tab Oracle.Ans)
    (h : ∀ z, T (Sum.inr z) = T' z) : lazy laws (p.via ora) T = lazy Oracle.dist p T' := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T T' h)
  | ask z k ih =>
    show lazy laws (.ask (Sum.inr z) fun v => (k v).via ora) T = _
    cases e : T' z with
    | some v => rw [lazy_ask_some _ ((h z).trans e), lazy_ask_some _ e]; exact ih v T T' h
    | none =>
      rw [lazy_ask_none _ ((h z).trans e), lazy_ask_none _ e]
      refine congrArg z.dist.bind (funext fun v => ih v _ _ fun y => ?_)
      by_cases same : y = z
      · subst same; exact (@update_self _ _ (_) ..).trans (@update_self Oracle (fun z => Option z.Ans) (_) y (some v) T').symm
      · exact (@update_of_ne _ _ (_) _ _ (fun e => same (Sum.inr.inj e)) ..).trans
          ((h y).trans (@update_of_ne _ _ (_) _ _ same ..).symm)
theorem only_keyGen : Only (kindOf · = 0) (keyGen.via ora) :=
  only_via (K' := fun z => kindOf (Sum.inr z) = 0) (fun _ h => only_call h)
    fun _ _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
theorem clash_le : clash ≤ 1 / 2 ^ 370 := by
  have less : (256⁻¹ : ℝ≥0∞) ^ 64 ≤ 256⁻¹ ^ 48 := pow_le_pow_of_le_one zero_le (by norm_num) (by norm_num)
  have e : (256⁻¹ : ℝ≥0∞) ^ 48 = (2 ^ 14 * 2 ^ 370)⁻¹ := by
    rw [← ENNReal.inv_pow, ← pow_add, show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  calc clash ≤ 8 ^ 2 * 256⁻¹ ^ 48 + (256⁻¹ ^ 48 + (2 * 256⁻¹ ^ 48 + (16 ^ 2 + 16) * 256⁻¹ ^ 48)) := by
        unfold clash clashμ clashH; gcongr
    _ = 339 * 256⁻¹ ^ 48 := by ring
    _ ≤ 2 ^ 14 * 256⁻¹ ^ 48 := by gcongr; norm_num
    _ ≤ 1 / 2 ^ 370 := by
        rw [one_div, ENNReal.le_inv_iff_mul_le, e, mul_right_comm]
        exact ENNReal.mul_inv_le_one _
theorem fresh : Fresh := fun E F T N t msg a => by
  refine le_trans ?_ (add_le_add le_rfl clash_le)
  show avg keyGenDist (fun κ => avg (unif (Fin (T - 1) → RQ)) fun co => after F T N t a κ co) ≤ _
  rw [keyGenDist, ← lazy_via_ora keyGen (fun _ => none) _ fun _ => rfl]
  refine low_mean laws fun r m => ?_
  have clean : Clean 1 r.2 := fun z hz => only_path laws only_keyGen _ r m z (by omega)
  show _ ≤ ((unif (Fin (T - 1) → RQ)).bind fun co => (strings t.signers.toList).bind fun u =>
    lazy laws (short F T N t msg a r.1 co u) r.2) true + clash
  rw [bind_true, ← avg_add_const]
  refine avg_le_avg' fun co => ?_
  rw [bind_true, ← avg_add_const, ← avg_const' (strings t.signers.toList) (after F T N t a r.1 co)]
  exact avg_le_avg' fun u => short_low F T N t msg a r.1 co u r.2 clean
end Graupel.Luck.Tie
