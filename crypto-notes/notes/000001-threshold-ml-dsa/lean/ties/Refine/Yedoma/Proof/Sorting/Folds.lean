import Refine.Yedoma.Proof.Sorting.Up
/-! # The bits of the number of a block -/
namespace Refine.Yedoma.Proof.Sorting
open Finset yedoma
open _root_.ExactSeeds.Sorter (Row Bit blocks)
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n k L : ℕ}

theorem ite_bind {α β : Type} (p : Prop) [Decidable p] (x y : Does σ α) (f : α → Does σ β) :
    (if p then x else y) >>= f = if p then x >>= f else y >>= f := by split <;> rfl

theorem fold_holds (hC : Units G V L) {w : W} {outer m mask len : ℕ} (h : V.Has u w (outer * m * len)) (ho : 0 < outer ∧ outer ≤ 256)
    (hm : 0 < m ∧ m ≤ 6) :
    V.Gives 16 u (G.fold w outer m mask) fun y u' => V.Has u' y (outer * len) ∧ (V.Agrees u' → ∀ o < outer, ∀ x < len,
      V.val y (o * len + x) = ∑ k ∈ range m with k &&& mask = mask, V.val w ((o * m + k) * len + x)) := by
  refine small hC h fun hN => ?_
  unfold Gates.fold
  refine hC.bind (k₁ := 0) (hC.lanesOf h) (by omega) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  rw [Nat.mul_div_cancel_left _ (Nat.mul_pos ho.1 hm.1)]
  have small' : outer * len < lanes := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm.1)) hN
  generalize hl : (List.range m).filter (fun k => k &&& mask = mask) = l
  have ll : l.length ≤ 6 := hl ▸ (List.length_filter_le _ _).trans (by simp; omega)
  have mem (k) (hk : k ∈ l) : k < m := by rw [← hl] at hk; simpa using (List.mem_filter.1 hk).1
  refine hC.bind (hC.mapM (k := 1) (fun i (a : Member W) u' => V.Fits u' (outer * len) [a] ∧ (V.Agrees u' → ∀ o < outer, ∀ x < len,
      V.value a (o * len + x) = V.val w ((o * m + l[i]!) * len + x))) (fun _ _ _ _ _ l h => ⟨l.fits h.1, fun a => h.2 (l.agrees a)⟩)
      fun i hi u' a => ?_) (by omega) ?_
  · have tot : total ((List.range outer).map fun o => (w, (o * m + l[i]) * len, len)) = outer * len := by
      rw [total_map (T := len) (by simp), List.length_range]
    refine hC.map ((hC.concat u' _ (by simp [lanes]; omega) (by rw [← total, tot]; exact small') ?_).imp fun y u'' _ hy => ?_)
    · intro x hx
      obtain ⟨o, ho', rfl⟩ := List.mem_map.1 hx
      refine ⟨_, a.has h, ?_⟩
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (lane_lt (by simpa using ho') (mem _ (by simp)))
    · rw [← total, tot] at hy
      refine ⟨by simpa using hy.1, fun ag o ho' x hx => ?_⟩
      rw [Reading.value_is, hy.2 ag _ (lane_lt ho' hx), joined_map _ (T := len) (by simp) (by simpa using ho') hx]
      simp [hi]
  rintro ms u₁ a₁ ⟨len1, each⟩
  have fits : V.Fits u₁ (outer * len) ms := fun y hy => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
    simpa [e] using (each i hi).1
  refine hC.bind (sum_holds hC fits) (by omega) ?_
  rintro y u₂ a₂ ⟨y1, y2, -⟩
  refine ((wire_holds hC small' y1).more (by omega)).imp fun z u₃ a₃ hz => ⟨hz.1, ?_⟩
  intro ag o ho' x hx
  rw [hz.2 ag _ (lane_lt ho' hx), y2 (a₃.agrees ag) _ (lane_lt ho' hx)]
  have : ms.map (V.value · (o * len + x)) = l.map fun k => V.val w ((o * m + k) * len + x) := by
    refine List.ext_getElem (by simp [len1]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    simp [(each i h1).2 (a₂.agrees (a₃.agrees ag)) o ho' x hx, h2]
  beta_reduce
  rw [this, ← hl]
  simp [Finset.sum, Finset.range, Multiset.range, Finset.filter]

/-- For each o and part a, the vector holds c o a in the run number q o a of its Q runs, and zeros in the others. -/
def Point (V : Reading σ W S) (u : V.World) (w : W) (outer Q n : ℕ) (P : ℕ → Prop) (c : ℕ → ℕ → Bit) (q : ℕ → ℕ → ℕ) : Prop :=
  V.Has u w (outer * (Q * n)) ∧ (V.Agrees u → ∀ a < n, P a → ∀ o < outer, ∀ i < Q,
    V.val w (o * (Q * n) + (i * n + a)) = if i = q o a then c o a else 0)
variable {P : ℕ → Prop} {c : ℕ → ℕ → Bit} {q : ℕ → ℕ → ℕ} {outer Q m : ℕ} {w : W}
theorem Point.later {t} (h : Point V u w outer Q n P c q) (l : V.Later k t u u') : Point V u' w outer Q n P c q :=
  ⟨l.has h.1, fun a => h.2 (l.agrees a)⟩
theorem Point.congr {c' q'} (h : Point V u w outer Q n P c q) (e : ∀ a < n, ∀ o < outer, c o a = c' o a ∧ (q o a = q' o a)) :
    Point V u w outer Q n P c' q' := ⟨h.1, fun ag a ha p o ho i hi => by rw [h.2 ag a ha p o ho i hi, (e a ha o ho).1, (e a ha o ho).2]⟩

theorem Point.fold (hC : Units G V L) (h : Point V u w outer (m * Q) n P c q) (hq : ∀ o a, q o a < m * Q) (ho : 0 < outer ∧ outer ≤ 256)
    (hm : 0 < m ∧ m ≤ 6) (mask : ℕ) : V.Gives 16 u (G.fold w outer m mask) fun y u' =>
      Point V u' y outer Q n P (fun o a => if q o a / Q &&& mask = mask then c o a else 0) fun o a => q o a % Q := by
  refine (fold_holds hC (len := Q * n) (by simpa [Nat.mul_assoc] using h.1) ho hm).imp fun y u' l hy => ⟨hy.1, ?_⟩
  intro ag a ha p o hoo i hi
  have hd : q o a / Q < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq o a)
  rw [hy.2 ag o hoo _ (lane_lt hi ha), sum_congr rfl (g := fun k => if k = q o a / Q then if i = q o a % Q then c o a else 0 else 0), sum_ite_eq']
  · simp only [mem_filter, mem_range, hd, true_and]
    split_ifs <;> rfl
  · intro k hk
    have hk : k < m := mem_range.1 (mem_filter.1 hk).1
    rw [show (o * m + k) * (Q * n) + (i * n + a) = o * (m * Q * n) + ((k * Q + i) * n + a) by ring, h.2 (l.agrees ag) a ha p o hoo _ (lane_lt hk hi)]
    by_cases e : k * Q + i = q o a
    · rw [if_pos e, ← e, lane_div hi, lane_mod hi, if_pos rfl, if_pos rfl]
    · rw [if_neg e]
      split_ifs with e1 e2
      · exact (e (by rw [e1, e2, Nat.div_add_mod'])).elim
      all_goals rfl

variable {kind : profile.Kind} {v : ℕ → ℕ → ℕ}
/-- The number of the node of level i above block v, under its child of the root. -/
abbrev up (kind : profile.Kind) (i v : ℕ) : ℕ := v / blocks (lowerLevels (shape kind) i)
theorem up_succ (i v : ℕ) : up kind (i + 1) v = up kind i v / (shape kind).fans[i]! := by
  rw [up, lowerLevels, ExactSeeds.Proof.Sorter.blocks_cons, Nat.mul_comm, Nat.div_div_eq_div_mul]
/-- A fold at level i reads the digit of this level. -/
theorem Point.level (hC : Units G V L) {i : ℕ} (hi : i < (shape kind).levels) (ho : 0 < outer ∧ outer ≤ 256)
    (h : Point V u w outer (width (shape kind) i) n P c fun o a => pos (fansFrom (shape kind) i) (up kind i (v o a))) (mask : ℕ) :
    V.Gives 16 u (G.fold w outer (shape kind).fans[i]! mask) fun y u' => Point V u' y outer (width (shape kind) (i + 1)) n P
      (fun o a => if up kind i (v o a) % (shape kind).fans[i]! &&& mask = mask then c o a else 0)
      fun o a => pos (fansFrom (shape kind) (i + 1)) (up kind (i + 1) (v o a)) := by
  obtain ⟨f1, f2, -⟩ := level_facts kind i hi
  have hw := width_cons kind hi
  rw [hw] at h
  refine (h.fold hC (fun o a => hw ▸ pos_lt _ _ (width_facts kind i hi.le).1) ho ⟨by omega, by omega⟩ mask).imp fun y u' _ hy =>
    hy.congr fun a _ o _ => ?_
  have lt := pos_lt (fansFrom (shape kind) (i + 1)) (up kind (i + 1) (v o a)) (width_facts kind (i + 1) hi).1
  rw [fansFrom_cons kind i hi, pos, ← up_succ, width, lane_div lt, lane_mod lt]
  exact ⟨rfl, rfl⟩

/-- The vector holds f j a in lane j n + a. -/
def Slots (V : Reading σ W S) (u : V.World) (J n : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ → Bit) (w : W) : Prop :=
  V.Has u w (J * n) ∧ (V.Agrees u → ∀ a < n, P a → ∀ j < J, V.val w (j * n + a) = f j a)
theorem Slots.later {J f t} (h : Slots V u J n P f w) (l : V.Later k t u u') : Slots V u' J n P f w := ⟨l.has h.1, fun a => h.2 (l.agrees a)⟩
theorem Point.slots (h : Point V u w outer 1 n P c q) (hq : ∀ o a, q o a = 0) : Slots V u outer n P c w :=
  ⟨by simpa using h.1, fun ag a ha p j hj => by simpa [hq] using h.2 ag a ha p j hj 0 (by omega)⟩
theorem and_two_pow (x b : ℕ) : x &&& 2 ^ b = 2 ^ b ↔ x.testBit b := by
  rw [Nat.and_two_pow]
  cases x.testBit b <;> simp [eq_comm]

theorem levelBits_holds (hC : Units G V L) {i : ℕ} (hi : i < (shape kind).levels)
    (h : Point V u w (shape kind).slots (width (shape kind) i) n P c fun o a => pos (fansFrom (shape kind) i) (up kind i (v o a))) :
    V.Gives 160 u (G.levelBits (shape kind) w i) fun l u' => l.length = (shape kind).fans[i]!.log2 ∧ ∀ b (h : b < l.length),
      Slots V u' (shape kind).slots n P (fun j a => if (up kind i (v j a) % (shape kind).fans[i]!).testBit b then c j a else 0) l[b] := by
  obtain ⟨-, -, -, -, s5, s6, -, s8, -⟩ := shape_numbers kind
  obtain ⟨f1, f2, -⟩ := level_facts kind i hi
  have : (shape kind).fans[i]!.log2 ≤ 2 := Nat.lt_succ_iff.1 ((Nat.log2_lt (by omega)).2 (by omega))
  unfold Gates.levelBits
  refine ((hC.mapM (k := 80) (fun b y u' => Slots V u' (shape kind).slots n P
    (fun j a => if (up kind i (v j a) % (shape kind).fans[i]!).testBit b then c j a else 0) y)
    (fun _ _ _ _ _ l h => Slots.later h l) fun b hb u' l => ?_).more (by rw [List.length_range]; omega)).imp
    fun l _ _ h => ⟨by simpa using h.1, h.2⟩
  rw [List.getElem_range]
  refine hC.bind ((h.later l).level hC hi (by omega) _) (by omega) fun y u₁ _ hy => ?_
  simp only [and_two_pow] at hy
  refine ((hC.foldlM (k := 16) (fun t y u' => Point V u' y (shape kind).slots (width (shape kind) (i + 1 + t)) n P _
    fun o a => pos (fansFrom (shape kind) (i + 1 + t)) (up kind (i + 1 + t) (v o a))) hy fun t ht y u₂ _ hy => ?_).more (by simp; omega)).imp
    fun y _ _ hy => ?_
  · simp only [List.length_range'] at ht
    rw [List.getElem_range', Nat.one_mul]
    exact (hy.level hC (by omega) (by omega) 0).imp fun _ _ _ h => h.congr fun _ _ _ _ => ⟨by simp, rfl⟩
  · rw [List.length_range', show i + 1 + ((shape kind).levels - (i + 1)) = (shape kind).levels by omega, width_top, fansFrom_top] at hy
    exact hy.slots fun _ _ => rfl

/-- If slot j of part a selects block b j a with the bit c j a, then bit t of the result is c times bit t of the block. -/
theorem blockBits_holds (hC : Units G V L) {b : ℕ → ℕ → ℕ} (hb : ∀ j a, b j a < (shape kind).blocks)
    (h : Point V u w (shape kind).slots (shape kind).blocks n P c fun j a => (shape kind).position (b j a)) :
    V.Gives 1024 u (G.blockBits (shape kind) w) fun l u' => l.length + 3 = (shape kind).inner + (shape kind).outer ∧ ∀ t (h : t < l.length),
      Slots V u' (shape kind).slots n P (fun j a => if (b j a).testBit t then c j a else 0) l[t] := by
  obtain ⟨s1, -, s3, s4, s5, s6, -, s8, -, -, -, -, s13, s14, s15⟩ := shape_numbers kind
  have w0 := (width_facts kind 0 (by omega)).1
  have top := (width_facts kind _ le_rfl).2.2
  rw [width_top, Nat.mul_one] at top
  have lt (x) : pos (fansFrom (shape kind) 0) x < width (shape kind) 0 := pos_lt _ x w0
  have hr (j a) : b j a / width (shape kind) 0 < (shape kind).wide := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← s1]; exact hb j a)
  have up0 (x) : up kind 0 x = x := by simp [up, lowerLevels, ExactSeeds.Proof.Sorter.blocks_nil]
  generalize hv : (fun j a => b j a % width (shape kind) 0) = v
  have hp (j a) : (shape kind).position (b j a) = b j a / width (shape kind) 0 * width (shape kind) 0 +
      pos (fansFrom (shape kind) 0) (up kind 0 (v j a)) := by rw [position_eq kind _ (hb j a), up0, ← hv]
  have wide : (shape kind).slots * (shape kind).wide ≤ 26 * 6 := Nat.mul_le_mul s6 s4
  have wide' : 0 < (shape kind).slots * (shape kind).wide := Nat.mul_pos (by omega) (by omega)
  unfold Gates.blockBits
  refine hC.bind ((s1 ▸ h).fold hC (fun j a => s1 ▸ position_below kind (hb j a)) (by omega) (by omega) 0) (by omega) fun rest u₁ a₁ h₁ => ?_
  refine hC.bind (hC.foldlM (k := 192) (fun i (x : List W × W × W) u' => x.1.length = ∑ j ∈ range i, (shape kind).fans[j]!.log2 ∧
      (∀ t (h : t < x.1.length), Slots V u' (shape kind).slots n P (fun j a => if (b j a).testBit t then c j a else 0) x.1[t]) ∧
      (i < (shape kind).levels → Point V u' x.2.1 (shape kind).slots (width (shape kind) i) n P c
        fun o a => pos (fansFrom (shape kind) i) (up kind i (v o a))) ∧
      Point V u' x.2.2 ((shape kind).slots * (shape kind).wide) (width (shape kind) i) n P
        (fun o a => if o % (shape kind).wide = b (o / (shape kind).wide) a / width (shape kind) 0 then c (o / (shape kind).wide) a else 0)
        fun o a => pos (fansFrom (shape kind) i) (up kind i (v (o / (shape kind).wide) a)))
      ⟨rfl, by simp, fun _ => h₁.congr fun a _ o _ => ⟨by simp, by rw [hp, lane_mod (lt _)]⟩, ?_⟩ ?_) (by simp; omega) ?_
  · refine ⟨by simpa [s1, Nat.mul_assoc] using a₁.has h.1, fun ag a ha p o ho i hi => ?_⟩
    have h1 : o / (shape kind).wide < (shape kind).slots := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have h2 : o % (shape kind).wide < (shape kind).wide := Nat.mod_lt _ (by omega)
    have := h.2 (a₁.agrees ag) a ha p _ h1 (o % (shape kind).wide * width (shape kind) 0 + i) (s1 ▸ lane_lt h2 hi)
    conv_lhs => rw [← Nat.div_add_mod' o (shape kind).wide]
    rw [show ∀ x y : ℕ, (x * (shape kind).wide + y) * (width (shape kind) 0 * n) + (i * n + a) =
      x * ((shape kind).blocks * n) + ((y * width (shape kind) 0 + i) * n + a) from fun x y => by rw [s1]; ring, this]
    beta_reduce
    rw [hp]
    by_cases e : o % (shape kind).wide * width (shape kind) 0 + i = b (o / (shape kind).wide) a / width (shape kind) 0 * width (shape kind) 0 +
      pos (fansFrom (shape kind) 0) (up kind 0 (v (o / (shape kind).wide) a))
    · have e1 := congrArg (· / width (shape kind) 0) e
      have e2 := congrArg (· % width (shape kind) 0) e
      simp only [lane_div hi, lane_mod hi, lane_div (show _ < width (shape kind) 0 from lt _), lane_mod (show _ < width (shape kind) 0 from lt _)] at e1 e2
      rw [if_pos e, if_pos e2, if_pos e1]
    · rw [if_neg e]
      split_ifs with e1 e2
      · exact (e (by rw [← e1, ← e2])).elim
      all_goals rfl
  · rintro i hi ⟨out, rest, roots⟩ u₂ - ⟨o1, o2, o3, o4⟩
    simp only [List.length_range] at hi
    simp only [List.getElem_range] at *
    refine hC.bind (levelBits_holds hC hi (o3 hi)) (by omega) ?_
    rintro bits u₃ a₃ ⟨b1, b2⟩
    rw [← ite_bind]
    refine hC.bind (k₁ := 16) (p := fun y u' => i + 1 < (shape kind).levels → Point V u' y (shape kind).slots (width (shape kind) (i + 1)) n P c
      fun o a => pos (fansFrom (shape kind) (i + 1)) (up kind (i + 1) (v o a))) ?_ (by omega) fun rest u₄ a₄ h₄ => ?_
    · split_ifs with c'
      · exact (((o3 hi).later a₃).level hC hi (by omega) 0).imp fun _ _ _ h _ => h.congr fun _ _ _ _ => ⟨by simp, rfl⟩
      · exact hC.pure fun h => (c' h).elim
    refine hC.bind (((o4.later a₃).later a₄).level hC hi (by omega) 0) (by omega) fun roots u₅ a₅ h₅ =>
      hC.pure ⟨by simp [o1, b1, sum_range_succ], fun t ht => ?_, fun h => (h₄ h).later a₅, h₅.congr fun _ _ _ _ => ⟨by simp, rfl⟩⟩
    by_cases c' : t < out.length
    · rw [List.getElem_append_left c']; exact (((o2 t c').later a₃).later a₄).later a₅
    · rw [List.getElem_append_right (by omega)]
      have lt' : t - out.length < bits.length := by simp at ht; omega
      have := ((b2 _ lt').later a₄).later a₅
      refine ⟨this.1, fun ag a ha p j hj => (this.2 ag a ha p j hj).trans ?_⟩
      have le : ∑ j ∈ range (i + 1), (shape kind).fans[j]!.log2 ≤ ∑ j ∈ range (shape kind).levels, (shape kind).fans[j]!.log2 :=
        sum_le_sum_of_subset (range_subset_range.2 hi)
      rw [sum_range_succ] at le
      beta_reduce
      rw [up, (width_facts kind i hi.le).2.2.2, (level_facts kind i hi).2.2.2.2.2, ← hv]
      simp only [← top.1, top.2, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, ← o1]
      rw [show t - out.length + out.length = t by omega]
      simp only [show t - out.length < (shape kind).fans[i]!.log2 by omega, show t < ∑ j ∈ range (shape kind).levels, (shape kind).fans[j]!.log2 by omega,
        decide_true, Bool.true_and]
  rintro ⟨out, rest, roots⟩ u₂ a₂ ⟨o1, o2, -, o4⟩
  simp only [List.length_range, width_top, fansFrom_top] at o1 o2 o4 ⊢
  have pt : Point V u₂ roots (shape kind).slots ((shape kind).wide * 1) n P c fun j a => b j a / width (shape kind) 0 := by
    refine ⟨by simpa [Nat.mul_assoc] using o4.1, fun ag a ha p j hj i hi => ?_⟩
    rw [Nat.mul_one] at hi
    have := o4.2 ag a ha p (j * (shape kind).wide + i) (lane_lt hj hi) 0 (by omega)
    simp only [lane_div hi, lane_mod hi, pos, if_true] at this
    rw [← this]; congr 1; ring
  refine hC.bind (hC.mapM (k := 16) (fun t y u' => Slots V u' (shape kind).slots n P
      (fun j a => if (b j a / width (shape kind) 0).testBit t then c j a else 0) y) (fun _ _ _ _ _ l h => Slots.later h l) fun t ht u' l => ?_)
    (by simp; omega) ?_
  · rw [List.getElem_range]
    refine ((pt.later l).fold hC (fun j a => by simpa using hr j a) (by omega) (by omega) _).imp fun _ _ _ h => ?_
    simpa only [and_two_pow, Nat.div_one] using h.slots fun _ _ => Nat.mod_one _
  rintro tops u₃ a₃ ⟨t1, t2⟩
  refine hC.pure ⟨by simp at t1; simp; omega, fun t ht => ?_⟩
  by_cases c' : t < out.length
  · rw [List.getElem_append_left c']; exact (o2 t c').later a₃
  · rw [List.getElem_append_right (by omega)]
    have := t2 (t - out.length) (by simp at ht; omega)
    simpa only [← top.1, top.2, Nat.testBit_div_two_pow, ← o1, show t - out.length + out.length = t by omega] using this
end Refine.Yedoma.Proof.Sorting
