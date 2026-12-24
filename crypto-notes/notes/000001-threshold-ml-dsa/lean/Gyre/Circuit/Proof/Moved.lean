import Gyre.Circuit.Proof.Run
/-! # New bits and trits under the old openings: the masks and scales follow -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
attribute [local irreducible] List.range places setAt factor wireL slotX gauge bitVal tritVal

/-- The parts of a tape with new values `a'` and `t'`, and with the masks and scales that keep all openings. -/
def moved (A : Mat) (s : Seg) (h : Shape) (a' t' : ℕ → Fq) : Seg :=
  let β := s.bit h.p; let θ := s.trit h.p'
  let β' i := bitVal (a' (h.p i)); let θ' i := tritVal (t' (h.p' i))
  let sc' := setAt 2816 h.slot
    (fun c => s.sc (h.slot c) * gauge (slotX β (h.slot c)) / gauge (slotX β' (h.slot c))) s.sc
  ⟨a', t', fun i => s.lt i + t' i * t' i - s.t i * s.t i, sc',
    fun i => s.ls i + sc' (i / 2) * factor β' i - s.sc (i / 2) * factor β i,
    fun j => s.l j + wireL A β' θ' h.slot (j / 1536) (j % 1536) - wireL A β θ h.slot (j / 1536) (j % 1536)⟩
/-- What the new values must meet. -/
structure Allowed (A : Mat) (s s' : Seg) (h : Shape) : Prop where
  square : ∀ i, s'.a i * s'.a i = s.a i * s.a i
  cube : ∀ i, s'.t i * (s'.t i * s'.t i) = s.t i * (s.t i * s.t i)
  other : ∀ k < 2830, (¬ ∃ c < 2816, h.slot c = k) → slotX (s'.bit h.p) k = slotX (s.bit h.p) k
  kept : ∀ c < 2816, ¬ IsSquare (slotX (s'.bit h.p) (h.slot c))
  opened : ∀ c < 1536, dL A (s'.bit h.p) (s'.trit h.p') h.slot c = dL A (s.bit h.p) (s.trit h.p') h.slot c

variable {A : Mat} {s s' : Seg} {h : Shape} {a' t' a'' t'' : ℕ → Fq}
theorem Fits.kept (hf : Fits s h) {c : ℕ} (hc : c < 2816) : ¬ IsSquare (slotX (s.bit h.p) (h.slot c)) :=
  not_isSquare_of_test ((places_spec hf.slots).1 c hc).2
theorem moved_third (hf : Fits s h) (ha : Allowed A s (moved A s h a' t') h) {k : ℕ} (hk : k < 2830) :
    third (moved A s h a' t') ((moved A s h a' t').bit h.p) k = third s (s.bit h.p) k := by
  unfold third
  rcases place_cases 2816 h.slot k with ⟨c, hc, rfl⟩ | hn
  · have e : (moved A s h a' t').sc (h.slot c) = _ := setAt_place hf.slots _ _ hc
    rw [e]
    exact rescale (hf.kept hc) (ha.kept c hc)
  · have e : (moved A s h a' t').sc k = _ := setAt_other _ _ hn
    rw [e, ha.other k hk hn]
theorem moved_fits (hf : Fits s h) (ha : Allowed A s (moved A s h a' t') h) : Fits (moved A s h a' t') h :=
  ⟨(places_congr fun i _ => by rw [ha.square]).trans hf.bits, (places_congr fun i _ => by rw [ha.cube]).trans hf.trits,
    (places_congr fun k hk => by
      have := moved_third hf ha hk
      unfold third at this
      rw [this]).trans hf.slots⟩
theorem block_shift (P P' : ℕ → ℕ → Fq) (l : ℕ → Fq) (g₀ n : ℕ) :
    block P' (fun j => l j + P' (j / 1536) (j % 1536) - P (j / 1536) (j % 1536)) g₀ n = block P l g₀ n := by
  unfold block
  refine List.map_congr_left fun i _ => ?_
  dsimp only
  rw [show (g₀ * 1536 + i) / 1536 = g₀ + i / 1536 by omega, show (g₀ * 1536 + i) % 1536 = i % 1536 by omega]
  ring
theorem late_shift (P P' : ℕ → ℕ → Fq) (l D D' : ℕ → Fq) (hD : ∀ c < 1536, D' c = D c) :
    lateOpenings P' (fun j => l j + P' (j / 1536) (j % 1536) - P (j / 1536) (j % 1536)) D' = lateOpenings P l D := by
  unfold lateOpenings
  rw [block_shift, block_shift, block_shift, block_shift, block_shift, block_shift, block_shift,
    List.map_congr_left fun c hc => hD c (List.mem_range.1 hc)]
theorem moved_open (hf : Fits s h) (ha : Allowed A s (moved A s h a' t') h) :
    openL A (moved A s h a' t') h = openL A s h := by
  have e1 (i : ℕ) : first (moved A s h a' t') i = first s i := by
    unfold first; split_ifs
    · exact ha.square i
    · show t' _ * t' _ - (_ + t' _ * t' _ - _) = _
      ring
  have e2 (i : ℕ) : second (moved A s h a' t') ((moved A s h a' t').bit h.p) i = second s (s.bit h.p) i := by
    unfold second; split_ifs
    · show (moved A s h a' t').sc (i / 2) * factor ((moved A s h a' t').bit h.p) i -
        (s.ls i + (moved A s h a' t').sc (i / 2) * factor ((moved A s h a' t').bit h.p) i - _) = _
      ring
    · exact ha.cube _
  unfold openL
  rw [List.map_congr_left fun i _ => e1 i, List.map_congr_left fun i _ => e2 i,
    List.map_congr_left fun k hk => moved_third hf ha (List.mem_range.1 hk)]
  exact congrArg _ (congrArg _ (congrArg _ (late_shift _ _ _ _ _ ha.opened)))
theorem Seg.ext' {s s' : Seg} (h1 : ∀ i, s.a i = s'.a i) (h2 : ∀ i, s.t i = s'.t i) (h3 : ∀ i, s.lt i = s'.lt i)
    (h4 : ∀ i, s.sc i = s'.sc i) (h5 : ∀ i, s.ls i = s'.ls i) (h6 : ∀ i, s.l i = s'.l i) : s = s' := by
  cases s; cases s'
  simp only [Seg.mk.injEq]
  exact ⟨funext h1, funext h2, funext h3, funext h4, funext h5, funext h6⟩
theorem moved_moved (hf : Fits s h) (ha : Allowed A s (moved A s h a' t') h) :
    moved A (moved A s h a' t') h a'' t'' = moved A s h a'' t'' := by
  have e (k : ℕ) : (moved A (moved A s h a' t') h a'' t'').sc k = (moved A s h a'' t'').sc k := by
    rcases place_cases 2816 h.slot k with ⟨c, hc, rfl⟩ | hn
    · have e0 : (moved A s h a' t').sc (h.slot c) = _ := setAt_place hf.slots _ _ hc
      refine (setAt_place hf.slots _ _ hc).trans (Eq.trans ?_ (setAt_place hf.slots _ _ hc).symm)
      rw [e0]
      exact congrArg (· / _) (div_mul_cancel₀ _ (gauge_ne (ha.kept c hc)))
    · exact (setAt_other _ _ hn).trans ((setAt_other _ _ hn).trans (setAt_other _ _ hn).symm)
  refine Seg.ext' (fun _ => rfl) (fun _ => rfl) (fun i => ?_) e (fun i => ?_) fun j => ?_
  · show s.lt i + t' i * t' i - s.t i * s.t i + t'' i * t'' i - t' i * t' i = s.lt i + t'' i * t'' i - s.t i * s.t i
    ring
  · show s.ls i + (moved A s h a' t').sc (i / 2) * factor ((moved A s h a' t').bit h.p) i - s.sc (i / 2) * _ +
        (moved A (moved A s h a' t') h a'' t'').sc (i / 2) * factor ((moved A s h a'' t'').bit h.p) i -
        (moved A s h a' t').sc (i / 2) * factor ((moved A s h a' t').bit h.p) i =
      s.ls i + (moved A s h a'' t'').sc (i / 2) * factor ((moved A s h a'' t'').bit h.p) i - s.sc (i / 2) * _
    rw [e]; ring
  · show s.l j + wireL A ((moved A s h a' t').bit h.p) ((moved A s h a' t').trit h.p') _ _ _ - _ + _ -
        wireL A ((moved A s h a' t').bit h.p) ((moved A s h a' t').trit h.p') _ _ _ = s.l j + _ - _
    ring
theorem moved_self (hf : Fits s h) : moved A s h s.a s.t = s := by
  have e (k : ℕ) : (moved A s h s.a s.t).sc k = s.sc k := by
    rcases place_cases 2816 h.slot k with ⟨c, hc, rfl⟩ | hn
    · exact (setAt_place hf.slots _ _ hc).trans (mul_div_cancel_right₀ _ (gauge_ne (hf.kept hc)))
    · exact setAt_other _ _ hn
  refine Seg.ext' (fun _ => rfl) (fun _ => rfl) (fun i => add_sub_cancel_right _ _) e (fun i => ?_)
    fun j => add_sub_cancel_right _ _
  show s.ls i + (moved A s h s.a s.t).sc (i / 2) * factor (s.bit h.p) i - _ = _
  rw [e]; exact add_sub_cancel_right _ _

/-! ## Only the entries inside each part matter -/
structure Agree (s s' : Seg) : Prop where
  a : ∀ i < 80453, s.a i = s'.a i
  t : ∀ i < 5635, s.t i = s'.t i
  lt : ∀ i < 5635, s.lt i = s'.lt i
  sc : ∀ i < 2830, s.sc i = s'.sc i
  ls : ∀ i < 5660, s.ls i = s'.ls i
  l : ∀ i < 36864, s.l i = s'.l i
theorem Agree.bit (e : Agree s s') (hf : Fits s h) : s.bit h.p = s'.bit h.p :=
  funext fun i => congrArg bitVal (e.a _ (places_lt hf.bits (by norm_num) i))
theorem Agree.trit (e : Agree s s') (hf : Fits s h) : s.trit h.p' = s'.trit h.p' :=
  funext fun i => congrArg tritVal (e.t _ (places_lt hf.trits (by norm_num) i))
theorem Agree.fits (e : Agree s s') (hf : Fits s h) : Fits s' h :=
  ⟨(places_congr fun i hi => by rw [e.a i hi]).trans hf.bits, (places_congr fun i hi => by rw [e.t i hi]).trans hf.trits,
    (places_congr fun k hk => by rw [e.sc k hk, e.bit hf]).trans hf.slots⟩
theorem block_congr (P : ℕ → ℕ → Fq) {l l' : ℕ → Fq} (e : ∀ i < 36864, l i = l' i) {g₀ n : ℕ} (hn : g₀ + n ≤ 24) :
    block P l g₀ n = block P l' g₀ n := by
  unfold block
  exact List.map_congr_left fun i hi => by rw [e _ (by have := List.mem_range.1 hi; omega)]
theorem Agree.opens (e : Agree s s') (hf : Fits s h) : openL A s h = openL A s' h := by
  have e1 (i : ℕ) (hi : i < 86088) : first s i = first s' i := by
    unfold first; split_ifs with h
    · rw [e.a i h]
    · rw [e.t _ (by omega), e.lt _ (by omega)]
  have e2 (β) (i : ℕ) (hi : i < 11295) : second s β i = second s' β i := by
    unfold second; split_ifs with h
    · rw [e.sc _ (by omega), e.ls i h]
    · rw [e.t _ (by omega)]
  have e3 (β) (k : ℕ) (hk : k < 2830) : third s β k = third s' β k := by rw [third, third, e.sc k hk]
  unfold openL lateOpenings
  rw [← e.bit hf, ← e.trit hf, List.map_congr_left fun i hi => e1 i (List.mem_range.1 hi),
    List.map_congr_left fun i hi => e2 _ i (List.mem_range.1 hi), List.map_congr_left fun i hi => e3 _ i (List.mem_range.1 hi),
    block_congr _ e.l (g₀ := 0) (by omega), block_congr _ e.l (g₀ := 10) (by omega), block_congr _ e.l (g₀ := 16) (by omega),
    block_congr _ e.l (g₀ := 18) (by omega), block_congr _ e.l (g₀ := 20) (by omega), block_congr _ e.l (g₀ := 22) (by omega),
    block_congr _ e.l (g₀ := 23) (by omega)]
theorem Agree.moved {b' u' : ℕ → Fq} (e : Agree s s') (hf : Fits s h) (ea : ∀ i < 80453, a' i = b' i)
    (et : ∀ i < 5635, t' i = u' i) : Agree (moved A s h a' t') (moved A s' h b' u') := by
  have eb : (fun i => bitVal (a' (h.p i))) = fun i => bitVal (b' (h.p i)) :=
    funext fun i => congrArg bitVal (ea _ (places_lt hf.bits (by norm_num) i))
  have eθ : (fun i => tritVal (t' (h.p' i))) = fun i => tritVal (u' (h.p' i)) :=
    funext fun i => congrArg tritVal (et _ (places_lt hf.trits (by norm_num) i))
  have es (k : ℕ) (hk : k < 2830) : (Circuit.moved A s h a' t').sc k = (Circuit.moved A s' h b' u').sc k := by
    rcases place_cases 2816 h.slot k with ⟨c, hc, rfl⟩ | hn
    · refine (setAt_place hf.slots _ _ hc).trans (Eq.trans ?_ (setAt_place hf.slots _ _ hc).symm)
      rw [e.sc _ hk, e.bit hf, eb]
    · exact (setAt_other _ _ hn).trans ((e.sc k hk).trans (setAt_other _ _ hn).symm)
  refine ⟨ea, et, fun i hi => ?_, es, fun i hi => ?_, fun j hj => ?_⟩
  · show s.lt i + t' i * t' i - s.t i * s.t i = s'.lt i + u' i * u' i - s'.t i * s'.t i
    rw [e.lt i hi, et i hi, e.t i hi]
  · show s.ls i + (Circuit.moved A s h a' t').sc (i / 2) * factor (fun i => bitVal (a' (h.p i))) i - _ =
      s'.ls i + (Circuit.moved A s' h b' u').sc (i / 2) * factor (fun i => bitVal (b' (h.p i))) i - _
    rw [e.ls i hi, es _ (by omega), eb, e.sc _ (by omega), e.bit hf]
  · show s.l j + wireL A (fun i => bitVal (a' (h.p i))) (fun i => tritVal (t' (h.p' i))) _ _ _ - _ =
      s'.l j + wireL A (fun i => bitVal (b' (h.p i))) (fun i => tritVal (u' (h.p' i))) _ _ _ - _
    rw [e.l j hj, eb, eθ, e.bit hf, e.trit hf]

/-- The tape with these parts. -/
def tapeOf (s : Seg) : Tape Fq := fun i =>
  if i.val < 80453 then s.a i else if i.val < 86088 then s.t (i - 80453) else if i.val < 91723 then s.lt (i - 86088)
  else if i.val < 94553 then s.sc (i - 91723) else if i.val < 100213 then s.ls (i - 94553) else s.l (i - 100213)
theorem agree_seg (s : Seg) : Agree s (seg (tapeOf s)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
    refine Eq.trans ?_ (nth_lt (tapeOf s) (by omega)).symm <;> unfold tapeOf <;> dsimp only <;>
    (repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]) <;> rw [Nat.add_sub_cancel_left]
theorem Agree.tape (e : Agree s s') : tapeOf s = tapeOf s' := by
  funext i
  have := i.2
  unfold tapeOf
  split_ifs
  exacts [e.a _ (by omega), e.t _ (by omega), e.lt _ (by omega), e.sc _ (by omega), e.ls _ (by omega), e.l _ (by omega)]
theorem seg_t (τ : Tape Fq) (i : ℕ) : (seg τ).t i = nth τ (80453 + i) := rfl
theorem seg_lt (τ : Tape Fq) (i : ℕ) : (seg τ).lt i = nth τ (86088 + i) := rfl
theorem seg_sc (τ : Tape Fq) (i : ℕ) : (seg τ).sc i = nth τ (91723 + i) := rfl
theorem seg_ls (τ : Tape Fq) (i : ℕ) : (seg τ).ls i = nth τ (94553 + i) := rfl
theorem seg_l (τ : Tape Fq) (i : ℕ) : (seg τ).l i = nth τ (100213 + i) := rfl
theorem tapeOf_seg (τ : Tape Fq) : tapeOf (seg τ) = τ := by
  funext i
  have key (b : ℕ) (hb : b ≤ i.val) : nth τ (b + (i - b)) = τ i := by rw [Nat.add_sub_cancel' hb, nth_val]
  unfold tapeOf
  split_ifs
  exacts [nth_val τ i, (seg_t τ _).trans (key 80453 (by omega)), (seg_lt τ _).trans (key 86088 (by omega)),
    (seg_sc τ _).trans (key 91723 (by omega)), (seg_ls τ _).trans (key 94553 (by omega)),
    (seg_l τ _).trans (key 100213 (by omega))]
end Gyre.Circuit
