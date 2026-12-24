import ExactSeeds.Statement.Protocol
import ExactSeeds.Witness.Values
/-! # Controls on the forms of a run

Each control shows what a form opens when a rule of the protocol is dropped: a slot that runs Shift twice, a slot whose wires
open, a gate that is read twice, and a low part that opens before its check. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common ExactSeeds.Proof
open scoped BigOperators

/-! ## Slots -/

theorem sum_unit {n h : ℕ} (hh : h < n) (g : ℕ → Fp) : ∑ i ∈ range n, unit (some h) i * g i = g h := by
  rw [sum_eq_single_of_mem h (mem_range.2 hh) fun i _ hi => by simp [unit, hi.symm]]; simp [unit]
/-- Shift on one-hot vectors is the mask, the entry at their place and the error there. -/
theorem shift_unit {x : Slot} {P : Part} {h i : ℕ} (ha : x.a = unit (some h)) (hb : x.b = unit (some i)) (hh : h < P.height)
    (hi : i < P.width) (e : ℕ → ℕ → Fp) (δ : ℕ → Fp) : x.shift P e δ = x.zeta + (e h i + δ h) := by
  rw [Slot.shift, ha, sum_unit hh, Slot.fetch, hb, sum_unit hi]
theorem entry_place {n : ℕ} (e : Vec n ℤ) (w : ℕ) (i : Fin (n * 256)) : entry e w (i / w) (i % w) = e i := by
  have h : w * (i.val / w) + i.val % w = i.val := Nat.div_add_mod _ _
  rw [entry, dif_pos (h.symm ▸ i.2)]
  exact congrArg (fun j => ((e j : ℤ) : Fp)) (Fin.ext h)
theorem place_lt {n : ℕ} {P : Part} (hP : P.width * P.height = n * 256) (i : Fin (n * 256)) :
    i.val / P.width < P.height ∧ i.val % P.width < P.width :=
  ⟨Nat.div_lt_of_lt_mul (i.2.trans_eq hP.symm), Nat.mod_lt _ (by cases P <;> decide)⟩
/-- The near places of a part, from kinds and distances. -/
abbrev nearOf {n : ℕ} (x : Vec n (Kind × ℤ)) : Finset (Fin (n * 256)) := {i | (x i).1 ≠ .far}
/-- Slot `j` is live and holds place `i`. -/
def Holds {n : ℕ} (σ : Sorting n) (x : Vec n (Kind × ℤ)) (j : ℕ) (i : Fin (n * 256)) : Prop :=
  ¬ σ.Over (nearOf x) ∧ ((nearOf x).sort (· ≤ ·))[j]? = some i ∧ (x i).1 = .live
/-- Slot `j` is empty. -/
def Idle {n : ℕ} (σ : Sorting n) (x : Vec n (Kind × ℤ)) (j : ℕ) : Prop :=
  ¬ σ.Over (nearOf x) ∧ ((nearOf x).sort (· ≤ ·))[j]? = none
theorem Holds.lt {n j : ℕ} {σ : Sorting n} {x i} (h : Holds σ x j i) : j < σ.slots := by
  have := (List.getElem?_eq_some_iff.1 h.2.1).1
  rw [length_sort] at this
  exact this.trans_le (not_lt.1 fun c => h.1 (σ.full _ c))
/-- Shift on a live slot is its mask plus the shift at its place. -/
theorem shift_live {n j : ℕ} {σ : Sorting n} {P : Part} (hP : P.width * P.height = n * 256) {x i} (h : Holds σ x j i)
    (ζ : Fp) (o : Choice) (e : Vec n ℤ) : (slotOf σ P.width x j ζ o).shift P (entry e P.width) 0 = ζ + e i := by
  have s : ∃ A B, slotOf σ P.width x j ζ o = ⟨unit (some (i / P.width)), unit (some (i % P.width)), ζ, A, B, 0⟩ := by
    simp only [slotOf]; rw [if_neg h.1, h.2.1]; exact ⟨_, _, if_pos h.2.2⟩
  obtain ⟨A, B, s⟩ := s
  rw [s, shift_unit rfl rfl (place_lt hP i).1 (place_lt hP i).2, entry_place, Pi.zero_apply, add_zero]
/-- Control: two values of Shift on one live slot, under two challenges, differ by a coefficient of `(c - c') s` modulo the prime. -/
theorem two_shifts {n j : ℕ} {σ : Sorting n} {P : Part} (hP : P.width * P.height = n * 256) {x i} (h : Holds σ x j i)
    (ζ : Fp) (o : Choice) (s : Vec n ℤ) (c c' : Chal) :
    (slotOf σ P.width x j ζ o).shift P (entry (scale c s) P.width) 0 -
      (slotOf σ P.width x j ζ o).shift P (entry (scale c' s) P.width) 0 = scale (c - c') s i := by
  rw [shift_live hP h, shift_live hP h, sub_scale, Pi.sub_apply]; push_cast; ring

section True
variable {Q : Type} {R : Q → Type} (N : ℕ) (ρ : Rule) (σ : Slots) (A : Mat) (s : Pair) (h : Held ρ)
/-- Control: the same for the values that the functionality shows on a kept part, if Shift runs on it for two attempts. -/
theorem two_shifts_kept {a a' : Name} {k : Vec 3 ℤ} {j : ℕ} {i ζ o} (same : (h.parts a).1 = (h.parts a').1)
    (hs : h.slots a .kept j = slotOf σ.kept 32 (spotsY k) j ζ o) (hi : Holds σ.kept (spotsY k) j i) (c c' : Chal) :
    ∃ v v', (trueValues (Q := Q) (R := R) N ρ σ A s).shift a true c 0 h = pure (v, h) ∧
      (trueValues (Q := Q) (R := R) N ρ σ A s).shift a' true c' 0 h = pure (v', h) ∧
      v .kept j - v' .kept j = keptOf (scale (c - c') s.1) i := by
  have on : OnSide true .kept ∧ j < σ.count .kept := ⟨by simp [OnSide], hi.lt⟩
  have hs' : h.slots a' .kept j = h.slots a .kept j := by simp only [Held.slots, same]
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [onSlots, if_pos on, hs', hs, shiftsOf, Pi.zero_apply]
  refine (congrArg₂ _ (shift_live (P := .kept) rfl hi ζ o _) (shift_live (P := .kept) rfl hi ζ o _)).trans ?_
  simp only [sub_scale, keptOf, Pi.sub_apply]; push_cast; ring
/-- Control: the same on the low part, if one attempt runs under two challenges. -/
theorem two_shifts_low {a : Name} {w : Vec 6 Fq} {j : ℕ} {i ζ o}
    (hs : h.slots a .low j = slotOf σ.low 64 (spotsW w) j ζ o) (hi : Holds σ.low (spotsW w) j i) (c c' : Chal) :
    ∃ v v', (trueValues (Q := Q) (R := R) N ρ σ A s).shift a false c 0 h = pure (v, h) ∧
      (trueValues (Q := Q) (R := R) N ρ σ A s).shift a false c' 0 h = pure (v', h) ∧
      v .low j - v' .low j = scale (c - c') s.2 i := by
  have on : OnSide false .low ∧ j < σ.count .low := ⟨by simp [OnSide], hi.lt⟩
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [onSlots, if_pos on, hs, shiftsOf, Pi.zero_apply]
  exact two_shifts (P := .low) rfl hi ζ o s.2 c c'
end True

theorem not_over_single {n J : ℕ} (pos : 0 < J) {nodes starts : List (ℕ × ℕ)} (h : ∀ x ∈ nodes ++ starts, 1 ≤ x.2)
    (i : Fin (n * 256)) : ¬ (tree n J pos nodes starts).Over {i} := by
  have le (p : Fin (n * 256) → Prop) [DecidablePred p] : #{k ∈ ({i} : Finset _) | p k} ≤ 1 := card_filter_le _ _
  rintro (c | ⟨x, hx, u, c⟩ | ⟨x, hx, c⟩)
  · rw [card_singleton] at c; omega
  · exact absurd (c.trans_le (le _)) (not_lt.2 (h x (List.mem_append_left _ hx)))
  · exact absurd (c.trans_le (le _)) (not_lt.2 (h x (List.mem_append_right _ hx)))
/-- At the design's slots, each place of a kept part can lie in a live slot: put its coefficient at the cut, and all others at 0. -/
theorem live_met (i : Fin (3 * 256)) : ∃ k : Vec 3 ℤ, (∀ p, -524287 ≤ k p ∧ k p ≤ 524288) ∧ Holds design.kept (spotsY k) 0 i := by
  have live : kindY 524288 = .live := (kindY_live (by omega) (by omega)).2 (by omega)
  have far : kindY 0 = .far := (kindY_far (by omega) (by omega)).2 (by omega)
  have e : nearOf (spotsY (Pi.single i 524288 : Vec 3 ℤ)) = {i} := by
    ext p; by_cases hp : p = i <;> simp [spotsY, hp, live, far]
  refine ⟨Pi.single i 524288, fun p => by by_cases hp : p = i <;> simp [hp], ?_, ?_, by simp [spotsY, live]⟩
  · rw [e]; exact not_over_single _ (by decide) i
  · rw [e, sort_singleton]; rfl

/-- Shift on an empty slot whose vectors point at the place `(h, i)` is its mask plus the shift there, and its mark is 0. -/
theorem shift_idle {n j : ℕ} {σ : Sorting n} {P : Part} {x} (hj : Idle σ x j) {h i : ℕ} (hh : h < P.height) (hi : i < P.width)
    (ζ : Fp) (m : Fin 1088) (e : ℕ → ℕ → Fp) : (slotOf σ P.width x j ζ ((some h, some i), m)).shift P e 0 = ζ + e h i ∧
      ∀ v, (slotOf σ P.width x j ζ ((some h, some i), m)).mark v = 0 := by
  have s : slotOf σ P.width x j ζ ((some h, some i), m) =
      ⟨unit (some h), unit (some i), ζ, 0, unit (some (m.val % 32)), 0⟩ := by
    simp only [slotOf]; rw [if_neg hj.1, hj.2]; simp
  rw [s, shift_unit rfl rfl hh hi, Pi.zero_apply, add_zero]
  exact ⟨rfl, fun v => by simp [Slot.mark]⟩
/-- Control: the wires of a slot must not open. In an empty slot of a kept part at the design's slots, a rule may leave a number `m`
with which `m + v` is a coefficient of `c s₁`, at any place, while the mark is 0. -/
theorem empty_slot (s : Pair) (c : Chal) (j : ℕ) (ζ : Fp) (i : Fin (3 * 256)) : ∃ o : Choice, Idle design.kept (spotsY 0) j ∧
    let x := slotOf design.kept 32 (spotsY 0) j ζ o
    (o.2.val : Fp) + x.shift .kept (shiftsOf s c .kept) 0 = keptOf (scale c s.1) i ∧ ∀ v, x.mark v = 0 := by
  have far : kindY 0 = .far := (kindY_far (by omega) (by omega)).2 (by omega)
  have e : nearOf (spotsY (0 : Vec 3 ℤ)) = ∅ := by ext p; simp [spotsY, far]
  have idle : Idle design.kept (spotsY 0) j := ⟨e ▸ not_over_empty _ _ _ _ _, by rw [e, sort_empty]; rfl⟩
  have lt := place_lt (n := 3) (P := .kept) rfl i
  let m : Fin 1088 := ⟨(-ζ).val, (ZMod.val_lt _).trans (by decide)⟩
  obtain ⟨a, b⟩ := shift_idle (P := .kept) idle lt.1 lt.2 ζ m (shiftsOf s c .kept)
  refine ⟨_, idle, (congrArg _ a).trans ?_, b⟩
  simp only [m, ZMod.natCast_val, ZMod.cast_id', id, shiftsOf]
  rw [neg_add_cancel_left]; exact entry_place _ 32 i

/-! ## Low and the gate -/

/-- The form of Low at one place, for the value `w`, the reply `w1` to Top, the shift `e` and the gate `m`. -/
def lowAt (w : Fq) (w1 : ZMod 16) (e m : ℤ) : Fq := ((both w : Fq) - w1.val) * (16 : Fq)⁻¹ + e + m
theorem low_eq {Q : Type} {R : Q → Type} (N : ℕ) (ρ : Rule) (σ : Slots) (A : Mat) (s : Pair) (h : Held ρ) (a g : Name) (w1 : Tops)
    (c : Chal) : (trueValues (Q := Q) (R := R) N ρ σ A s).low a g w1 c h =
      pure (fun k => lowAt (A.app (modq (h.nonce a)) k) (w1 k) (scale c s.2 k) (h.gate g k), h) := rfl
/-- On the true reply to Top, Low is `κ + e + m` for every value, whether it passes or fails. -/
theorem lowAt_top (w : Fq) (e m : ℤ) : lowAt w (top w) e m = ((kappa w + e + m : ℤ) : Fq) := by
  have : (16 : Fq) * (16 : Fq)⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one (n := q) 16 (by norm_num)
  rw [lowAt, both_eq]; push_cast; linear_combination (kappa w : Fq) * this
/-- Control: a gate that two attempts read cancels. The two values of Low differ by the difference of the two low parts. So the response
`z'` of one attempt gives `A z - c t` of the other, which need not be released. -/
theorem gate_twice {Q : Type} {R : Q → Type} (N : ℕ) (ρ : Rule) (σ : Slots) (A : Mat) (s : Pair) (h : Held ρ) (a a' g : Name)
    (c c' : Chal) :
    let val := trueValues (Q := Q) (R := R) N ρ σ A s
    let w := A.app (modq (h.nonce a)); let w' := A.app (modq (h.nonce a'))
    ∃ V V' z z', val.low a g (tops w) c h = pure (V, h) ∧ val.low a' g (tops w') c' h = pure (V', h) ∧
      val.release a c h = pure (z, h) ∧ val.release a' c' h = pure (z', h) ∧ ∀ k,
      V k - V' k = (kappa (w k) + scale c s.2 k - (kappa (w' k) + scale c' s.2 k) : ℤ) ∧
      (A.app z - scale c (image A s)) k = (A.app z' - scale c' (image A s)) k +
        523776 * ((tops w k).val - (tops w' k).val) - (V k - V' k) := by
  intro val w w'
  refine ⟨_, _, _, _, low_eq .., low_eq .., rfl, rfl, fun k => ?_⟩
  have p (x : Fq) : x = 523776 * ((top x).val : Fq) + ((261888 - kappa x : ℤ) : Fq) := by rw [← point_eq, point_top_kappa]
  rw [app_response, app_response]
  simp only [tops, Pi.sub_apply, scale_modq_apply]
  rw [lowAt_top, lowAt_top]
  have p1 := p (w k)
  have p2 := p (w' k)
  push_cast at p1 p2 ⊢
  exact ⟨by ring, by linear_combination p1 - p2⟩
theorem lowAt_centred (w : Fq) {e m : ℤ} (he : |e| ≤ 196) (hm : 0 ≤ m ∧ m ≤ 130944) :
    (lowAt w (top w) e m).valMinAbs = kappa w + e + m := by
  have := kappa_range w
  have := abs_le.1 he
  rw [lowAt_top, ZMod.valMinAbs_spec]
  exact ⟨rfl, by simp only [q, Set.mem_Ioc]; push_cast; omega⟩
/-- Control: Low must follow the check on the marks. For each `t` in `[-196, 196]` some refused value opens `V = t` under the shift `t`. This
value of `V` shows a bound on the coefficient of `c s₂`, since it opens under shifts up to `t + 1` only, whatever the gate. -/
theorem low_before_check {t : ℤ} (ht : |t| ≤ 196) :
    (∃ w : Fq, Refused (leakAt (kindW w) (distW w) t) ∧ lowAt w (top w) t 0 = t) ∧
      ∀ (w : Fq) (e m : ℤ), |e| ≤ 196 → 0 ≤ m ∧ m ≤ 130944 → lowAt w (top w) e m = t → e ≤ t + 1 := by
  have k := kappa_point (α := 0) (k := 0) (.inl (by omega))
  have b := abs_le.1 ht
  refine ⟨⟨point 0 0, not_not.1 (mt (passW_iff _ ht).1 (by omega)), by rw [lowAt_top, k]; simp⟩, fun w e m he hm h => ?_⟩
  have c := lowAt_centred w he hm
  have := kappa_range w
  rw [h, (ZMod.valMinAbs_spec _ t).2 ⟨rfl, by simp only [q, Set.mem_Ioc]; push_cast; omega⟩] at c
  omega
/-- On values that pass, `V` lies in `[197, G - 197 + B]` under every shift, and each passing low part occurs under every shift and in every cell. -/
theorem low_after_check {e : ℤ} (he : |e| ≤ 196) :
    (∀ (w : Fq) (m B : ℤ), 0 ≤ m ∧ m ≤ B → B ≤ 130944 → ¬ Refused (leakAt (kindW w) (distW w) e) →
      197 ≤ (lowAt w (top w) e m).valMinAbs ∧ (lowAt w (top w) e m).valMinAbs ≤ G - 197 + B) ∧
    ∀ (α : ZMod 16) (u : ℤ), 197 ≤ u ∧ u ≤ G - 197 →
      ∃ w : Fq, top w = α ∧ ¬ Refused (leakAt (kindW w) (distW w) e) ∧ ∀ m, lowAt w α e m = ((u + m : ℤ) : Fq) := by
  have b := abs_le.1 he
  refine ⟨fun w m B hm hB h => ?_, fun α u hu => ?_⟩
  · have := (passW_iff w he).1 h
    rw [lowAt_centred w he ⟨hm.1, hm.2.trans hB⟩]; simp only [G]; omega
  · have v : Valid α (u - e) := .inl (by simp only [G] at hu; omega)
    refine ⟨point α (u - e), top_point v, (passW_iff _ he).2 (by rw [kappa_point v]; simp only [G] at hu; omega), fun m => ?_⟩
    have := lowAt_top (point α (u - e)) e m
    rwa [top_point v, kappa_point v, sub_add_cancel] at this
end ExactSeeds.Witness
