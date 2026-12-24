import Aggregate.Circuit.Proof.Fidelity.VerifierAux

open Finset hiding val
open Classical

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {lb : R → ℕ → R}
  {σ : ℕ → K} {p : Top.Pins} {c : Ran.Class} {Z : Statement}

theorem Tied.num_vk (T : Tied X φ lb) {a : Lc R} {n : ℕ} (h : Holds X σ a n) :
    Ran.num (vk σ a) = n := by
  have e : ∃ w < 2 ^ 64, vk σ a = Fields.word w := ⟨n, h.1, by rw [vk_eq h.2, T.word n h.1]⟩
  rw [Ran.num, dif_pos e]
  refine T.laws.wdInj e.choose_spec.1 h.1 ?_
  rw [T.word _ e.choose_spec.1, ← e.choose_spec.2, vk_eq h.2]

theorem isWord_of {a : Lc R} {n : ℕ} (h : Holds X σ a n) : IsWord σ a := by
  rw [IsWord, vk_eq h.2]; exact h.2

theorem flat_bits (T : Tied X φ lb) {l : List (Lc R)} {bs : List (List (Lc R))}
    (h : List.Forall₂ (fun a b => ∃ n, Holds X σ a n ∧ Spells σ b 64 n) l bs) :
    (∀ a ∈ l, IsWord σ a) ∧ Tab σ bs.flatten (64 * l.length) fun i =>
      if (Ran.num (vk σ (l.getD (i / 64) []))).testBit (i % 64) then 1 else 0 := by
  induction h with
  | nil => exact ⟨by simp, rfl, by simp⟩
  | @cons a b l bs h _ ih =>
    obtain ⟨n, hn, hb⟩ := h
    refine ⟨by simpa [isWord_of hn] using ih.1, by simp [hb.1, ih.2.1]; omega, fun i hi => ?_⟩
    rw [List.flatten_cons, evs]
    beta_reduce
    by_cases h64 : i < 64
    · rw [List.getD_append _ _ _ _ (by rwa [hb.1]), Nat.div_eq_of_lt h64, Nat.mod_eq_of_lt h64,
        List.getD_cons_zero, T.num_vk hn]
      exact hb.2 i h64
    · rw [List.getD_append_right _ _ _ _ (by rw [hb.1]; omega), hb.1,
        show i / 64 = (i - 64) / 64 + 1 by omega, show i % 64 = (i - 64) % 64 by omega,
        List.getD_cons_succ]
      exact ih.2.2 (i - 64) (by simp at hi; omega)

theorem fits_n (F : Z.Fits) : Z.pins.n = 8 ∨ Z.pins.n = 10 ∨ Z.pins.n = 12 := by
  have := F.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h <;> rw [h] <;> simp [pins8, pins10, pins12]

theorem countedOk (T : Tied X φ lb) (F : Z.Fits) (A : Agree p c Z) : CountedOk X σ p Z := by
  intro bitmap
  have L := T.laws
  have hn : p.n = Z.pins.n := A.front.1
  have h12 := fits_n F
  refine Spec.bind (Φ := fun b => b.length = p.n + 1 ∧ ∀ a ∈ b, ev σ a = 0 ∨ ev σ a = 1)
    (spec_scope ?_) fun sb => ?_
  · refine (spec_seq _ (fun _ _ => True) _ fun _ _ => spec_hintK.mono fun _ _ _ => trivial).bind fun b => ?_
    exact (spec_allBits b).bind fun _ => Spec.pure fun _ h hl => ⟨by simpa using hl.length_eq.symm, h⟩
  refine (spec_combK _ _).bind fun cnt => ?_
  refine (spec_each _ _ _ fun a _ => spec_bits L a).bind fun bs => Spec.pure ?_
  rintro - hb ⟨-, hc⟩ ⟨hl, h01⟩
  obtain ⟨s, hs, hsp, hw⟩ := exists_spells L sb h01
  rw [hl] at hs hsp hw
  have hs' : s < 2 ^ 64 := hs.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hh : Holds X σ cnt s := ⟨hs', by
    rw [hc, comb_eq L, hw (by omega), hl]
    exact sum_congr rfl fun i hi => by simp [List.getD_eq_getElem?_getD, mem_range.1 hi]⟩
  obtain ⟨w, t⟩ := flat_bits T hb
  simp only [T.num_vk hh]
  refine ⟨w, hs, hh, fun hlen hbm hZ => ⟨?_, by rw [hZ, ← hn]; exact hsp, by rw [hZ, ← hn]; exact hs⟩⟩
  have e : 64 * bitmap.length = 2 ^ Z.pins.n := by
    rw [hlen, hn]; rcases h12 with h | h | h <;> rw [h] <;> norm_num
  rw [e] at t
  exact ⟨t.1, fun i hi => by rw [t.2 i hi]; simp only [hbm i hi]⟩

abbrev Covers (x : List (Lc R) × ℕ) (j : ℕ) : Prop := x.2 ≤ j ∧ j < x.2 + x.1.length

theorem evs_writeAt {v w : List (Lc R)} {a : ℕ} (h : a + w.length ≤ v.length) :
    (writeAt v a w).length = v.length ∧ ∀ j, evs σ (writeAt v a w) j =
      if Covers (w, a) j then evs σ w (j - a) else evs σ v j := by
  refine ⟨by simp [writeAt]; omega, fun j => ?_⟩
  have hl : (v.take a).length = a := by simp; omega
  simp only [evs, writeAt, Covers, List.getD_eq_getElem?_getD, List.getElem?_append, hl,
    List.length_append, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | rfl | omega | (congr 3; omega)

theorem evs_fold (l : List (List (Lc R) × ℕ)) (v : List (Lc R))
    (hf : ∀ x ∈ l, x.2 + x.1.length ≤ v.length)
    (hd : l.Pairwise fun x y => ∀ j, Covers x j → ¬ Covers y j)
    (h0 : ∀ x ∈ l, ∀ j, Covers x j → evs σ v j = 0) :
    (l.foldl (fun v x => writeAt v x.2 x.1) v).length = v.length ∧
      ∀ j, evs σ (l.foldl (fun v x => writeAt v x.2 x.1) v) j =
        evs σ v j + (l.map fun x => if Covers x j then evs σ x.1 (j - x.2) else 0).sum := by
  induction l generalizing v with
  | nil => simp
  | cons x l ih =>
    obtain ⟨e1, e2⟩ := evs_writeAt (σ := σ) (hf x (by simp))
    rw [List.pairwise_cons] at hd
    obtain ⟨i1, i2⟩ := ih (writeAt v x.2 x.1) (fun y hy => e1 ▸ hf y (by simp [hy])) hd.2 fun y hy j hj => by
      rw [e2, if_neg fun h => hd.1 y hy j h hj]; exact h0 y (by simp [hy]) j hj
    refine ⟨i1.trans e1, fun j => ?_⟩
    rw [List.foldl_cons, i2, e2, List.map_cons, List.sum_cons, ← add_assoc]
    split_ifs with h
    · rw [h0 x (by simp) j h, zero_add]
    · rw [add_zero]

theorem region_one (F : Z.Fits) (A : Agree p c Z) (t : Items K) (π : Fin 2) (its : List (List (Lc R)))
    (hw : ∀ i < Z.M.n + 1 + Z.M.nItems, Words σ (its.getD i []) (Z.M.itemLen i) (Z.M.itemWord t π i))
    (hf : regionFits p its = true) : IsRegion σ Z t π (region p its) := by
  obtain ⟨hc, hn, hk⟩ := A.clear
  simp only [regionFits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hf
  set N := Z.M.n + 1 + Z.M.nItems
  have hz : its.zip p.clearAt = (List.range N).map fun i => (its.getD i [], Z.M.clearAt i) := by
    have hl : its.length = N := by simpa [hc] using hf.1
    refine List.ext_getElem (by simp [hc, hl]) fun i h1 h2 => ?_
    have : i < its.length := by simpa [hl] using h2
    simp [hc, this]
  have fit : ∀ i < N, Z.M.clearAt i + Z.M.itemLen i ≤ p.clearEnd := fun i hi => by
    have := hf.2 (its.getD i [], Z.M.clearAt i) (by rw [hz]; exact List.mem_map.2 ⟨i, by simpa using hi, rfl⟩)
    rwa [(hw i hi).1] at this
  have z : ∀ j, evs σ (List.replicate p.clearEnd ([] : Lc R)) j = 0 := fun j => by
    simp only [evs, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  have e12 := evs_fold (σ := σ) (its.zip p.clearAt) (List.replicate p.clearEnd [])
    (by simpa using hf.2) ?_ fun _ _ j _ => z j
  · obtain ⟨e1, e2⟩ := e12
    have hl : (region p its).length = p.clearEnd := by simpa [region] using e1
    refine ⟨⟨rfl, fun j _ => ?_⟩, hl ▸ hn, fun j hj => ?_, hl ▸ hk⟩
    · refine (e2 j).trans ?_
      rw [z, zero_add, hz, List.map_map, Rm.clearWord, List.map_nil, List.sum_nil, add_zero, map_sum]
      refine Eq.trans (show _ = ∑ i ∈ range N, _ from rfl) (sum_congr rfl fun i hi => ?_)
      have := hw i (mem_range.1 hi)
      simp only [Function.comp, Covers, this.1]
      show _ = algebraMap K R (if Z.M.clearAt i ≤ j ∧ j < Z.M.clearAt i + Z.M.itemLen i then
        Z.M.itemWord t π i (j - Z.M.clearAt i) else 0)
      split_ifs with h
      · exact this.2 _ (by omega)
      · simp
    · rw [Rm.clearWord, List.map_nil, List.sum_nil, add_zero]
      refine sum_eq_zero fun i hi => if_neg fun h => ?_
      have : Z.M.clearAt i + Z.M.itemLen i ≤ p.clearEnd := fit i (mem_range.1 hi)
      have h2 : j < Z.M.clearAt i + Z.M.itemLen i := h.2
      omega
  · rw [hz, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab j h1 h2 => ?_
    have := ((F.2.1.places.1 b (by simpa using hb)).2.1 a hab)
    simp only [Covers, (hw a (by simpa using ha)).1, (hw b (by simpa using hb)).1] at h1 h2
    omega

theorem regionOk (F : Z.Fits) (A : Agree p c Z) : RegionOk (R := R) σ p Z := by
  intro sb b t _ hs hb hi f0 f1
  have hn : Z.M.n = p.n := F.2.2.2.1.trans A.front.1.symm
  have hI : Z.M.nItems = nItems p.n p.queries := by
    rw [A.front.1, A.front.2.1]; exact F.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : Z.M.len = itemLen p.n p.queries := by
    rw [A.front.1, A.front.2.1]; exact F.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl : (sItems sb).length = p.n + 1 := by simp [sItems, hs.1]
  have key : ∀ i < Z.M.n + 1 + Z.M.nItems, let x := (sItems sb ++ b).getD i ([], [])
      Words σ x.1 (Z.M.itemLen i) (Z.M.itemWord t 0 i) ∧ Words σ x.2 (Z.M.itemLen i) (Z.M.itemWord t 1 i) := by
    intro i h
    by_cases h1 : i ≤ p.n
    · have e : (sItems sb ++ b).getD i ([], []) =
          ([sb.getD (p.n - i) [], [], [], [], []], [sb.getD (p.n - i) [], [], [], [], []]) := by
        rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
          List.getD_eq_getElem _ _ (by rw [hs.1]; omega)]
        simp [sItems, resize, hs.1]
      have w : ∀ π, Words σ [sb.getD (p.n - i) [], [], [], [], []] (Z.M.itemLen i) (Z.M.itemWord t π i) := by
        intro π
        rw [Rm.itemLen, if_pos (by omega)]
        refine ⟨rfl, fun w hw => ?_⟩
        rw [Rm.itemWord, if_pos (by omega), hn]
        have := hs.2 (p.n - i) (by omega)
        interval_cases w
        · simpa [evs, apply_ite] using this
        all_goals simp
      rw [e]; exact ⟨w 0, w 1⟩
    · have e : ∀ π, Z.M.itemWord t π i = t π (0 + (i - (p.n + 1))) := fun π => by
        funext w; rw [Rm.itemWord, if_neg (by omega), hn, zero_add]
      rw [List.getD_append_right _ _ _ _ (by omega), hl, e, e, Rm.itemLen, if_neg (by omega), hL, hn,
        ← zero_add (i - (p.n + 1))]
      simpa using hi (i - (p.n + 1)) (by omega)
  refine ⟨region_one F A t 0 _ (fun i h => ?_) f0, region_one F A t 1 _ (fun i h => ?_) f1⟩
  · exact (List.getD_map (n := i) (sItems sb ++ b) ([], []) Prod.fst) ▸ (key i h).1
  · exact (List.getD_map (n := i) (sItems sb ++ b) ([], []) Prod.snd) ▸ (key i h).2

end Aggregate.Iop.Fidelity.Top
