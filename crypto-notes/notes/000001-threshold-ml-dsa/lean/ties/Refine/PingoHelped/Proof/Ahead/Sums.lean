import Refine.PingoHelped.Proof.Ahead.Bits
/-! # Helpers ahead: weights in halves, and the points of the sums of series bits -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead ControlFlow
variable {Γ : Family}

open Sd Finset
open Refine.Pingo.Cl (small_is signed_is)
namespace Vl

theorem horner_spec (y : zeroize.Zeroizing (alloc.vec.Vec Halves)) (x : Usize) (hx : x.val < y.val.val.length) :
    values.Held.bits_loop1_loop0 ⟨0#usize, 8#usize⟩ y x field.Fe.ZERO ⦃ r => Is r (∑ h ∈ range 8, (at' y.val.val x.val h : F) * (2 ^ 32) ^ h) ⦄ := by
  unfold values.Held.bits_loop1_loop0
  refine index_loop _ (fun k r => Is r (∑ h ∈ range k, (at' y.val.val x.val (8 - k + h) : F) * (2 ^ 32) ^ h)) _ _ _ _ (by simp) (by simpa using zero_is) ?_ ?_
  · intro k it it' r hk e h
    have hk : k.val < 8 := by simpa using hk
    simp only [values.Held.bits_loop1_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, hi⟩
    step with small_is i (2 ^ 32) (by rw [hi]; simp [U64.size, U64.numBits]) as ⟨f, hf⟩
    step with mul_is h hf as ⟨f1, h1⟩
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨w, hw⟩
    have hj' : j.val = 8 - (k.val + 1) := by omega
    step with small_is w (at' y.val.val x.val (8 - (k.val + 1)))
      (by rw [at', getElem!_pos y.val.val x.val hx, ← ha, ← hj', getElem!_pos a.val j.val (by simp; omega), hw]) as ⟨f2, h2⟩
    step with add_is h1 h2 as ⟨z, hz⟩
    refine ⟨_, rfl, hz.congr ?_⟩
    rw [sum_range_succ', sum_mul]
    refine congrArg₂ _ (sum_congr rfl fun h _ => ?_) (by simp)
    rw [show 8 - (k.val + 1) + (h + 1) = 8 - k.val + h by omega]; push_cast; ring
  · intro it it' r e h
    simp only [values.Held.bits_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem digits (w : Halves) : ((Nat.ofDigits (2 ^ 32) (nats w.val) : ℕ) : F) = ∑ h ∈ range 8, ((w.val[h]!).val : F) * (2 ^ 32) ^ h := by
  have hl : w.val.length = 8 := w.property
  generalize w.val = l at hl
  match l, hl with
  | [a, b, c, d, e, f, g, h], _ => simp [nats, Nat.ofDigits, sum_range_succ]; ring
theorem halves_spec (w : field.Fe) : values.weights_loop1_loop1 ⟨0#usize, 8#usize⟩ w (Array.repeat 8#usize 0#u64) ⦃ r =>
    (∀ h ∈ r.val, h.val < 2 ^ 32) ∧ ((Nat.ofDigits (2 ^ 32) (nats r.val) : ℕ) : F) = fe w ⦄ := by
  unfold values.weights_loop1_loop1
  refine spec_mono (fill_loop _ (fun h v => v.val = (w.val[h / 2]!).val / 2 ^ (32 * (h % 2)) % 2 ^ 32) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro h it it' r _ hh e _ _
    have hh : h.val < 8 := by simpa using hh
    simp only [values.weights_loop1_loop1.body, e, lift, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    step as ⟨r', hr⟩
    refine ⟨_, ?_, by rw [hr]⟩
    rw [UScalar.val_and, hb, Nat.shiftRight_eq_div_pow, ha, hk, hj, ← hi, getElem!_pos w.val i.val (by simp; omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  · intro it it' r e
    simp [values.weights_loop1_loop1.body, e]
  · have g (h : ℕ) (hh : h < 8) := hr.1 h (by simp) (by simpa using hh)
    refine ⟨fun u hu => ?_, ?_⟩
    · obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hu
      have hh' : h < 8 := by simpa using hh
      rw [← getElem!_pos r.val h hh, g h hh']; exact Nat.mod_lt _ (by norm_num)
    · rw [digits, sum_congr rfl fun h hh => by rw [g h (mem_range.1 hh)], fe, whole]
      have hl : w.val.length = 4 := w.property
      generalize w.val = l at hl
      match l, hl with
      | [a, b, c, d], _ =>
        have cut (x : U64) : (x.val : F) = (x.val % 2 ^ 32 : ℕ) + 2 ^ 32 * (x.val / 2 ^ 32 % 2 ^ 32 : ℕ) := by
          have : x.val < 2 ^ 64 := by scalar_tac
          rw [Nat.mod_eq_of_lt (show x.val / 2 ^ 32 < 2 ^ 32 by omega)]
          exact_mod_cast congrArg (Nat.cast : ℕ → F) (Nat.mod_add_div x.val (2 ^ 32)).symm
        simp only [sum_range_succ, range_zero, sum_empty, nats, List.map, Nat.ofDigits, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceDiv,
          Nat.reduceMod, Nat.reduceMul, pow_zero, Nat.div_one]
        push_cast
        rw [cut a, cut b, cut c, cut d]
        push_cast
        ring

variable {R : Rig Γ} {p : engine.Parts} {Z : Form} {z : Sizes} (c : Rigged R p Z z)
include c
theorem phi_spec : values.weights p.seeds ⦃ w => PhiIs R p.seeds w.val ⦄ := by
  unfold values.weights values.weights_loop0 values.weights_loop1
  obtain ⟨et, -, em, -, hT, -⟩ := c.seeds
  have := c.seeds.listed.1.count; have := @usize_big; have := R.K.j.2
  let ρ (u : ℕ) : F := ((u : F) - R.K.j.val) * ((u + 1 : ℕ) : F)⁻¹
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec field.Fe => Each Is v.val Γ.row.T ρ) ?_ fun v hv => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec field.Fe) => Each Is v.val k ρ) _ _ _ _ (by simp) Each.nil ?_ ?_
    · intro u it it' v hu e h
      have lv := h.1
      simp only [values.weights_loop0.body, e, lift, bind_tc_ok]
      have k : ∀ x : Usize, x.val < 17 → (UScalar.hcast .I128 x).val = x.val := fun x hx => by
        rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp [IScalarTy.numBits]; omega)
      have c1 := k u (by omega); have c2 := k p.seeds.me (by omega); have c3 := usize_cast_u64 u
      step as ⟨i, hi⟩
      step with signed_is i ((u.val : ℤ) - R.K.j.val) (by omega) as ⟨f, hf⟩
      step as ⟨j, hj⟩
      step with small_is j (u.val + 1) (by omega) as ⟨f1, h1⟩
      step as ⟨f2, h2⟩
      step with mul_is hf (h1.2 ▸ h2) as ⟨f3, h3⟩
      step as ⟨v', hv⟩
      exact ⟨_, rfl, hv ▸ h.snoc (h3.congr (by simp [ρ]))⟩
    · intro it it' v e h
      simp only [values.weights_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, et ▸ h⟩
  let P (w : Halves) (i : ℕ) := (∀ h ∈ w.val, h.val < 2 ^ 32) ∧ ∀ U : Sets Γ.row.T Γ.row.f, (p.seeds.sets.val[i]!).val = word U.1 →
    ((Nat.ofDigits (2 ^ 32) (nats w.val) : ℕ) : F) = Γ.places.phi U.1 (Γ.places.x R.K.j)
  refine index_loop _ (fun k (w : alloc.vec.Vec Halves) => Each P w.val k id) _ _ _ _ (by simp) Each.nil ?_ ?_
  · intro i it it' w hi e h
    have hi : i.val < p.seeds.sets.val.length := by simpa using hi
    have lw := h.1
    simp only [values.weights_loop1.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun f => Is f (∏ u ∈ range Γ.row.T with (p.seeds.sets.val[i.val]!).val.testBit u, ρ u)) ?_ fun f hf => ?_
    · unfold values.weights_loop1_loop0
      refine index_loop _ (fun k f => Is f (∏ u ∈ range k with (p.seeds.sets.val[i.val]!).val.testBit u, ρ u)) _ _ _ _ (by simp) (by simpa using one_is) ?_ ?_
      · intro u it it' f hu e g
        have lv := hv.1
        simp only [values.weights_loop1_loop0.body, e, lift, bind_tc_ok]
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have bit : (b &&& 1#u32).val = ((p.seeds.sets.val[i.val]!).val.testBit u.val).toNat :=
          Eng.and_one_shift b _ rfl _ _ (by rw [hb, ha, getElem!_pos p.seeds.sets.val i.val hi])
        rw [range_add_one, filter_insert]
        split
        · rename_i d
          have d : (p.seeds.sets.val[i.val]!).val.testBit u.val := by rw [d] at bit; revert bit; cases Nat.testBit _ _ <;> simp
          step as ⟨r, hr⟩
          step with mul_is g (hr ▸ hv.2 _ _) as ⟨f', h'⟩
          exact ⟨_, rfl, by rw [if_pos d, prod_insert (by simp), mul_comm]; exact h'⟩
        · rename_i d
          exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun k => d (UScalar.eq_of_val_eq (by rw [bit, k]; rfl))]; exact g⟩
      · intro it it' f e g
        simp only [values.weights_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, et ▸ g⟩
    step as ⟨a, ha⟩
    step with halves_spec a as ⟨b, b1, b2⟩
    step as ⟨w', hw⟩
    refine ⟨_, rfl, hw ▸ h.snoc ⟨b1, fun U hU => ?_⟩⟩
    rw [id] at hU
    rw [b2, ha, hf.2, hU, Places.phi, prod_filter, prod_range, ← prod_filter]
    refine prod_congr (by ext u; simp [testBit_word]) fun u _ => ?_
    simp only [ρ, c.counts _, div_eq_mul_inv]; push_cast; ring
  · intro it it' w e h
    simp only [values.weights_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h.1, fun i hi => by rw [getElem!_pos w.val i hi]; exact h.2 i hi⟩

omit c in
theorem flat_range {α : Type} (k : ℕ) (g : ℕ → ℕ → α) (n : ℕ) :
    (List.range n).flatMap (fun a => (List.range k).map (g a)) = (List.range (k * n)).map fun x => g (x / k) (x % k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_cancel_left_eq]
    refine List.map_congr_left fun x hx => ?_
    have hx := List.mem_range.1 hx
    simp [Nat.mul_add_div (show k > 0 by omega), Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]
omit c in
theorem signing_flat {α : Type} (hn : Γ.row.active ≤ Γ.row.T) (u : Place Γ → List α) (v : ℕ → List α) (h : ∀ a : Place Γ, a.val < Γ.row.active → u a = v a.val) :
    (signing Γ).flatMap u = (List.range Γ.row.active).flatMap v := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp [signing, hn]) fun i h1 h2 => ?_
  have hi : i < Γ.row.active := by simpa using h2
  simpa [signing] using h ⟨i, by omega⟩ hi

theorem bits_spec {h pid μ} (k : Keeps R p Z z h pid μ) (s : Usize) (points : Bool) : values.Held.bits h p s points ⦃ r =>
    nats r.own.val = (ofFn fun l => if Signs R then Coin.bitSum R.K.j (seriesBit R pid s.val R.K.j l) else 0) ∧ (points = true →
      Holds r.points.val ((signing Γ).flatMap fun a => ofFn fun l => pointOf R a fun U => (seriesBit R pid s.val a l U).toNat)) ⦄ := by
  obtain ⟨wf, ls, hs⟩ := c.seeds.listed
  have := wf.count; have := @usize_big; have fc := c.facts; have en := c.signers; have ez := k.sizes; subst ez
  have lp : h.phi.val.length = p.seeds.sets.length := k.phi.1
  unfold values.Held.bits values.series_start
  simp only [lift, bind_tc_ok, bind_assoc, show stream.LANES = 4#usize by simp [stream.LANES], show params.SCORE_BITS = 13#usize by simp [params.SCORE_BITS]]
  step with label_on (t := values.SERIES) (by unfold values.SERIES; exact labelled "pingo/helped-series" (by simp)) as ⟨la, hla⟩
  step with input_one c.words h.pid s as ⟨v, hv, lv⟩
  step with hla v.deref (by simp [lv]) as ⟨on, hon⟩
  rw [deref_val, hv, k.pool] at hon
  simp only [stream.Four.idle, bind_tc_ok]
  step as ⟨n, hn⟩
  have cl (a : Halves) : (core.clone.CloneArray 8#usize core.clone.CloneU64).clone a = ok a := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl); exact e
  step with alloc.vec.from_elem_spec _ _ n (cl _) as ⟨w, w1, w2⟩
  step as ⟨y, hy⟩
  step as ⟨n', _⟩
  step as ⟨m, hm⟩
  let f := flowOf p.seeds "pingo/helped-series" (input pid [s.val])
  let G (t x i : ℕ) := ∑ u ∈ range t, term p.seeds h.phi f points u x i
  let C (t l : ℕ) := ∑ u ∈ range t, one p.seeds f p.place.val h.sizes.signers.val u l
  have lm : 4 * m.val < p.seeds.sets.length + 4 ∧ p.seeds.sets.length ≤ 4 * m.val := by rw [hm]; simp; omega
  refine spec_bind (Pₘ := fun r => Sums r h.sizes.signers.val (G (4 * m.val)) (C (4 * m.val))) ?_ ?_
  · unfold values.Held.bits_loop0
    refine index_loop _ (fun t (r : stream.Four × _) => Sums r.2 h.sizes.signers.val (G (4 * t)) (C (4 * t))) _ _ _ _ (by simp) ⟨by simp [hy, w2, hn], fun x hx i hi => ?_, fun l hl => ?_⟩ ?_ ?_
    · have : x < n.val := by omega
      rw [at', hy, w1, getElem!_pos _ x (by simpa using this), List.getElem_replicate, Array.repeat_val, getElem!_pos _ i (by simpa using hi), List.getElem_replicate]
      simp [G]
    · rw [Array.repeat_val, getElem!_pos _ l (by simpa using hl), List.getElem_replicate]
      simp [C]
    · rintro t it it' ⟨four, y, a⟩ ht e g
      simp only [values.Held.bits_loop0.body, e, bind_tc_ok, show stream.LANES = 4#usize by simp [stream.LANES]]
      step as ⟨b, hb⟩
      step with lanes_spec p.seeds wf b (by omega) as ⟨idx, hi⟩
      step with turn_spec p.seeds wf idx (fun l hl => (hi l hl).1) hon four as ⟨four1, h1⟩
      step with block_spec c.laws h1 as ⟨block, four2, b1, b2, _⟩
      have bb : Bits block.val (fun k => bitsOf (f (idx.val[k]!).val)) 17 := by simpa [show block.val.length = 17 from b1] using Bits.of_words b2
      refine spec_bind (Pₘ := fun r => Sums r h.sizes.signers.val (G (4 * t.val + 4)) (C (4 * t.val + 4))) ?_ fun ⟨y', a'⟩ g' => (spec_ok _).2 ⟨_, rfl, g'⟩
      unfold values.Held.bits_loop0_loop0
      refine index_loop _ (fun l r => Sums r h.sizes.signers.val (G (4 * t.val + l)) (C (4 * t.val + l))) _ _ _ _ (by simp) g ?_ ?_
      · rintro l it it' ⟨y, a⟩ hl e g
        have hl : l.val < 4 := by simpa using hl
        simp only [values.Held.bits_loop0_loop0.body, e, bind_tc_ok]
        step with slot_loop p.seeds h.phi f points lp p.place h.sizes.signers t l (by omega) (by omega) hl idx (hb ▸ (hi _ hl).2) block bb y a g as ⟨y', a', g'⟩
        exact ⟨_, rfl, g'.congr (fun x _ i => (sum_range_succ _ _).symm) fun l => (sum_range_succ _ _).symm⟩
      · rintro it it' ⟨y, a⟩ e g
        simp only [values.Held.bits_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok (done (y, a))).2 ⟨_, rfl, g⟩
    · rintro it it' ⟨four, y, a⟩ e g
      simp only [values.Held.bits_loop0.body, e, bind_tc_ok]
      exact (spec_ok (done (y, a))).2 ⟨_, rfl, g⟩
  rintro ⟨y, a⟩ ⟨g1, g2, g3⟩
  dsimp only at g1 g2 g3
  have trim {β : Type} [AddCommMonoid β] (u : ℕ → β) (hu : ∀ i, p.seeds.sets.length ≤ i → u i = 0) : ∑ i ∈ range (4 * m.val), u i = ∑ i ∈ range p.seeds.sets.length, u i :=
    (sum_subset (range_mono lm.2) fun i _ hi => hu i (by simpa using hi)).symm
  simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec field.Fe => Each Is v.val (13 * Γ.row.active) fun x => ∑ i ∈ range 8, (at' y.val.val x i : F) * (2 ^ 32) ^ i) ?_
    fun v hv => (spec_ok _).2 ⟨?_, fun on => ?_⟩
  · unfold values.Held.bits_loop1
    refine index_loop _ (fun t (v : alloc.vec.Vec field.Fe) => Each Is v.val t fun x => ∑ i ∈ range 8, (at' y.val.val x i : F) * (2 ^ 32) ^ i)
      _ _ _ _ (by simp) Each.nil ?_ ?_
    · intro x it it' v hx e q
      have hx : x.val < y.val.val.length := by simpa using hx
      have := q.1
      simp only [values.Held.bits_loop1.body, e, bind_tc_ok]
      step with horner_spec y x hx as ⟨u, hu⟩
      step as ⟨v', hv⟩
      exact ⟨_, rfl, hv ▸ q.snoc hu⟩
    · intro it it' v e q
      simp only [values.Held.bits_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, g1, en] at q⟩
  · refine List.ext_getElem (by simp) fun l h1 h2 => ?_
    have hl : l < 13 := by simpa using h2
    have e : C (4 * m.val) l = if Signs R then Coin.bitSum R.K.j (seriesBit R pid s.val R.K.j ⟨l, hl⟩) else 0 := by
      simp only [C, en, c.place]
      rw [trim (fun i => one p.seeds f R.K.j.val Γ.row.active i l) fun i hi => if_neg (by omega)]
      split_ifs with q
      · rw [Coin.bitSum, value_without]
        refine hs.sum ℕ _ _ fun i hi => ?_
        have := hs.len
        have lack : ¬ (Sd.setOf p.seeds i).testBit R.K.j.val := by
          obtain ⟨-, -, -, -, -, l', -, mem, e1, -⟩ := c.seeds
          have i' : i < l'.length := by
            have e2 : p.seeds.sets.length = l'.length := by simpa using congrArg List.length e1
            omega
          rw [Sd.setOf, map_get e1 i i', testBit_word]
          exact (mem _).1 (List.getElem_mem _)
        rw [one, if_pos ⟨q, by omega, lack⟩]
        simp only [f, hs.flow i hi]; rfl
      · exact sum_eq_zero fun i _ => if_neg fun k => q k.1
    have small : C (4 * m.val) l < 2 ^ 16 := by
      rw [e]
      split_ifs
      · rw [Coin.bitSum, value]
        refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 1 fun U _ => ?_) ?_
        · unfold without; split
          · omega
          · exact Bool.toNat_le _
        · have : Fintype.card (Sets Γ.row.T Γ.row.f) ≤ 24310 := by
            rw [Fintype.card_finset_len, Fintype.card_fin]
            exact (Nat.choose_le_choose _ fc.2.2.2.1).trans (Nat.choose_le_middle _ _)
          rw [card_univ, smul_eq_mul]; omega
      · norm_num
    simp only [nats, List.getElem_map, List.getElem_ofFn]
    rw [← getElem!_pos a.val l (by simpa using hl), g3 l hl, Nat.mod_eq_of_lt small, e]
  · let V (a l : ℕ) : F := ∑ i ∈ range 8, (at' y.val.val (13 * a + l) i : F) * (2 ^ 32) ^ i
    rw [signing_flat fc.2.1 _ (fun a => (List.range 13).map (V a)) fun a ha => ?_, flat_range]
    · exact (hv.congr fun x _ => by simp only [V, Nat.div_add_mod]).holds
    refine List.ext_getElem (by simp) fun l h1 h2 => ?_
    have hl : l < 13 := by simpa using h2
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, V]
    have ph (u) (hu : u < p.seeds.sets.length) (i) (hi : i < 8) : at' h.phi.val u i < 2 ^ 32 :=
      (k.phi.2 u (lp ▸ hu)).1 _ (by rw [getElem!_pos _ i (by simpa using hi)]; exact List.getElem_mem _)
    have e (i) (hi : i ∈ Finset.range 8) : at' y.val.val (13 * a + l) i = ∑ u ∈ range p.seeds.sets.length, term p.seeds h.phi f points u (13 * a + l) i := by
      rw [g2 _ (by omega) i (mem_range.1 hi)]
      simp only [G]
      rw [trim (fun u => term p.seeds h.phi f points u (13 * a + l) i) fun u hu => if_neg (by omega)]
      refine Nat.mod_eq_of_lt (lt_of_le_of_lt (sum_le_card_nsmul _ _ (2 ^ 32) fun u hu => ?_) (by rw [card_range, smul_eq_mul]; omega))
      have := ph u (mem_range.1 hu) i (mem_range.1 hi)
      unfold term; split
      · cases bitsOf _ _ <;> simp; omega
      · omega
    rw [sum_congr rfl fun i hi => by rw [e i hi, Nat.cast_sum, sum_mul], sum_comm, pointOf, Places.point]
    refine (hs.sum F _ _ fun u hu => ?_).symm
    have := hs.len
    rw [← (k.phi.2 u (by omega)).2 ls[u] (hs.set u hu), digits, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [term, show (13 * a.val + l) / 13 = a.val by omega, show (13 * a.val + l) % 13 = l by omega, hs.set u hu, without]
    by_cases q : a ∈ ls[u].1
    · rw [if_neg fun k => k.2.2 ((testBit_word _ _).2 q), if_pos q]; simp
    · rw [if_pos ⟨on, by omega, mt (testBit_word _ _).1 q⟩, if_neg q]
      simp only [f, hs.flow u hu, at', seriesBit, Pingo.Signer.ofSet]; push_cast; ring

end Vl

end Refine.PingoHelped.Ahead
