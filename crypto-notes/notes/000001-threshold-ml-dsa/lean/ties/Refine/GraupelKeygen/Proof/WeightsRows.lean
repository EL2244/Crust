import Refine.GraupelKeygen.Proof.WeightsBase
/-! # src/claims.rs: the groups that hold a prime, and the weights of a claim on rows -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Weigh
omit X
set_option maxRecDepth 20000

theorem hcast_u64 (g : I128) (h0 : 0 ≤ g.val) (h : g.val < 2 ^ 64) : ((IScalar.hcast .U64 g).val : ℤ) = g.val := by scalar_tac
theorem tie_primes : ∀ l : Fin 34, (∃ i < 3, GraupelFhe.prime i = prime l) ↔ l.val < 3 := by decide +kernel
set_option maxRecDepth 100000 in
theorem mem_holds (l : Fin 34) (b : Fin 55) : l ∈ holds b ↔
    if b.val = 54 then l.val < 3 else ∃ r < 72, offset r / 61440 = b.val ∧ prime l ∈ (shape r).primes := by
  delta holds
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases c : b = 54
  · rw [if_pos c, if_pos (by rw [c]; rfl)]
  · rw [if_neg c, if_neg (show ¬ b.val = 54 from fun h => c (Fin.ext h))]
theorem group_lt {r} (hr : r < 72) : offset r / 61440 < 54 := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := shape_fine r hr
  have : 0 < (shape r).count := by rw [h1]; split <;> omega
  omega
theorem held_spec (groups : Slice (Array Usize 2#usize)) (halves : Slice (Option (Array (alloc.vec.Vec U32) 2#usize))) (p : U64) (l : Fin 34)
    (hp : p.val = prime l) (hg : GroupsAre groups.val) (hl : halves.val.length = 72)
    (hh : ∀ r (h : r < halves.val.length), halves.val[r].isSome ↔ prime l ∈ (shape r).primes) :
    claims.held groups halves p ⦃ v => v.val = upTo 55 fun b => decide (l ∈ holds (.ofNat 55 b)) ⦄ := by
  have gl : groups.val.length = 72 := by simpa using congrArg List.length hg
  have gv : ∀ r (h : r < groups.val.length), groups.val[r].val[0]!.val = offset r / 61440 := fun r h => by
    have := congrArg (·[r]?) hg
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, upTo, List.getElem?_range (gl ▸ h), Option.map_some, Option.some.injEq] at this
    have h2 := groups.val[r].property
    have := congrArg (·[0]?) this
    rw [getElem!_pos _ 0 (by simp)]
    simpa [nats, List.getElem?_eq_getElem (show 0 < groups.val[r].val.length by simp)] using this
  unfold claims.held
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨h0, e0, e0'⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec Bool => v.val.length = 55 ∧ ∀ b < 55,
      (v.val[b]! = true ↔ ∃ r < 72, offset r / 61440 = b ∧ prime l ∈ (shape r).primes)) ?_ fun v hv => ?_
  · unfold claims.held_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec Bool) => v.val.length = 55 ∧ ∀ b < 55,
      (v.val[b]! = true ↔ ∃ r < k, offset r / 61440 = b ∧ prime l ∈ (shape r).primes)) _ _ _ _ (by simp)
      ⟨by rw [e0]; simp; omega, fun b hb => by rw [e0, getElem!_pos _ b (by simp; omega)]; simp⟩ ?_ ?_
    · rintro r it it' s hr e ⟨h1, h2⟩
      have hr : r.val < 72 := by simpa [gl] using hr
      unfold claims.held_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨o, ho⟩
      step as ⟨a, ha⟩
      step as ⟨g, hg'⟩
      have eg : g.val = offset r / 61440 := by rw [hg', ha, ← gv r (by omega), getElem!_pos _ 0 (by simp)]
      have := group_lt hr
      step as ⟨b1, back, hb1, hback⟩
      refine ⟨_, rfl, by simp [hback, h1], fun b hb => ?_⟩
      have hs := hh r (by omega)
      rw [hback]
      simp only [alloc.vec.Vec.set_val_eq]
      by_cases c : b = g.val
      · rw [c, Refine.Graupel.get_set_eq _ _ _ (by omega), hb1, Refine.Graupel.get_bang, Bool.or_eq_true, h2 _ (by omega), ho]
        simp only [hs]
        constructor
        · rintro (⟨k, hk, h⟩ | h)
          exacts [⟨k, by omega, h⟩, ⟨r, by omega, eg.symm, h⟩]
        · rintro ⟨k, hk, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c' | rfl
          exacts [.inl ⟨k, c', h⟩, .inr h.2]
      · rw [Refine.Graupel.get_set_ne _ _ c, h2 b hb]
        refine ⟨fun ⟨k, hk, h⟩ => ⟨k, by omega, h⟩, fun ⟨k, hk, h⟩ => ⟨k, ?_, h⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c' | rfl
        exacts [c', absurd (h.1.symm.trans eg.symm) c]
    · rintro it it' s e hs
      unfold claims.held_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [gl] using hs⟩
  · unfold claims.held_loop1
    have t3 : claims.TIE_PRIMES.val = 3 := by unfold claims.TIE_PRIMES; rfl
    refine index_loop _ (fun k (w : alloc.vec.Vec Bool) => w.val.length = 55 ∧ (∀ b < 54, w.val[b]! = v.val[b]!) ∧
      (w.val[54]! = true ↔ ∃ i < k, GraupelFhe.prime i = prime l)) _ _ _ _ (by simp)
      ⟨hv.1, fun _ _ => rfl, ?_⟩ ?_ ?_
    · rw [hv.2 54 (by omega)]
      simp only [UScalar.ofNatCore_val_eq, Nat.not_lt_zero, false_and, exists_false, iff_false]
      rintro ⟨r, hr, h, -⟩
      have := group_lt hr
      omega
    · rintro k it it' s hk e ⟨h1, h2, h3⟩
      rw [t3] at hk
      unfold claims.held_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨x, hx⟩
      have ex : x.val = GraupelFhe.prime k := by rw [hx, Refine.Graupel.get_bang, Refine.Graupel.Residues.primes_get _ (by omega)]
      step as ⟨g, hg'⟩
      step as ⟨b1, back, hb1, hback⟩
      refine ⟨_, rfl, by simp [hback, h1], fun b hb => ?_, ?_⟩
      · rw [hback]
        simp only [alloc.vec.Vec.set_val_eq]
        rw [Refine.Graupel.get_set_ne _ _ (by omega), h2 b hb]
      · rw [hback]
        simp only [alloc.vec.Vec.set_val_eq]
        rw [← hg', Refine.Graupel.get_set_eq _ _ _ (by omega), hb1, Refine.Graupel.get_bang, Bool.or_eq_true, hg', h3, decide_eq_true_iff,
          UScalar.eq_equiv, ex, hp]
        constructor
        · rintro (⟨j, hj, h⟩ | h)
          exacts [⟨j, by omega, h⟩, ⟨k, by omega, h⟩]
        · rintro ⟨j, hj, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c' | rfl
          exacts [.inl ⟨j, c', h⟩, .inr h]
    · rintro it it' s e ⟨h1, h2, h3⟩
      unfold claims.held_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [h1]) fun b hb _ => ?_⟩
      have hb : b < 55 := h1 ▸ hb
      rw [upTo_getElem, Refine.Graupel.get_bang, Bool.eq_iff_iff, decide_eq_true_iff, mem_holds, Fin.val_ofNat, Nat.mod_eq_of_lt hb]
      by_cases c : b = 54
      · subst c; rw [h3, t3, tie_primes]; simp
      · rw [h2 b (by omega), hv.2 b hb, if_neg c]

theorem long_val : layout.LONG_MASKS.val = 256974 := by unfold layout.LONG_MASKS; rfl
theorem projection_val : draws.places.PROJECTION.val = 512 := by unfold draws.places.PROJECTION; rfl
theorem zeros_spec : alloc.vec.from_elem core.clone.CloneU64 0#u64 layout.LONG_MASKS ⦃ v => WordsAre v.val At.long fun _ => 0 ⦄ := by
  step as ⟨v, h1, h2⟩
  refine ⟨by rw [h1, List.length_replicate, long_val], fun i hi => ?_⟩
  rw [h1, getElem!_pos _ i (by rw [List.length_replicate, long_val]; exact hi)]; simp
theorem on_masks_spec (weights alpha beta : Slice U64) (p : U64) (m : ℕ) [NeZero m] (hm : p.val = m) (hp : m < 2 ^ 30)
    (w α β : ℕ → ZMod m) (hw : WordsAre weights.val At.long fun i => (w i).val) (ha : WordsAre alpha.val 55 fun i => (α i).val)
    (hb : WordsAre beta.val 512 fun i => (β i).val) : claims.on_masks weights alpha beta p ⦃ v => WordsAre v.val At.long fun i =>
      (if At.m ≤ i ∧ i < At.m + 55 * 512 then α ((i - At.m) / 512) * β ((i - At.m) % 512)
        else if At.m + 55 * 512 ≤ i ∧ i < At.m2 then α 54 * β ((i - At.m) % 512) * 2 ^ 16 else w i).val ⦄ := by
  have h0 := NeZero.pos m
  have pv := projection_val
  unfold claims.on_masks
  step as ⟨r, r1, r2⟩
  step as ⟨i, hi⟩
  step as ⟨first, hf⟩
  step as ⟨r', r1', r2'⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨high, hh⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have ef : first.val = 222786 := by omega
  have eh : high.val = 250946 := by omega
  have e5 : i5.val = 28160 := by rw [hi5, hi4, hi3, pv]
  refine spec_bind (Pₘ := fun v : Slice U64 => WordsAre v.val At.long fun i =>
      (if At.m ≤ i ∧ i < At.m + 28160 then α ((i - At.m) / 512) * β ((i - At.m) % 512) else w i).val) ?_ fun v hv => ?_
  · unfold claims.on_masks_loop0
    refine index_loop _ (fun k (v : Slice U64) => WordsAre v.val At.long fun i =>
      (if At.m ≤ i ∧ i < At.m + k then α ((i - At.m) / 512) * β ((i - At.m) % 512) else w i).val) _ _ _ _ (by simp)
      (hw.congr fun i _ => by rw [if_neg (by simp)]) ?_ ?_
    · rintro k it it' s hk e hs
      have := ha.1; have := hb.1; have := hs.1
      simp only [At.long] at this
      unfold claims.on_masks_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨a, ea⟩
      rw [pv] at ea
      step as ⟨x, hx⟩
      step as ⟨b, eb⟩
      rw [pv] at eb
      step as ⟨y, hy⟩
      have ex : x.val = (α (k / 512)).val := by rw [hx, ha.get, ea]
      have ey : y.val = (β (k % 512)).val := by rw [hy, hb.get, eb]
      have := mul_lt (ZMod.val_lt (α (k / 512))) (ZMod.val_lt (β (k % 512))) hp
      have : x.val * y.val < 2 ^ 64 := by rw [ex, ey]; omega
      step as ⟨z, hz⟩
      step as ⟨j, hj⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hs', Slice.set_val_eq]
      refine (hs.set _ _).congr fun i _ => ?_
      by_cases c : i = j.val
      · rw [c, Function.update_self, if_pos (by simp only [At.m]; omega), hz, ex, ey, hm, ZMod.val_mul,
          show j.val - At.m = k.val by simp only [At.m]; omega]
      · rw [Function.update_of_ne c]
        exact congrArg ZMod.val (if_congr (by simp only [At.m]; omega) rfl rfl)
    · rintro it it' s e hs
      unfold claims.on_masks_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, e5 ▸ hs⟩
  · unfold claims.on_masks_loop1
    refine index_loop _ (fun k (v : Slice U64) => WordsAre v.val At.long fun i =>
      (if At.m ≤ i ∧ i < At.m + 55 * 512 then α ((i - At.m) / 512) * β ((i - At.m) % 512)
        else if At.m + 55 * 512 ≤ i ∧ i < At.m + 55 * 512 + k then α 54 * β ((i - At.m) % 512) * 2 ^ 16 else w i).val) _ _ _ _ (by simp)
      (hv.congr fun i _ => congrArg ZMod.val (if_congr .rfl rfl (if_neg (by simp)).symm)) ?_ ?_
    · rintro k it it' s hk e hs
      have := hs.1
      simp only [At.long] at this
      unfold claims.on_masks_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      step as ⟨x, hx⟩
      have ex : x.val = (α 54 * β k).val := by
        rw [hx, hs.get, if_pos (by simp only [At.m]; omega), show (b.val - At.m) / 512 = 54 by simp only [At.m]; omega,
          show (b.val - At.m) % 512 = k.val by simp only [At.m]; omega]
      unfold projection.HIGH
      step as ⟨g, hg⟩
      have eg' : g.val = 65536 := by rw [hg, I128.size_def, I128.numBits_def]; decide +kernel
      have eg : (IScalar.hcast .U64 g).val = 65536 := by have := hcast_u64 g (by omega) (by omega); omega
      have := ZMod.val_lt (α 54 * β k)
      have : x.val * (IScalar.hcast .U64 g).val < 2 ^ 64 := by rw [ex, eg]; omega
      step as ⟨z, hz⟩
      step as ⟨j, hj⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hs', Slice.set_val_eq]
      refine (hs.set _ _).congr fun i _ => ?_
      by_cases c : i = j.val
      · rw [c, Function.update_self, if_neg (by simp only [At.m]; omega), if_pos (by simp only [At.m]; omega), hz, ex, eg, hm,
          show (j.val - At.m) % 512 = k.val by simp only [At.m]; omega]
        exact val_of_cast (by push_cast; simp; norm_num)
      · rw [Function.update_of_ne c]
        exact congrArg ZMod.val (if_congr .rfl rfl (if_congr (by simp only [At.m]; omega) rfl rfl))
    · rintro it it' s e hs
      unfold claims.on_masks_loop1.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      rw [pv] at hs
      exact (spec_ok _).2 ⟨_, rfl, hs⟩

theorem gamma_val : draws.places.GAMMA.val = 128 := by unfold draws.places.GAMMA; rfl
theorem main_val : draws.places.MAIN.val = 61440 := by unfold draws.places.MAIN; rfl
theorem weight_word (k : Usize) : Array.index_usize upload.GAMMA_WEIGHT (UScalar.cast_fromBool .Usize (decide (k > 0#usize)))
    ⦃ x => ((IScalar.hcast .U64 x).val : ℤ) = weight k.val ⦄ := by
  have h := bool_val (decide (k > 0#usize))
  have : (UScalar.cast_fromBool .Usize (decide (k > 0#usize))).val < 2 := by rw [h]; split <;> omega
  step as ⟨x, hx⟩
  have : x.val = weight k.val := by
    unfold weight
    by_cases c : k.val = 0
    · rw [if_neg (by scalar_tac)] at h
      rw [if_pos c, hx]; simp only [h]; unfold upload.GAMMA_WEIGHT; simp
    · rw [if_pos (by scalar_tac)] at h
      rw [if_neg c, hx]; simp only [h]; unfold upload.GAMMA_WEIGHT; simp
  have : 0 ≤ weight k.val ∧ weight k.val < 2 ^ 32 := by unfold weight; split <;> omega
  rw [hcast_u64 x (by omega) (by omega)]; assumption
theorem WordsAre.grow {m : ℕ} {w : List U64} {n a k} {x : ℕ → ZMod m}
    (h : WordsAre w n fun i => if a ≤ i ∧ i < a + k then (x (a + (i - a))).val else (if i < a then x i else 0).val) (b : ℕ) (hb : a + k = b) :
    WordsAre w n fun i => (if i < b then x i else 0).val := h.congr fun i _ => by
  split_ifs <;> first | rfl | omega | (congr 2; omega)
theorem on_secrets_spec (pulled : graupel_fhe.adjoint.Weights) (eta : Slice U64) (tie p : U64) (m : ℕ) [NeZero m] (hm : p.val = m) (hp : m < 2 ^ 30)
    (x γ η : ℕ → ZMod m) (τ : ZMod m) (ht : tie.val = τ.val) (he : WordsAre eta.val 61440 fun i => (η i).val)
    (h1 : WordsAre pulled.main.val 61440 fun i => (x (0 + i)).val) (h2 : WordsAre pulled.square.val 61440 fun i => (x (61440 + i)).val)
    (h3 : WordsAre pulled.opening.val 15360 fun i => (x (122880 + i)).val) (h4 : WordsAre pulled.lock_keys.val 4800 fun i => (x (138240 + i)).val)
    (h5 : WordsAre pulled.lock_products.val 76800 fun i => (x (143040 + i)).val)
    (h6 : WordsAre pulled.signing.val 2816 fun i => (x (219840 + i)).val) (hγ : WordsAre pulled.gamma.val 128 fun i => (γ i).val) :
    claims.on_secrets pulled eta tie p ⦃ v => WordsAre v.val At.long fun i =>
      (if i < At.a then x i else if i < At.bits then -(τ * η (i - At.a) * weight (i - At.a))
        else if i < At.gamma then 0 else γ (i - At.gamma) + τ * η (i - At.gamma) * 2 ^ 24).val ⦄ := by
  have h0 := NeZero.pos m
  unfold claims.on_secrets
  step with zeros_spec as ⟨w0, e0⟩
  replace e0 : WordsAre w0.val At.long fun i => (if i < 0 then x i else 0).val := e0.congr fun i _ => by simp
  step with copy_spec w0 draws.places.SK _ 0 61440 _ e0 (by unfold draws.places.SK; rfl) (by unfold draws.places.SK; exact main_val)
    (by simp only [At.long]; omega) as ⟨s, back, ls, hb⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s _ (ls.trans h1.deref.1.symm) as ⟨s2, es⟩
  have e' := hb _ _ h1.deref
  have e1 := WordsAre.grow (x := x) (a := 0) (k := 61440) e' 61440 (by omega)
  rw [es]
  clear hb es ls e'
  generalize back pulled.main.deref = w1 at e1 ⊢
  step as ⟨r, a1, a2⟩
  step with copy_spec _ r _ 61440 61440 _ e1 a1 a2 (by simp only [At.long]; omega) as ⟨s, back, ls, hb⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s _ (ls.trans h2.deref.1.symm) as ⟨s2, es⟩
  have e' := hb _ _ h2.deref
  have e2 := WordsAre.grow (x := x) (a := 61440) (k := 61440) e' 122880 (by omega)
  rw [es]
  clear hb es ls e'
  generalize back pulled.square.deref = w2 at e2 ⊢
  step as ⟨r, a1, a2⟩
  step with copy_spec _ r _ 122880 15360 _ e2 a1 a2 (by simp only [At.long]; omega) as ⟨s, back, ls, hb⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s _ (ls.trans h3.deref.1.symm) as ⟨s2, es⟩
  have e' := hb _ _ h3.deref
  have e3 := WordsAre.grow (x := x) (a := 122880) (k := 15360) e' 138240 (by omega)
  rw [es]
  clear hb es ls e'
  generalize back pulled.opening.deref = w3 at e3 ⊢
  step as ⟨r, a1, a2⟩
  step with copy_spec _ r _ 138240 4800 _ e3 a1 a2 (by simp only [At.long]; omega) as ⟨s, back, ls, hb⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s _ (ls.trans h4.deref.1.symm) as ⟨s2, es⟩
  have e' := hb _ _ h4.deref
  have e4 := WordsAre.grow (x := x) (a := 138240) (k := 4800) e' 143040 (by omega)
  rw [es]
  clear hb es ls e'
  generalize back pulled.lock_keys.deref = w4 at e4 ⊢
  step as ⟨r, a1, a2⟩
  step with copy_spec _ r _ 143040 76800 _ e4 a1 a2 (by simp only [At.long]; omega) as ⟨s, back, ls, hb⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s _ (ls.trans h5.deref.1.symm) as ⟨s2, es⟩
  have e' := hb _ _ h5.deref
  have e5 := WordsAre.grow (x := x) (a := 143040) (k := 76800) e' 219840 (by omega)
  rw [es]
  clear hb es ls e'
  generalize back pulled.lock_products.deref = w5 at e5 ⊢
  step as ⟨r, a1, a2⟩
  step with copy_spec _ r _ 219840 2816 _ e5 a1 a2 (by simp only [At.long]; omega) as ⟨s, back, ls, hb⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s _ (ls.trans h6.deref.1.symm) as ⟨s2, es⟩
  have e' := hb _ _ h6.deref
  have e6 := WordsAre.grow (x := x) (a := 219840) (k := 2816) e' 222656 (by omega)
  rw [es]
  clear hb es ls e'
  generalize back pulled.signing.deref = w6 at e6 ⊢
  unfold claims.on_secrets_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => WordsAre v.val At.long fun i =>
      (if i < At.a then x i else if i < At.a + k then -(τ * η (i - At.a) * weight (i - At.a))
        else if At.gamma ≤ i ∧ i < At.gamma + k then γ (i - At.gamma) + τ * η (i - At.gamma) * 2 ^ 24 else 0).val) _ _ _ _ (by simp)
      (e6.congr fun i _ => congrArg ZMod.val ?_) ?_ ?_
  · simp only [At.a, At.gamma, UScalar.ofNatCore_val_eq]
    split_ifs <;> first | rfl | omega
  · rintro k it it' s hk e hs
    rw [gamma_val] at hk
    have := he.1; have := hγ.1; have := hs.1
    simp only [At.long] at this
    unfold claims.on_secrets_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    have eu : u.val = (η k).val := by rw [hu, he.get]
    have := mul_lt (ZMod.val_lt τ) (ZMod.val_lt (η k)) hp
    have : tie.val * u.val < 2 ^ 64 := by rw [ht, eu]; omega
    step as ⟨t1, ht1⟩
    have et : t1.val = (τ * η k).val := by rw [ht1, ht, eu, hm, ZMod.val_mul]
    step as ⟨g, hg⟩
    have eg : g.val = (γ k).val := by rw [hg, hγ.get]
    step as ⟨i2, hi2⟩
    have e2 : i2.val = 2 ^ 24 := by rw [hi2, U64.size_def, U64.numBits_def]; decide +kernel
    step as ⟨i3, hi3⟩
    have l3 : i3.val < m := by rw [hi3, hm]; exact Nat.mod_lt _ h0
    have lt := ZMod.val_lt (τ * η k)
    have := mul_lt lt l3 hp
    have : t1.val * i3.val < 2 ^ 64 := by rw [et]; omega
    step as ⟨i4, hi4⟩
    have : i4.val < m := by rw [hi4, hm]; exact Nat.mod_lt _ h0
    have := ZMod.val_lt (γ k)
    step as ⟨i5, hi5⟩
    step as ⟨og, hog⟩
    have eog : og.val = (γ k + τ * η k * 2 ^ 24).val := by
      rw [hog, hm]; refine val_of_cast ?_
      rw [hi5, hi4, hi3, e2, eg, et, hm]; simp; norm_num
    simp only [Std.lift, bind_tc_ok]
    step with weight_word k as ⟨i7, h8⟩
    generalize IScalar.hcast .U64 i7 = i8 at h8 ⊢
    step as ⟨i9, hi9⟩
    have l9 : i9.val < m := by rw [hi9, hm]; exact Nat.mod_lt _ h0
    have := mul_lt lt l9 hp
    have : t1.val * i9.val < 2 ^ 64 := by rw [et]; omega
    step as ⟨i10, hi10⟩
    have l10 : i10.val < m := by rw [hi10, hm]; exact Nat.mod_lt _ h0
    step as ⟨i11, hi11⟩
    step as ⟨oa, hoa⟩
    have eoa : oa.val = (-(τ * η k * weight k)).val := by
      rw [hoa, hm]; refine val_of_cast ?_
      rw [hi11, hm, Nat.cast_sub l10.le, hi10, hi9, et, hm, ← h8]; simp
    step as ⟨r, b1, b2⟩
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    step as ⟨i14, h14⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨r1, c1, c2⟩
    step as ⟨i15, h15⟩
    have : (back og).val.length = 256974 := by simp [*]
    step as ⟨_, back1, _, hback1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback1, hback]
    simp only [alloc.vec.Vec.set_val_eq]
    refine ((hs.set _ _).set _ _).congr fun i _ => ?_
    simp only [At.a, At.gamma]
    by_cases c : i = i15.val
    · rw [c, Function.update_self, if_neg (by omega), if_pos (by omega), eoa, show i15.val - 222656 = k.val by omega]
    rw [Function.update_of_ne c]
    by_cases c' : i = i14.val
    · rw [c', Function.update_self, if_neg (by omega), if_neg (by omega), if_pos (by omega), eog, show i14.val - 256846 = k.val by omega]
    rw [Function.update_of_ne c']
    exact congrArg ZMod.val (if_congr .rfl rfl (if_congr (by omega) rfl (if_congr (by omega) rfl rfl)))
  · rintro it it' s e hs
    unfold claims.on_secrets_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [gamma_val] at hs
    refine (spec_ok _).2 ⟨_, rfl, hs.congr fun i hi => congrArg ZMod.val (if_congr .rfl rfl (if_congr .rfl rfl ?_))⟩
    simp only [At.gamma, At.long] at hi ⊢
    split_ifs <;> first | rfl | omega
end Weigh
end Refine.GraupelKeygen
