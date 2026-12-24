import Refine.Frazil.Proof.Keygen.Engine
/-! # The steps of key generation on vectors -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open Refine.SeedEngine.Large (P Fp RedP IsP resP)
open Refine.SeedEngine (q Fq Red res)
open Refine.Frazil.Proof

theorem hold_of {v : List U64} {n : ℕ} {f : ℕ → Fp} (hl : v.length = n) (h : ∀ j < n, IsP v[j]! (f j)) : Hold v ((List.range n).map f) :=
  List.ext_getElem (by simpa [nats] using hl) fun j h1 h2 => by
    have hj : j < v.length := by simpa [nats] using h1
    have := val_of (h j (hl ▸ hj))
    rw [getElem!_pos v j hj] at this
    simpa [nats] using this
theorem red_get {v : List U64} (h : RedP v) {i : ℕ} (hi : i < v.length) : IsP v[i] (residues v)[i]! :=
  residues_get hi ▸ isP_self (h _ (List.getElem_mem _))
theorem set_upto {α : Type} [Inhabited α] {R : ℕ → α → Prop} {v : List α} {i : ℕ} {x : α} (hi : i < v.length) (h : ∀ j < i, R j v[j]!) (hx : R i x) :
    ∀ j < i + 1, R j (v.set i x)[j]! := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [getElem!_pos _ j (by simp; omega), List.getElem_set_ne (by omega), ← getElem!_pos v j]; exact h j hj
  · rw [getElem!_pos _ j (by simpa using hi), List.getElem_set_self]; exact hx
theorem upto_isP {f : ℕ → Fp} (v : alloc.vec.Vec U64) (i : Usize) (x : U64) (hi : i.val < v.val.length) (h : ∀ j < i.val, IsP v.val[j]! (f j))
    (hx : IsP x (f i.val)) : ∀ j < i.val + 1, IsP (v.set i x).val[j]! (f j) := by
  rw [alloc.vec.Vec.set_val_eq]
  exact set_upto (R := fun j a => IsP a (f j)) hi h hx
theorem zeros64 (n : Usize) : alloc.vec.from_elem core.clone.CloneU64 0#u64 n ⦃ v => v.val = List.replicate n.val 0#u64 ⦄ := by
  step as ⟨v, h1, h2⟩
  exact h1
theorem hold_zeros (n : ℕ) : Hold (List.replicate n 0#u64) (List.replicate n 0) := by simp [Hold, nats]
theorem cands : keygen.CANDIDATES.val = 6 := by unfold keygen.CANDIDATES; rfl
theorem top_val : keygen.TOP.val = 460 := by unfold keygen.TOP; rfl
@[step] theorem BITS_spec : keygen.BITS ⦃ r => r.val = 134 ⦄ := by
  unfold keygen.BITS
  have := cands
  step*

theorem covered_spec (s m : Slice U64) (n : Usize) (hs : RedP s.val) (hm : RedP m.val) (h1 : n.val ≤ s.val.length) (h2 : n.val ≤ m.val.length) :
    keygen.covered s m n ⦃ r => Hold r.val ((List.range n.val).map fun i => (residues s.val)[i]! + (residues m.val)[i]!) ⦄ := by
  unfold keygen.covered
  step with zeros64 n as ⟨z, hz⟩
  unfold keygen.covered_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = n.val ∧
    ∀ j < k, IsP v.val[j]! ((residues s.val)[j]! + (residues m.val)[j]!)) _ _ _ _ (by simp) ⟨by simp [hz], by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨hl, hv⟩
    unfold keygen.covered_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with Refine.SeedEngine.Large.addP a b (ha ▸ red_get hs (by omega)) (hb ▸ red_get hm (by omega)) as ⟨c, hc⟩
    step as ⟨x, back, hx, hback⟩
    exact ⟨_, rfl, by simp [hback, hl], hback ▸ upto_isP v i c (by omega) hv hc⟩
  · rintro it it' v e ⟨hl, hv⟩
    unfold keygen.covered_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hold_of hl hv⟩

theorem added_spec (s m : Slice U32) (n : Usize) (x y : ℕ → Fq) (h1 : n.val ≤ s.val.length) (h2 : n.val ≤ m.val.length)
    (hs : ∀ i < n.val, s.val[i]!.val = (x i).val) (hm : ∀ i < n.val, m.val[i]!.val = (y i).val) :
    keygen.added s m n ⦃ r => nats r.val = ((List.range n.val).map fun i => x i + y i).map ZMod.val ⦄ := by
  unfold keygen.added
  step as ⟨z, hz, hz'⟩
  unfold keygen.added_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.length = n.val ∧ ∀ j < k, v.val[j]!.val = (x j + y j).val) _ _ _ _
    (by simp) ⟨by simp [hz], by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨hl, hv⟩
    unfold keygen.added_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = (x i.val).val := by rw [ha, ← getElem!_pos s.val i.val, hs _ hi]
    have eb : b.val = (y i.val).val := by rw [hb, ← getElem!_pos m.val i.val, hm _ hi]
    have la : a.val < 8380417 := ea ▸ ZMod.val_lt _
    have lb : b.val < 8380417 := eb ▸ ZMod.val_lt _
    step as ⟨c, hc, ec⟩
    step as ⟨z, back, hx, hback⟩
    refine ⟨_, rfl, by simp [hback, hl], ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine set_upto (R := fun j (a : U32) => a.val = (x j + y j).val) (by omega) hv ?_
    rw [ea, eb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at ec
    exact (ZMod.val_cast_of_lt hc).symm.trans (congrArg ZMod.val ec)
  · rintro it it' v e ⟨hl, hv⟩
    unfold keygen.added_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simpa [nats] using hl) fun j h h' => ?_⟩
    have hj : j < v.val.length := by simpa [nats] using h
    have := hv j (hl ▸ hj)
    rw [getElem!_pos v.val j hj] at this
    simpa [nats] using this

theorem coefficients_spec (t : Slice U64) (y : List Fp) (ht : Hold t.val y) (hl : y.length = 5632) :
    keygen.coefficients t ⦃ s w => Hold s.val (coefficients y) ∧ Hold w.val (weighted (coefficients y)) ⦄ := by
  have gamma_is := GAMMA_val; have both_is := BOTH_val
  unfold keygen.coefficients
  have := ht.length
  step with zeros64 profile.BOTH as ⟨z, hz⟩
  step with zeros64 profile.BOTH as ⟨z', hz'⟩
  unfold keygen.coefficients_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64 × alloc.vec.Vec U64) => v.1.val.length = 2816 ∧ v.2.val.length = 2816 ∧
    (∀ j < k, IsP v.1.val[j]! (3 * y[j]! + y[2816 + j]!)) ∧
    ∀ j < k, IsP v.2.val[j]! ((3 * y[j]! + y[2816 + j]!) * if j < 1280 then 1 else 12)) _ _ _ _ (by simp)
    ⟨by rw [hz, List.length_replicate, BOTH_val], by rw [hz', List.length_replicate, BOTH_val], by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, w⟩ hi e ⟨l1, l2, h1, h2⟩
    rw [BOTH_val] at hi
    dsimp only at l1 l2 h1 h2
    unfold keygen.coefficients_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with Refine.SeedEngine.Large.mulP 3#u64 a (x := 3) ⟨by rw [P_eq]; decide, rfl⟩ (ha ▸ ht.isP (by omega)) as ⟨b, hb⟩
    step as ⟨j, hj⟩
    rw [BOTH_val] at hj
    step as ⟨c, hc⟩
    step with Refine.SeedEngine.Large.addP b c hb (hc ▸ ht.isP (by omega)) as ⟨d, hd⟩
    rw [hj] at hd
    step as ⟨x, back, hx, hback⟩
    have lb : (back d).val.length = 2816 := by simp [hback, l1]
    step as ⟨d', hd'⟩
    have ed : d' = d := by rw [hd']; simp [hback]
    step with places_spec 0#usize (by decide) as ⟨n, hn⟩
    have : (if i < n then ok 1#u64 else ok 12#u64 : Result U64) ⦃ u => IsP u (if i.val < 1280 then 1 else 12) ⦄ := by
      have en : n.val = 1280 := hn
      split
      · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 isP_one
      · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨by rw [P_eq]; decide, rfl⟩
    step with this as ⟨u, hu⟩
    step with Refine.SeedEngine.Large.mulP d' u (ed ▸ hd) hu as ⟨g, hg⟩
    step as ⟨x', back', hx', hback'⟩
    exact ⟨_, rfl, by simp [hback, l1], by simp [hback', l2], hback ▸ upto_isP s i d (by omega) h1 hd,
      hback' ▸ upto_isP w i g (by omega) h2 hg⟩
  · rintro it it' ⟨s, w⟩ e ⟨l1, l2, h1, h2⟩
    unfold keygen.coefficients_loop.body
    simp only [e, bind_tc_ok]
    rw [BOTH_val] at h1 h2
    refine (spec_ok _).2 ⟨_, rfl, hold_of l1 h1, ?_⟩
    convert hold_of l2 h2 using 1
    exact List.ext_getElem (by simp [weighted, coefficients]) fun j _ _ => by simp [weighted, coefficients]

theorem scaled_spec (g : Slice U64) (f : U64) (hg : RedP g.val) (hl : g.val.length = 128) (hf : f.val < P) :
    keygen.scaled g f ⦃ r => Hold r.val ((residues g.val).map (· * (f.val : Fp))) ⦄ := by
  unfold keygen.scaled
  step as ⟨z, hz⟩
  unfold keygen.scaled_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = 128 ∧ (∀ j < k, IsP v.val[j]! ((residues g.val)[j]! * f.val)) ∧
    ∀ j, k ≤ j → v.val[j]? = g.val[j]?) _ _ _ _ (by simp) ⟨by rw [← hl, hz]; rfl, by simp, fun _ _ => by rw [hz]; rfl⟩ ?_ ?_
  · rintro i it it' v hi e ⟨l1, h1, h2⟩
    rw [GAMMA_val] at hi
    unfold keygen.scaled_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a = g.val[i.val] := by
      have := h2 i.val le_rfl
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      rw [ha, Option.some.inj this]
    step with Refine.SeedEngine.Large.mulP a f (ea ▸ red_get hg (by omega)) (isP_self hf) as ⟨c, hc⟩
    step as ⟨x, back, hx, hback⟩
    refine ⟨_, rfl, by simp [hback, l1], hback ▸ upto_isP v i c (by omega) h1 hc, fun j hj => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [List.getElem?_set_ne (by omega), h2 j (by omega)]
  · rintro it it' v e ⟨l1, h1, -⟩
    unfold keygen.scaled_loop.body
    simp only [e, bind_tc_ok]
    rw [GAMMA_val] at h1
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    convert hold_of l1 h1 using 1
    refine List.ext_getElem (by simp [residues, hl]) fun j h _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [getElem!_pos]

theorem passed_spec (s : Slice U64) (h : RedP s.val) : keygen.passed s ⦃ r => r = orTest (residues s.val = [1]) ⦄ := by
  unfold keygen.passed
  by_cases c : s.val.length = 1
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 c
    simp only [if_pos (show s.len = 1#usize from UScalar.eq_of_val_eq (by simpa using c))]
    step as ⟨y, hy⟩
    have ey : y = x := by simp [hy, hx]
    have := eq_iff (isP_self (h x (by simp [hx]))) isP_one
    split
    · rename_i c'
      rw [orTest, if_pos (by simpa [hx, residues] using this.1 (ey ▸ c'))]; simp
    · rename_i c'
      rw [orTest, if_neg (by simpa [hx, residues] using fun e => c' (ey ▸ this.2 e))]; simp
  · simp only [if_neg (show ¬ s.len = 1#usize from fun e => c (by simpa using congrArg UScalar.val e))]
    rw [orTest, if_neg fun e => c (by simpa [residues_length] using congrArg List.length e)]; simp

/-! ## Masks -/
theorem numberOf_snoc (l : List Fp) (x : Fp) : numberOf (l ++ [x]) = numberOf l + x * 2 ^ l.length := by
  simp [numberOf, List.mapIdx_append]
theorem maskBits_length {l : List Fp} (h : 134 ≤ l.length) {i n : ℕ} (hi : i < 6) (hn : n < 2) : (maskBits l i n).length = 49 := by
  simp [maskBits]; omega
theorem maskBits_get {l : List Fp} (h : 134 ≤ l.length) {i n b : ℕ} (hi : i < 6) (hn : n < 2) (hb : b < 49) :
    (maskBits l i n)[b]! = l[if b < 40 then 54 + 40 * n + b else 9 * i + b - 40]! := by
  rw [getElem!_pos _ b (by rw [maskBits_length h hi hn]; exact hb), getElem!_pos l _ (by split <;> omega)]
  simp only [maskBits, List.getElem_append, List.length_take, List.length_drop, List.getElem_take, List.getElem_drop,
    show min 40 (l.length - (54 + 40 * n)) = 40 by omega]
  split
  · rfl
  · congr 1; omega
theorem maskBits_append {l : List Fp} (h : 134 ≤ l.length) (m : List Fp) {i n : ℕ} (hi : i < 6) (hn : n < 2) :
    maskBits (l ++ m) i n = maskBits l i n := by
  simp only [maskBits]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega),
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem mask_spec (v : alloc.vec.Vec U64) (l : List Fp) (i n : Usize) (s : U64) (x : Fp) (hv : Hold v.val l) (h1 : 134 ≤ l.length)
    (h2 : l.length < 2 ^ 20) (hi : i.val < 6) (hn : n.val < 2) (hs : IsP s x) :
    keygen.mask v i n s ⦃ r v' => IsP r (x + numberOf (maskBits l i.val n.val)) ∧ Hold v'.val (l ++ maskBits l i.val n.val) ⦄ := by
  unfold keygen.mask keygen.mask_loop
  have hm := maskBits_length h1 hi hn
  have := cands
  refine index_loop _ (fun k (y : alloc.vec.Vec U64 × U64) => IsP y.2 (x + numberOf ((maskBits l i.val n.val).take k)) ∧
    Hold y.1.val (l ++ (maskBits l i.val n.val).take k)) _ _ _ _ (by decide) ⟨by simpa [numberOf] using hs, by simpa using hv⟩ ?_ ?_
  · rintro b it it' ⟨w, t⟩ hb e ⟨ht, hw⟩
    have hb' : b.val < 49 := hb
    dsimp only at ht hw
    have hl := hw.length
    simp only [List.length_append, List.length_take] at hl
    unfold keygen.mask_loop.body
    simp only [e, bind_tc_ok]
    have place : (if b < 40#usize then do
          let i1 ← 9#usize * keygen.CANDIDATES
          let i2 ← 40#usize * n
          let i3 ← i1 + i2
          i3 + b
        else do
          let i1 ← 9#usize * i
          let i2 ← i1 + b
          i2 - 40#usize : Result Usize) ⦃ a => a.val = if b.val < 40 then 54 + 40 * n.val + b.val else 9 * i.val + b.val - 40 ⦄ := by
      split
      · rw [if_pos (by scalar_tac)]; step*
      · rw [if_neg (by scalar_tac)]
        step as ⟨a, ha⟩
        step as ⟨c, hc⟩
        step as ⟨d, hd⟩
        omega
    step with place as ⟨a, ha⟩
    have la : a.val < 134 := by rw [ha]; split <;> omega
    step as ⟨u, hu⟩
    have hu' : IsP u (maskBits l i.val n.val)[b.val]! := by
      have := hw.isP (i := a.val) (by omega)
      rw [← hu, getElem!_pos _ a.val (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos l a.val, ha] at this
      rwa [maskBits_get h1 hi hn hb']
    step as ⟨w', hw'⟩
    step as ⟨p, hp⟩
    have hp' : IsP p (2 ^ b.val) := by
      have lt : 2 ^ b.val ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by omega)
      have ep : p.val = 2 ^ b.val := by
        rw [hp, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by rw [Refine.SeedEngine.Large.size64']; omega)]
      exact ⟨by rw [ep, P_eq]; omega, by rw [resP, ep]; simp⟩
    step with Refine.SeedEngine.Large.mulP u p hu' hp' as ⟨c, hc⟩
    step with Refine.SeedEngine.Large.addP t c ht hc as ⟨d, hd⟩
    rw [getElem!_pos _ b.val (by omega)] at hd hu'
    refine ⟨_, rfl, ?_, ?_⟩
    · rwa [List.take_succ_eq_append_getElem (by omega), numberOf_snoc, List.length_take, min_eq_left (by omega), ← add_assoc]
    · rw [List.take_succ_eq_append_getElem (by omega), hw', ← List.append_assoc]
      exact hw.snoc hu'
  · rintro it it' ⟨w, t⟩ e h
    unfold keygen.mask_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by rw [hm]; decide)] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The bits and the sums after the listed candidates, at most two, are taken. -/
def taking (l : List Fp) (a b : Fp) : List ℕ → List Fp × List Fp
  | [] => (l, [a, b])
  | [i] => (l ++ maskBits l i 0, [a + numberOf (maskBits l i 0), b])
  | i :: j :: _ => (l ++ maskBits l i 0 ++ maskBits l j 1, [a + numberOf (maskBits l i 0), b + numberOf (maskBits l j 1)])
theorem masks_spec (u : Slice U64) (v : alloc.vec.Vec U64) (s : Slice U64) (l : List Fp) (a b : Fp) (hu : u.val.length = 6) (hv : Hold v.val l)
    (hl : l.length = 134) (hs : Hold s.val [a, b]) :
    keygen.masks u v s ⦃ t v' s' => (∃ m, Hold s'.val m ∧ m.length = 2) ∧ match chosen (nats u.val) with
      | some (i, j) => t.val = 2 ∧ Hold v'.val (taking l a b [i, j]).1 ∧ Hold s'.val (taking l a b [i, j]).2
      | none => t.val ≠ 2 ⦄ := by
  unfold keygen.masks keygen.masks_loop
  have := cands
  refine index_loop _ (fun k (y : alloc.vec.Vec U64 × Slice U64 × Usize) =>
    let ones := (List.range k).filter ((nats u.val)[·]! = 1)
    if ∀ j < k, (nats u.val)[j]! ≤ 1 then y.2.2.val = min 2 ones.length ∧ Hold y.1.val (taking l a b ones).1 ∧ Hold y.2.1.val (taking l a b ones).2
    else y.2.2.val = 3 ∧ ∃ m, Hold y.2.1.val m ∧ m.length = 2) _ _ _ _ (by simp) (by simpa [taking] using ⟨hv, hs⟩) ?_ ?_
  · rintro i it it' ⟨w, z, t⟩ hi e h
    unfold keygen.masks_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : (nats u.val)[i.val]! = x.val := by rw [getElem!_pos _ i.val (by simp [nats]; omega), hx]; simp [nats]
    have small : (∀ j < i.val + 1, (nats u.val)[j]! ≤ 1) ↔ (∀ j < i.val, (nats u.val)[j]! ≤ 1) ∧ x.val ≤ 1 := by
      rw [Nat.forall_lt_succ_right, ex]
    have below : ∀ j ∈ (List.range i.val).filter ((nats u.val)[·]! = 1), j < 6 := fun j hj => by
      have := List.mem_range.1 (List.mem_filter.1 hj).1; omega
    simp only [small, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, ex]
    generalize (List.range i.val).filter ((nats u.val)[·]! = 1) = ones at h below
    have two : ∃ m, Hold z.val m ∧ m.length = 2 := by
      dsimp only at h
      split at h
      · exact ⟨_, h.2.2, by unfold taking; split <;> rfl⟩
      · exact h.2
    have other (c : ¬ (x = 1#u64 ∧ t < 2#usize)) : (do
        let i2 ← Slice.index_usize u i
        if i2 > 1#u64 then ok (ControlFlow.cont (it', w, z, 3#usize)) else ok (ControlFlow.cont (it', w, z, t)) :
          Result (ControlFlow (Span × alloc.vec.Vec U64 × Slice U64 × Usize) (Usize × alloc.vec.Vec U64 × Slice U64))) ⦃ r => ∃ y, r = .cont (it', y) ∧
        if (∀ j < i.val, (nats u.val)[j]! ≤ 1) ∧ x.val ≤ 1 then y.2.2.val = min 2 (ones ++ if decide (x.val = 1) = true then [i.val] else []).length ∧
          Hold y.1.val (taking l a b (ones ++ if decide (x.val = 1) = true then [i.val] else [])).1 ∧
          Hold y.2.1.val (taking l a b (ones ++ if decide (x.val = 1) = true then [i.val] else [])).2
        else y.2.2.val = 3 ∧ ∃ m, Hold y.2.1.val m ∧ m.length = 2 ⦄ := by
      step as ⟨x', hx'⟩
      have : x' = x := by rw [hx', hx]
      subst this
      dsimp only at h
      split
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac)]; exact ⟨rfl, two⟩⟩
      · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have le : x'.val ≤ 1 := by scalar_tac
        simp only [le, and_true]
        split at h
        · rename_i c1
          rw [if_pos c1]
          by_cases c2 : x'.val = 1
          · have : 2 ≤ t.val := by by_contra c3; exact c ⟨UScalar.eq_of_val_eq c2, by scalar_tac⟩
            match ones, h with
            | i :: j :: rest, h => simpa [c2, taking] using h
            | [], h => simp at h; omega
            | [_], h => simp at h; omega
          · simpa [c2] using h
        · rename_i c1
          rwa [if_neg c1]
    split
    · rename_i c1
      split
      · rename_i c2
        have e1 : x.val = 1 := by rw [c1]; rfl
        dsimp only at h
        split at h
        · rename_i c3
          obtain ⟨m, hm, lm⟩ := two
          have := hm.length
          step as ⟨y, hy⟩
          match ones, h, below with
          | [], h, _ =>
            have et : t.val = 0 := by simpa using h.1
            step with mask_spec w l i t y a h.2.1 (by omega) (by omega) (by omega) (by omega)
              (by have := h.2.2.isP (i := t.val) (by omega); rw [← hy, et] at this; exact this) as ⟨r, w', hr, hw'⟩
            step as ⟨z', hz'⟩
            step as ⟨t', ht'⟩
            refine ⟨_, rfl, ?_⟩
            rw [if_pos ⟨c3, by omega⟩]
            rw [et] at hr hw'
            refine ⟨by simp [e1]; omega, by simpa [e1, taking] using hw', ?_⟩
            have := h.2.2
            simp only [Hold, taking, nats, hz', Slice.set_val_eq, List.map_set, et, val_of hr, e1] at this ⊢
            rw [this]; rfl
          | [j], h, below =>
            have et : t.val = 1 := by simpa using h.1
            have hj := below j (by simp)
            have lj := maskBits_length hl.ge hj (show 0 < 2 by decide)
            step with mask_spec w _ i t y b h.2.1 (by simp [taking]; omega) (by simp [taking]; omega) (by omega) (by omega)
              (by have := h.2.2.isP (i := t.val) (by omega); rw [← hy, et] at this; exact this) as ⟨r, w', hr, hw'⟩
            step as ⟨z', hz'⟩
            step as ⟨t', ht'⟩
            refine ⟨_, rfl, ?_⟩
            rw [if_pos ⟨c3, by omega⟩]
            simp only [et, taking, maskBits_append hl.ge _ (show i.val < 6 by omega) (show 1 < 2 by decide)] at hr hw'
            refine ⟨by simp [e1]; omega, by simpa [e1, taking] using hw', ?_⟩
            have := h.2.2
            simp only [Hold, taking, nats, hz', Slice.set_val_eq, List.map_set, et, val_of hr, e1] at this ⊢
            rw [this]; rfl
          | _ :: _ :: _, h, _ => exact absurd h.1 (by simp; scalar_tac)
        · exact absurd h.1 (by scalar_tac)
      · rename_i c2
        exact other fun c => c2 c.2
    · rename_i c1
      exact other fun c => c1 c.1
  · rintro it it' ⟨w, z, t⟩ e h
    unfold keygen.masks_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [cands] at h
    have all : (∀ x ∈ nats u.val, x ≤ 1) ↔ ∀ j < 6, (nats u.val)[j]! ≤ 1 := by
      have lu : (nats u.val).length = 6 := by simpa [nats] using hu
      refine ⟨fun h j hj => ?_, fun h x hx => ?_⟩
      · rw [getElem!_pos _ j (by omega)]; exact h _ (List.getElem_mem _)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
        rw [← getElem!_pos (nats u.val) j]; exact h j (by omega)
    simp only [chosen, all]
    generalize (List.range 6).filter ((nats u.val)[·]! = 1) = ones at h
    dsimp only at h
    split at h
    · rename_i c
      refine ⟨⟨_, h.2.2, by unfold taking; split <;> rfl⟩, ?_⟩
      match ones, h with
      | [], h => simp at h ⊢; omega
      | [_], h => simp at h ⊢; omega
      | i :: j :: _, h => simp only [if_pos c]; exact ⟨by simpa using h.1, h.2⟩
    · rename_i c
      refine ⟨h.2, ?_⟩
      match ones with
      | [] => simp; omega
      | [_] => simp; omega
      | i :: j :: _ => simp only [if_neg c]; omega

end Refine.Frazil.Keygen.Proof
