import Refine.FrazilRobust.Proof.Rebuild.Expand
/-! # The parts of the masks of a dispute -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open Refine.Frazil.Sources (window window_read at_spec cast128)
variable {m : ℕ}

/-! ## Pairs and factors -/
/-- The first block of the masks of a pair, and the run that the place of the pair names. -/
def pairBlock (j l : ℕ) : ℕ := 5 * (32 * min j l + max j l)
def Named (runs : List (Usize × Usize)) (place : List Usize) (j l : ℕ) : Prop := ∃ r ∈ runs[(place[32 * j + l]!).val]?, r.1.val = pairBlock j l
def Pairs (all : List ℕ) (a b : ℕ) (runs : List (Usize × Usize)) (place : List Usize) : Prop :=
  place.length = 1024 ∧ runs.length ≤ 32 * a + b ∧ (∀ r ∈ runs, r.1.val < 2 ^ 13 ∧ r.2.val = 5) ∧
    ∀ x y, x < y → y < all.length → x < a ∨ x = a ∧ y < b → Named runs place all[x]! all[y]! ∧ Named runs place all[y]! all[x]!
theorem pair_up_spec (W : Words64) (T : Tags) (all : Slice Usize) (h32 : ∀ j ∈ all.val, j.val < 32) (hl : all.val.length ≤ 32) (a : Usize) (ha : a.val < all.val.length)
    (runs) (place : Slice Usize) (h : Pairs (nats all.val) a.val 0 runs.val place.val) :
    rebuild.pair_up all a runs place ⦃ r p => Pairs (nats all.val) (a.val + 1) 0 r.val p.val ⦄ := by
  have := huge W
  unfold rebuild.pair_up rebuild.pair_up_loop
  step as ⟨b, hb⟩
  refine index_loop _ (fun y (s : alloc.vec.Vec (Usize × Usize) × Slice Usize) => Pairs (nats all.val) a.val y s.1.val s.2.val) _ _ _ _ (by simp; omega)
    ⟨h.1, by have := h.2.1; dsimp only; omega, h.2.2.1, fun x y c d e => h.2.2.2 x y c d (by omega)⟩ ?_ ?_
  · rintro y it it' ⟨r, p⟩ hy e ⟨h1, h2, h3, h4⟩
    have hy : y.val < all.val.length := by simpa using hy
    have j32 := h32 _ (List.getElem_mem ha)
    have l32 := h32 _ (List.getElem_mem hy)
    dsimp only at h1 h2 h3 h4
    simp only [rebuild.pair_up_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat all a ha, sat all y hy]
    generalize ej : all.val[a.val] = j at j32
    generalize el : all.val[y.val] = l at l32
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨p1, hp1⟩
    step as ⟨c', hc'⟩
    step as ⟨d', hd'⟩
    step as ⟨p2, hp2⟩
    refine spec_bind ((T W default default j j l 0#usize 0#u8).2.2.2.1 j32 l32 (by simp)) fun w hw => ?_
    have ew : w.block.val = pairBlock j.val l.val := by simpa [wish, maskWish, pairBlock] using congrArg Prod.fst hw
    step as ⟨r', hr⟩
    have new (u v : ℕ) (c : u = j.val ∧ v = l.val ∨ u = l.val ∧ v = j.val) : Named r'.val p2.val u v := by
      refine ⟨(w.block, 5#usize), ?_, by rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ew, pairBlock, min_comm, max_comm]⟩
      have : p2.val[32 * u + v]! = r.len := by
        simp only [hp2, hp1, Slice.set_val_eq, Sources.get_set _ _ _ _ (show d'.val < (p.val.set d.val r.len).length by simp; omega),
          Sources.get_set _ _ _ _ (show d.val < p.val.length by omega)]
        split_ifs <;> first | rfl | omega
      simp [this, hr]
    have old (u v : ℕ) (hu : u < 32) (hv : v < 32) (c : Named r.val p.val u v) : Named r'.val p2.val u v := by
      by_cases z : u = j.val ∧ v = l.val ∨ u = l.val ∧ v = j.val
      · exact new u v z
      obtain ⟨t, t1, t2⟩ := c
      refine ⟨t, ?_, t2⟩
      rw [hp2, hp1, Slice.set_val_eq, Slice.set_val_eq, SeedEngine.Proof.Roots.set_other _ (by omega), SeedEngine.Proof.Roots.set_other _ (by omega), hr,
        Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 t1).1]
      exact t1
    refine ⟨_, rfl, by simp [hp2, hp1, h1], by simp [hr]; omega, fun t ht => ?_, fun x z c d e => ?_⟩
    · rcases List.mem_append.1 (hr ▸ ht) with c | c
      · exact h3 t c
      · rw [List.mem_singleton.1 c, ew, pairBlock]; exact ⟨by omega, rfl⟩
    · have lt (u) (hu : u < (nats all.val).length) : (nats all.val)[u]! < 32 := by
        rw [nats_at (by simpa using hu)]; exact h32 _ (List.getElem_mem _)
      by_cases q : x = a.val ∧ z = y.val
      · rw [q.1, q.2, nats_at ha, nats_at hy, ej, el]
        exact ⟨new _ _ (.inl ⟨rfl, rfl⟩), new _ _ (.inr ⟨rfl, rfl⟩)⟩
      · exact (h4 x z c d (by omega)).imp (old _ _ (lt _ (by omega)) (lt _ d)) (old _ _ (lt _ d) (lt _ (by omega)))
  · rintro it it' ⟨r, p⟩ e ⟨h1, h2, h3, h4⟩
    simp only [rebuild.pair_up_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simp only [Slice.len_val, Slice.length, nats_length] at h2 h4
    exact ⟨_, rfl, h1, by omega, h3, fun x y c d e => h4 x y c (by simpa using d) (by simp at d; omega)⟩
/-- The factors of holder u for the point of j, in E and modulo P. -/
def Factor (m me j u : ℕ) (x : U8 × U64) : Prop := IsE m x.1 ((pointE m me - pointE m u) * Ring.inverse (pointE m j - pointE m u)) ∧
  IsP x.2 ((pointP me - pointP u) * Ring.inverse (pointP j - pointP u))
theorem room_for {t : Terms} (h : Valid t) : t.n.val < 2 ^ degreeOf t := by
  obtain ⟨-, -, h3, -, h5, -⟩ := h
  unfold degreeOf degree
  split_ifs <;> omega
theorem factors_spec (W : Words64) {k : Keys} (hk : Seeded k) (provers : Slice Usize) (hl : provers.val.length ≤ 32) (hp : ∀ j ∈ provers.val, j.val < k.terms.n.val) :
    rebuild.factors k provers ⦃ r => r.val.length = provers.val.length * k.terms.n.val ∧ ∀ i < provers.val.length, ∀ u < k.terms.n.val,
      Factor (degreeOf k.terms) k.me.val (nats provers.val)[i]! u r.val[i * k.terms.n.val + u]! ⦄ := by
  have := huge W
  have n31 := hk.valid.2.2.1
  have := hk.me
  have room := room_for hk.valid
  have diff (a b : Usize) (ha : a.val < 32) (hb : b.val < 32) : seed_engine.large.sub (UScalar.cast .U64 a) (UScalar.cast .U64 b) ⦃ r => IsP r (pointP a.val - pointP b.val) ⦄ := by
    have (c : Usize) (h : c.val < 32) : (UScalar.cast .U64 c).val = c.val := by scalar_tac
    refine spec_mono (Large.subP_spec _ _ (by rw [this a ha, Large.P_eq]; omega) (by rw [this b hb, Large.P_eq]; omega)) fun r hr => ?_
    rw [resP, resP, this a ha, this b hb] at hr
    rwa [pointP, pointP, Nat.cast_succ, Nat.cast_succ, add_sub_add_right_eq_sub]
  unfold rebuild.factors rebuild.factors_loop
  refine spec_bind (SeedEngine.Proof.small_spec _ hk.valid) fun e he => ?_
  have : provers.val.length * k.terms.n.val ≤ 32 * 32 := Nat.mul_le_mul hl (by omega)
  step as ⟨c, hc⟩
  have hc : c.val = provers.val.length * k.terms.n.val := by simpa using hc
  refine spec_mono (push_loop (·.val) _ (fun i x => Factor (degreeOf k.terms) k.me.val (nats provers.val)[i / k.terms.n.val]! (i % k.terms.n.val) x)
    (fun _ _ => True) _ c _ (by simp) trivial ?_ ?_) ?_
  · rintro i it it' x - hi en lx -
    simp only [rebuild.factors_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    have la : a.val < provers.val.length := by rw [ha, Nat.div_lt_iff_lt_mul (by omega)]; omega
    have lj := hp _ (List.getElem_mem la)
    rw [sat provers a la, bind_tc_ok, ← ha, nats_at la]
    generalize provers.val[a.val] = j at lj
    step as ⟨u, hu⟩
    have lu : u.val < k.terms.n.val := hu ▸ Nat.mod_lt _ (by omega)
    refine spec_bind (diff j u (by omega) (by omega)) fun d hd => spec_bind (Large.inverseP_spec d hd.1) fun v hv => ?_
    refine spec_bind (Pₘ := fun s => IsE (degreeOf k.terms) s ((pointE (degreeOf k.terms) k.me.val - pointE (degreeOf k.terms) u.val) *
      Ring.inverse (pointE (degreeOf k.terms) j.val - pointE (degreeOf k.terms) u.val))) ?_ fun s hs => ?_
    · split
      · subst u; simpa using SeedEngine.Proof.isE_zero
      · step as ⟨U, hU⟩
        have hU := one_shl (by omega) hU
        have : (UScalar.cast .U8 j).val = j.val := by scalar_tac
        step as ⟨z, hz⟩
        refine spec_mono (SeedEngine.Proof.phiE_spec (x := pointE _ j.val) k.terms.n.val e U k.me z he ⟨by omega, by rw [hz, this]; rfl⟩ room
          (hU ▸ Nat.pow_lt_pow_right (by norm_num) lu) (by omega) (by omega)) fun s hs => ?_
        rwa [phi, hU, show members (2 ^ u.val) = {u.val} from Finset.ext fun t => by
          simp only [mem_members, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]; omega, prod_singleton] at hs
    refine spec_bind (diff k.me u (by omega) (by omega)) fun f hf => spec_bind (Large.mulP_spec f v ?_) fun g hg => ?_
    · exact (Nat.mul_lt_mul'' hf.1 hv.1).trans (by decide)
    simp at lx
    step as ⟨x', hx⟩
    exact ⟨_, _, rfl, hx, hu ▸ hs, by rwa [hf.2, hv.2, hd.2, hu] at hg⟩
  · intro it it' x en
    simp [rebuild.factors_loop.body, en]
  · rintro r ⟨-, l, e1, e2⟩
    obtain ⟨l1, l2⟩ := List.forall₂_iff_get.1 e2
    simp only [List.length_range', Nat.sub_zero, show (0#usize : Usize).val = 0 from rfl, List.get_eq_getElem, List.getElem_range', zero_add, one_mul] at l1 l2
    replace e1 : r.val = l := by simpa using e1
    refine ⟨by rw [e1, l1, hc], fun i hi u hu => ?_⟩
    have lt : i * k.terms.n.val + u < c.val := by have := Nat.mul_le_mul_right k.terms.n.val (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; omega
    have := l2 _ (l1 ▸ lt) lt
    rwa [← getElem!_pos l _ (l1 ▸ lt), ← e1, show (i * k.terms.n.val + u) / k.terms.n.val = i by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero], Nat.mul_add_mod', Nat.mod_eq_of_lt hu] at this
theorem weights_spec {e} (he : IsSmall e m) (f : Slice (U8 × U64)) (inside : Slice Usize) {a : ℕ → K} {b : ℕ → Fp}
    (h : ∀ u ∈ inside.val, u.val < f.val.length ∧ IsE m f.val[u.val]!.1 (a u.val) ∧ IsP f.val[u.val]!.2 (b u.val)) :
    rebuild.weights e f inside ⦃ x y => IsE m x ((nats inside.val).map a).prod ∧ IsP y ((nats inside.val).map b).prod ⦄ := by
  unfold rebuild.weights rebuild.weights_loop
  refine index_loop _ (fun i (s : U8 × U64) => IsE m s.1 (((nats inside.val).take i).map a).prod ∧ IsP s.2 (((nats inside.val).take i).map b).prod)
    _ _ _ _ (by simp) ⟨SeedEngine.Proof.isE_one he.1, by decide, by simp [resP]⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi en ⟨h1, h2⟩
    have hi : i.val < inside.val.length := by simpa using hi
    obtain ⟨l, f1, f2⟩ := h _ (List.getElem_mem hi)
    rw [getElem!_pos f.val _ l] at f1 f2
    simp only [rebuild.weights_loop.body, en, bind_tc_ok, uncurry_apply_pair, sat _ i hi, sat f _ l]
    refine spec_bind (SeedEngine.Proof.mulE_spec e x _ he h1 f1) fun x' hx => spec_bind (Large.mulP_spec y _ ((Nat.mul_lt_mul'' h2.1 f2.1).trans (by decide)))
      fun y' hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.map_append, List.prod_append, List.prod_append]
    replace hy : IsP y' (resP y * resP f.val[inside.val[i.val].val].2) := hy
    rw [h2.2, f2.2] at hy
    simpa [nats] using And.intro hx hy
  · rintro it it' ⟨x, y⟩ en h
    simp only [rebuild.weights_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
/-- The other signers outside the set U, if j is outside it. -/
def beyond (S U j : ℕ) : List ℕ := ((rising S).erase j).filter fun l => U &&& (2 ^ j ||| 2 ^ l) = 0
theorem outside_spec (S U : U32) (j : Usize) (hj : j.val < 32) : rebuild.outside S U j ⦃ r => nats r.val = beyond S.val U.val j.val ⦄ := by
  have avoid (l : ℕ) : U.val &&& (2 ^ j.val ||| 2 ^ l) = 0 ↔ U.val.testBit j.val = false ∧ U.val.testBit l = false := by
    rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff, Nat.and_two_pow, Nat.and_two_pow]
    cases U.val.testBit j.val <;> cases U.val.testBit l <;> simp
  have flip (x : U32) (t : ℕ) (h : t < 32) : (~~~x).val.testBit t = !x.val.testBit t := by
    rw [show (~~~x).val = 2 ^ 32 - (x.val + 1) from (show (~~~x.bv).toNat = _ from BitVec.toNat_not).trans (by change 2 ^ 32 - 1 - x.val = _; omega),
      Nat.testBit_two_pow_sub_succ (n := 32) x.hBounds]
    simp [h]
  unfold rebuild.outside beyond
  step as ⟨a, ha⟩
  have b := bit_val ha (b := a &&& 1#u32) rfl
  simp only [lift, bind_tc_ok, avoid]
  split
  · have c : U.val.testBit j.val = false := by cases e : U.val.testBit j.val <;> simp_all
    step as ⟨o, ho⟩
    have ho := one_shl hj ho
    refine spec_mono (rising_spec _) fun r hr => ?_
    rw [hr, (rising_nodup _).erase_eq_filter, rising, rising, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun t ht => by
      have := List.mem_range.1 ht
      simp only [UScalar.val_and, Nat.testBit_and, flip _ t this, ho, c, Nat.testBit_two_pow, bne]
      by_cases q : t = j.val <;> simp [q, Bool.and_comm, eq_comm (a := j.val), beq_eq_decide]
  · have c : U.val.testBit j.val = true := by cases e : U.val.testBit j.val <;> simp_all [UScalar.eq_equiv]
    simp [c, nats]

/-! ## Sums -/
theorem add_six_spec (p : Array U64 6#usize) (x : Slice U64) (add : Bool) (hx : ∀ c < 6, c < x.val.length ∧ (x.val[c]!).val < P) {n : ℕ} (hn : n < 64)
    (hp : ∀ c < 6, (p.val[c]!).val ≤ n * P) : rebuild.add_six p x add ⦃ r => ∀ c < 6, (r.val[c]!).val ≤ (n + 1) * P ∧
      resP r.val[c]! = resP p.val[c]! + (if add then 1 else -1 : Fp) * resP x.val[c]! ⦄ := by
  unfold rebuild.add_six rebuild.add_six_loop
  refine spec_mono (fill_loop _ (fun c (r : U64) => r.val ≤ (n + 1) * P ∧ resP r = resP p.val[c]! + (if add then 1 else -1 : Fp) * resP x.val[c]!) _ _ _ (by simp)
    (by simp) ?_ ?_) fun r h c hc => h.1 c (by simp) hc
  · intro c it it' y _ hc en _ same
    have hc : c.val < 6 := hc
    obtain ⟨l, lt⟩ := hx _ hc
    have := hp _ hc
    simp only [rebuild.add_six_loop.body, en, bind_tc_ok, uncurry_apply_pair, SeedEngine.Proof.Roots.sget x c l, SeedEngine.Proof.Gr.aget y c hc, same c.val (.inr le_rfl), lift]
    refine spec_bind (Pₘ := fun (t : U64) => t.val ≤ P ∧ resP t = (if add then 1 else -1 : Fp) * resP x.val[c.val]!) ?_ fun t ⟨t1, t2⟩ => ?_
    · cases add
      · simp only [Bool.false_eq_true, if_false]
        step with largeP_spec as ⟨q, hq⟩
        have ev : (core.num.U64.wrapping_sub q x.val[c.val]!).val = P - (x.val[c.val]!).val := by
          simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, hq, Large.P_eq] at *; omega
        exact ⟨by omega, by rw [resP, ev, Nat.cast_sub lt.le, ZMod.natCast_self, resP]; ring⟩
      · exact (spec_ok _).2 ⟨lt.le, by simp⟩
    step as ⟨y', hy⟩
    have ev : (core.num.U64.wrapping_add p.val[c.val]! t).val = (p.val[c.val]!).val + t.val := by
      simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64, Large.P_eq] at *; omega
    exact ⟨core.num.U64.wrapping_add p.val[c.val]! t, by rw [ev, Nat.succ_mul]; omega, by rw [Large.resP, ev, Nat.cast_add, ← t2]; rfl, by rw [hy]⟩
  · intro it it' y en
    simp [rebuild.add_six_loop.body, en]
theorem add_pieces_spec (W : Words64) (words : Slice U64) (place : Slice Usize) (j : Usize) (others : Slice Usize) (k) (p) (hj : j.val < 32)
    (hl : others.val.length ≤ 32) (lp : place.val.length = 1024) {a : ℕ → K} {b : ℕ → ℕ → ℕ} (h : ∀ l ∈ others.val, l.val < 32 ∧
      let r := (place.val[32 * j.val + l.val]!).val
      10 * r + 10 ≤ words.val.length ∧ Sources.whole (fun c => Sources.D (words.val[10 * r + c]!).val) = a l.val ∧
        ∀ c < 6, (words.val[10 * r + 4 + c]!).val = b l.val c ∧ b l.val c < P) (hp : ∀ c < 6, (p.val[c]!).val = 0) :
    rebuild.add_pieces (words, place) j others k p ⦃ k' p' => elK k' = elK k + ((nats others.val).map a).sum ∧ ∀ c < 6, (p'.val[c]!).val ≤ 32 * P ∧
      resP p'.val[c]! = ((nats others.val).map fun l => (if j.val < l then 1 else -1) * (b l c : Fp)).sum ⦄ := by
  have := words.property
  simp only [rebuild.add_pieces, rebuild.add_pieces_loop]
  refine index_loop _ (fun i (s : seed_engine.k.K × Array U64 6#usize) => elK s.1 = elK k + (((nats others.val).take i).map a).sum ∧ ∀ c < 6,
    (s.2.val[c]!).val ≤ i * P ∧ resP s.2.val[c]! = (((nats others.val).take i).map fun l => (if j.val < l then 1 else -1) * (b l c : Fp)).sum)
    _ _ _ _ (by simp) ⟨by simp, fun c hc => by simp only [resP, hp c hc]; simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi en ⟨h1, h2⟩
    have hi : i.val < others.val.length := by simpa using hi
    obtain ⟨l32, r1, r2, r3⟩ := h _ (List.getElem_mem hi)
    simp only [rebuild.add_pieces_loop.body, en, bind_tc_ok, uncurry_apply_pair, sat _ i hi]
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    rw [SeedEngine.Proof.Roots.sget place d (by omega), bind_tc_ok, hd, hc]
    step as ⟨t, ht⟩
    refine spec_bind (from_spec words t (by omega)) fun s hs => spec_bind (upto_spec s _ (by simp [hs]; omega)) fun u hu => ?_
    have lu : u.val.length = 10 := by simp [hu, hs]; omega
    have eu (c) (h : c < 10) : u.val[c]! = words.val[t.val + c]! := by rw [hu, List.getElem!_take_of_lt _ _ _ (by simpa using h), hs, List.getElem!_drop]
    simp only [SeedEngine.Proof.Roots.sget u _ (show (0#usize : Usize).val < _ by simp [lu]), SeedEngine.Proof.Roots.sget u _ (show (1#usize : Usize).val < _ by simp [lu]),
      SeedEngine.Proof.Roots.sget u _ (show (2#usize : Usize).val < _ by simp [lu]), SeedEngine.Proof.Roots.sget u _ (show (3#usize : Usize).val < _ by simp [lu]), bind_tc_ok]
    refine spec_bind (SeedEngine.Proof.plusK_spec x _) fun x' hx => spec_bind (from_spec u 4#usize (by simp [lu])) fun v hv => ?_
    have ev (c) (h : c < 6) : (v.val[c]!).val = b others.val[i.val].val c := by
      rw [hv, List.getElem!_drop, eu _ (by simp; omega), ← (r3 c h).1, ht, add_assoc]; rfl
    refine spec_bind (add_six_spec y v _ (fun c hc => ⟨by simp [hv, lu]; omega, ev c hc ▸ (r3 c hc).2⟩) (n := i.val) (by omega) fun c hc => (h2 c hc).1)
      fun y' hy => (spec_ok _).2 ⟨_, rfl, ?_, fun c hc => ⟨(hy c hc).1, ?_⟩⟩
    · rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.sum_append, ← add_assoc, ← h1, hx, Sources.elK_four]
      simp only [nats, List.getElem_map, List.map_singleton, List.sum_singleton, ← r2, ← ht, ← eu 0 (by omega), ← eu 1 (by omega), ← eu 2 (by omega),
        ← eu 3 (by omega), Sources.whole]
      rfl
    · rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.sum_append, ← (h2 c hc).2, (hy c hc).2, Large.resP.eq_1 v.val[c]!, ev c hc]
      simp [nats]
  · rintro it it' ⟨x, y⟩ en ⟨h1, h2⟩
    simp only [rebuild.add_pieces_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1 h2
    exact ⟨_, rfl, h1, fun c hc => ⟨(h2 c hc).1.trans (Nat.mul_le_mul_right _ (by simpa using hl)), (h2 c hc).2⟩⟩
/-- The point that m planes hold. -/
def planed (m : ℕ) (x : ℕ → seed_engine.k.K) : K := ∑ c ∈ range m, zeta m ^ c * elK (x c)
theorem add_planes_spec (x : Slice seed_engine.k.K) (n : Usize) (hn : n.val ≤ 8) (hx : x.val.length = 8) (s : U8) {y} (hs : IsE n.val s y) (k) :
    rebuild.add_planes x n s k ⦃ r => r.val.length = 8 ∧ planed n.val (r.val[·]!) = planed n.val (x.val[·]!) + y * elK k ⦄ := by
  unfold rebuild.add_planes rebuild.add_planes_loop
  refine index_loop _ (fun i (r : Slice seed_engine.k.K) => r.val.length = 8 ∧ ∀ c < 8,
    elK r.val[c]! = elK x.val[c]! + if c < i then ((s.val.testBit c).toNat : K) * elK k else 0) _ _ _ _ (by simp) ⟨hx, by simp⟩ ?_ ?_
  · rintro i it it' r hi en ⟨h1, h2⟩
    simp only [rebuild.add_planes_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    have b : (a &&& 1#u8).val = (s.val.testBit i.val).toNat := by rw [UScalar.val_and, ha]; exact SeedEngine.Proof.Gr.bit_val ..
    have same := h2 i.val (by omega)
    rw [if_neg (lt_irrefl _), add_zero] at same
    split
    · have c : s.val.testBit i.val = true := by cases e : s.val.testBit i.val <;> simp_all
      rw [SeedEngine.Proof.Roots.sget r i (by omega), bind_tc_ok]
      refine spec_bind (SeedEngine.Proof.plusK_spec _ k) fun z hz => ?_
      step as ⟨r', hr⟩
      refine ⟨_, rfl, by simpa [hr] using h1, fun u hu => ?_⟩
      rw [hr, Slice.set_val_eq, Sources.get_set _ _ _ _ (by omega)]
      split
      · subst u; rw [hz, same, c, if_pos (Nat.lt_succ_self _)]; simp
      · rw [h2 u hu, if_congr (show u < i.val ↔ u < i.val + 1 by omega) rfl rfl]
    · have c : s.val.testBit i.val = false := by cases e : s.val.testBit i.val <;> simp_all [UScalar.eq_equiv]
      refine (spec_ok _).2 ⟨_, rfl, h1, fun u hu => ?_⟩
      by_cases q : u = i.val
      · subst u; rw [same, c]; simp
      · rw [h2 u hu, if_congr (show u < i.val ↔ u < i.val + 1 by omega) rfl rfl]
  · rintro it it' r en ⟨h1, h2⟩
    simp only [rebuild.add_planes_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h1, ?_⟩
    rw [planed, planed, ← hs.2, inE, SeedEngine.Proof.digits_eq _ hs.1, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun c hc => by have := mem_range.1 hc; rw [h2 c (by omega), if_pos this]; ring
theorem add_sums_spec (x : Slice U128) (hx : x.val.length = 6) (p : Array U64 6#usize) (w : U64) (hw : w.val < P) {n : ℕ} (hn : n ≤ 2 ^ 15)
    (h : ∀ c < 6, (x.val[c]!).val ≤ n * 2 ^ 103 ∧ (p.val[c]!).val ≤ 32 * P) : rebuild.add_sums x p w ⦃ r => r.val.length = 6 ∧ ∀ c < 6,
      (r.val[c]!).val ≤ (n + 1) * 2 ^ 103 ∧ ((r.val[c]!).val : Fp) = (x.val[c]!).val + resP p.val[c]! * resP w ⦄ := by
  unfold rebuild.add_sums rebuild.add_sums_loop
  refine spec_mono (SeedEngine.Proof.Gr.each_loop _ (fun c (r : U128) => r.val ≤ (n + 1) * 2 ^ 103 ∧ (r.val : Fp) = (x.val[c]!).val + resP p.val[c]! * resP w) _ _
    (by simp [hx]) ?_ ?_) fun r ⟨l, q, _⟩ => ⟨l.trans hx, q⟩
  · intro c it it' y hc en ly same
    have hc : c.val < 6 := hc
    obtain ⟨h1, h2⟩ := h _ hc
    simp only [rebuild.add_sums_loop.body, en, bind_tc_ok, uncurry_apply_pair, SeedEngine.Proof.Roots.sget y c (by omega), SeedEngine.Proof.Gr.aget p c hc, same, lift]
    step as ⟨y', hy⟩
    have b : (p.val[c.val]!).val * w.val ≤ 2 ^ 103 := (Nat.mul_le_mul h2 hw.le).trans (by decide)
    have ev : (core.num.U128.wrapping_add x.val[c.val]! (core.num.U128.wrapping_mul (UScalar.cast .U128 p.val[c.val]!) (UScalar.cast .U128 w))).val =
        (x.val[c.val]!).val + (p.val[c.val]!).val * w.val := by
      simp only [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, Scalar.size_eq, cast128,
        UScalarTy.numBits]
      omega
    refine ⟨_, ?_, ?_, by rw [hy]⟩ <;> rw [ev]
    · omega
    · push_cast; rfl
  · intro it it' y en
    simp [rebuild.add_sums_loop.body, en]

end Refine.FrazilRobust.Proof.Parts
