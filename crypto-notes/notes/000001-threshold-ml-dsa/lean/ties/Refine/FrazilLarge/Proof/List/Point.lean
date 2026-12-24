import Refine.FrazilLarge.Proof.List.Small
/-! # The point of the number -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)
open Finset Refine.LargeEngine.Proof

/-- Coordinate c of part b. -/
def cell (p : Array Element 6#usize) (b c : ℕ) : ZMod (2 ^ 64) := ((p.val[b]!).val[c]!).val
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem cast_add (a b : U64) : ((core.num.U64.wrapping_add a b).val : ZMod (2 ^ 64)) = a.val + b.val := by
  rw [core.num.U64.wrapping_add_val_eq, size64, ZMod.natCast_mod, Nat.cast_add]
theorem cast_mul (a b : U64) : ((core.num.U64.wrapping_mul a b).val : ZMod (2 ^ 64)) = a.val * b.val := by
  rw [core.num.U64.wrapping_mul_val_eq, size64, ZMod.natCast_mod, Nat.cast_mul]
theorem cast_signed (a : I64) : ((IScalar.hcast .U64 a).val : ZMod (2 ^ 64)) = a.val := by
  rw [IScalar.hcast_val_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  exact ZMod.intCast_mod a.val (2 ^ 64)
theorem cell_at (p : Array Element 6#usize) {b c : ℕ} (hb : b < 6) (hc : c < 8) :
    cell p b c = ((p.val[b]'(by simpa using hb)).val[c]'(by simpa using hc)).val := by
  rw [cell, getElem!_pos p.val b (by simpa using hb), getElem!_pos _ c (by simpa using hc)]
/-- One coordinate of one part grows by t. -/
theorem cell_bump (p : Array Element 6#usize) (b c : Usize) (hb : b.val < 6) (hc : c.val < 8) (t : U64) (b' c' : ℕ) :
    cell (p.set b ((p.val[b.val]'(by simpa using hb)).set c (core.num.U64.wrapping_add
      ((p.val[b.val]'(by simpa using hb)).val[c.val]'(by simpa using hc)) t))) b' c' =
      cell p b' c' + if b' = b.val ∧ c' = c.val then (t.val : ZMod (2 ^ 64)) else 0 := by
  have v := cell_at p hb hc
  simp only [cell, Array.set_val_eq] at v ⊢
  by_cases k : b' = b.val
  · rw [k, set_self! _ _ (by simpa using hb), Array.set_val_eq]
    by_cases k' : c' = c.val
    · rw [k', set_self! _ _ (by simpa using hc), if_pos ⟨rfl, rfl⟩, cast_add, v]
    · rw [set_ne! _ _ (Ne.symm k'), if_neg (fun h => k' h.2), add_zero, getElem!_pos p.val b.val (by simpa using hb)]
  · rw [set_ne! _ _ (Ne.symm k), if_neg (fun h => k h.1), add_zero]

theorem lanes_spec (r : moulin_core.pick.Pick) (a : Attempt) (p : Array Element 6#usize) (c : Usize) (hc : c.val < 8) (ha : a.u.val.length = 512) :
    Signer.number_loop0_loop0 ⟨0#usize, 256#usize⟩ r a p c ⦃ r' a' p' => r' = r ∧ a' = a ∧ ∀ b c', cell p' b c' = cell p b c' +
      if c' = c.val then ∑ i ∈ range 256, if i % 4 = b then
        2 ^ 47 * (((ints r.c.val).getD i 0 : ℤ) * ((nats a.u.val).getD (64 * c' + i / 4) 0 : ℕ) : ZMod (2 ^ 64)) else 0 else 0 ⦄ := by
  unfold Signer.number_loop0_loop0
  refine index_loop _ (fun k p' => ∀ b c', cell p' b c' = cell p b c' + if c' = c.val then ∑ i ∈ range k, if i % 4 = b then
    2 ^ 47 * (((ints r.c.val).getD i 0 : ℤ) * ((nats a.u.val).getD (64 * c' + i / 4) 0 : ℕ) : ZMod (2 ^ 64)) else 0 else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' x hk e I
    have hk : k.val < 256 := by simpa using hk
    simp only [Signer.number_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    step as ⟨b, eb⟩
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    step as ⟨t, et, _⟩
    step as ⟨b', eb'⟩
    obtain rfl : b' = b := UScalar.eq_of_val_eq (eb'.trans eb.symm)
    step as ⟨a1, back, f1, f2⟩
    step as ⟨a2, f3⟩
    subst f1 f2 f3
    refine ⟨_, rfl, fun b c' => ?_⟩
    rw [ez, ey, cell_bump x b' c (by omega) hc, I, sum_range_succ, add_assoc]
    by_cases k1 : c' = c.val
    · subst k1
      simp only [if_true, and_true, eb, eq_comm (a := b)]
      congr 3
      rw [et, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], ZMod.natCast_mod, Nat.shiftLeft_eq, Nat.cast_mul, cast_mul, cast_signed,
        ints_getD _ (by simpa using hk), nats_getD, ← ew, ← e1, ← ei, ← e2, getElem!_pos a.u.val _ (by omega), ← eu,
        show (UScalar.cast .U64 u).val = u.val by scalar_tac]
      simp [mul_comm]
    · simp [k1]
  · intro it it' x e I
    simp only [Signer.number_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, I⟩

variable [G : Given]
theorem gram_spec (r : moulin_core.pick.Pick) (γ : large_engine.base.Planes large_engine.base.Wide U64) (p : Array Element 6#usize) (c : Usize)
    (hc : c.val < 8) (hγ : Shaped .Wide γ 8 128) (hr : ∀ x ∈ r.cc.val, |x.val| ≤ 256) :
    Signer.number_loop0_loop1 ⟨0#usize, profile.GAMMA⟩ r p γ c ⦃ r' p' => r' = r ∧ ∀ b c', cell p' b c' = cell p b c' +
      if b = 4 ∧ c' = c.val then ∑ i ∈ range 128,
        2132919163 * ((((if i = 0 then 1 else 2) * (ints r.cc.val).getD i 0 : ℤ) : ZMod (2 ^ 64)) * (seen .Wide γ).val c' i) else 0 ⦄ := by
  unfold Signer.number_loop0_loop1
  have g : profile.GAMMA.val = 128 := by unfold profile.GAMMA; rfl
  have len : γ.data.val.length = γ.planes.val * wordsFor .Wide γ.count.val := hγ.1.length
  refine index_loop _ (fun k p' => ∀ b c', cell p' b c' = cell p b c' + if b = 4 ∧ c' = c.val then ∑ i ∈ range k,
    2132919163 * ((((if i = 0 then 1 else 2) * (ints r.cc.val).getD i 0 : ℤ) : ZMod (2 ^ 64)) * (seen .Wide γ).val c' i) else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' x hk e I
    have hk : k.val < 128 := g ▸ hk
    have l : k.val < r.cc.val.length := by simp; omega
    simp only [Signer.number_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (Pₘ := fun w => w.val = (if k.val = 0 then 1 else 2) * (ints r.cc.val).getD k.val 0) ?_ fun w ew => ?_
    · rw [ints_getD _ l]
      split <;> rename_i z
      · subst z
        step as ⟨y, ey⟩
        simp [ey]
      · have := abs_le.1 (hr _ (List.getElem_mem l))
        step as ⟨y, ey⟩
        step as ⟨y', ey'⟩
        rw [if_neg (by scalar_tac), ey', ey]
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    refine spec_bind ((G.copies.1 large_engine.base.Wide.Insts.Large_engineBaseBaseU64 .Wide).1 γ c len (hγ.2.1 ▸ hc)) fun s hs => ?_
    have ls : k.val < s.val.length := by
      rw [hs, List.length_take, List.length_drop, len, hγ.2.1, hγ.2.2, show wordsFor .Wide 128 = 128 from rfl]; omega
    rw [slice_index_eq s k ls, bind_tc_ok]
    step as ⟨a1, back, f1, f2⟩
    step as ⟨a2, f3⟩
    subst f1 f2 f3
    refine ⟨_, rfl, fun b c' => ?_⟩
    subst ez ey
    refine (cell_bump x 4#usize c (by simp) hc _ b c').trans ?_
    rw [I, sum_range_succ, add_assoc]
    by_cases k1 : b = 4 ∧ c' = c.val
    · rw [if_pos k1, if_pos k1, if_pos (by simpa using k1), cast_mul, cast_mul, cast_signed, ew, k1.2]
      simp only [seen, LargeEngine.lane, ← hs, nats_getD, getElem!_pos s.val k.val ls, show profile.FACTOR.val = 2132919163 by unfold profile.FACTOR; rfl]
      push_cast; ring
    · rw [if_neg k1, if_neg k1, if_neg (by simpa using k1), add_zero]
  · intro it it' x e I
    simp only [Signer.number_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, g ▸ I⟩

/-- Coordinate c of part b, when the loops have ended. -/
def partAt (γ : Grid) (r : moulin_core.pick.Pick) (a : Attempt) (k : Kit) (b c : ℕ) : ℤ :=
  (∑ i ∈ range 256, if i % 4 = b then 2 ^ 47 * ((ints r.c.val).getD i 0 * ((nats a.u.val).getD (64 * c + i / 4) 0 : ℕ)) else 0) +
  (if b = 4 then ∑ i ∈ range 128, 2132919163 * (((if i = 0 then 1 else 2) * (ints r.cc.val).getD i 0) * γ.val c i) else 0) +
  if b = k.lane.val then ((nats k.rho.val).getD c 0 : ℕ) else 0
theorem parts_spec (r : moulin_core.pick.Pick) (a : Attempt) (k : Kit) (γ : large_engine.base.Planes large_engine.base.Wide U64)
    (ha : a.u.val.length = 512) (hk : k.lane.val < 4) (hγ : Shaped .Wide γ 8 128) (hr : ∀ x ∈ r.cc.val, |x.val| ≤ 256) :
    Signer.number_loop0 ⟨0#usize, 8#usize⟩ r a k (Array.repeat 6#usize (Array.repeat 8#usize 0#u64)) γ ⦃ k' p => k' = k ∧
      ∀ b < 6, ∀ c < 8, cell p b c = partAt (seen .Wide γ) r a k b c ⦄ := by
  unfold Signer.number_loop0
  refine index_loop _ (fun n (x : moulin_core.pick.Pick × Attempt × Array Element 6#usize) => x.1 = r ∧ x.2.1 = a ∧
    ∀ b < 6, ∀ c < 8, cell x.2.2 b c = if c < n then (partAt (seen .Wide γ) r a k b c : ZMod (2 ^ 64)) else 0) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun b hb c hc => by rw [cell_at _ hb hc]; simp [-List.reduceReplicate]⟩ ?_ ?_
  · rintro c it it' ⟨_, _, x⟩ hc e ⟨rfl, rfl, I⟩
    have hc : c.val < 8 := by simpa using hc
    simp only [Signer.number_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (lanes_spec _ _ x c hc ha) ?_
    rintro ⟨_, _, x1⟩ ⟨rfl, rfl, h1⟩
    refine spec_bind (gram_spec _ γ x1 c hc hγ hr) ?_
    rintro ⟨_, x2⟩ ⟨rfl, h2⟩
    simp only [uncurry_apply_pair]
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    step as ⟨w, ew⟩
    step as ⟨a1, back, f1, f2⟩
    step as ⟨a2, f3⟩
    subst f1 f2 f3
    refine ⟨_, rfl, rfl, rfl, fun b hb c' hc' => ?_⟩
    dsimp only at I ⊢
    rw [ez, ey, cell_bump x2 k.lane c (by omega) hc, h2, h1, I b hb c' hc']
    by_cases k1 : c' = c.val
    · subst k1
      simp only [lt_irrefl, Nat.lt_succ_self, if_true, if_false, and_true, partAt, zero_add, nats_getD k.rho.val, ew,
        getElem!_pos k.rho.val c.val (by simpa using hc)]
      push_cast
      rfl
    · simp only [k1, and_false, if_false, add_zero, show c' < c.val + 1 ↔ c' < c.val by omega]
  · rintro it it' ⟨_, _, x⟩ e ⟨rfl, rfl, I⟩
    simp only [Signer.number_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, fun b hb c hc => (I b hb c hc).trans (if_pos hc)⟩

omit G in
theorem cc_small {c : Fin 256 → ℤ} (h : ∀ i, |c i| ≤ 1) (k : Fin 256) : |Common.Negacyclic.mul c (Common.Negacyclic.conj c) k| ≤ 256 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans (by simp))
  rw [abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) ?_
  · split <;> simp [h]
  · unfold Common.Negacyclic.conj; split <;> simp [h]
omit G in
theorem fit_small {r : view.Picked} (h : (taken r).Fit) : (∀ x ∈ r.pick.c.val, |x.val| ≤ 1) ∧ ∀ x ∈ r.pick.cc.val, |x.val| ≤ 256 := by
  obtain ⟨y, e, -, one, -⟩ := h
  obtain ⟨-, -, -, -, e1, e2⟩ := (taken_iff r y).1 e
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (show x.val ∈ List.ofFn y.pick.c by rw [← e1]; exact List.mem_map_of_mem hx)
    exact hi ▸ one i
  · obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (show x.val ∈ List.ofFn _ by rw [← e2]; exact List.mem_map_of_mem hx)
    exact hi ▸ cc_small one i
theorem pointIn_eq {a : Element} {y : Pt .Wide} (h : IsElem .Wide a y) : pointIn a = y :=
  elem_unique ((G.points G.words).2.2.1 a).1 h
omit G in
theorem parts_sum (γ : Grid) (r : moulin_core.pick.Pick) (a : Attempt) (k : Kit) (hk : k.lane.val < 4) :
    ∑ b ∈ range 5, theta b * elem .Wide (partAt γ r a k b) + pointIn k.cover = numberPoint γ (ints r.c.val) (ints r.cc.val) a k := by
  have e (b : ℕ) : elem .Wide (partAt γ r a k b) =
      (∑ i ∈ range 256, if i % 4 = b then 2 ^ 47 * (((ints r.c.val).getD i 0 : ℤ) *
        elem .Wide fun c => ((nats a.u.val).getD (64 * c + i / 4) 0 : ℕ)) else 0) +
      (if b = 4 then ∑ i ∈ range 128, 2132919163 * ((((if i = 0 then 1 else 2) * (ints r.cc.val).getD i 0 : ℤ) : Pt .Wide) * γ.point .Wide 0 i) else 0) +
      if b = k.lane.val then pointIn k.rho else 0 := by
    unfold partAt
    rw [elem_add, elem_add, elem_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine sum_congr rfl fun i _ => ?_
      split
      · rw [elem_scale, elem_scale, Int.cast_pow, Int.cast_ofNat]
      · exact elem_zero
    · split
      · rw [elem_sum]
        exact sum_congr rfl fun i _ => by rw [elem_scale, elem_scale]; simp [Grid.point]
      · exact elem_zero
    · split
      · rfl
      · exact elem_zero
  simp only [e, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range, numberPoint, mul_sum]
  rw [sum_comm, if_pos (by omega), if_pos (by omega)]
  simp only [sum_ite_eq, mem_range, show ∀ i, i % 4 < 5 from fun i => by omega, if_true]
  have (x y z w x' y' : Pt .Wide) (h : x = x') (h' : y = y') : x + y + z + w = w + z + x' + y' := by rw [h, h']; ring
  exact this _ _ _ _ _ _ (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring)

theorem point_spec (s : Signer) (hs : FitSigner s) (r : view.Picked) (a : Attempt) (k : Kit) (hr : (taken r).Fit) (ha : a.u.val.length = 512)
    (hk : k.lane.val < 4) : Signer.number s r.pick a k ⦃ y =>
      pointIn y = numberPoint (seen .Wide s.share.vectors.gamma) (taken r).c (taken r).cc a k ⦄ := by
  unfold Signer.number
  refine spec_bind (parts_spec r.pick a k _ ha hk hs.share.1.vectors.gamma (fit_small hr).2) ?_
  rintro ⟨_, p⟩ ⟨rfl, hp⟩
  simp only [uncurry_apply_pair, rules, holds_eq, bind_tc_ok, if_true, lift]
  step as ⟨p', ep⟩
  step as ⟨t0, e0⟩
  step as ⟨t1, e1⟩
  step as ⟨t2, e2⟩
  step as ⟨t3, e3⟩
  step as ⟨t4, e4⟩
  refine spec_bind ((G.onPoints large_engine.base.Wide.Insts.Large_engineBaseBaseU64 .Wide).1 _ 1 (scalar_one _)) fun one h1 => ?_
  refine spec_bind ((G.points G.words).2.2.2.2.2 _ _ (by simp)) fun y hy => ?_
  obtain ⟨z, ez⟩ := Refine.Mldsa.array_zeroize_returns (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
    (Refine.Mldsa.array_zeroize_returns _ Refine.Mldsa.u64_returns) p'
  rw [ez, bind_tc_ok, spec_ok, hy]
  refine Eq.trans ?_ (parts_sum _ r.pick a _ hk)
  have th (b : ℕ) (hb : b < 5) : pointIn (s.readers.val[b]'(by simpa using hb)) = theta b := by
    have := elems_at hs.readers (i := b) (by simpa using hb)
    rw [getElem!_pos s.readers.val b (by simpa using hb), List.getD_eq_getElem _ _ (by simpa using hb)] at this
    simpa using pointIn_eq this
  have pa (b : ℕ) (hb : b < 5) : pointIn (p.val[b]'(by simp; omega)) = elem .Wide (partAt (seen .Wide s.share.vectors.gamma) r.pick a _ b) :=
    elem_congr fun c hc => by
      have := hp b (by omega) c hc
      rw [cell, getElem!_pos p.val b (by simp; omega), ← nats_getD] at this
      exact (Int.cast_natCast _).trans this
  obtain ⟨p0, p1, p2, p3, p4, p5, e⟩ : ∃ p0 p1 p2 p3 p4 p5, p.val = [p0, p1, p2, p3, p4, p5] := by
    have l : p.val.length = 6 := by simp
    match p.val, l with | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  simp only [sum_range_succ, sum_range_zero, ← th 0 (by omega), ← th 1 (by omega), ← th 2 (by omega), ← th 3 (by omega), ← th 4 (by omega),
    ← pa 0 (by omega), ← pa 1 (by omega), ← pa 2 (by omega), ← pa 3 (by omega), ← pa 4 (by omega), ← e0, ← e1, ← e2, ← e3, ← e4]
  simp [ep, e, pointIn_eq h1, add_assoc]

end Refine.FrazilLarge.Lists
