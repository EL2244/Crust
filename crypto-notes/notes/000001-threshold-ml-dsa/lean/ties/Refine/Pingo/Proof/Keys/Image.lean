import Refine.Pingo.Proof.Keys.Base
import Refine.Mldsa.Proof.Exact
/-! # Images, masks and fractions -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace Kg
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
open Mldsa (AllRed Red)

theorem kept_loop {σ γ α : Type} (body : σ → Result (ControlFlow σ γ)) (w : ℕ) (keep : Bytes → Option α) (f : Flow) (n : ℕ)
    (At : List α → ℕ → σ → Prop) (post : γ → List α → Prop) (s0 : σ) (h0 : At [] 0 s0)
    (hs : ∀ s xs j, xs.length < n → At xs j s → body s ⦃ r => ∃ s', r = cont s' ∧ At (xs ++ (keep (read f j w)).toList) (j + w) s' ⦄)
    (hd : ∀ s xs j, xs.length = n → At xs j s → body s ⦃ r => ∃ y, r = .done y ∧ post y xs ⦄) :
    Runs (loop body s0) ((Glaze.draws (Glaze.firstKept w keep f) n 0).map (·.1)) post := by
  have turn (s xs j) (h : xs.length < n) (a : At xs j s) : ∃ s', loop body s = loop body s' ∧ At (xs ++ (keep (read f j w)).toList) (j + w) s' := by
    obtain ⟨_, e, s', rfl, q⟩ := spec_imp_exists (hs s xs j h a)
    exact ⟨s', by rw [Glaze.loop_turn, e]; simp, q⟩
  have reach (m : ℕ) (hm : m ≤ n) : match Glaze.draws (Glaze.firstKept w keep f) m 0 with
      | some p => ∃ s, At p.1 p.2 s ∧ p.1.length = m ∧ loop body s0 = loop body s
      | none => loop body s0 = .div := by
    induction m with
    | zero => exact ⟨s0, h0, rfl, rfl⟩
    | succ m ih =>
      have := ih (by omega)
      rw [Glaze.draws]
      rcases e : Glaze.draws (Glaze.firstKept w keep f) m 0 with _ | ⟨xs, j⟩ <;> rw [e] at this
      · exact this
      obtain ⟨s, a, l, e0⟩ := this
      dsimp only at a l
      have skip (t : ℕ) (ht : ∀ u < t, ¬ (keep (read f (j + w * u) w)).isSome) : ∃ s', loop body s = loop body s' ∧ At xs (j + w * t) s' := by
        induction t with
        | zero => exact ⟨s, rfl, a⟩
        | succ t ih =>
          obtain ⟨s1, e1, a1⟩ := ih fun u hu => ht u (by omega)
          obtain ⟨s2, e2, a2⟩ := turn s1 xs _ (by omega) a1
          rw [Option.not_isSome_iff_eq_none.1 (ht t (by omega)), Option.toList_none, List.append_nil, add_assoc, ← mul_add_one] at a2
          exact ⟨s2, e1.trans e2, a2⟩
      simp only [Option.bind_eq_bind, Option.bind_some, Glaze.firstKept]
      split_ifs with c
      · obtain ⟨s1, e1, a1⟩ := skip _ fun u hu => Nat.find_min c hu
        obtain ⟨s2, e2, a2⟩ := turn s1 xs _ (by omega) a1
        rw [← Option.some_get (Nat.find_spec c), Option.toList_some, add_assoc, ← mul_add_one] at a2
        exact ⟨s2, a2, by simp [l], e0.trans (e1.trans e2)⟩
      · refine e0.trans (Glaze.loop_div body (fun s => ∃ t, At xs (j + w * t) s) (fun s ⟨t, a⟩ => spec_mono (hs s xs _ (by omega) a) ?_) s ⟨0, a⟩)
        rintro _ ⟨s', rfl, q⟩
        rw [Option.not_isSome_iff_eq_none.1 fun x => c ⟨t, x⟩, Option.toList_none, List.append_nil, add_assoc, ← mul_add_one] at q
        exact ⟨s', rfl, t + 1, q⟩
  have := reach n le_rfl
  rcases e : Glaze.draws (Glaze.firstKept w keep f) n 0 with _ | p <;> rw [e] at this
  · exact this
  · obtain ⟨s, a, l, e0⟩ := this
    obtain ⟨_, e1, y, rfl, q⟩ := spec_imp_exists (hd s _ _ l a)
    rw [e0, Glaze.loop_turn, e1]; simpa using Runs.ok q

theorem uget {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, e⟩; rw [e, getElem!_pos]
theorem umut {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, b, e, f⟩; exact ⟨by rw [e, getElem!_pos], fun y => by rw [f]; simp⟩
/-- n polynomials hold the elements g, reduced. -/
def Has (v : List Mldsa.Poly) (n : ℕ) (g : ℕ → Fq) : Prop :=
  v.length = n ∧ ∀ c < 256 * n, (cell v (c / 256) (c % 256)).val < Common.q ∧ ((cell v (c / 256) (c % 256)).val : Fq) = g c
theorem Has.at {v n g} (h : Has v n g) {j i : ℕ} (hj : j < n) (hi : i < 256) : (cell v j i).val < Common.q ∧ ((cell v j i).val : Fq) = g (256 * j + i) := by
  have := h.2 (256 * j + i) (by omega)
  rwa [show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega] at this
theorem Has.red {v n g} (h : Has v n g) {j : ℕ} (hj : j < n) : Red v[j]! := fun _ hi => (h.at hj hi).1
theorem Has.congr {v n g g'} (h : Has v n g) (e : ∀ c < 256 * n, g c = g' c) : Has v n g' := ⟨h.1, fun c hc => e c hc ▸ h.2 c hc⟩
theorem rq_at (a : Mldsa.Poly) (i : ℕ) (h : i < 256) : (Mldsa.rq a)[i] = ((a.val[i]!).val : Fq) := by simp only [Mldsa.rq, Vector.getElem_ofFn]
/-- One row of a loop that adds or takes away polynomials. -/
theorem Has.row {v} {g h' : ℕ → Fq} (op : Fq → Fq → Fq) (l : ℕ) (hl : l < 6) (h : Has v 6 fun c => if c / 256 < l then op (g c) (h' c) else g c)
    (b r : Mldsa.Poly) (hb : ∀ i < 256, ((b.val[i]!).val : Fq) = h' (256 * l + i)) (h1 : Red r)
    (h2 : Mldsa.rq r = Vector.zipWith op (Mldsa.rq v[l]!) (Mldsa.rq b)) : Has (v.set l r) 6 fun c => if c / 256 < l + 1 then op (g c) (h' c) else g c := by
  refine ⟨by simp [h.1], fun c hc => ?_⟩
  have m : c % 256 < 256 := Nat.mod_lt _ (by decide)
  unfold cell
  rw [Sto.bang_set _ _ _ _ (by rw [h.1]; exact hl)]
  split
  · rename_i e
    refine ⟨h1 _ m, ?_⟩
    have := (h.2 c hc).2
    dsimp only at this ⊢
    rw [if_neg (by omega), e, cell] at this
    rw [← rq_at r _ m, h2, Vector.getElem_zipWith, rq_at, rq_at, this, hb _ m, if_pos (by omega), show 256 * l + c % 256 = c by omega]
  · exact ⟨(h.2 c hc).1, (h.2 c hc).2.trans (if_congr (by omega) rfl rfl)⟩
theorem Has.rows {v} {g h' : ℕ → Fq} {op : Fq → Fq → Fq} (h : Has v 6 fun c => if c / 256 < 6 then op (g c) (h' c) else g c) : Has v 6 fun c => op (g c) (h' c) :=
  h.congr fun c hc => if_pos (by omega)
def spread {n : ℕ} (x : Common.Vec n Fq) (c : ℕ) : Fq := if h : c < n * 256 then x ⟨c, h⟩ else 0
theorem image_of_spec (rho : Std.Array U8 32#usize) (x : Slice Mldsa.Poly) (y : Common.Pair) (h : Has x.val 11 fun c => ((Run.coeffs y)[c]! : ℤ) * (1024 : Fq)⁻¹) :
    keygen.image_of rho x ⦃ v => Has v.val 6 (spread (Run.imageOf (bytes rho.val) y)) ⦄ := by
  unfold keygen.image_of
  simp only [k_eq, l_eq, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 6#usize as ⟨o, lo, _⟩
  step with Mldsa.expand_a_exact .MlDsa65 rho as ⟨m, hm, _⟩
  have lx := h.1
  step as ⟨t, ht, _⟩
  have tj (j : ℕ) (hj : j < 5) : t.val[j]! = x.val[j]! := by
    rw [ht, getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by omega)]; simp
  refine spec_bind (Mldsa.times_spec m (matrix (bytes rho.val)) t o.slice hm ⟨by simp [ht]; omega, fun j hj => tj j hj ▸ h.red (by omega)⟩ lo.ge) fun r ⟨r1, r2, r3⟩ => ?_
  have c1 (c : ℕ) (hc : c < 1280) : (Run.coeffs y)[c]! = y.1 ⟨c, hc⟩ := by
    rw [Run.coeffs, getElem!_pos _ c (by simp only [List.length_append, List.length_ofFn]; omega), List.getElem_append_left (by simpa only [List.length_ofFn] using hc), List.getElem_ofFn]
  have c2 (c : ℕ) (hc : c < 1536) : (Run.coeffs y)[1280 + c]! = y.2 ⟨c, hc⟩ := by
    rw [Run.coeffs, getElem!_pos _ _ (by simp only [List.length_append, List.length_ofFn]; omega), List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
    exact congrArg y.2 (Fin.ext (by simp only [List.length_ofFn]; omega))
  have e1 : Common.modq (Fips204.toVec (Mldsa.vi t.val 5)) = (1024 : Fq)⁻¹ • Common.modq y.1 := funext fun c => by
    have := (h.2 c.val (by have := c.2; omega)).2
    simp only [Common.modq, Fips204.toVec, Mldsa.vi, Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn, Pi.smul_apply, smul_eq_mul, Fin.divNat, Fin.modNat]
    rw [tj _ (by have := c.2; omega), ← c1 c.val c.2, mul_comm (1024 : Fq)⁻¹, Int.cast_natCast]; exact this
  have e2 : Fips204.modq (Mldsa.vi t.val 5) = Mldsa.vq t.val 5 := by
    ext j hj i hi; simp [Fips204.modq, Mldsa.vi, Mldsa.vq, Mldsa.ri, Mldsa.rq, Fips204.toRq]
  have e3 := Fips204.app_toMat (matrix (bytes rho.val)) (Mldsa.vi t.val 5)
  rw [e1, e2, ← Fips204.matrixVectorNTT_intt, ← r2, Common.app_smul] at e3
  have h0 : Has r.val 6 (spread ((1024 : Fq)⁻¹ • (Fips204.toMat (matrix (bytes rho.val))).app (Common.modq y.1))) := by
    refine ⟨r3.1.trans lo, fun c hc => ⟨r1.2 _ (by omega) _ (Nat.mod_lt _ (by decide)), ?_⟩⟩
    rw [spread, dif_pos (by omega), e3]
    simp only [Fips204.toVec, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.divNat, Fin.modNat, cell]
  unfold keygen.image_of_loop
  let G := spread ((1024 : Fq)⁻¹ • (Fips204.toMat (matrix (bytes rho.val))).app (Common.modq y.1))
  refine index_loop _ (fun l (v : alloc.vec.Vec Mldsa.Poly) => Has v.val 6 fun c => if c / 256 < l then G c + ((Run.coeffs y)[1280 + c]! : ℤ) * (1024 : Fq)⁻¹ else G c)
    _ _ _ _ (by simp) (h0.congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · rintro l it it' v hl e q
    have hl : l.val < 6 := hl
    simp only [keygen.image_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, l_eq]
    refine spec_bind (vmut v l (by rw [q.1]; exact hl)) ?_
    rintro ⟨a, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair]
    step as ⟨i, hi⟩
    step with sget x i (by omega) as ⟨b, eb⟩
    step with Mldsa.add_assign_spec _ b (q.red hl) (eb ▸ h.red (by omega)) as ⟨u, u1, u2⟩
    refine ⟨_, rfl, hb u ▸ q.row (· + ·) _ hl b u (fun k hk => ?_) u1 u2⟩
    rw [eb]; exact (h.at (by omega) hk).2.trans (by rw [hi]; congr 3; omega)
  · rintro it it' v e q
    simp only [keygen.image_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, (Has.rows (op := (· + ·)) q).congr fun c hc => ?_⟩
    simp only [G, spread, dif_pos (show c < 6 * 256 by omega), Run.imageOf, Common.image, smul_add, Pi.add_apply, c2 c (by omega), Pi.smul_apply, smul_eq_mul, Common.modq, mul_comm, mul_add]
theorem step_spec : (1#u32 <<< ramp.GRID : Result U32) = ok 1024#u32 ∧ key.inverse 1024#u32 ⦃ y => y.val < Common.q ∧ (y.val : Fq) = (1024 : Fq)⁻¹ ⦄ := by
  refine ⟨?_, spec_mono (Sto.inverse_spec 1024#u32 (by simp [Common.q]) (by simp)) fun y h => ⟨h.1, h.2.trans (by congr 1)⟩⟩
  obtain ⟨a, e, h⟩ := spec_imp_exists (show (1#u32 <<< ramp.GRID : Result U32) ⦃ r => r.val = 1024 ⦄ by
    unfold ramp.GRID; step as ⟨y, hy, _⟩; rw [hy]; simp [U32.size, U32.numBits])
  rw [e]; congr 1; scalar_tac
theorem Has.set {v n g} (h : Has v n g) (c j i : Usize) (hc : c.val < 256 * n) (hj : j.val = c.val / 256) (hi : i.val = c.val % 256) (y : U32) (hy : y.val < Common.q) :
    Has (v.set j.val ((v[j.val]!).set i y)) n (Function.update g c.val y.val) := by
  refine ⟨by simp [h.1], fun d hd => ?_⟩
  rw [cell_set _ _ _ (by rw [h.1]; omega) (by omega)]
  split
  · rw [show d = c.val by omega, Function.update_self]; exact ⟨hy, rfl⟩
  · rw [Function.update_of_ne (by omega)]; exact h.2 d hd
theorem three_bytes (a b c : U8) (x y z : U32) (hx : x.val = (UScalar.cast .U32 b).val <<< 8 % U32.size) (hy : y = UScalar.cast .U32 c &&& 127#u32)
    (hz : z.val = y.val <<< 16 % U32.size) : ((UScalar.cast .U32 a ||| x) ||| z).val = number [byte a, byte b, byte c] % 2 ^ 23 := by
  have ha := a.hBounds; have hb := b.hBounds; have hc := c.hBounds
  have e : y.val = c.val % 128 := by rw [hy, UScalar.val_and]; simpa using Nat.and_two_pow_sub_one_eq_mod c.val 7
  simp only [UScalarTy.numBits] at ha hb hc
  simp only [UScalar.val_or, hx, hz, e, Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits, UScalar.cast_val_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := b.val) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := _ * _) (by omega),
    Nat.or_comm a.val, mul_comm b.val, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.or_comm, mul_comm (c.val % 128), ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  simp [number, byte, Nat.ofDigits]; omega
set_option maxRecDepth 20000 in
theorem mask_loop (i j : Usize) (image : zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) (g : ℕ → Fq) (h : Has image.val.val 6 g) (mask f) (hm : Gives mask f 0) :
    Runs (keygen.KeyGen.contribute_loop1_loop0 i image j mask 0#usize) (Run.below f) fun r m =>
      Has r.val.val 6 fun c => g c + (if i.val < j.val then (1 : ℤ) else -1 : ℤ) * (m[c]! : ℕ) := by
  unfold keygen.KeyGen.contribute_loop1_loop0 Run.below
  refine kept_loop _ _ _ f 1536 (fun xs p (s : zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly) × mldsa.keccak.Stream × Usize) => Gives s.2.1 f p ∧ s.2.2.val = xs.length ∧
    Has s.1.val.val 6 fun c => g c + (if i.val < j.val then (1 : ℤ) else -1 : ℤ) * (xs[c]! : ℕ)) _ _ ⟨hm, rfl, by simpa using h⟩ ?_ ?_
  · rintro ⟨im, m, c⟩ xs p hl ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    simp only [keygen.KeyGen.contribute_loop1_loop0.body, k_eq, bind_tc_ok, lift, ct.open, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step as ⟨n, hn⟩
    rw [if_pos (by scalar_tac)]
    step with Mldsa.byte_spec m q1 as ⟨b0, m1, e0, g1⟩
    step with Mldsa.byte_spec m1 g1 as ⟨b1, m2, e1, g2⟩
    step as ⟨x, hx, _⟩
    step with Mldsa.byte_spec m2 g2 as ⟨b2, m3, e2, g3⟩
    step as ⟨z, hz, _⟩
    have ev := three_bytes b0 b1 b2 x _ z hx rfl hz
    rw [e0, e1, e2, show [f p, f (p + 1), f (p + 1 + 1)] = read f p 3 by simp [Mldsa.read, List.ofFn_succ, add_assoc]] at ev
    generalize (UScalar.cast .U32 b0 ||| x) ||| z = v at ev ⊢
    rw [← ev]
    by_cases c1 : v.val < Common.q
    swap
    · rw [if_neg (by simpa [← Sto.Q_val] using c1), if_neg c1]
      exact (spec_ok _).2 ⟨_, rfl, g3, by simpa using q2, by simpa using q3⟩
    rw [if_pos (by simpa [← Sto.Q_val] using c1), if_pos c1]
    step as ⟨a, ha⟩
    step with uget im.val a (by rw [q3.1]; omega) as ⟨r, er⟩
    step as ⟨b, hb⟩
    step with aget r b (by simp; omega) as ⟨y, ey⟩
    have old := q3.2 c.val (by omega)
    dsimp only at old
    rw [← ha, ← hb, cell, ← er, ← ey, getElem!_neg xs c.val (by omega)] at old
    refine spec_bind (Pₘ := fun u : U32 => u.val < Common.q ∧ (u.val : Fq) = g c.val + (if i.val < j.val then (1 : ℤ) else -1 : ℤ) * (v.val : Fq)) ?_ fun u ⟨u1, u2⟩ => ?_
    · split
      · exact spec_mono (Mldsa.add_spec y v old.1 c1) fun u hu => ⟨hu.1, by rw [hu.2, old.2, if_pos (by scalar_tac)]; simp⟩
      · exact spec_mono (Mldsa.sub_spec y v old.1 c1) fun u hu => ⟨hu.1, by rw [hu.2, old.2, if_neg (by scalar_tac)]; simp [sub_eq_add_neg]⟩
    step as ⟨a', ha'⟩
    refine spec_bind (umut im.val a' (by rw [q3.1]; omega)) ?_
    rintro ⟨_, back⟩ ⟨rfl, hk⟩
    simp only [uncurry_apply_pair]
    step as ⟨b', hb'⟩
    step as ⟨w, ew⟩
    step as ⟨c', hc'⟩
    refine ⟨_, rfl, g3, by simp [hc', q2], ?_⟩
    simp only [hk, ew]
    refine (q3.set c a' b' (by omega) ha' hb' u u1).congr fun d _ => ?_
    by_cases e : d = c.val
    · rw [e, Function.update_self, u2, q2]; simp
    · rw [Function.update_of_ne e]
      congr 3
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, Option.toList_some]
      rcases Nat.lt_or_gt_of_ne e with e | e
      · rw [List.getElem?_append_left (by omega)]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · rintro ⟨im, m, c⟩ xs p hl ⟨-, q2, q3⟩
    simp only [keygen.KeyGen.contribute_loop1_loop0.body, k_eq, bind_tc_ok]
    step as ⟨n, hn⟩
    rw [if_neg (by dsimp only at q2; scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, q3⟩

end Kg

end Refine.Pingo
