import Sylvanite.Proof.Impl.NizkProjZ
import Sylvanite.Proof.Impl.NizkClientDefs
import Sylvanite.Proof.Impl.NizkStmtNtt
import Sylvanite.Proof.Impl.NizkVecF
import Sylvanite.Proof.Impl.ProtoDefs
import Sylvanite.Gen.Nizk
/-! The key matrix, the offsets and the norm test of the client proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

@[step] theorem pointwise_spec (h : Zq.WF z q) (a b : Slice U64) {n f g} (ha : IsVec q n a.val f)
    (hb : IsVec q n b.val g) : nizk.pointwise z a b ⦃ r => IsVec q n r.val fun i => f i * g i ⦄ := by
  unfold nizk.pointwise nizk.pointwise_loop
  have la := ha.len
  have lb := hb.len
  apply loop.spec_decr_nat (fun p : VecU × Usize => n - p.2.val)
    (fun p => p.2.val ≤ n ∧ IsVec q p.2.val p.1.val fun i => f i * g i)
  · rintro ⟨o, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk.pointwise_loop.body
    dsimp only
    split
    · have hc : c.val < n := by scalar_tac
      step with idx_spec as ⟨x, hx⟩
      step with idx_spec as ⟨y, hy⟩
      have hx' := hx ▸ ha.get hc
      have hy' := hy ▸ hb.get hc
      step with mul_spec h x y hx'.1 hy'.1 as ⟨r, hr, hr'⟩
      have := h2.len
      step as ⟨o1, ho1⟩
      step as ⟨c1, hc1⟩
      exact ⟨by omega, by rw [ho1, hc1]; exact h2.push hr (by rw [hr', hx'.2, hy'.2]), by omega⟩
    · simp only [WP.spec_ok]
      exact h2.cast (by scalar_tac)
  · exact ⟨by simp, IsVec.nil _⟩

theorem Vals.hatV {r : ring.Ring} {N logn : ℕ} {ψ : ZMod q} {h : Ring.WF r q N logn ψ} {l x}
    (hv : Vals h l fun _ : Fin 1 => x) : HatV logn h.root l x :=
  ⟨by simpa using hv.len, hv.red, fun c hc => by
    have := congrFun (hv.eq 0) ⟨c, hc⟩
    simpa [blk, Neg.ntt_apply, nv] using this⟩

theorem sq_shift (hq : q % 2 = 1) {x : ℕ} (hx : x < q) {a : ZMod q} (e : (x : ZMod q) = a + (q / 2 : ℕ)) :
    a.valMinAbs = (x : ℤ) - (q / 2 : ℕ) := by
  have : NeZero q := ⟨by omega⟩
  rw [ZMod.valMinAbs_spec]
  refine ⟨by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, e, add_sub_cancel_right], ?_, ?_⟩ <;> omega

theorem short_spec (h : Zq.WF z q) (v : Slice U64) (bound : U128) {n f} (hv : IsVec q n v.val f)
    (hn : n ≤ 2 ^ 20) :
    nizk.short z v bound ⦃ b => b = true ↔ Math.Projection.normSq (fun j : Fin n => f j) ≤ (bound.val : ℤ) ⦄ := by
  unfold nizk.short nizk.short_loop
  have q48 := h.lt48
  have q0 := h.pos
  have qe := h.q_eq
  have odd : q % 2 = 1 := by rcases h.ok with c | c <;> omega
  have lv := hv.len
  step as ⟨hh, hh'⟩
  replace hh' : hh.val = q / 2 := by rw [hh', qe]
  have key : loop (fun (p : U128 × Usize) => nizk.short_loop.body z.q z.bits z.small z.c z.qi z.mu z.t24 z.t32 z.t58
      z.t64 v hh p.1 p.2) (0#u128, 0#usize) ⦃ s => (s.val : ℤ) = ∑ j ∈ range n, (f j).valMinAbs ^ 2 ∧ s.val < 2 ^ 120 ⦄ := by
    apply loop.spec_decr_nat (fun p : U128 × Usize => n - p.2.val)
      (fun p => p.2.val ≤ n ∧ p.1.val ≤ p.2.val * 2 ^ 97 ∧ (p.1.val : ℤ) = ∑ j ∈ range p.2.val, (f j).valMinAbs ^ 2)
    · rintro ⟨s, c⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold nizk.short_loop.body
      dsimp only
      split
      · have hc : c.val < n := by scalar_tac
        step with idx_spec as ⟨y, hy⟩
        have hy' := hy ▸ hv.get hc
        step with add_spec h y hh hy'.1 (by omega) as ⟨x, hx, hx'⟩
        have e := sq_shift odd hx (by rw [hx', hy'.2, hh'])
        have m1 : x.val * x.val ≤ 2 ^ 48 * 2 ^ 48 := Nat.mul_le_mul (by omega) (by omega)
        have m2 : hh.val * hh.val ≤ 2 ^ 48 * 2 ^ 48 := Nat.mul_le_mul (by omega) (by omega)
        have m3 : 2 * x.val * hh.val ≤ x.val * x.val + hh.val * hh.val := by nlinarith [sq_nonneg ((x.val : ℤ) - hh.val)]
        have m4 : c.val * 2 ^ 97 ≤ 2 ^ 20 * 2 ^ 97 := Nat.mul_le_mul_right _ (by omega)
        have cx : (UScalar.cast .U128 x).val = x.val := by scalar_tac
        have ch : (UScalar.cast .U128 hh).val = hh.val := by scalar_tac
        have mx : U128.max = 2 ^ 128 - 1 := by scalar_tac
        simp only [lift, bind_tc_ok]
        step with U128.mul_spec (by rw [cx]; omega) as ⟨a1, ha1⟩
        step with U128.mul_spec (by rw [ch]; omega) as ⟨a2, ha2⟩
        rw [cx] at ha1; rw [ch] at ha2
        step as ⟨a3, ha3⟩
        step with U128.mul_spec (x := 2#u128) (by rw [cx]; scalar_tac) as ⟨a4, ha4⟩
        replace ha4 : a4.val = 2 * x.val := by rw [ha4, cx]
        step with U128.mul_spec (x := a4) (by rw [ch, ha4]; omega) as ⟨a5, ha5⟩
        rw [ch, ha4] at ha5
        step as ⟨a6, ha6⟩
        step as ⟨s1, hs1⟩
        step as ⟨c1, hc1⟩
        refine ⟨by omega, by rw [hc1, add_mul]; omega, ?_, by omega⟩
        rw [hc1, sum_range_succ, ← h3, e, ← hh', hs1, ha6, ha3, ha1, ha2, ha5]
        push_cast [m3]
        ring
      · simp only [WP.spec_ok]
        have : c.val = n := by scalar_tac
        exact ⟨by rw [h3, this], by omega⟩
    · simp
  step with key as ⟨s, hs, hs'⟩
  step with nexceeds_spec as ⟨x, hx⟩
  rw [Math.Projection.normSq, Fin.sum_univ_eq_sum_range (fun j => (f j).valMinAbs ^ 2), ← hs]
  rw [decide_eq_true_eq, Nat.cast_le, ← hx]
  exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩

theorem times_all_spec (h : Zq.WF z q) (a : Slice U64) (xs : Slice VecU) {r n f M} (ha : IsVec q n a.val f)
    (hM : IsMat q r n xs.val M) (hn : 0 < n) (hl : r * n ≤ Usize.max) :
    nizk.times_all z a xs ⦃ o => IsVec q (r * n) o.val fun j => f (j % n) * M (j / n) (j % n) ⦄ := by
  unfold nizk.times_all nizk.times_all_loop
  have lm := hM.len
  apply loop.spec_decr_nat (fun p : VecU × Usize => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ IsVec q (p.2.val * n) p.1.val fun j => f (j % n) * M (j / n) (j % n))
  · rintro ⟨o, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk.times_all_loop.body
    dsimp only
    split
    · have hc : c.val < r := by scalar_tac
      step with idx_spec as ⟨x, hx⟩
      step with pointwise_spec h a x.deref ha (by rw [val_deref, hx]; exact hM.row _ hc) as ⟨y, hy⟩
      have := blk_le (N := n) hc
      step with extend_u64 o y.deref (by rw [val_deref, h2.len, hy.len]; omega) as ⟨o1, ho1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, hc1, val_deref, add_mul, one_mul]
      exact h2.extend hy fun i hi => by
        rw [Nat.mul_add_mod_of_lt hi, mul_comm c.val, Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero]
    · simp only [WP.spec_ok]
      exact h2.cast (by rw [show c.val = r by scalar_tac])
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

theorem key_row_spec (h : Zq.WF z q) (n nb w i : Usize) (x y : Slice VecU) (a : Slice U64) {N rx ry f X Y}
    (ha : IsVec q N a.val f) (hx : IsMat q rx N x.val X) (hy : IsMat q ry N y.val Y) (hs : n.val + nb.val ≤ 2 ^ 16)
    (h1 : ∀ j < n.val, j * w.val + i.val < rx) (h2 : ∀ j < nb.val, i.val * nb.val + j < ry) :
    nizk.key_row z n nb x w y i a ⦃ o => IsMat q (n.val + nb.val) N o.val fun j c =>
      f c * if j < n.val then X (j * w.val + i.val) c else Y (i.val * nb.val + (j - n.val)) c ⦄ := by
  unfold nizk.key_row nizk.key_row_loop
  have lx := hx.len
  have ly := hy.len
  have um := usize_max_ge
  have bx : x.val.length ≤ Usize.max := x.property
  have by' : y.val.length ≤ Usize.max := y.property
  step as ⟨t, ht⟩
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec VecU × Usize => n.val + nb.val - p.2.val)
    (fun p => p.2.val ≤ n.val + nb.val ∧ IsMat q p.2.val N p.1.val fun j c =>
      f c * if j < n.val then X (j * w.val + i.val) c else Y (i.val * nb.val + (j - n.val)) c)
  · rintro ⟨o, j⟩ ⟨k1, k2⟩
    dsimp only at k1 k2 ⊢
    unfold nizk.key_row_loop.body
    step as ⟨t1, ht1⟩
    have lo := k2.len
    split
    · have hj : j.val < n.val + nb.val := by scalar_tac
      split
      · have hn : j.val < n.val := by scalar_tac
        have := h1 _ hn
        step with Usize.mul_spec (x := j) (y := w) (by omega) as ⟨u, hu⟩
        step as ⟨u1, hu1⟩
        step with idx_spec as ⟨v, hv⟩
        step with pointwise_spec h a v.deref ha (by rw [val_deref, hv]; exact hx.row _ (by omega)) as ⟨r, hr⟩
        step as ⟨o1, ho1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ho1, hj1]
        exact k2.push (hr.congr fun c _ => by rw [if_pos hn, hu1, hu])
      · have hn : ¬ j.val < n.val := by scalar_tac
        have := h2 (j.val - n.val) (by omega)
        step with Usize.mul_spec (x := i) (y := nb) (by omega) as ⟨u, hu⟩
        step as ⟨u0, hu0⟩
        step as ⟨u1, hu1⟩
        step with idx_spec as ⟨v, hv⟩
        step with pointwise_spec h a v.deref ha (by rw [val_deref, hv]; exact hy.row _ (by omega)) as ⟨r, hr⟩
        step as ⟨o1, ho1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ho1, hj1]
        exact k2.push (hr.congr fun c _ => by rw [if_neg hn, hu1, hu, hu0])
    · simp only [WP.spec_ok]
      exact k2.cast (by scalar_tac) rfl
  · exact ⟨by simp, IsMat.nil _ _⟩

/-- Entry `u` of a matrix read row by row. -/
noncomputable def flat2 {α : Type} [Zero α] {a b : ℕ} (M : Fin a → Fin b → α) (u : ℕ) : α :=
  ext0 (fun i => ext0 (M i) (u % b)) (u / b)

theorem flat2_at {α : Type} [Zero α] {a b : ℕ} (M : Fin a → Fin b → α) (i : ℕ) {j : ℕ} (hj : j < b) :
    flat2 M (i * b + j) = ext0 (fun i => ext0 (M i) j) i := by
  rw [flat2, Nat.mul_add_mod_of_lt hj, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]

theorem flat2_fin {α : Type} [Zero α] {a b : ℕ} (M : Fin a → Fin b → α) {u : ℕ} (hu : u < a * b) :
    flat2 M u = M (finProdFinEquiv.symm ⟨u, hu⟩).1 (finProdFinEquiv.symm ⟨u, hu⟩).2 := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [flat2, ext0, dif_pos (Nat.div_lt_of_lt_mul (mul_comm a b ▸ hu)), ext0, dif_pos (Nat.mod_lt _ hb)]
  rfl

theorem flat2_out {α : Type} [Zero α] {a b : ℕ} (M : Fin a → Fin b → α) {u : ℕ} (hu : a * b ≤ u) :
    flat2 M u = 0 := by
  unfold flat2 ext0
  split_ifs with h1 h2 <;> try rfl
  have := (Nat.div_lt_iff_lt_mul (k := b) (by omega)).1 h1
  omega

theorem Coefs2.ringF {N a b : ℕ} {l} {v : Fin a → Fin b → Neg (ZMod q) N} (h : Coefs2 q N l v) {u : ℕ}
    (hu : u < a * b) : ringF N (vw q l) u = flat2 v u := by
  rw [flat2_fin v hu, ← h.eq]
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  show _ = cf q N l (u / b * b + u % b)
  rw [Nat.div_add_mod']; rfl

theorem coefF_ringF' {N : ℕ} [NeZero N] (f : ℕ → ZMod q) (j : ℕ) : coefF (ringF N f) j = f j := by
  rw [coefF, ringF, Neg.coeff_ofCoeff, ext0, dif_pos (Nat.mod_lt _ (NeZero.pos N))]
  exact congrArg f (Nat.div_add_mod' j N)

variable {P : Params} {t : ntt.Ntt} {logn : ℕ} {ψ : ZMod P.q} {p : nizk_a.ParamsA}

theorem offsets_spec (h : NttOk z t P.q P.N logn ψ) (hp : PaShape p P) (th u v : Slice U64) {ct : P.Ct}
    (ht : HatV logn h.root th.val P.tq) (hu : Coefs2 P.q P.N u.val ct.u) (hv : Coefs2 P.q P.N v.val ct.v) :
    nizk.offsets z t p th u v ⦃ r => IsVec P.q p.ne.val r.val (coefF (ctRing ct)) ⦄ := by
  unfold nizk.offsets
  obtain ⟨d1, d2, d3, d4, -⟩ := hp.wf.small
  rw [hp.copies] at d2; rw [hp.n] at d3; rw [hp.m] at d4
  have um := usize_max_ge
  have N0 := NeZero.pos P.N
  have u1 : P.G * P.m ≤ 16 * 16 := Nat.mul_le_mul d2 d4
  have u2 : P.G * P.m * P.N ≤ 16 * 16 * 1024 := Nat.mul_le_mul u1 d1
  have u3 : P.G * P.n * P.N ≤ 16 * 16 * 1024 := Nat.mul_le_mul (Nat.mul_le_mul d2 d3) d1
  have ne : p.ne.val = P.G * P.n * P.N + P.G * P.m * P.N + P.G * (P.e * P.m) * P.N := by rw [hp.ne]; ring
  step with Usize.mul_spec (x := p.shape.copies) (y := p.shape.m) (by rw [hp.copies, hp.m]; omega) as ⟨w, hw⟩
  rw [hp.copies, hp.m] at hw
  step with ntt_many_spec h v _ w false hp.wf.deg ((IsVec.self hv.red).cast (by rw [hv.len, hw])) as ⟨v1, h1⟩
  step with times_all_spec h.zq th v1.deref ht (by rw [val_deref]; exact h1) N0 (by rw [hw]; omega) as ⟨tv, h2⟩
  step with to_vec_u64 as ⟨c0, h3⟩
  step with intt_many_spec h tv.deref _ w false (a := fun i => P.tq * ringF P.N (vw P.q v.val) i) hp.wf.deg
    (by rw [val_deref]; exact h2.congr fun j _ => by rw [map_mul]; rfl) as ⟨v2, h4⟩
  rw [hw] at h4
  step with extend_u64 c0 v2.deref (by rw [val_deref, h3, hu.len, h4.len]; omega) as ⟨c1, h5⟩
  step as ⟨c2, h6⟩
  rw [h6, h5, h3, val_deref]
  refine (((((IsVec.self hu.red).cast hu.len).append h4).resize h.zq.pos (by omega))).congr fun j _ => ?_
  have e1 : j < P.G * P.n * P.N ↔ j / P.N < P.G * P.n := (Nat.div_lt_iff_lt_mul N0).symm
  have e2 : j < P.G * P.n * P.N + P.G * P.m * P.N ↔ j / P.N < P.G * P.n + P.G * P.m := by
    rw [← add_mul]; exact (Nat.div_lt_iff_lt_mul N0).symm
  split_ifs with c1 c2
  · rw [← coefF_ringF' (N := P.N) (vw P.q u.val), coefF, coefF, ctRing, if_pos (e1.1 c2), hu.ringF (e1.1 c2)]; rfl
  · have e3 : (j - P.G * P.n * P.N) / P.N = j / P.N - P.G * P.n := by
      rw [mul_comm _ P.N, Nat.sub_mul_div]
    have e4 : (j - P.G * P.n * P.N) % P.N = j % P.N := by
      rw [mul_comm _ P.N, Nat.sub_mul_mod (by rw [mul_comm]; omega)]
    rw [coefF, coefF, e3, e4, ctRing, if_neg (mt e1.2 c2), cj, if_neg (by simp),
      hv.ringF (by have := e2.1 c1; omega)]; rfl
  · have e3 : flat2 ct.v (j / P.N - P.G * P.n) = 0 := flat2_out _ (by have := mt e2.2 c1; omega)
    rw [coefF, ctRing, if_neg (mt e1.2 (by omega)), ext0, dif_pos (Nat.mod_lt _ N0)]
    unfold flat2 at e3
    rw [e3]
    simp

theorem key_matrix_spec {cx : params_ctx.Ctx} {C : Consts P} (h : Ctx.WF cx C) (hp : PaShape cx.pa P)
    (st : nizk_pk.PkStmt) (K : P.FullKey) (hs : PkStmt.Rep h st K) :
    nizk.key_matrix cx.rg.zq cx.pa.shape st cx.th.deref
      ⦃ mx => KeyMat C.logN h.rg.root cx.pa.shape mx.val (keyM K) ⦄ := by
  have mr : ∀ {a b : ℕ} {l} {M : Fin a → Fin b → P.Rq}, MatRows h l M →
      HatRows C.logN h.rg.root (a * b) l (flat2 M) := fun {a b l M} hm =>
    ⟨hm.1, fun u hu => by
      have hl : u < l.length := by rw [hm.1]; exact hu
      have := (hm.2 ⟨u, hu⟩ hl).hatV
      rw [getElem!_pos l u hl, flat2_fin M hu]; exact this⟩
  have ha := mr hs.a
  have hb := mr hs.b
  have hu := mr hs.u
  have hv := mr hs.v
  have hz := h.rg.zq
  have q1 : 1 < P.q := P.primeq.out.one_lt
  have um := usize_max_ge
  obtain ⟨-, -, d3, d4, d5⟩ := hp.wf.small
  have en := hp.n
  have em := hp.m
  have eb := hp.nb
  unfold nizk.key_matrix nizk.key_matrix_loop
  step as ⟨one, h1⟩
  have ho : IsVec P.q P.N one.val fun _ => 1 := by
    rw [h1, hp.wf.deg]
    exact .of_get List.length_replicate fun i hi => by rw [get_replicate _ hi]; exact ⟨q1, Nat.cast_one⟩
  step as ⟨t, ht⟩
  generalize cx.pa.shape = s at *
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec (alloc.vec.Vec VecU) × Usize => s.n.val + s.m.val - p.2.val)
    (fun p => p.2.val ≤ s.n.val + s.m.val ∧ p.1.val.length = p.2.val ∧
      ∀ i < p.2.val, HatRows C.logN h.rg.root (s.n.val + s.nb.val) p.1.val[i]!.val (keyM K i))
  · rintro ⟨o, i⟩ ⟨k1, k2, k3⟩
    dsimp only at k1 k2 k3 ⊢
    unfold nizk.key_matrix_loop.body
    step as ⟨t1, ht1⟩
    have fin : ∀ (r : alloc.vec.Vec VecU) (o1 : alloc.vec.Vec (alloc.vec.Vec VecU)), o1.val = o.val ++ [r] →
        HatRows C.logN h.rg.root (s.n.val + s.nb.val) r.val (keyM K i) → ∀ u < i.val + 1,
        HatRows C.logN h.rg.root (s.n.val + s.nb.val) o1.val[u]!.val (keyM K u) := fun r o1 e hr u hu => by
      rw [e, get_append, k2]
      split_ifs with c
      · exact k3 u c
      · obtain rfl : u = i.val := by omega
        simpa using hr
    split
    · have hi : i.val < s.n.val + s.m.val := by scalar_tac
      split
      · have hn : i.val < s.n.val := by scalar_tac
        step with key_row_spec hz s.n s.nb s.n i st.a.deref st.u.deref one.deref (by rw [val_deref]; exact ho)
          (by rw [val_deref]; exact ha) (by rw [val_deref]; exact hu) (by omega)
          (fun j hj => by rw [← en]; have := blk_le (N := s.n.val) hj; omega)
          (fun j hj => by rw [← en, ← eb]; have := blk_le (N := s.nb.val) hn; omega) as ⟨r, hr⟩
        step as ⟨o1, ho1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by rw [ho1]; simp; omega, hi1 ▸ fin r o1 ho1 (hr.congr fun j hj c _ => ?_), by omega⟩
        rw [one_mul, keyM, if_pos (show i.val < P.n by omega), en]
        split_ifs with cj
        · exact congrArg _ (flat2_at K.A j (show i.val < P.n by omega))
        · rw [eb, flat2_at _ _ (by omega)]; rfl
      · have hn : ¬ i.val < s.n.val := by scalar_tac
        step as ⟨i5, hi5⟩
        have h5 : i5.val < s.m.val := by omega
        step with key_row_spec hz s.n s.nb s.m i5 st.b.deref st.v.deref cx.th.deref
          (by rw [val_deref]; exact h.th.hatV)
          (by rw [val_deref]; exact hb) (by rw [val_deref]; exact hv) (by omega)
          (fun j hj => by rw [← en, ← em]; have := blk_le (N := s.m.val) hj; omega)
          (fun j hj => by rw [← eb, ← em]; have := blk_le (N := s.nb.val) h5; omega) as ⟨r, hr⟩
        step as ⟨o1, ho1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by rw [ho1]; simp; omega, hi1 ▸ fin r o1 ho1 (hr.congr fun j hj c _ => ?_), by omega⟩
        rw [keyM, if_neg (show ¬ i.val < P.n by omega), map_mul, hi5, en]
        congr 1
        split_ifs with cj
        · rw [em]; exact congrArg _ (flat2_at K.B j (by omega))
        · rw [eb, flat2_at _ _ (by omega)]; rfl
    · simp only [WP.spec_ok]
      have : i.val = s.n.val + s.m.val := by scalar_tac
      exact ⟨by omega, this ▸ k3⟩
  · exact ⟨by simp, by simp, by simp⟩

end Sylvanite.Impl
