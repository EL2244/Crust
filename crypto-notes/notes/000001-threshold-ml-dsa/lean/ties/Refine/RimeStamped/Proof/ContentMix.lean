import Refine.RimeStamped.Abs
import Rust.Rime.Funs.Content
/-! # content.rs: the digits times the columns -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Finset
open Common hiding fixed
open Refine.Mldsa (rq)
variable {ρ : Row}

/-- The polynomial x is the transform of f. -/
def IsHat (x : Poly) (f : Fin 256 → Fq) : Prop := In1 0 q x ∧ ∀ k : Fin 256, (co1 x k : Fq) = Fips204.Ntt.ntt f k
/-- The transforms of the first m of the vectors v, n polynomials each. -/
def AreColumns (n m : ℕ) (l : List Poly) {M : ℕ} (v : Fin M → Vec n Fq) : Prop := l.length = n * m ∧
  ∀ (a : Fin M) (i : Fin n), a.val < m → IsHat l[n * a.val + i.val]! fun k => v a (finProdFinEquiv (i, k))
theorem wipe_row (a : Array U32 256#usize) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ :=
  Refine.Gauss.wipe_array _ (fun _ => (spec_ok _).2 trivial) a
theorem signed_red (a : Array U32 256#usize) (h : Refine.Mldsa.Red a) : fips.signed a ⦃ p => In1 0 q p ∧ ∀ k : Fin 256, (co1 p k : Fq) = (rq a).get k ⦄ :=
  spec_mono (signed_spec a h) fun z hz => ⟨fun k hk => by rw [hz k hk]; exact ⟨by positivity, by exact_mod_cast h k hk⟩, fun k => by
    rw [hz k k.isLt, Int.cast_natCast]; exact (Vector.getElem_ofFn (f := fun i : Fin 256 => ((a.val[i.val]!).val : Fq)) k.isLt).symm⟩
theorem ntt_hat (p : Poly) : fips.ntt p ⦃ x => IsHat x fun k => co1 p k ⦄ := by
  unfold fips.ntt
  refine spec_bind (residues_spec p) fun a ha => ?_
  have red : Refine.Mldsa.Red a := fun k hk => by have := ha k hk; have := freeze_lt (co1 p k); omega
  refine spec_bind (Refine.Mldsa.ntt_spec a red) fun b ⟨rb, eb⟩ => spec_bind (signed_red b rb) fun x ⟨h1, h2⟩ =>
    spec_bind (wipe_row _) fun _ _ => (spec_ok _).2 ⟨h1, fun k => ?_⟩
  rw [h2, eb, Fips204.ntt_get]
  refine congrFun (congrArg _ (funext fun j => ?_)) k
  rw [show (rq a).get j = ((a.val[j.val]!).val : Fq) from Vector.getElem_ofFn (f := fun i : Fin 256 => ((a.val[i.val]!).val : Fq)) j.isLt,
    ← Int.cast_natCast, ha j j.isLt, cast_mod]
/-- Value k of a row of sums. -/
def wideAt (s : Array I64 256#usize) (k : ℕ) : ℤ := (s.val[k]!).val
theorem wrap64 {x : ℤ} (h : 0 ≤ x ∧ x < 2 ^ 62) : x.bmod (2 ^ 64) = x := Int.bmod_eq_of_le (by omega) (by omega)
theorem add_product_spec (a b : Poly) (s : Array I64 256#usize) (ha : In1 0 q a) (hb : In1 0 q b)
    (hs : ∀ k < 256, 0 ≤ wideAt s k ∧ wideAt s k < 2 ^ 60) :
    fips.add_product a b s ⦃ r => ∀ k < 256, wideAt r k = wideAt s k + co1 a k * co1 b k ⦄ := by
  unfold fips.add_product fips.add_product_loop
  refine spec_mono (fill_loop _ (fun k (u : I64) => u.val = wideAt s k + co1 a k * co1 b k) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' x _ hi e _ h2
    have hi' : i.val < 256 := hi
    unfold fips.add_product_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index x i hi') fun u hu => spec_bind (array_index a i hi') fun v hv => spec_bind (array_index b i hi') fun w hw => ?_
    step as ⟨z, hz⟩
    refine ⟨_, ?_, by rw [hz]⟩
    have h1 := ha i hi'; have h3 := hb i hi'; have h4 := hs i hi'
    rw [q_int] at h1 h3
    have ev : v.val = co1 a i := by rw [hv]; rfl
    have ew : w.val = co1 b i := by rw [hw]; rfl
    have eu : u.val = wideAt s i := by rw [hu, h2 _ (.inr le_rfl)]; rfl
    have m : 0 ≤ co1 a i * co1 b i ∧ co1 a i * co1 b i < 2 ^ 47 := ⟨mul_nonneg h1.1 h3.1, by nlinarith⟩
    have cv : (IScalar.cast .I64 v).val = v.val := by simp
    have cw : (IScalar.cast .I64 w).val = w.val := by simp
    rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq, cv, cw, ev, ew, eu]
    exact (congrArg (fun z => (wideAt s i + z).bmod (2 ^ 64)) (wrap64 (x := co1 a i * co1 b i) (by omega))).trans (wrap64 (by omega))
  · intro it it' x e
    unfold fips.add_product_loop.body
    simp [e]
theorem settle_spec (s : Array I64 256#usize) (hs : ∀ k < 256, 0 ≤ wideAt s k ∧ wideAt s k < 2 ^ 52) :
    fips.settle s ⦃ r => In1 0 q r ∧ ∀ k : Fin 256, (co1 r k : Fq) = Fips204.Ntt.intt (fun j => (wideAt s j : Fq)) k ⦄ := by
  unfold fips.settle
  have : fips.reduced s ⦃ a => ∀ k < 256, ((a.val[k]!).val : ℤ) = wideAt s k % q ⦄ := by
    unfold fips.reduced fips.reduced_loop
    refine spec_mono (fill_loop _ (fun k (u : U32) => (u.val : ℤ) = wideAt s k % q) _ _ _ (by simp) (by simp) ?_ ?_)
      fun r hr k hk => hr.1 k (Nat.zero_le _) hk
    · intro i it it' x _ hi e _ h2
      have hi' : i.val < 256 := hi
      unfold fips.reduced_loop.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (array_index s i hi') fun u hu => ?_
      have eu : u.val = wideAt s i := by rw [hu]; rfl
      have h4 := hs i hi'
      have c : ((IScalar.hcast .U64 u).val : ℤ) = u.val := by
        rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
      refine spec_bind (Refine.Mldsa.reduce_spec _ (by omega)) fun z hz => ?_
      step as ⟨w, hw⟩
      exact ⟨z, by rw [hz, ← eu, ← c]; push_cast; rfl, by rw [hw]⟩
    · intro it it' x e
      unfold fips.reduced_loop.body
      simp [e]
  refine spec_bind this fun a ha => ?_
  have red : Refine.Mldsa.Red a := fun k hk => by have := ha k hk; have := freeze_lt (wideAt s k); omega
  refine spec_bind (Refine.Mldsa.intt_spec a red) fun b ⟨rb, eb⟩ => spec_bind (signed_red b rb) fun x ⟨h1, h2⟩ =>
    spec_bind (wipe_row _) fun _ _ => (spec_ok _).2 ⟨h1, fun k => ?_⟩
  rw [h2, eb, Fips204.intt_get]
  refine congrFun (congrArg _ (funext fun j => ?_)) k
  rw [show (rq a).get j = ((a.val[j.val]!).val : Fq) from Vector.getElem_ofFn (f := fun i : Fin 256 => ((a.val[i.val]!).val : Fq)) j.isLt,
    ← Int.cast_natCast, ha j j.isLt, cast_mod]
theorem transforms (x : Slice Poly) (out : alloc.vec.Vec Poly) (h : out.val.length + x.val.length ≤ 2 ^ 20) :
    content.put_transforms x out ⦃ r => r.val.length = out.val.length + x.val.length ∧ (∀ i < out.val.length, r.val[i]! = out.val[i]!) ∧
      ∀ i < x.val.length, IsHat r.val[out.val.length + i]! fun k => co1 x.val[i]! k ⦄ := by
  have := Sess.big
  unfold content.put_transforms content.put_transforms_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec Poly) => r.val.length = out.val.length + j ∧ (∀ i < out.val.length, r.val[i]! = out.val[i]!) ∧
      ∀ i < j, IsHat r.val[out.val.length + i]! fun k => co1 x.val[i]! k) _ _ _ _ (by simp) ⟨by simp, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    have hi' : i.val < x.val.length := by simpa using hi
    unfold content.put_transforms_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index x i hi') fun a ha => spec_bind (ntt_hat a) fun b hb => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', h1]; omega, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hr', List.getElem!_append_left _ _ _ (by omega), h2 j hj]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [hr', List.getElem!_append_left _ _ _ (by omega)]; exact h3 j c
      · rw [hr', List.getElem!_append_right _ _ _ (by omega), h1, Nat.sub_self]; exact ha ▸ hb
  · rintro it it' r e h
    unfold content.put_transforms_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem vq_at {n : ℕ} (l : List Poly) (i : Fin n) (k : Fin 256) : vq n l (finProdFinEquiv (i, k)) = co1 l[i.val]! k := by
  rw [vq, show (finProdFinEquiv (i, k)).val = 256 * i.val + k.val by simp [finProdFinEquiv]; ring, coef_at _ _ k.isLt]
/-- One more column. -/
theorem put_transforms_spec {n M : ℕ} (hn : n ≤ 8) (hM : M ≤ 48) (x : Slice Poly) (out : alloc.vec.Vec Poly) {v : Fin M → Vec n Fq} (a : Fin M)
    (ho : AreColumns n a.val out.val v) (hl : x.val.length = n) (hx : vq n x.val = v a) :
    content.put_transforms x out ⦃ r => AreColumns n (a.val + 1) r.val v ⦄ := by
  have := a.isLt
  have m : n * a.val ≤ 8 * 48 := Nat.mul_le_mul hn (by omega)
  refine spec_mono (transforms x out (by rw [ho.1, hl]; omega)) fun r ⟨h1, h2, h3⟩ => ⟨by rw [h1, ho.1, hl]; ring, fun b i hb => ?_⟩
  have := i.isLt
  rcases Nat.lt_succ_iff_lt_or_eq.1 hb with c | c
  · have : n * (b.val + 1) ≤ n * a.val := Nat.mul_le_mul_left _ c
    rw [h2 _ (by rw [ho.1]; rw [Nat.mul_succ] at this; omega)]; exact ho.2 b i c
  · obtain rfl : b = a := Fin.ext c
    have := h3 i (by omega)
    rw [ho.1] at this
    simpa only [← hx, vq_at] using this
theorem widened_spec (d : Array I16 256#usize) : content.widened d ⦃ r => ∀ k < 256, co1 r k = (d.val[k]!).val ⦄ := by
  unfold content.widened content.widened_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = (d.val[k]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' x _ hi e _ _
    unfold content.widened_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index d i hi) fun u hu => ?_
    step as ⟨z, hz⟩
    exact ⟨IScalar.cast .I32 u, by rw [← hu]; simp, by rw [hz]⟩
  · intro it it' x e
    unfold content.widened_loop.body
    simp [e]
theorem add_products_spec (d : Poly) (col : Slice Poly) (s : Slice (Array I64 256#usize)) (hl : col.val.length = s.val.length) (hd : In1 0 q d)
    (hc : ∀ l < col.val.length, In1 0 q col.val[l]!) (hs : ∀ l < s.val.length, ∀ k < 256, 0 ≤ wideAt s.val[l]! k ∧ wideAt s.val[l]! k < 2 ^ 60) :
    content.add_products d col s ⦃ r => r.val.length = s.val.length ∧
      ∀ l < s.val.length, ∀ k < 256, wideAt r.val[l]! k = wideAt s.val[l]! k + co1 d k * co1 col.val[l]! k ⦄ := by
  unfold content.add_products content.add_products_loop
  refine spec_mono (fill_list (·.val) _ (fun l (u : Array I64 256#usize) => ∀ k < 256, wideAt u k = wideAt s.val[l]! k + co1 d k * co1 col.val[l]! k)
    _ _ s (by simp) (by simp [hl]) ?_ ?_) fun r ⟨h1, h2, _⟩ => ⟨h1, fun l hl' => h2 l (Nat.zero_le _) (by simpa [hl] using hl')⟩
  · intro i it it' x _ hi e lx _ h2
    have hi' : i.val < col.val.length := by simpa using hi
    unfold content.add_products_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index col i hi') fun a ha => ?_
    step as ⟨u, back, hu, hb⟩
    have eu : u = s.val[i.val]! := by rw [hu, ← h2 _ (.inr le_rfl), getElem!_pos]
    refine spec_bind (add_product_spec d a u hd (ha ▸ hc _ hi') (eu ▸ hs _ (hl ▸ hi'))) fun z hz => (spec_ok _).2 ⟨_, z, ?_, ?_, rfl⟩
    · rw [← eu, ← ha]; exact hz
    · rw [hb]; simp
  · intro it it' x e
    unfold content.add_products_loop.body
    simp [e]
theorem sum_upto {m i : ℕ} (f : Fin m → Fq) (h : i < m) : ∑ a : Fin m with a.val < i + 1, f a = ∑ a : Fin m with a.val < i, f a + f ⟨i, h⟩ := by
  rw [add_comm _ (f _), ← sum_insert (by simp)]
  exact sum_congr (by ext a; simp [Fin.ext_iff]; omega) fun _ _ => rfl
theorem mix_spec (hρ : ρ ∈ served) {n : ℕ} (hn : n ≤ 8) (d : Slice (Array I16 256#usize)) (cols : Slice Poly) (width : Usize) (hw : width.val = n)
    {u : Digits ρ} {v : Fin ρ.m → Vec n Fq} (hd : d.val.length = ρ.m ∧ ∀ (a : Fin ρ.m) (p : Fin 256), ((d.val[a.val]!).val[p.val]!).val = u.poly a p)
    (hc : AreColumns n ρ.m cols.val v) : content.mix d cols width ⦃ r => IsVq n r.val (mix u v) ⦄ := by
  have := Sess.big
  obtain ⟨-, -, -, -, -, -, -, m48, -⟩ := sizes ρ hρ
  let F (a : Fin ρ.m) (l : Fin n) : Fin 256 → Fq :=
    Fips204.Ntt.ntt (fun k => (u.poly a k : Fq)) * Fips204.Ntt.ntt fun k => v a (finProdFinEquiv (l, k))
  unfold content.mix
  dsimp only
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec (Array I64 256#usize) => z.val = List.replicate n (Array.repeat 256#usize 0#i64)) ?_ fun z hz => ?_
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 256#usize 0#i64) fun x _ => rfl)
    exact spec_mono (alloc.vec.from_elem_spec _ _ width e) fun v h => by rw [h.1, hw]
  refine spec_bind (wiped_spec _ _) fun s0 e0 => spec_bind (zeros_eq _) fun o ho => spec_bind (wiped_spec _ _) fun o0 e1 => ?_
  subst e0 e1
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec (Array I64 256#usize) => s.val.length = n ∧ ∀ l : Fin n, ∀ k : Fin 256,
    (0 ≤ wideAt s.val[l.val]! k ∧ wideAt s.val[l.val]! k ≤ ρ.m * 8380416 ^ 2) ∧ (wideAt s.val[l.val]! k : Fq) = ∑ a, F a l k) ?_ fun s ⟨ls, hs⟩ => ?_
  · unfold content.mix_loop0
    refine index_loop _ (fun j (s : alloc.vec.Vec (Array I64 256#usize)) => s.val.length = n ∧ ∀ l : Fin n, ∀ k : Fin 256,
      (0 ≤ wideAt s.val[l.val]! k ∧ wideAt s.val[l.val]! k ≤ j * 8380416 ^ 2) ∧ (wideAt s.val[l.val]! k : Fq) = ∑ a with a.val < j, F a l k)
      _ _ _ _ (by simp) ⟨by simp [hz], fun l k => ?init⟩ ?_ ?_
    case init =>
      have : wideAt s0.val[l.val]! k = 0 := by
        rw [hz, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos l.isLt, wideAt, Option.getD_some, Steer.repeat_get _ _ k.isLt]; rfl
      rw [this]; simp
    · rintro i it it' s hi e ⟨ls, hs⟩
      have hi' : i.val < ρ.m := by simpa [hd.1] using hi
      unfold content.mix_loop0.body
      simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (slice_index d i (hd.1 ▸ hi')) fun a ha => spec_bind (widened_spec a) fun b hb => spec_bind (ntt_hat b) fun t ht => ?_
      have m1 : n * (i.val + 1) ≤ n * ρ.m := Nat.mul_le_mul_left _ hi'
      have m2 : n * ρ.m ≤ 8 * 48 := Nat.mul_le_mul hn m48
      have m3 : n * (i.val + 1) = n * i.val + n := by ring
      refine spec_bind (Usize.mul_spec (by rw [hw]; scalar_tac)) fun j hj => spec_bind (Usize.add_spec (by scalar_tac)) fun i1 h1 =>
        spec_bind (Usize.mul_spec (by rw [hw, h1]; scalar_tac)) fun j2 hj2 => ?_
      replace h1 : i1.val = i.val + 1 := h1
      rw [hw] at hj hj2; rw [h1] at hj2
      have := hc.1
      step as ⟨c, hc1, hc2⟩
      have lc : c.val.length = n := by simp only [Slice.length] at hc2; omega
      have ec (l : Fin n) : c.val[l.val]! = cols.val[n * i.val + l.val]! := by
        rw [hc1, Steer.slice_get _ _ _ _ (by have := l.isLt; omega) (by rw [hc.1]; omega), hj]
      have hat (l : Fin n) := ec l ▸ hc.2 ⟨i.val, hi'⟩ l hi'
      have sm : (i.val : ℤ) * 8380416 ^ 2 ≤ 48 * 8380416 ^ 2 := by gcongr; exact_mod_cast (by omega : i.val ≤ 48)
      refine spec_bind (add_products_spec t c s.slice (by rw [lc]; exact ls.symm) ht.1 (fun l hl => (hat ⟨l, lc ▸ hl⟩).1) fun l hl k hk => ?_)
        fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, r1.trans ls, fun l k => ?_⟩
      · have := (hs ⟨l, ls ▸ hl⟩ ⟨k, hk⟩).1
        exact ⟨this.1, this.2.trans_lt (by omega)⟩
      · have e := r2 l (by show _ < s.val.length; rw [ls]; exact l.isLt) k k.isLt
        have b1 := ht.1 k k.isLt; have b2 := (hat l).1 k k.isLt
        rw [q_int] at b1 b2
        have h0 := (hs l k).1
        change wideAt r.val[l.val]! k = wideAt s.val[l.val]! k + _ at e
        refine ⟨?_, ?_, ?_⟩
        · show 0 ≤ wideAt r.val[l.val]! k; rw [e]; have := mul_nonneg b1.1 b2.1; omega
        · show wideAt r.val[l.val]! k ≤ _; rw [e]; push_cast; nlinarith
        · show (wideAt r.val[l.val]! k : Fq) = _
          rw [e, sum_upto _ hi', ← (hs l k).2]; push_cast
          rw [ht.2, (hat l).2, show (fun k : Fin 256 => ((co1 b k : ℤ) : Fq)) = fun k => (u.poly ⟨i.val, hi'⟩ k : Fq) from
            funext fun k => by rw [hb k k.isLt, ha, hd.2 ⟨i.val, hi'⟩ k]]; rfl
    · rintro it it' s e ⟨ls, hs⟩
      unfold content.mix_loop0.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ls, fun l k => ?_⟩
      have := hs l k
      rwa [show (Slice.len d).val = ρ.m by simp [hd.1], filter_true_of_mem fun a _ => a.isLt] at this
  unfold content.mix_loop1
  refine index_loop _ (fun j (x : alloc.vec.Vec (Array I64 256#usize) × alloc.vec.Vec Poly) => x.1 = s ∧ x.2.val.length = n ∧ ∀ l : Fin n, l.val < j →
    In1 0 q x.2.val[l.val]! ∧ ∀ k : Fin 256, (co1 x.2.val[l.val]! k : Fq) = mix u v (finProdFinEquiv (l, k))) _ _ _ _ (by simp)
    ⟨rfl, by simp [ho, hw], by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, x⟩ hi e ⟨rfl, lx, hx⟩
    have hi' : i.val < n := hw ▸ hi
    unfold content.mix_loop1.body
    simp only [e, bind_tc_ok] at lx hx ⊢
    have sm : (ρ.m : ℤ) * 8380416 ^ 2 ≤ 48 * 8380416 ^ 2 := by gcongr; exact_mod_cast m48
    refine spec_bind (vec_index _ i (ls ▸ hi')) fun a ha => spec_bind (settle_spec a fun k hk => ?_) fun b hb =>
      spec_bind (Steer.vec_put x i (by omega)) ?_
    · have := (hs ⟨i.val, hi'⟩ ⟨k, hk⟩).1
      rw [ha]; exact ⟨this.1, this.2.trans_lt (by omega)⟩
    rintro ⟨_, back⟩ ⟨-, hb'⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [hb', lx], fun l hl => ?_⟩
    dsimp only
    rw [hb', get_set _ _ _ _ (by omega)]
    split_ifs with c
    · obtain rfl : l = ⟨i.val, hi'⟩ := Fin.ext c
      refine ⟨hb.1, fun k => ?_⟩
      rw [hb.2, show (fun j : Fin 256 => ((wideAt a j : ℤ) : Fq)) = ∑ a, F a ⟨i.val, hi'⟩ from
        funext fun j => by rw [ha, (hs ⟨i.val, hi'⟩ j).2, Finset.sum_apply]]
      have : Fips204.Ntt.intt (∑ a, F a ⟨i.val, hi'⟩) = ∑ a, ringMul (fun k => (u.poly a k : Fq)) (v a) ⟨i.val, hi'⟩ :=
        Fips204.Ntt.intt_eq (by rw [Fips204.ntt_sum]; exact sum_congr rfl fun a _ => by rw [Fips204.Ntt.carries]; rfl)
      rw [this, mix, Finset.sum_apply, Finset.sum_apply]
      refine sum_congr rfl fun a _ => ?_
      have := finProdFinEquiv.symm_apply_apply ((⟨i.val, hi'⟩ : Fin n), k)
      simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at this
      rw [scale, this.1, this.2]
    · exact hx l (by omega)
  · rintro it it' ⟨_, x⟩ e ⟨rfl, lx, hx⟩
    unfold content.mix_loop1.body
    simp only [e, bind_tc_ok] at lx hx ⊢
    refine (spec_ok _).2 ⟨_, rfl, lx, fun a ha => ?_, funext fun p => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_get ha
      exact (hx ⟨l, lx ▸ hl⟩ (by show l < _; omega)).1
    · rw [← finProdFinEquiv.apply_symm_apply p, ← (hx _ (by rw [hw]; exact Fin.isLt _)).2, ← vq_at]
end Rime.Mldsa87.StampedTie
