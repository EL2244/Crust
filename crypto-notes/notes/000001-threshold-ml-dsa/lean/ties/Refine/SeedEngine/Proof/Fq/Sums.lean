import Refine.SeedEngine.Proof.Fq.Ring
/-! # Products in F, summed before their reduction -/
noncomputable section
namespace Refine.SeedEngine.Proof.Residue
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset
open Refine.Mldsa (Gives read)

/-- A sum before its reduction holds y, and its first eleven words are at most B. -/
def _root_.Refine.SeedEngine.Proof.IsSum
    (s : fq.Sum) (B : ℕ) (y : F) : Prop := (∀ x ∈ s.val.take 11, x.val ≤ B) ∧ fOf (nats (s.val.take 11)) = y
/-- w is the form of b that products read. -/
def _root_.Refine.SeedEngine.Proof.IsWrapped (w : fq.Wrapped) (b : fq.F) : Prop :=
  Red b.val ∧ (∀ i < 10, (w.val[i]!).val = 2 * (b.val[i + 1]!).val) ∧ (∀ i < 11, (w.val[10 + i]!).val = (b.val[i]!).val)

theorem isSum_iff {s : fq.Sum} {B y} :
    IsSum s B y ↔ (∀ k < 11, (s.val[k]!).val ≤ B) ∧ ∑ k ∈ range 11, ((s.val[k]!).val : F) * genF ^ k = y := by
  have hl : s.val.length = 12 := s.property
  have g : ∀ k < 11, (s.val.take 11)[k]! = s.val[k]! := fun k hk => by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  refine and_congr ⟨fun h k hk => ?_, fun h x hx => ?_⟩ ?_
  · rw [← g k hk, getElem!_pos _ _ (by simp; omega)]; exact h _ (List.getElem_mem _)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < 11 := by simp at hk; omega
    have := h k hk'
    rwa [← g k hk', getElem!_pos (s.val.take 11) k hk] at this
  · refine Eq.congr_left ?_
    rw [fOf_eq, nats_length, List.length_take, hl]
    exact sum_congr rfl fun k hk => by rw [nats_get, g k (mem_range.1 hk)]
theorem _root_.Refine.SeedEngine.Proof.IsSum.mono
    {s B B' y} (h : IsSum s B y) (hB : B ≤ B') : IsSum s B' y := ⟨fun x hx => (h.1 x hx).trans hB, h.2⟩
theorem defaultSum_eq : fq.Sum.Insts.CoreDefaultDefault.default = ok (Array.repeat 12#usize 0#u64) := by
  simp [fq.Sum.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]; rfl
theorem defaultWrapped_eq : fq.Wrapped.Insts.CoreDefaultDefault.default = ok (Array.repeat 24#usize 0#u64) := by
  simp [fq.Wrapped.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]; rfl
@[step] theorem _root_.Refine.SeedEngine.Proof.defaultSum_spec
    : fq.Sum.Insts.CoreDefaultDefault.default ⦃ r => IsSum r 0 0 ⦄ := by
  rw [defaultSum_eq, spec_ok, isSum_iff]
  simp only [Array.repeat_val, replicate_zero (z := 0#u64) rfl]
  simp
@[step] theorem _root_.Refine.SeedEngine.Proof.defaultWrapped_spec
    : fq.Wrapped.Insts.CoreDefaultDefault.default ⦃ r => IsWrapped r fq.F.ZERO ⦄ := by
  rw [defaultWrapped_eq, spec_ok]
  refine ⟨isF_zero.1, ?_⟩
  simp only [Array.repeat_val, zero_val, replicate_zero (z := 0#u64) rfl, replicate_zero (z := 0#u32) rfl]
  simp
@[step] theorem _root_.Refine.SeedEngine.Proof.wrapped_spec
    (b : fq.F) (h : Red b.val) : fq.F.wrapped b ⦃ r => IsWrapped r b ⦄ := by
  unfold fq.F.wrapped fq.F.wrapped_loop0 fq.F.wrapped_loop1
  have d := degree_val
  rw [defaultWrapped_eq, bind_tc_ok]
  step as ⟨n, en⟩
  have en : n.val = 10 := by omega
  refine spec_bind (fill_with _ (fun x => (b, x)) (fun x => (b, x)) (fun i (v : U64) => v.val = 2 * (b.val[i + 1]!).val) 0 _ _
    (by simp [en]) ?_ ?_) ?_
  · intro i it it' x hi e
    simp only [fq.F.wrapped_loop0.body, e, lift, bind_tc_ok]
    step as ⟨j, ej⟩
    refine spec_bind (at_spec b j (by show _ < 11; omega)) fun u eu => ?_
    have hu : u.val < 8380417 := eu ▸ red_get h _
    step as ⟨v, ev, _⟩
    step as ⟨y, ey⟩
    refine ⟨i, v, by simp, ?_, by rw [ey]⟩
    rw [ev, ← ej, ← eu, Nat.shiftLeft_eq, U64.size, U64.numBits]
    simp; omega
  · intro it it' x e
    simp [fq.F.wrapped_loop0.body, e]
  · rintro _ ⟨x, rfl, h1, -⟩
    refine spec_mono (fill_with _ (fun x => (b, x)) id (fun i (v : U64) => v.val = (b.val[i]!).val) 10 _ _
      (by simp [d]) ?_ ?_) ?_
    · intro i it it' x hi e
      simp only [fq.F.wrapped_loop1.body, e, lift, bind_tc_ok]
      refine spec_bind (at_spec b i (by show _ < 11; omega)) fun u eu => ?_
      step as ⟨j, ej⟩
      step as ⟨k, ek⟩
      step as ⟨y, ey⟩
      exact ⟨k, UScalar.cast .U64 u, by omega, by rw [← eu]; simp, by rw [ey]⟩
    · intro it it' x e
      simp [fq.F.wrapped_loop1.body, e]
    · rintro _ ⟨y, rfl, h2, h3⟩
      refine ⟨h, fun i hi => ?_, fun i hi => h2 i (by omega)⟩
      rw [h3 i (.inl hi)]; simpa using h1 i (by omega)

/-- The wrapped form, read from place 10 - i on, is the product with X^i. -/
theorem shifted (c b : ℕ → F) (h1 : ∀ t < 10, c t = 2 * b (t + 1)) (h2 : ∀ t < 11, c (10 + t) = b t) (i : ℕ) (hi : i < 11) :
    ∑ k ∈ range 11, c (10 - i + k) * genF ^ k = genF ^ i * ∑ k ∈ range 11, b k * genF ^ k := by
  induction i with
  | zero => rw [pow_zero, one_mul]; exact sum_congr rfl fun k hk => by rw [Nat.sub_zero, h2 k (mem_range.1 hk)]
  | succ i ih =>
    have ih := ih (by omega)
    have e1 : ∑ k ∈ range 11, c (10 - i + k) * genF ^ k =
      ∑ k ∈ range 10, c (10 - i + k) * genF ^ k + c (10 - i + 10) * genF ^ 10 := sum_range_succ _ 10
    have e2 : ∑ k ∈ range 11, c (10 - (i + 1) + k) * genF ^ k =
      ∑ k ∈ range 10, c (10 - (i + 1) + (k + 1)) * genF ^ (k + 1) + c (10 - (i + 1) + 0) * genF ^ 0 := sum_range_succ' _ 10
    have e3 : ∑ k ∈ range 10, c (10 - (i + 1) + (k + 1)) * genF ^ (k + 1) = genF * ∑ k ∈ range 10, c (10 - i + k) * genF ^ k := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      rw [show 10 - (i + 1) + (k + 1) = 10 - i + k by omega]; ring
    have e4 : c (10 - (i + 1) + 0) = 2 * b (10 - i) := by rw [h1 _ (by omega)]; congr 2; omega
    have e5 : c (10 - i + 10) = b (10 - i) := by rw [add_comm, h2 _ (by omega)]
    rw [e4, e3] at e2; rw [e5] at e1
    linear_combination e2 + genF * ih - genF * e1 - b (10 - i) * genF_pow
theorem add_mul_word (s x y : U64) (h : s.val + x.val * y.val < 2 ^ 64) :
    (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul x y)).val = s.val + x.val * y.val := by
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64,
    Nat.mod_eq_of_lt (a := x.val * y.val) (by omega), Nat.mod_eq_of_lt (by omega)]
theorem add_shifted_spec {B y b} (s : fq.Sum) (a : U32) (i : Usize) (w : fq.Wrapped) (hs : IsSum s B y) (ha : a.val < q)
    (hi : i.val < 11) (hw : IsWrapped w b) (hB : B + 2 ^ 47 < 2 ^ 64) :
    fq.Sum.add_shifted s a i w ⦃ r => IsSum r (B + 2 ^ 47) (y + (a.val : F) * genF ^ i.val * elF b) ⦄ := by
  unfold fq.Sum.add_shifted fq.Sum.add_shifted_loop
  have d := degree_val
  obtain ⟨s1, s2⟩ := isSum_iff.1 hs
  have small : ∀ t < 21, (w.val[t]!).val < 2 ^ 24 := fun t ht => by
    by_cases c : t < 10
    · have : _ < 8380417 := red_get hw.1 (t + 1)
      rw [hw.2.1 t c]; omega
    · have : _ < 8380417 := red_get hw.1 (t - 10)
      have e := hw.2.2 (t - 10) (by omega)
      rw [show 10 + (t - 10) = t by omega] at e; omega
  have prod : ∀ t < 21, a.val * (w.val[t]!).val ≤ 2 ^ 47 := fun t ht =>
    (Nat.mul_le_mul (show a.val ≤ 2 ^ 23 from ha.le.trans (by decide)) (small t ht).le).trans (by norm_num)
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨v, ev, lv⟩
  have lv : v.val.length = 12 := by have : v.val.length = _ := lv; omega
  have hv : ∀ k < 12, v.val[k]! = w.val[10 - i.val + k]! := fun k hk => by
    rw [ev, to_slice_val, show 10 - i.val = i2.val by omega, List.getElem!_slice _ _ _ _ (by have : w.val.length = 24 := w.property; omega)]
  refine spec_mono (fill_loop _ (fun k (x : U64) => k < 11 → x.val = (s.val[k]!).val + a.val * (w.val[10 - i.val + k]!).val) _ _ s
    (by simp) (by simp) ?_ ?_) ?_
  · intro k it it' x _ hk e _ rest
    have hk : k.val < 12 := hk
    simp only [fq.Sum.add_shifted_loop.body, e, lift, bind_tc_ok]
    refine spec_bind (at_spec x k hk) fun u eu => spec_bind (slice_at_spec v k (by omega)) fun t et => ?_
    step as ⟨z, ez⟩
    refine ⟨_, fun h => ?_, by rw [ez]⟩
    rw [rest _ (.inr le_rfl)] at eu
    rw [hv _ hk] at et
    have := s1 _ h
    have p := prod (10 - i.val + k.val) (by omega)
    have t1 := small (10 - i.val + k.val) (by omega)
    rw [← et] at p t1 ⊢
    rw [← eu] at this ⊢
    have c1 : (UScalar.cast .U64 a).val = a.val := by simp
    have c2 : (UScalar.cast .U64 (UScalar.cast .U32 t)).val = t.val := by
      rw [UScalar.cast_val_eq, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
    rw [add_mul_word _ _ _ (by rw [c1, c2]; omega), c1, c2]
  · intro it it' x e
    simp [fq.Sum.add_shifted_loop.body, e]
  · rintro r ⟨h, -⟩
    have h : ∀ k < 11, (r.val[k]!).val = _ := fun k hk => h k (by simp) (by show _ < 12; omega) hk
    refine isSum_iff.2 ⟨fun k hk => ?_, ?_⟩
    · rw [h k hk]; exact Nat.add_le_add (s1 k hk) (prod _ (by omega))
    · rw [← s2, mul_assoc, elF_eq, ← shifted (fun t => ((w.val[t]!).val : F)) (fun t => ((b.val[t]!).val : F))
        (fun t ht => by rw [hw.2.1 t ht]; simp) (fun t ht => by rw [hw.2.2 t ht]) _ hi, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]; push_cast; ring

/-- The first n of the terms c are added. -/
def Added (B : ℕ) (y : F) (c : ℕ → F) (n : ℕ) (s : fq.Sum) : Prop := IsSum s (B + n * 2 ^ 47) (y + ∑ m ∈ range n, c m)
theorem Added.next {B y c n b s} (hs : Added B y c n s) {a : U32} {i : Usize} {w : fq.Wrapped} (ha : a.val < q) (hi : i.val < 11)
    (hw : IsWrapped w b) (hB : B + (n + 1) * 2 ^ 47 < 2 ^ 64) (hc : c n = (a.val : F) * genF ^ i.val * elF b) :
    fq.Sum.add_shifted s a i w ⦃ Added B y c (n + 1) ⦄ := by
  refine spec_mono (add_shifted_spec s a i w hs ha hi hw (by omega)) fun r hr => ?_
  rw [Added, sum_range_succ, hc, ← add_assoc, add_mul, one_mul, ← add_assoc]; exact hr
theorem _root_.Refine.SeedEngine.Proof.add_productF_spec
    {B y b} (s : fq.Sum) (a : fq.F) (w : fq.Wrapped) (hs : IsSum s B y) (ha : Red a.val) (hw : IsWrapped w b)
    (hB : B + 11 * 2 ^ 47 < 2 ^ 64) : fq.Sum.add_product s a w ⦃ r => IsSum r (B + 11 * 2 ^ 47) (y + elF a * elF b) ⦄ := by
  have next : ∀ {n s} (k : Usize) {u}, Added B y (fun m => ((a.val[m]!).val : F) * genF ^ m * elF b) n s → u = a.val[k.val]! →
      k.val = n → n < 11 → fq.Sum.add_shifted s u k w ⦃ Added B y (fun m => ((a.val[m]!).val : F) * genF ^ m * elF b) (n + 1) ⦄ := by
    rintro n s k u h rfl rfl hn
    exact h.next (red_get ha _) hn hw ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) B).trans_lt hB) rfl
  have h : Added B y (fun m => ((a.val[m]!).val : F) * genF ^ m * elF b) 0 s := by simpa [Added] using hs
  unfold fq.Sum.add_product
  iterate 10 refine spec_bind (at_spec a _ (by simp)) fun _ e => spec_bind (next _ h e (by simp) (by omega)) fun _ h => ?_
  refine spec_bind (at_spec a _ (by simp)) fun _ e => spec_mono (next _ h e (by simp) (by omega)) fun _ h => ?_
  rw [elF_eq a, sum_mul]; exact h
theorem _root_.Refine.SeedEngine.Proof.add_column_spec
    {B y} (s : fq.Sum) (a : Array U32 8#usize) (i : Usize) (w : Array fq.Wrapped 8#usize) (b : ℕ → fq.F)
    (hs : IsSum s B y) (ha : Red a.val) (hi : i.val < 11) (hw : ∀ m < 8, IsWrapped w.val[m]! (b m)) (hB : B + 8 * 2 ^ 47 < 2 ^ 64) :
    fq.Sum.add_column s a i w ⦃ r => IsSum r (B + 8 * 2 ^ 47)
      (y + ∑ m ∈ Finset.range 8, inF (res a.val[m]!) * genF ^ i.val * elF (b m)) ⦄ := by
  have next : ∀ {n s} (k : Usize) {u v}, Added B y (fun m => inF (res a.val[m]!) * genF ^ i.val * elF (b m)) n s → u = a.val[k.val]! →
      v = w.val[k.val]! → k.val = n → n < 8 →
      fq.Sum.add_shifted s u i v ⦃ Added B y (fun m => inF (res a.val[m]!) * genF ^ i.val * elF (b m)) (n + 1) ⦄ := by
    rintro n s k u v h rfl rfl rfl hn
    exact h.next (red_get ha _) hi (hw _ hn) ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) B).trans_lt hB) (by rw [inF_res])
  have h : Added B y (fun m => inF (res a.val[m]!) * genF ^ i.val * elF (b m)) 0 s := by simpa [Added] using hs
  unfold fq.Sum.add_column
  iterate 7
    refine spec_bind (at_spec a _ (by simp)) fun _ e => spec_bind (at_spec w _ (by simp)) fun _ e' =>
      spec_bind (next _ h e e' (by simp) (by omega)) fun _ h => ?_
  exact spec_bind (at_spec a _ (by simp)) fun _ e => spec_bind (at_spec w _ (by simp)) fun _ e' => next _ h e e' (by simp) (by omega)

theorem add_row_spec {B y} (s : fq.Sum) (a : Slice fq.F) (b : Slice U32) (i : Usize) (hs : IsSum s B y) (ha : RedF a.val)
    (hb : Red b.val) (hi : i.val < a.val.length) (hi' : i.val < b.val.length) (hB : B + 2 ^ 46 < 2 ^ 64) :
    fq.Sum.add_scaled_loop0_loop0 { start := 0#usize, «end» := fq.DEGREE } s a b i ⦃ r =>
      IsSum r (B + 2 ^ 46) (y + elF a.val[i.val]! * (b.val[i.val]!).val) ⦄ := by
  unfold fq.Sum.add_scaled_loop0_loop0
  have d := degree_val
  obtain ⟨s1, s2⟩ := isSum_iff.1 hs
  have prod : ∀ t : ℕ, ((a.val[i.val]!).val[t]!).val * (b.val[i.val]!).val ≤ 2 ^ 46 := fun t =>
    (Nat.mul_le_mul (show _ ≤ 2 ^ 23 from (red_get (redF_get ha hi) t).le.trans (by decide))
      (show _ ≤ 2 ^ 23 from (red_get hb _).le.trans (by decide))).trans (by norm_num)
  refine spec_mono (fill_loop _ (fun k (x : U64) => x.val = (s.val[k]!).val + ((a.val[i.val]!).val[k]!).val * (b.val[i.val]!).val)
    _ _ s (by simp) (by simp [d]) ?_ ?_) ?_
  · intro k it it' x _ hk e _ rest
    rw [d] at hk
    simp only [fq.Sum.add_scaled_loop0_loop0.body, e, lift, bind_tc_ok]
    refine spec_bind (at_spec x k (by show _ < 12; omega)) fun u eu => spec_bind (slice_at_spec a i hi) fun f ef =>
      spec_bind (at_spec f k hk) fun t et => spec_bind (slice_at_spec b i hi') fun c ec => ?_
    step as ⟨z, ez⟩
    refine ⟨_, ?_, by rw [ez]⟩
    rw [rest _ (.inr le_rfl)] at eu
    have := s1 _ hk
    have p := prod k.val
    rw [← ef, ← et, ← ec] at p ⊢
    rw [← eu] at this ⊢
    have c1 : (UScalar.cast .U64 t).val = t.val := by simp
    have c2 : (UScalar.cast .U64 c).val = c.val := by simp
    rw [add_mul_word _ _ _ (by rw [c1, c2]; omega), c1, c2]
  · intro it it' x e
    simp [fq.Sum.add_scaled_loop0_loop0.body, e]
  · rintro r ⟨h, -⟩
    have h : ∀ k < 11, (r.val[k]!).val = _ := fun k hk => h k (by simp) (by omega)
    refine isSum_iff.2 ⟨fun k hk => ?_, ?_⟩
    · rw [h k hk]; exact Nat.add_le_add (s1 k hk) (prod _)
    · rw [← s2, elF_eq, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]; push_cast; ring
theorem _root_.Refine.SeedEngine.Proof.add_scaledF_spec
    {B y} (s : fq.Sum) (a : Slice fq.F) (b : Slice U32) (hs : IsSum s B y) (ha : RedF a.val) (hb : Red b.val)
    (hl : a.val.length ≤ b.val.length) (hB : B + a.val.length * 2 ^ 46 < 2 ^ 64) : fq.Sum.add_scaled s a b ⦃ r =>
      IsSum r (B + a.val.length * 2 ^ 46) (y + dot (elsF a.val) (b.val.map fun x => inF (res x))) ⦄ := by
  unfold fq.Sum.add_scaled fq.Sum.add_scaled_loop0
  refine index_loop _ (fun k t => IsSum t (B + k * 2 ^ 46) (y + ∑ m ∈ range k, elF a.val[m]! * (b.val[m]!).val)) _ _ _ _
    (by simp) (by simpa using hs) ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < a.val.length := hi
    simp only [fq.Sum.add_scaled_loop0.body, e, bind_tc_ok]
    refine spec_bind (add_row_spec t a b i ht ha hb hi (by omega) (by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [sum_range_succ, ← add_assoc, add_mul, one_mul, ← add_assoc]; exact hr
  · intro it it' t e ht
    simp only [fq.Sum.add_scaled_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [dot_eq _ _ (n := a.val.length) (by simp [elsF, hl]), sum_congr rfl (g := fun m => elF a.val[m]! * (b.val[m]!).val)]
    · exact ht
    · intro m hm
      have hm := mem_range.1 hm
      have hm' : m < b.val.length := by omega
      simp [elsF, hm, hm', inF_res]
theorem _root_.Refine.SeedEngine.Proof.reduceF_spec {B y} (s : fq.Sum) (hs : IsSum s B y) : fq.Sum.reduce s ⦃ r => IsF r y ⦄ := by
  unfold fq.Sum.reduce fq.Sum.reduce_loop
  refine spec_bind (fill_with _ (fun x => (s, x)) id (fun i v => IsQ v ((s.val[i]!).val : Fq)) 0 _ _ (by simp [degree_val]) ?_ ?_) ?_
  · intro i it it' x hi e
    rw [degree_val] at hi
    simp only [fq.Sum.reduce_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec s i (by show _ < 12; omega)) fun u eu => ?_
    step as ⟨v, ev⟩
    step as ⟨z, ez⟩
    exact ⟨i, v, by simp, ⟨ev ▸ Nat.mod_lt _ (by decide), by rw [res, ev, ZMod.natCast_mod, eu]⟩, by rw [ez]⟩
  · intro it it' x e
    simp [fq.Sum.reduce_loop.body, e]
  · rintro _ ⟨x, rfl, h, -⟩
    refine (spec_ok _).2 (isF_filled h ?_)
    simp only [inF_nat]
    exact (isSum_iff.1 hs).2
@[step] theorem _root_.Refine.SeedEngine.Proof.timesF_spec
    (a b : fq.F) (ha : Red a.val) (hb : Red b.val) : fq.F.times a b ⦃ r => IsF r (elF a * elF b) ⦄ := by
  unfold fq.F.times
  refine spec_bind defaultSum_spec fun s hs => spec_bind (wrapped_spec b hb) fun w hw =>
    spec_bind (add_productF_spec s a w hs ha hw (by norm_num)) fun t ht => ?_
  rw [zero_add (elF a * elF b)] at ht
  exact reduceF_spec t ht

end Refine.SeedEngine.Proof.Residue
