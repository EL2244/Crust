import Refine.Nunatak.Proof.Check.Base
/-! # The plan, draws, messages and coins -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before least_spec
  before_pos width_pos before_succ le_mul_blocks)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
theorem open_vec {T : Type} (v : alloc.vec.Vec T) :
    Std.lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ x, (back x).val = x.val ⦄ :=
  (WP.spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem least_le {e m L : ℕ} (a : 1 ≤ L) (b : m ≤ L ^ (e + 1)) : least e m ≤ L := Nat.sInf_le ⟨a, b⟩
theorem before_le {n : ℕ} (h : n ≤ 2 ^ 24) : ∀ k, 1 ≤ k → k ≤ 4 → before n k ≤ 64 ^ (5 - k)
  | 0, a, _ => by omega
  | 1, _, _ => by simp only [before, if_true]; omega
  | k + 2, _, b => by
    have ih := before_le h (k + 1) (by omega) (by omega)
    have w : width n (k + 1) ≤ 64 := least_le (by norm_num) (by rwa [show 4 - (k + 1) + 1 = 5 - (k + 1) by omega])
    have p := width_pos n (k + 1)
    have s : before n (k + 1) ≤ width n (k + 1) ^ (4 - (k + 1) + 1) := (least_spec _ _).2
    rw [before_succ n (k + 1) (by omega), show 5 - (k + 2) = 4 - (k + 1) by omega]
    refine le_trans ?_ (Nat.pow_le_pow_left w _)
    rw [pow_succ, mul_comm] at s
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).2 (by rw [Nat.succ_mul, mul_comm]; omega))
theorem width_le {n : ℕ} (h : n ≤ 2 ^ 24) {k : ℕ} (a : 1 ≤ k) (b : k ≤ 4) : width n k ≤ 64 := least_le (by norm_num)
  (by rw [show 4 - k + 1 = 5 - k by omega]; exact before_le h k a b)
theorem fits {n : ℕ} (h : n ≤ 2 ^ 24) : Nunatak.Engine.Check.Fits n := fun k hk => by
  have := width_le h (mem_Icc.1 hk).1 (mem_Icc.1 hk).2
  omega
theorem stride_le {n : ℕ} (h : n ≤ 2 ^ 24) : n ≤ stride n ∧ stride n ≤ 2 ^ 25 := by
  have w := width_le h (k := 1) le_rfl (by norm_num)
  refine ⟨le_mul_blocks n _ (width_pos n 1), ?_⟩
  have := Nat.mul_div_le (max n 1 + width n 1 - 1) (width n 1)
  unfold stride blocks
  omega
theorem reaches_spec (l r m : Usize) (pos : 1 ≤ l.val) (hl : l.val ≤ 64) (hm : m.val ≤ 2 ^ 24) :
    nunatak.proof.reaches l r m ⦃ b => (b = true ↔ m.val ≤ l.val ^ r.val) ⦄ := by
  have loop : nunatak.proof.reaches_loop ⟨0#usize, r⟩ l m 1#usize ⦃ p => (m.val ≤ p.val ↔ m.val ≤ l.val ^ r.val) ⦄ := by
    unfold nunatak.proof.reaches_loop
    refine index_loop _ (fun k (p : Usize) => p.val = l.val ^ k ∨ m.val ≤ p.val ∧ m.val ≤ l.val ^ k) _ _ _ _ (by simp)
      (.inl (by simp)) ?_ ?_
    · intro i it it' p _ e h
      have up : l.val ^ i.val ≤ l.val ^ (i.val + 1) := Nat.pow_le_pow_right pos (by omega)
      simp only [nunatak.proof.reaches_loop.body, e, bind_tc_ok]
      split
      · rename_i c
        have c : p.val < m.val := c
        have : p.val * l.val ≤ 2 ^ 24 * 64 := Nat.mul_le_mul (by omega) hl
        have := usize_big
        step as ⟨q, hq⟩
        exact ⟨_, rfl, .inl (by rw [hq, pow_succ]; congr 1; omega)⟩
      · rename_i c
        have c : ¬ p.val < m.val := c
        exact .ret ⟨_, rfl, .inr (by omega)⟩
    · intro it it' p e h
      simp only [nunatak.proof.reaches_loop.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, by omega⟩
  unfold nunatak.proof.reaches
  step with loop as ⟨p, hp⟩
  simpa using hp
theorem least_loop (m left : Usize) (e : ℕ) (he : left.val = e + 1) (hm : m.val ≤ 2 ^ 24) (top : m.val ≤ 64 ^ (e + 1)) :
    nunatak.proof.plan_loop0_loop0 m left 1#usize ⦃ l => l.val = least e m.val ⦄ := by
  have w : least e m.val ≤ 64 := least_le (by norm_num) top
  unfold nunatak.proof.plan_loop0_loop0
  refine loop.spec_decr_nat (fun l : Usize => 64 - l.val) (fun l => 1 ≤ l.val ∧ l.val ≤ least e m.val) _ _ _ ?_
    ⟨by simp, (least_spec _ _).1⟩
  rintro l ⟨a, b⟩
  unfold nunatak.proof.plan_loop0_loop0.body
  step with reaches_spec as ⟨c, hc⟩
  split
  · rename_i x
    exact .ret (le_antisymm b (least_le a (he ▸ hc.1 x)))
  · rename_i x
    have : l.val ≠ least e m.val := fun y => x (hc.2 (by rw [he, y]; exact (least_spec _ _).2))
    step as ⟨l', hl'⟩
    exact ⟨by omega, by omega, by omega⟩
theorem plan_spec (n : Usize) (h : n.val ≤ 2 ^ 24) : nunatak.proof.plan n ⦃ l => nats l.val = widths n.val ⦄ := by
  have loop (o : alloc.vec.Vec Usize) (m b : Usize) (ho : o.val = []) (hm : m.val = before n.val 1) (hb : b.val = 4) :
      nunatak.proof.plan_loop0 ⟨0#usize, b⟩ o m ⦃ l => nats l.val = widths n.val ⦄ := by
    unfold nunatak.proof.plan_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec Usize × Usize) =>
      nats s.1.val = (List.range k).map (fun j => width n.val (j + 1)) ∧ s.2.val = before n.val (k + 1)) _ _ _ (o, m)
      (by simp) ⟨by simp [ho, nats], hm⟩ ?_ ?_
    · rintro i it it' ⟨o, m⟩ hi e ⟨h₁, h₂⟩
      dsimp only at h₁ h₂
      have top := before_le h (i.val + 1) (by omega) (by omega)
      have top' : 64 ^ (5 - (i.val + 1)) ≤ 64 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have len : o.val.length = i.val := by simpa using congrArg List.length h₁
      simp only [nunatak.proof.plan_loop0.body, e, bind_tc_ok, global_simps]
      step as ⟨i1, hi1⟩
      step as ⟨left, hleft⟩
      have inner := least_loop m left (4 - (i.val + 1)) (by omega) (by omega)
        (by rw [show 4 - (i.val + 1) + 1 = 5 - (i.val + 1) by omega]; omega)
      step with inner as ⟨l, hl⟩
      have hw : l.val = width n.val (i.val + 1) := by rw [hl, h₂]; rfl
      have := width_pos n.val (i.val + 1)
      step as ⟨o', ho'⟩
      step as ⟨m', hm'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [ho', nats_append, h₁, List.range_succ, List.map_append]; simp [nats, hw]
      · dsimp only; rw [hm', h₂, hw, before_succ n.val (i.val + 1) (by omega)]
    · rintro it it' ⟨o, m⟩ e ⟨h₁, -⟩
      simp only [nunatak.proof.plan_loop0.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, by rw [h₁, hb]; rfl⟩
  unfold nunatak.proof.plan
  simp only [global_simps]
  step as ⟨i, hi⟩
  split
  · rename_i z
    simp only [bind_tc_ok]
    step as ⟨b, hb⟩
    exact loop _ _ _ rfl (by simp [before, z]) (by omega)
  · rename_i z
    have : n.val ≠ 0 := fun y => z (UScalar.eq_of_val_eq y)
    simp only [bind_tc_ok]
    step as ⟨b, hb⟩
    exact loop _ _ _ rfl (by simp only [before, if_true]; omega) (by omega)
theorem sent_spec (n : Usize) (h : n.val ≤ 2 ^ 24) :
    nunatak.proof.sent n ⦃ l => nats l.val = (List.range 5).map (count n.val) ⦄ := by
  have w (k : ℕ) (a : 1 ≤ k) (b : k ≤ 4) : 1 ≤ width n.val k ∧ width n.val k ≤ 64 := ⟨width_pos _ _, width_le h a b⟩
  have at' (p : alloc.vec.Vec Usize) (hp : nats p.val = widths n.val) (i : Usize) (hi : i.val < 4) :
      p.index_usize i ⦃ x => x.val = width n.val (i.val + 1) ⦄ := by
    have len : p.val.length = 4 := by simpa [widths] using congrArg List.length hp
    step as ⟨x, hx⟩
    have := congrArg (·[i.val]?) hp
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (len ▸ hi : i.val < p.val.length), Option.map_some, ← hx] at this
    obtain ⟨k, hk⟩ : ∃ k, i.val = k := ⟨_, rfl⟩
    rw [hk] at hi this ⊢
    interval_cases k <;> simpa [widths] using this
  have loop (p o : alloc.vec.Vec Usize) (b : Usize) (hp : nats p.val = widths n.val) (ho : nats o.val = [15]) (hb : b.val = 3) :
      nunatak.proof.sent_loop ⟨0#usize, b⟩ p o ⦃ l => nats l.val = (List.range 4).map (count n.val) ⦄ := by
    unfold nunatak.proof.sent_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec Usize) => nats s.val = (List.range (k + 1)).map (count n.val)) _ _ _ o
      (by simp) (by simpa [count] using ho) ?_ ?_
    · intro i it it' o hi e h₁
      have len : o.val.length = i.val + 1 := by simpa using congrArg List.length h₁
      have := w (i.val + 1) (by omega) (by omega)
      have ix := at' p hp i (by omega)
      simp only [nunatak.proof.sent_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with ix as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho', nats_append, h₁, List.range_succ (n := i.val + 1), List.map_append]
      simp only [nats, List.map_cons, List.map_nil, count, hz, hy, hx]
      rw [if_neg (by omega), if_neg (by omega)]
    · intro it it' o e h₁
      simp only [nunatak.proof.sent_loop.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, by rw [h₁, hb]⟩
  unfold nunatak.proof.sent
  simp only [global_simps, alloc.vec.Vec.index_slice_index]
  step with plan_spec as ⟨p, hp⟩
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  · exact lt_of_lt_of_le (by norm_num [alloc.vec.Vec.with_capacity]) usize_big
  step as ⟨b, hb⟩
  have run := loop p o b hp (by simp [ho, nats, hi, alloc.vec.Vec.with_capacity]) (by omega)
  step with run as ⟨l, hl⟩
  step as ⟨j, hj⟩
  have hj4 : j.val < 4 := by omega
  have ix := at' p hp j hj4
  step with ix as ⟨x, hx⟩
  have := w 4 (by norm_num) le_rfl
  have hx' : x.val = width n.val 4 := by rw [hx, show j.val + 1 = 4 by omega]
  step as ⟨y, hy⟩
  have len : l.val.length = 4 := by simpa using congrArg List.length hl
  step as ⟨r, hr⟩
  rw [hr, nats_append, hl, List.range_succ (n := 4), List.map_append]
  simp [nats, count, hy, hx']
theorem padded_spec (n l : Usize) (h : n.val ≤ 2 ^ 25) (pos : 0 < l.val) (hl : l.val ≤ 64) :
    nunatak.proof.padded n l ⦃ r => r.val = l.val * blocks n.val l.val ⦄ := by
  have le := Nat.mul_div_le (max n.val 1 + l.val - 1) l.val
  have := usize_big
  unfold nunatak.proof.padded blocks
  split
  · rename_i z
    have z : n.val = 0 := by rw [z]; rfl
    simp only [bind_tc_ok]
    step as ⟨i, hi⟩
    have e : i.val = (max n.val 1 + l.val - 1) / l.val := by rw [hi, z]; rfl
    have : l.val * i.val ≤ Usize.max := by rw [e]; omega
    step as ⟨r, hr⟩
    rw [hr, e]
  · rename_i z
    have z : n.val ≠ 0 := fun y => z (UScalar.eq_of_val_eq y)
    simp only [bind_tc_ok]
    step as ⟨i, hi⟩
    have e : i.val = (max n.val 1 + l.val - 1) / l.val := by rw [hi, max_eq_left (by omega)]
    have : l.val * i.val ≤ Usize.max := by rw [e]; omega
    step as ⟨r, hr⟩
    rw [hr, e]
theorem slots_spec (shape : nunatak.proof.Shape) (h : (products shape).sum ≤ 2 ^ 24) :
    nunatak.proof.Shape.slots shape ⦃ n => n.val = (products shape).sum ⦄ := by
  unfold nunatak.proof.Shape.slots nunatak.proof.Shape.slots_loop
  refine index_loop _ (fun k (n : Usize) => n.val = ((products shape).take k).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' n hi e hn
    have hi : i.val < shape.products.val.length := by simpa using hi
    have step' : ((products shape).take (i.val + 1)).sum = ((products shape).take i.val).sum + shape.products.val[i.val].val := by
      rw [List.sum_take_succ _ _ (by simpa [products] using hi)]; simp [products, nats]
    have le : ((products shape).take (i.val + 1)).sum ≤ (products shape).sum := (List.take_sublist _ _).sum_le_sum (by simp)
    have := usize_big
    simp only [nunatak.proof.Shape.slots_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hy' : y.val = shape.products.val[i.val].val := by rw [hy, ← hx]; scalar_tac
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' n e hn
    simp only [nunatak.proof.Shape.slots_loop.body, e, bind_tc_ok]
    exact .ret ⟨_, rfl, by rw [hn, List.take_of_length_le (by simp [products])]⟩
theorem place_add (f : ℕ → Fin 256) (i a p : ℕ) : place R f (place R f i a) p = place R f i (a + p) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [place, ih]; rfl
variable (L : Laws fi R)
include L
theorem pad_spec (v : alloc.vec.Vec F) (n : Usize) (le : v.val.length ≤ n.val) (w : Wf R v.val) :
    nunatak.proof.pad fi v n ⦃ r => Held R r.val n.val (rd R v.val) ⦄ := by
  have zero := L.zero
  have ext := extend_values L
  have wipe := wipe_spec L
  have loop (o : alloc.vec.Vec F) (ho : o.val = v.val) : nunatak.proof.pad_loop fi n o ⦃ r => Held R r.val n.val (rd R v.val) ⦄ := by
    unfold nunatak.proof.pad_loop
    refine loop.spec_decr_nat (fun x : alloc.vec.Vec F => n.val - x.val.length)
      (fun x => v.val.length ≤ x.val.length ∧ x.val.length ≤ n.val ∧ Held R x.val x.val.length (rd R v.val)) _ _ _ ?_
      ⟨by rw [ho], by rw [ho]; exact le, by rw [ho]; exact .self w⟩
    rintro x ⟨a, b, c⟩
    unfold nunatak.proof.pad_loop.body
    dsimp only
    split
    · rename_i lt
      have lt : x.val.length < n.val := by scalar_tac
      step with zero as ⟨t, d, e⟩
      step as ⟨y, hy⟩
      have len : y.val.length = x.val.length + 1 := by simp [hy]
      exact ⟨by omega, by omega, by rw [len, hy]; exact c.concat d (by rw [e, rd_past a]), by omega⟩
    · rename_i lt
      have : x.val.length = n.val := by scalar_tac
      exact .ret (this ▸ c)
  unfold nunatak.proof.pad
  dsimp only
  step with ext as ⟨o, ho⟩
  · simpa [alloc.vec.Vec.with_capacity] using v.property
  have run := loop o (by simpa [alloc.vec.Vec.with_capacity] using ho)
  step with run as ⟨r, hr⟩
  step with wipe
  exact hr
theorem prepend_spec (x : F) (v : Slice F) (h : v.val.length < Usize.max) :
    nunatak.proof.prepend fi x v ⦃ r => r.val = x :: v.val ⦄ := by
  have ext := extend_values L
  unfold nunatak.proof.prepend
  dsimp only
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  · exact lt_of_lt_of_le (by norm_num [alloc.vec.Vec.with_capacity]) usize_big
  have ho' : o.val = [x] := by simpa [alloc.vec.Vec.with_capacity] using ho
  refine spec_mono (ext o v (by rw [ho']; simp; omega)) fun r hr => by rw [hr, ho']; rfl
theorem draw_spec {f i N} (a : ℕ) (s : mldsa.keccak.Stream) (g : Gives s f (place R f i a)) (p : Plenty R f i N) (h : a < N) :
    fi.draw s ⦃ x s' => R.wf x ∧ R.val x = drawn R f i a ∧ Gives s' f (place R f i (a + 1)) ⦄ := L.draw s f _ g (p ⟨a, h⟩)
theorem drawn_spec {f i N} (a : ℕ) (n : Usize) (s : mldsa.keccak.Stream) (g : Gives s f (place R f i a)) (p : Plenty R f i N)
    (h : a + n.val ≤ N) :
    nunatak.proof.drawn fi n s ⦃ r s' => Held R r.val n.val (fun q => drawn R f i (a + q)) ∧
      Gives s' f (place R f i (a + n.val)) ⦄ := by
  unfold nunatak.proof.drawn nunatak.proof.drawn_loop
  refine index_loop _ (fun k (x : mldsa.keccak.Stream × alloc.vec.Vec F) =>
    Held R x.2.val k (fun q => drawn R f i (a + q)) ∧ Gives x.1 f (place R f i (a + k))) _ _ _ (s, _) (by simp) ⟨.nil _, g⟩ ?_ ?_
  · rintro j it it' ⟨s, o⟩ hj e ⟨h₁, h₂⟩
    have dr := draw_spec L (a + j.val) s h₂ p (by have : j.val < n.val := by simpa using hj
                                                  omega)
    have := h₁.1
    simp only [nunatak.proof.drawn_loop.body, e, bind_tc_ok]
    step with dr as ⟨x, s', w, hx, gs⟩
    step as ⟨o', ho⟩
    exact ⟨_, rfl, ho ▸ h₁.concat w hx, gs⟩
  · rintro it it' ⟨s, o⟩ e h
    simp only [nunatak.proof.drawn_loop.body, e, bind_tc_ok]
    exact .ret ⟨_, rfl, h⟩
theorem fresh_spec {f i N} (a : ℕ) (last : Bool) (s : mldsa.keccak.Stream) (g : Gives s f (place R f i a)) (p : Plenty R f i N)
    (h : last = true → a < N) :
    nunatak.proof.fresh fi last s ⦃ x s' => R.wf x ∧ (last = true → R.val x = drawn R f i a) ∧
      Gives s' f (place R f i (a + if last then 1 else 0)) ⦄ := by
  have zero := L.zero
  unfold nunatak.proof.fresh
  cases last
  · simp only [Bool.false_eq_true, if_false]
    step with zero as ⟨t, d, e⟩
    exact ⟨d, False.elim, g⟩
  · simp only [if_true]
    exact spec_mono (draw_spec L a s g p (h rfl)) fun r h => ⟨h.1, fun _ => h.2.1, h.2.2⟩
theorem share_spec {f i N} (a : ℕ) (v : Slice F) (skip : Usize) (s : mldsa.keccak.Stream) (n : ℕ) (cap : v.val.length ≤ 2 ^ 16)
    (hn : n = if skip.val < v.val.length then v.val.length - 1 else v.val.length) (w : Wf R v.val)
    (g : Gives s f (place R f i a)) (p : Plenty R f i N) (room : a + n ≤ N) : nunatak.proof.share fi v skip s ⦃ m s' =>
      bytes m.val = ((List.range n).flatMap fun q =>
        R.enc (rd R v.val (if q < skip.val then q else q + 1) - drawn R f i (a + q))) ∧ Gives s' f (place R f i (a + n)) ⦄ := by
  have sub := L.sub
  have size := bytes_spec L
  have big := usize_big
  have small := L.size.2.2
  let c (k : ℕ) : ℕ := if skip.val < k then k - 1 else k
  let g' (q : ℕ) : Bytes := R.enc (rd R v.val (if q < skip.val then q else q + 1) - drawn R f i (a + q))
  have loop (o b : alloc.vec.Vec U8) (ho : o.val = []) (hb : b.val.length = R.size) :
      nunatak.proof.share_loop fi ⟨0#usize, v.len⟩ v skip s o b ⦃ s' m _ =>
        bytes m.val = (List.range n).flatMap g' ∧ Gives s' f (place R f i (a + n)) ⦄ := by
    unfold nunatak.proof.share_loop
    refine index_loop _ (fun k (x : mldsa.keccak.Stream × alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
      Gives x.1 f (place R f i (a + c k)) ∧ x.2.2.val.length = R.size ∧ x.2.1.val.length ≤ 64 * k ∧
        bytes x.2.1.val = (List.range (c k)).flatMap g') _ _ _ (s, o, b) (by simp) ⟨by simpa [c] using g, hb, by simp [ho], by simp [ho, c]⟩
      ?_ ?_
    · rintro k it it' ⟨s, o, b⟩ hk e ⟨h₁, h₂, h₃, h₄⟩
      dsimp only at h₁ h₂ h₃ h₄
      have hk : k.val < v.val.length := by simpa using hk
      simp only [nunatak.proof.share_loop.body, e, bind_tc_ok]
      show spec (ite ((k != skip) = true) _ _) _
      by_cases ne : (k != skip) = true
      · rw [if_pos ne]
        have ne : k.val ≠ skip.val := fun y => by simp [UScalar.eq_of_val_eq y] at ne
        have next : c (k.val + 1) = c k.val + 1 := by simp only [c]; split_ifs <;> omega
        have place' : (if c k.val < skip.val then c k.val else c k.val + 1) = k.val := by simp only [c]; split_ifs <;> omega
        have ix := slice_at (R := R) v k hk w
        have dr := draw_spec L (a + c k.val) s h₁ p (by simp only [c]; split_ifs at hn ⊢ <;> omega)
        step with ix as ⟨x, wx, hx⟩
        step with dr as ⟨y, s', wy, hy, gs⟩
        step with sub as ⟨z, wz, hz⟩
        step with open_vec as ⟨u, back, hu, hback⟩
        have tb := L.to_bytes z u wz (by rw [hu, h₂])
        step with tb as ⟨u', hu'⟩
        have len : u'.val.length = R.size := by simpa [(L.code _).1] using congrArg List.length hu'
        have val : (back u').val = u'.val := hback u'
        step as ⟨o', ho'⟩
        · simp only [deref_val, val]; omega
        refine ⟨_, rfl, by rw [next]; exact gs, by simp only [val, len], by simp [ho', val]; omega, ?_⟩
        dsimp only
        rw [ho', bytes_append, h₄, next, List.range_succ, List.flatMap_append, deref_val, val, hu', hz, hx, hy]
        simp only [g', place', List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rfl
      · rw [if_neg ne]
        have eq : k.val = skip.val := by simpa using ne
        have next : c (k.val + 1) = c k.val := by simp only [c]; split_ifs <;> omega
        exact .ret ⟨_, rfl, next ▸ h₁, h₂, by dsimp only; omega, next ▸ h₄⟩
    · rintro it it' ⟨s, o, b⟩ e ⟨h₁, -, -, h₄⟩
      have last : c (v.len).val = n := by simp only [c, hn, Slice.len_val]
      simp only [nunatak.proof.share_loop.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, last ▸ h₄, last ▸ h₁⟩
  unfold nunatak.proof.share
  dsimp only
  step with size as ⟨n₁, h₁⟩
  have : v.val.length * n₁.val ≤ 2 ^ 16 * 64 := Nat.mul_le_mul cap (by omega)
  step as ⟨n₂, h₂⟩
  step with size as ⟨n₃, h₃⟩
  step as ⟨b, hb⟩
  have run := loop (alloc.vec.Vec.with_capacity U8 n₂) b rfl (by simp [hb, h₃])
  step with run as ⟨s', m, b', hm, gs⟩
  step
  exact ⟨hm, gs⟩
theorem read_spec (x : Slice U8) (n : Usize) (cap : n.val ≤ 2 ^ 16) : nunatak.proof.read fi x n ⦃ r =>
    let good := x.val.length = R.size * n.val ∧ ∀ p < n.val, R.dec (((bytes x.val).drop (R.size * p)).take R.size) ≠ none
    match r with
    | .Ok v => good ∧ Held R v.val n.val (readVals (bytes x.val))
    | .Err e => ¬ good ∧ e = .Malformed ⦄ := by
  have size := bytes_spec L
  have big := usize_big
  have small := L.size.2.2
  have wipe := wipe_spec L
  let chunk (p : ℕ) : Bytes := ((bytes x.val).drop (R.size * p)).take R.size
  have loop (o : alloc.vec.Vec F) (ho : o.val = []) (hx : x.val.length = R.size * n.val) :
      nunatak.proof.read_loop fi ⟨0#usize, n⟩ x o false ⦃ r bad => (bad = false ↔ ∀ p < n.val, R.dec (chunk p) ≠ none) ∧
        (bad = false → Held R r.val n.val (readVals (bytes x.val))) ⦄ := by
    unfold nunatak.proof.read_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec F × Bool) => y.1.val.length ≤ k ∧
      (y.2 = false ↔ ∀ p < k, R.dec (chunk p) ≠ none) ∧ (y.2 = false → Held R y.1.val k (readVals (bytes x.val)))) _ _ _ (o, false)
      (by simp) ⟨by simp [ho], by simp, fun _ => ho ▸ .nil _⟩ ?_ ?_
    · rintro k it it' ⟨o, bad⟩ hk e ⟨h₁, h₂, h₃⟩
      dsimp only at h₁ h₂ h₃
      have fit : (k.val + 1) * R.size ≤ n.val * R.size := Nat.mul_le_mul_right _ hk
      have top : n.val * R.size ≤ 2 ^ 16 * 64 := Nat.mul_le_mul cap small
      have split' : (k.val + 1) * R.size = k.val * R.size + R.size := Nat.succ_mul _ _
      have hx' : x.val.length = n.val * R.size := by rw [hx, mul_comm]
      simp only [nunatak.proof.read_loop.body, e, bind_tc_ok]
      step with size as ⟨n₁, e₁⟩
      have b₁ : k.val * n₁.val = k.val * R.size := by rw [e₁]
      step as ⟨i₁, f₁⟩
      step as ⟨i₂, f₂⟩
      step with size as ⟨n₃, e₃⟩
      have b₂ : i₂.val * n₃.val = (k.val + 1) * R.size := by rw [e₃, f₂]
      step as ⟨i₄, f₄⟩
      step as ⟨u, hu, lu⟩
      have cu : bytes u.val = chunk k.val := by
        rw [hu, List.slice, bytes_take, bytes_drop, f₄, f₁, b₁, b₂, split', Nat.add_sub_cancel_left, mul_comm]
      have fb := L.from_bytes u (by simp only [Slice.length] at lu; omega)
      step with fb as ⟨r, hr, wr⟩
      rw [cu] at hr
      have more : (∀ p < k.val + 1, R.dec (chunk p) ≠ none) ↔ (∀ p < k.val, R.dec (chunk p) ≠ none) ∧ R.dec (chunk k.val) ≠ none :=
        Nat.forall_lt_succ_right
      cases r with
      | none => exact .ret ⟨_, rfl, by dsimp only; omega, ⟨fun y => (by cases y), fun y => absurd hr.symm (more.1 y).2⟩,
          fun y => by cases y⟩
      | some y =>
        step as ⟨o', ho'⟩
        refine ⟨_, rfl, by simp [ho']; omega, by simp only [more, h₂, ← hr]; simp, fun z => ?_⟩
        exact ho' ▸ (h₃ z).concat (wr y rfl) (by simp only [readVals]; rw [show R.dec _ = _ from hr.symm]; rfl)
    · rintro it it' ⟨o, bad⟩ e ⟨-, h⟩
      simp only [nunatak.proof.read_loop.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, h⟩
  unfold nunatak.proof.read
  dsimp only
  step with size as ⟨n₁, h₁⟩
  have : n.val * n₁.val ≤ 2 ^ 16 * 64 := Nat.mul_le_mul cap (by omega)
  step as ⟨n₂, h₂⟩
  split
  · rename_i ne
    refine .ret ⟨fun y => ?_, rfl⟩
    have : x.len = n₂ := UScalar.eq_of_val_eq (by rw [h₂, h₁, mul_comm, ← y.1]; simp)
    simp [this] at ne
  · rename_i ne
    have eq : x.val.length = R.size * n.val := by
      have : x.val.length = n₂.val := by simpa using ne
      rw [this, h₂, h₁, mul_comm]
    have run := loop (alloc.vec.Vec.with_capacity F n) rfl eq
    step with run as ⟨o, bad, a, b⟩
    split
    · rename_i y
      step with wipe
      exact fun z => by simp [a.2 z.2] at y
    · rename_i y
      have y : bad = false := by simpa using y
      exact .ret ⟨eq, a.1 y, b y⟩
theorem complete_spec (v : Slice F) (a first : Usize) (η : F) (h : first.val ≤ a.val) (le : a.val ≤ v.val.length)
    (cap : v.val.length ≤ 2 ^ 16) (w : Wf R v.val) (wη : R.wf η) :
    nunatak.proof.complete fi v a first η ⦃ r => Held R r.val (v.val.length + 1) fun y =>
      if y < a.val then rd R v.val y else if y = a.val then R.val η - ∑ k ∈ Ico first.val a.val, rd R v.val k
      else rd R v.val (y - 1) ⦄ := by
  have sub := L.sub
  have big := usize_big
  have first' : nunatak.proof.complete_loop0 fi ⟨first, a⟩ v η ⦃ d =>
      R.wf d ∧ R.val d = R.val η - ∑ k ∈ Ico first.val a.val, rd R v.val k ⦄ := by
    unfold nunatak.proof.complete_loop0
    refine index_loop _ (fun k d => first.val ≤ k ∧ R.wf d ∧ R.val d = R.val η - ∑ j ∈ Ico first.val k, rd R v.val j) _ _ _ η h
      ⟨le_rfl, wη, by simp⟩ ?_ ?_
    · rintro k it it' d hk e ⟨h₀, h₁, h₂⟩
      have ix := slice_at (R := R) v k (by omega) w
      simp only [nunatak.proof.complete_loop0.body, e, bind_tc_ok]
      step with ix as ⟨x, wx, hx⟩
      step with sub as ⟨y, wy, hy⟩
      exact ⟨_, rfl, by omega, wy, by rw [hy, h₂, hx, sum_Ico_succ_top h₀, sub_sub]⟩
    · rintro it it' d e ⟨-, h⟩
      simp only [nunatak.proof.complete_loop0.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, h⟩
  have low (o : alloc.vec.Vec F) (ho : o.val = []) :
      nunatak.proof.complete_loop1 ⟨0#usize, a⟩ v o ⦃ r => Held R r.val a.val (rd R v.val) ⦄ := by
    unfold nunatak.proof.complete_loop1
    refine index_loop _ (fun k (x : alloc.vec.Vec F) => Held R x.val k (rd R v.val)) _ _ _ o (by simp) (ho ▸ .nil _) ?_ ?_
    · intro k it it' x hk e h₁
      have ix := slice_at (R := R) v k (by omega) w
      have := h₁.1
      simp only [nunatak.proof.complete_loop1.body, e, bind_tc_ok]
      step with ix as ⟨y, wy, hy⟩
      step as ⟨x', hx⟩
      exact ⟨_, rfl, hx ▸ h₁.concat wy hy⟩
    · intro it it' x e h₁
      simp only [nunatak.proof.complete_loop1.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, h₁⟩
  have high (U : ℕ → R.E) (hU : ∀ y, a.val < y → U y = rd R v.val (y - 1)) (o : alloc.vec.Vec F) (ho : Held R o.val (a.val + 1) U) :
      nunatak.proof.complete_loop2 ⟨a, v.len⟩ v o ⦃ r => Held R r.val (v.val.length + 1) U ⦄ := by
    unfold nunatak.proof.complete_loop2
    refine index_loop _ (fun k (x : alloc.vec.Vec F) => a.val ≤ k ∧ Held R x.val (k + 1) U) _ _ _ o (by simpa) ⟨le_rfl, ho⟩ ?_ ?_
    · rintro k it it' x hk e ⟨h₀, h₁⟩
      have hk : k.val < v.val.length := by simpa using hk
      have ix := slice_at (R := R) v k hk w
      have := h₁.1
      simp only [nunatak.proof.complete_loop2.body, e, bind_tc_ok]
      step with ix as ⟨y, wy, hy⟩
      step as ⟨x', hx⟩
      exact ⟨_, rfl, by omega, hx ▸ h₁.concat wy (by rw [hy, hU _ (by omega)]; rfl)⟩
    · rintro it it' x e ⟨-, h₁⟩
      simp only [nunatak.proof.complete_loop2.body, e, bind_tc_ok]
      exact .ret ⟨_, rfl, by simpa using h₁⟩
  unfold nunatak.proof.complete
  step with first' as ⟨d, wd, hd⟩
  step as ⟨i, hi⟩
  have run := low (alloc.vec.Vec.with_capacity F i) rfl
  step with run as ⟨o, ho⟩
  have := ho.1
  step as ⟨o', ho'⟩
  refine high _ (fun y hy => by rw [if_neg (by omega), if_neg (by omega)]) o' ?_
  rw [ho']
  exact (ho.congr fun y hy => by rw [if_pos hy]).concat wd (by simp [hd])
theorem checked_spec (x : F) (w : R.wf x) : nunatak.proof.checked fi x ⦃ r =>
    IsNode R.nd (R.val x) ∧ r = .Err .Malformed ∨ ¬ IsNode R.nd (R.val x) ∧ r = .Ok x ⦄ := by
  have node := L.is_node x w
  unfold nunatak.proof.checked
  step with node as ⟨b, hb⟩
  step as ⟨c, hc⟩
  split
  · rename_i y; exact .ret (.inl ⟨hb.1 (hc ▸ y), rfl⟩)
  · rename_i y; exact .ret (.inr ⟨fun z => y (hc ▸ hb.2 z), rfl⟩)
theorem accept_spec (u v z1 z2 : F) (a : R.wf u) (b : R.wf v) (c : R.wf z1) (d : R.wf z2) :
    nunatak.proof.accept fi u v z1 z2 ⦃ r =>
      (r = .Ok () ↔ Nunatak.Engine.Check.test (R.val u, R.val z1) (R.val v, R.val z2)) ∧
      (r ≠ .Ok () → r = .Err .Proof) ⦄ := by
  have mul := L.mul
  have sub := L.sub
  have zero := L.is_zero
  unfold nunatak.proof.accept
  step with mul as ⟨t, wt, ht⟩
  step with sub as ⟨t1, w1, h1⟩
  step with sub as ⟨t2, w2, h2⟩
  step with zero as ⟨b, hb⟩
  step as ⟨e, he⟩
  have iff : b = true ↔ Nunatak.Engine.Check.test (R.val u, R.val z1) (R.val v, R.val z2) := by
    rw [hb, h2, h1, ht, sub_sub, sub_eq_zero]; rfl
  split
  · rename_i y; exact .ret ⟨⟨fun _ => iff.1 (he ▸ y), fun _ => rfl⟩, fun z => absurd rfl z⟩
  · rename_i y; exact .ret ⟨⟨fun z => (by cases z), fun z => absurd (he ▸ iff.2 z) y⟩, fun _ => rfl⟩

end Refine.Nunatak.Check
