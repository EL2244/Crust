import Refine.SeedEngine.Proof.CheckBits.Room
import Refine.SeedEngine.Proof.CheckBits.Wipe
/-! # The fold of groups -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {s : store.Store} {x : Mem}

/-- With blocks of size places, the place i lies in the first ceil((total - i) / size) blocks. -/
theorem in_blocks {total size i n : ℕ} (hs : 0 < size) (hi : i < total) : n < (total - i + size - 1) / size ↔ n * size + i < total := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hs, add_mul]; omega

theorem all_factors (W : Words64) (hP : Check.All.Base P) (M : Usize) (hM : M.val = deg P) (a b : Slice k.K) (ha : a.val.length = 8) :
    check.bits.fold_loop0 M ⟨0#usize, b.len⟩ P a b (alloc.vec.Vec.new _) ⦃ f => f.val.length = b.val.length ∧
      ∀ j (h : j < f.val.length), Factored M.val f.val[j] (elsK a.val) (elK b.val[j]!) ⦄ := by
  unfold check.bits.fold_loop0
  refine index_loop _ (fun n (f : alloc.vec.Vec check.bits.Factors) => f.val.length = n ∧
    ∀ j (h : j < f.val.length), Factored M.val f.val[j] (elsK a.val) (elK b.val[j]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it it' f hn e ⟨I1, I2⟩
    have hn : n.val < b.val.length := by simpa using hn
    have := b.property
    simp only [check.bits.fold_loop0.body, e, bind_tc_ok]
    step with Gaps.read_slice as ⟨k1, h1⟩
    refine spec_bind (factors_spec W hP M hM a ha k1) fun f1 hf => ?_
    step as ⟨f2, h2⟩
    refine ⟨_, rfl, by simp [h2, I1], fun j hj => ?_⟩
    simp only [h2] at hj ⊢
    by_cases c : j < f.val.length
    · rw [List.getElem_append_left c]; exact I2 j c
    · have : j = n.val := by simp at hj; omega
      rw [List.getElem_append_right (by omega), List.getElem_singleton, this, ← h1]; exact hf
  · rintro it it' f e ⟨I1, I2⟩
    simp only [check.bits.fold_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I1, I2⟩

theorem place_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) {a : List K} {b : List k.K} (f : alloc.vec.Vec check.bits.Factors) (hl : f.val.length = b.length)
    (hf : ∀ j (h : j < f.val.length), Factored M.val f.val[j] a (elK b[j]!)) (size i here : Usize) (h0 : 0 < size.val)
    (hi : i.val < g.size.val) (hb : g.size.val ≤ b.length * size.val) (hh : here.val = (g.size.val - i.val + size.val - 1) / size.val)
    (r : check.bits.Room) (ht : Tabled r.tables) :
    check.bits.fold_loop1_loop0 M ⟨0#usize, here⟩ s g.entries g.weights g.size r f size i ⦃ r' => Tabled r'.tables ∧ ∀ l < 256,
      rowSum r'.left.rows l = ∑ n ∈ range b.length, elK b[n]! * onceL g x a (n * size.val + i.val) l ∧
      rowSum r'.right.rows l = ∑ n ∈ range b.length, elK b[n]! * onceR g x a (n * size.val + i.val) l ⦄ := by
  have hin : ∀ n, n < here.val ↔ n * size.val + i.val < g.size.val := fun n => hh ▸ in_blocks h0 hi
  have hle : here.val ≤ b.length := by
    by_contra c
    have := (hin b.length).1 (by omega)
    omega
  unfold check.bits.fold_loop1_loop0
  refine index_loop _ (fun m (y : check.bits.Room) => Tabled y.tables ∧ (0 < m → ∀ l < 256,
      rowSum y.left.rows l = ∑ n ∈ range m, elK b[n]! * onceL g x a (n * size.val + i.val) l ∧
      rowSum y.right.rows l = ∑ n ∈ range m, elK b[n]! * onceR g x a (n * size.val + i.val) l)) _ _ _ _ (by simp) ⟨ht, by simp⟩ ?_ ?_
  · rintro n it it' y hn e ⟨I1, I2⟩
    have := (hin _).1 hn
    have := g.size.hBounds
    simp only [check.bits.fold_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨f1, h1⟩
    refine spec_bind (roomAdd_spec W hP hs M hM g hg y I1 i3 f1 (h1 ▸ hf n.val (by omega)) _) fun y' hy => ?_
    refine (spec_ok _).2 ⟨_, rfl, hy.1, fun _ l hl => ?_⟩
    rw [(hy.2 l hl).1, (hy.2 l hl).2, sum_range_succ, sum_range_succ, h3, h2]
    by_cases c : n = 0#usize
    · subst c; simp
    · have c' : 0 < n.val := by scalar_tac
      simp only [c, decide_false, Bool.false_eq_true, if_false, (I2 c' l hl).1, (I2 c' l hl).2, and_self]
  · rintro it it' y e ⟨I1, I2⟩
    simp only [check.bits.fold_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I1, fun l hl => ?_⟩
    have I := I2 ((hin 0).2 (by omega)) l hl
    have out : ∀ n, n ∉ range here.val → g.size.val ≤ n * size.val + i.val := fun n hn => by
      have := (hin n).not.1 (by simpa using hn); omega
    rw [I.1, I.2]
    exact ⟨sum_subset (range_subset_range.2 hle) fun n _ hn => by rw [onceL_out g x a (out n hn), mul_zero],
      sum_subset (range_subset_range.2 hle) fun n _ hn => by rw [onceR_out g x a (out n hn), mul_zero]⟩

theorem at_append {T : Type} [Inhabited T] {u v : List T} {n i l : ℕ} (hu : u.length = 256 * n) (hi : i < n + 1) (hl : l < 256) :
    (u ++ v)[256 * i + l]! = if i < n then u[256 * i + l]! else v[l]! := by
  simp only [List.getElem!_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), show 256 * i + l - u.length = l by omega]

theorem fold_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) (a b : Slice k.K) (ha : a.val.length = 8) (h1 : 1 ≤ b.val.length) (h8 : b.val.length ≤ 8)
    (u v : alloc.vec.Vec k.K) (hu : u.val = []) (hv : v.val = []) {size : ℕ} (e : size = (g.size.val + b.val.length - 1) / b.val.length) :
    check.bits.fold M P s g a b u v ⦃ u' v' => u'.val.length = 256 * size ∧ v'.val.length = 256 * size ∧ ∀ i < size, ∀ l < 256,
      elK u'.val[256 * i + l]! = ∑ n ∈ range b.val.length, elK b.val[n]! * (gen ^ l * onceL g x (elsK a.val) (n * size + i) l) ∧
      elK v'.val[256 * i + l]! = ∑ n ∈ range b.val.length, elK b.val[n]! * onceR g x (elsK a.val) (n * size + i) l ⦄ := by
  obtain ⟨g1, g2, g3⟩ := hg.size
  have hmax := umax W
  have hup : g.size.val ≤ b.val.length * size := by
    have := Nat.div_add_mod (g.size.val + b.val.length - 1) b.val.length
    have := Nat.mod_lt (g.size.val + b.val.length - 1) h1
    rw [e]; omega
  have hdown : size ≤ g.size.val := by
    rw [e]
    refine Nat.div_le_of_le_mul ?_
    obtain ⟨c, hc⟩ : ∃ c, g.size.val = c + 1 := ⟨g.size.val - 1, by omega⟩
    have := Nat.le_mul_of_pos_left c h1
    rw [hc, mul_add]; omega
  unfold check.bits.fold
  refine spec_bind new_spec fun room hroom => ?_
  step as ⟨sz, hsz⟩
  have hsz : sz.val = size := by rw [hsz, e]; simp
  refine spec_bind (all_factors W hP M hM a b ha) fun f ⟨hl, hf⟩ => ?_
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec k.K × alloc.vec.Vec k.K × Array k.K 256#usize × Array k.K 256#usize =>
    r.1.val.length = 256 * size ∧ r.2.1.val.length = 256 * size ∧ ∀ i < size, ∀ l < 256,
      elK r.1.val[256 * i + l]! = ∑ n ∈ range b.val.length, elK b.val[n]! * (gen ^ l * onceL g x (elsK a.val) (n * size + i) l) ∧
      elK r.2.1.val[256 * i + l]! = ∑ n ∈ range b.val.length, elK b.val[n]! * onceR g x (elsK a.val) (n * size + i) l) ?_ ?_
  · unfold check.bits.fold_loop1
    refine index_loop _ (fun m (r : alloc.vec.Vec k.K × alloc.vec.Vec k.K × check.bits.Room × Array k.K 256#usize × Array k.K 256#usize) =>
      Tabled r.2.2.1.tables ∧ r.1.val.length = 256 * m ∧ r.2.1.val.length = 256 * m ∧ ∀ i < m, ∀ l < 256,
      elK r.1.val[256 * i + l]! = ∑ n ∈ range b.val.length, elK b.val[n]! * (gen ^ l * onceL g x (elsK a.val) (n * size + i) l) ∧
      elK r.2.1.val[256 * i + l]! = ∑ n ∈ range b.val.length, elK b.val[n]! * onceR g x (elsK a.val) (n * size + i) l)
      _ _ _ _ (by simp) ⟨hroom, by simp [hu], by simp [hv], by simp⟩ ?_ ?_
    · rintro i it it' ⟨y, z, r, left, right⟩ hi e' ⟨I0, I1, I2, I3⟩
      dsimp only at I0 I1 I2 I3
      simp only [check.bits.fold_loop1.body, e', bind_tc_ok, lift, Array.to_slice_mut]
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      refine spec_bind (place_spec W hP hs M hM g hg f hl hf sz i i3 (by omega) (by omega) (hsz ▸ hup) (by rw [h3, h2]) r I0)
        fun r1 hr1 => ?_
      refine spec_bind (roomTake_spec r1 left.to_slice right.to_slice (by simp) (by simp)) ?_
      rintro ⟨r2, s2, s3⟩ ⟨t0, t2, t3, tt⟩
      have e2 : (left.from_slice s2).to_slice.val = s2.val := by simp [t2]
      have e3 : (right.from_slice s3).to_slice.val = s3.val := by simp [t3]
      refine spec_bind (extend_spec' _ cloneK y _ (by rw [e2]; omega)) fun y1 hy => ?_
      refine spec_bind (extend_spec' _ cloneK z _ (by rw [e3]; omega)) fun z1 hz => ?_
      rw [e2] at hy
      rw [e3] at hz
      refine (spec_ok _).2 ⟨_, rfl, t0 ▸ hr1.1, by simp [hy]; omega, by simp [hz]; omega, fun j hj l hl' => ?_⟩
      dsimp only
      rw [hy, hz, at_append I1 hj hl', at_append I2 hj hl']
      split
      · exact I3 j ‹_› l hl'
      · rw [(tt l hl').1, (tt l hl').2, (hr1.2 l hl').1, (hr1.2 l hl').2, mul_sum, hsz, show j = i.val by omega]
        exact ⟨sum_congr rfl fun n _ => mul_left_comm _ _ _, rfl⟩
    · rintro it it' ⟨y, z, r, left, right⟩ e' ⟨-, I⟩
      simp only [check.bits.fold_loop1.body, e', bind_tc_ok]
      rw [hsz] at I
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  · rintro ⟨y, z, left, right⟩ h
    refine spec_bind (wipe_Ks left) fun _ _ => ?_
    refine spec_bind (wipe_Ks right) fun _ _ => ?_
    exact (spec_ok _).2 h

end Refine.SeedEngine.Batch.Proof.Bits
