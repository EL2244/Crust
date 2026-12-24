import Refine.Frazil.Proof.Draw.Base
import Refine.Frazil.Proof.Draw.Bits
import Refine.SeedEngine.Proof.Gr
import Refine.SeedEngine.Proof.Keys
/-! # Weights in the Galois ring -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof (degree_of small_spec inG_holds)
open Refine.SeedEngine.Proof.Gr (nats_at el elG_eq along_el)

/-- φ of the set with the one member u. -/
def single (k : seed_engine.keys.Keys) (slot u w : ℕ) : GR (degreeOf k.terms) w :=
  phi (pointG _ w) (slotG k.terms w slot) (2 ^ u) k.me.val

theorem ring_products_spec (k : seed_engine.keys.Keys) (hk : Seeded k) (slot a b : Usize) (hs : slot.val < k.terms.slots.val)
    (hab : a.val ≤ b.val) (hb : b.val ≤ k.terms.n.val) (h16 : b.val - a.val ≤ 16) : draw.ring_products k slot a b ⦃ v =>
      v.val.length = 2 ^ (b.val - a.val) ∧ ∀ S < 2 ^ (b.val - a.val), IsG (degreeOf k.terms) v.val[S]! fun w =>
        bitsProd (b.val - a.val) (fun u => single k slot.val (a.val + u) w) S ⦄ := by
  have ⟨hm, hd⟩ := degree_of hk.valid
  have ⟨h1, h2, h3, _, h5, h6, _⟩ := hk.valid
  have hme := hk.me
  have big : 2 ^ (b.val - a.val) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) h16
  unfold draw.ring_products
  refine spec_bind (small_spec _ hk.valid) fun e he => ?_
  obtain ⟨one, -, two, three⟩ := inG_holds.2.2.2 e _ he
  step as ⟨i, hi⟩
  refine spec_bind (table_shl _ (by omega)) fun i1 e1 => ?_
  rw [hi] at e1
  refine spec_bind (fromElem_spec _ _ (cloneArray core.clone.CloneU64 (fun _ => rfl) _) i1) fun out ho => ?_
  refine spec_bind (Pₘ := fun (f : alloc.vec.Vec (Array U64 8#usize)) => f.val.length = b.val - a.val ∧
    ∀ u < b.val - a.val, IsG (degreeOf k.terms) f.val[u]! (single k slot.val (a.val + u))) ?_ fun f ⟨fl, hf⟩ => ?_
  · unfold draw.ring_products_loop0
    refine index_loop _ (fun t (f : alloc.vec.Vec (Array U64 8#usize)) => a.val ≤ t ∧ f.val.length = t - a.val ∧
      ∀ u < t - a.val, IsG (degreeOf k.terms) f.val[u]! (single k slot.val (a.val + u))) _ _ _ _ hab ⟨le_rfl, by simp, by simp⟩ ?_ ?_
    · rintro u it it' f hu nx ⟨p1, l, p⟩
      simp only [draw.ring_products_loop0.body, nx, bind_tc_ok]
      step as ⟨x, ex⟩
      have ex : x.val = 2 ^ u.val := by
        rw [ex, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
        rw [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by norm_num) (by simp only [UScalarTy.numBits]; omega)
      step as ⟨y, ey⟩
      have ey : y.val = k.me.val := by rw [ey, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
      step as ⟨z, ez⟩
      refine spec_bind (slot_val _ slot hk.valid hs) fun s es => ?_
      refine spec_bind ((three k.terms.n.val x z s 0#usize (by omega) (ex ▸ Nat.pow_lt_pow_right (by norm_num) (by omega))
        (by rw [es]; split <;> omega)).1 (by omega)) fun g hg => ?_
      step as ⟨f', ef⟩
      refine ⟨_, rfl, by omega, by simp [ef, l]; omega, fun v hv => ?_⟩
      by_cases c : v < u.val - a.val
      · rw [ef, List.getElem!_append_left _ _ _ (by omega)]; exact p v c
      · have ev : v = f.val.length := by omega
        rw [ef, ev, List.getElem!_append_right _ _ _ le_rfl, Nat.sub_self, l, show a.val + (u.val - a.val) = u.val by omega]
        refine ⟨hg.1, fun w hw => (hg.2 w hw).trans ?_⟩
        have : inG (degreeOf k.terms) w s.val = slotG k.terms w slot.val := by
          rw [es, slotG]; split
          · simp [inG, digits]
          · rfl
        beta_reduce
        rw [single, phiG, phi, ex, ez, ey, this]; rfl
    · rintro it it' f nx ⟨-, l, p⟩
      simp only [draw.ring_products_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, l, p⟩
  unfold draw.ring_products_loop1
  refine index_loop _ (fun t (v : alloc.vec.Vec (Array U64 8#usize)) => 1 ≤ t ∧ v.val.length = 2 ^ (b.val - a.val) ∧
    ∀ S < t, IsG (degreeOf k.terms) v.val[S]! fun w => bitsProd (b.val - a.val) (fun u => single k slot.val (a.val + u) w) S) _ _ _ _
    (by simp [ho, e1, Nat.one_le_two_pow]) ?_ ?_ ?_
  · refine ⟨by simp, by simp [ho, e1], fun S hS => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    rw [ho, getElem!_pos _ _ (by simp [e1])]
    simpa [bitsProd_zero] using one
  · rintro set it it' v hs nx ⟨p1, l, p⟩
    have hs : set.val < 2 ^ (b.val - a.val) := by simpa [ho, e1] using hs
    simp only [draw.ring_products_loop1.body, nx, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have ey : y.val = set.val &&& (set.val - 1) := by rw [ey, UScalar.val_and, ex]
    have bl : y.val < set.val := by rw [ey]; exact Nat.and_le_right.trans_lt (by omega)
    refine spec_bind (cell_spec v y (by omega)) fun c hc => ?_
    refine spec_bind (lowest_spec set (by omega) hs (by omega)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨t', ht'⟩
    have ht' : t'.val = t.val := by rw [ht']; scalar_tac
    refine spec_bind (cell_spec f t' (by omega)) fun g hg => ?_
    refine spec_bind (two c g).1 fun r hr => ?_
    step as ⟨o, back, _, hback⟩
    refine ⟨_, rfl, by omega, by simp [hback, l], fun S hS => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · subst S
      refine ⟨hr.1, fun w hw => (hr.2 w hw).trans ?_⟩
      beta_reduce
      rw [t1.prod t2, ← ey, hc, hg, (p _ bl).2 w hw, (hf _ (by omega)).2 w hw, ht']
    · exact p S (by omega)
  · rintro it it' v nx ⟨-, l, p⟩
    simp only [draw.ring_products_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun S hS => p S (by simpa [ho, e1] using hS)⟩

theorem narrow_columns_spec (x : Array (Array U64 8#usize) 8#usize) : draw.narrow_columns x ⦃ r =>
    ∀ d < 8, ∀ c < 8, ((r.val[d]!).val[c]!).val = ((x.val[d]!).val[c]!).val % 2 ^ 32 ⦄ := by
  unfold draw.narrow_columns draw.narrow_columns_loop
  refine index_loop _ (fun t (r : Array (Array U32 8#usize) 8#usize) => ∀ d < 8, ∀ c < 8, 8 * d + c < t →
    ((r.val[d]!).val[c]!).val = ((x.val[d]!).val[c]!).val % 2 ^ 32) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi nx p
    have hi : i.val < 64 := hi
    simp only [draw.narrow_columns_loop.body, nx, bind_tc_ok]
    step as ⟨d, ed⟩
    step as ⟨c, ec⟩
    refine spec_bind (at_spec x d (by simp; omega)) fun a ea => ?_
    refine spec_bind (at_spec a c (by simp; omega)) fun y ey => ?_
    step as ⟨d', ed'⟩
    step as ⟨c', ec'⟩
    step as ⟨row, back, erow, hback⟩
    step as ⟨z, ez⟩
    step as ⟨row', erow'⟩
    refine ⟨_, rfl, fun D hD C hC h => ?_⟩
    have l8 : r.val.length = 8 := r.property
    have l8' : row.val.length = 8 := row.property
    rw [hback, Array.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · rw [erow', Array.set_val_eq, table_set _ _ _ _ (by omega)]
      split
      · rw [ez, UScalar.cast_val_eq, ey, ea, show D = d.val by omega, show C = c.val by omega]; rfl
      · have := p D hD C hC (by omega)
        rwa [erow, ← getElem!_pos r.val d'.val (by omega), ← ‹D = d'.val›]
    · exact p D hD C hC (by omega)
  · rintro it it' r nx p
    simp only [draw.narrow_columns_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun d hd c hc => p d hd c hc (by show _ < 64; omega)⟩

theorem of_row_spec (low : Array U64 8#usize) (high : Array (Array U32 8#usize) 8#usize) (out : Array U32 8#usize) (d : Usize) (hd : d.val < 8) :
    draw.OverRing.of_loop0_loop0 ⟨0#usize, 8#usize⟩ low high out d ⦃ r => ∀ c < 8,
      (r.val[c]!).val = ((out.val[c]!).val + ((high.val[d.val]!).val[c]!).val * (low.val[d.val]!).val) % 2 ^ 32 ⦄ := by
  unfold draw.OverRing.of_loop0_loop0
  refine spec_mono (fill_loop _ (fun c v => v.val = ((out.val[c]!).val + ((high.val[d.val]!).val[c]!).val * (low.val[d.val]!).val) % 2 ^ 32)
    _ _ out (by simp) (by simp) ?_ ?_) fun r h c hc => h.1 c (by simp) hc
  · intro c it it' x _ hc nx _ rest
    have hc : c.val < 8 := hc
    simp only [draw.OverRing.of_loop0_loop0.body, nx, bind_tc_ok]
    refine spec_bind (at_spec x c hc) fun u eu => ?_
    refine spec_bind (at_spec high d hd) fun a ea => ?_
    refine spec_bind (at_spec a c hc) fun v ev => ?_
    refine spec_bind (at_spec low d hd) fun y ey => ?_
    step as ⟨y', ey'⟩
    step as ⟨m, em⟩
    step as ⟨s, es⟩
    step as ⟨z, ez⟩
    refine ⟨s, ?_, by rw [ez]⟩
    rw [es, core.num.U32.wrapping_add_val_eq, em, core.num.U32.wrapping_mul_val_eq, ey', UScalar.cast_val_eq, eu, rest _ (.inr le_rfl), ev, ea, ey,
      Scalar.size_eq]
    show (_ + _ * (_ % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = _
    rw [Nat.mul_mod_mod, Nat.add_mod_mod]
  · intro it it' x nx
    simp [draw.OverRing.of_loop0_loop0.body, nx]

theorem of_rows_spec (low : Array U64 8#usize) (high : Array (Array U32 8#usize) 8#usize) :
    draw.OverRing.of_loop0 ⟨0#usize, 8#usize⟩ low high (Array.repeat 8#usize 0#u32) ⦃ r => ∀ c < 8,
      (r.val[c]!).val = (∑ d ∈ Finset.range 8, ((high.val[d]!).val[c]!).val * (low.val[d]!).val) % 2 ^ 32 ⦄ := by
  unfold draw.OverRing.of_loop0
  refine index_loop _ (fun t (r : Array U32 8#usize) => ∀ c < 8,
    (r.val[c]!).val = (∑ d ∈ Finset.range t, ((high.val[d]!).val[c]!).val * (low.val[d]!).val) % 2 ^ 32) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro c hc
    rw [Proof.Gr.repeat_at _ _ hc]; simp
  · intro d it it' r hd nx p
    simp only [draw.OverRing.of_loop0.body, nx, bind_tc_ok]
    refine spec_bind (of_row_spec low high r d hd) fun r' h => (spec_ok _).2 ⟨_, rfl, fun c hc => ?_⟩
    rw [h c hc, p c hc, Finset.sum_range_succ, Nat.mod_add_mod]
  · intro it it' r nx p
    simp only [draw.OverRing.of_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, p⟩

/-- The rows of x are the low words of the columns of the product with y. -/
def Columns (m : ℕ) (x : Array (Array U32 8#usize) 8#usize) (y : (w : ℕ) → GR m w) : Prop := ∃ cols : Array (Array U64 8#usize) 8#usize,
  (∀ d < 8, IsG m cols.val[d]! fun w => if d < m then y w * genG m w ^ d else 0) ∧
  ∀ d < 8, ∀ c < 8, ((x.val[d]!).val[c]!).val = ((cols.val[d]!).val[c]!).val % 2 ^ 32

theorem Columns.times {m : ℕ} (hm : m ≤ 8) {x y} (h : Columns m x y) {low : Array U64 8#usize} {z} (hl : IsG m low z) {r : Array U32 8#usize}
    (hr : ∀ c < 8, (r.val[c]!).val = (∑ d ∈ Finset.range 8, ((x.val[d]!).val[c]!).val * (low.val[d]!).val) % 2 ^ 32) :
    (∀ c, m ≤ c → (nats r.val)[c]! = 0) ∧ ∀ w ≤ 32, along (genG m w) m ((nats r.val)[·]!) = z w * y w := by
  obtain ⟨cols, hc, hx⟩ := h
  refine ⟨fun c hmc => ?_, fun w hw => ?_⟩
  · rw [nats_at]
    by_cases c8 : c < 8
    · rw [hr c c8, Finset.sum_eq_zero fun d hd => ?_, Nat.zero_mod]
      have hd := Finset.mem_range.1 hd
      rw [hx d hd c c8, ← nats_at, (hc d hd).1 c hmc]; simp
    · rw [getElem!_neg r.val c (by rw [show r.val.length = 8 from r.property]; omega)]; rfl
  · have two : (2 : GR m w) ^ 32 = 0 := Proof.two_pow_G m hw
    have e : ∀ c ∈ Finset.range m, (((nats r.val)[c]! : ℕ) : GR m w) * genG m w ^ c =
        ∑ d ∈ Finset.range 8, ((low.val[d]!).val : GR m w) * ((((cols.val[d]!).val[c]!).val : GR m w) * genG m w ^ c) := fun c hc' => by
      have c8 : c < 8 := by have := Finset.mem_range.1 hc'; omega
      rw [nats_at, hr c c8, Proof.Gr.cast_mod two, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hx d (Finset.mem_range.1 hd) c c8, Nat.cast_mul, Proof.Gr.cast_mod two]; ring
    rw [along, Finset.sum_congr rfl e, Finset.sum_comm, ← hl.2 w (by omega), elG_eq, el, Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_subset_range.2 hm) fun d hd nd => ?_]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd := Finset.mem_range.1 hd
      have := (hc d (by omega)).2 w (by omega)
      simp only [elG_eq, el, if_pos hd] at this
      rw [← Finset.mul_sum, this]; ring
    · have := (hc d (Finset.mem_range.1 hd)).2 w (by omega)
      simp only [elG_eq, el, if_neg (show ¬ d < m by simpa using nd)] at this
      rw [← Finset.mul_sum, this, mul_zero]

theorem ringWeights_holds : RingWeights := by
  intro W k hk slot hs
  have ⟨hm, hd⟩ := degree_of hk.valid
  have ⟨h1, h2, h3, _, h5, h6, _⟩ := hk.valid
  have m8 := hm.bounds.2.1
  unfold draw.OverRing.new
  refine spec_bind (small_spec _ hk.valid) fun e he => ?_
  obtain ⟨-, -, two, -⟩ := inG_holds.2.2.2 e _ he
  step as ⟨half, eh⟩
  refine spec_bind (ring_products_spec k hk slot half k.terms.n hs (by omega) le_rfl (by omega)) fun upper ⟨ul, hu⟩ => ?_
  have big : 2 ^ (k.terms.n.val - half.val) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine spec_bind (Pₘ := fun (v : alloc.vec.Vec (Array (Array U32 8#usize) 8#usize)) => v.val.length = 2 ^ (k.terms.n.val - half.val) ∧ ∀ S < 2 ^ (k.terms.n.val - half.val),
    Columns _ v.val[S]! fun w => bitsProd (k.terms.n.val - half.val) (fun u => single k slot.val (half.val + u) w) S) ?_ fun high ⟨hl, hh⟩ => ?_
  · unfold draw.OverRing.new_loop
    refine index_loop _ (fun t (v : alloc.vec.Vec (Array (Array U32 8#usize) 8#usize)) => v.val.length = t ∧ ∀ S < t,
      Columns _ v.val[S]! fun w => bitsProd (k.terms.n.val - half.val) (fun u => single k slot.val (half.val + u) w) S) _ _ _ _
      (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · rintro S it it' v hS nx ⟨l, p⟩
      have hS : S.val < 2 ^ (k.terms.n.val - half.val) := by simpa [ul] using hS
      simp only [draw.OverRing.new_loop.body, nx, bind_tc_ok]
      refine spec_bind (cell_spec upper S (by omega)) fun a ea => ?_
      refine spec_bind (two a a).2.2.2 fun cols ⟨c0, hc⟩ => ?_
      refine spec_bind (narrow_columns_spec cols) fun x hx => ?_
      have := usize_big
      step as ⟨v', ev⟩
      refine ⟨_, rfl, by simp [ev, l], fun T hT => ?_⟩
      by_cases c : T < S.val
      · rw [ev, List.getElem!_append_left _ _ _ (by omega)]; exact p T c
      · have eT : T = v.val.length := by omega
        rw [ev, eT, List.getElem!_append_right _ _ _ le_rfl, Nat.sub_self, l]
        have ha := ea ▸ hu _ hS
        refine ⟨cols, fun d hd => ?_, hx⟩
        rcases Nat.eq_zero_or_pos d with rfl | pos
        · rw [c0]
          exact ⟨ha.1, fun w hw => by rw [ha.2 w hw]; beta_reduce; rw [if_pos (by have := hm.bounds.1; omega), pow_zero, mul_one]⟩
        · exact ⟨(hc d pos hd).1, fun w hw => by rw [(hc d pos hd).2 w hw]; beta_reduce; rw [ha.2 w hw]⟩
    · rintro it it' v nx ⟨l, p⟩
      simp only [draw.OverRing.new_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [ul] using l, fun S hS => p S (by simpa [ul] using hS)⟩
  refine spec_bind (ring_products_spec k hk slot 0#usize half hs (by simp) (by omega) (by simp; omega)) fun low ⟨ll, hlow⟩ => ?_
  refine (spec_ok _).2 fun U hU => ?_
  unfold draw.OverRing.of
  dsimp only
  step as ⟨i, ei⟩
  refine spec_bind (table_shl half (by omega)) fun i1 e1 => ?_
  have := Nat.two_pow_pos half.val
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3 : i3.val = U.val % 2 ^ half.val := by rw [e3, Scalar.and_low (k := half.val) (by omega), ei, cast_set]
  have lt : i3.val < 2 ^ ((half : Usize).val - (0#usize).val) := by rw [e3]; exact Nat.mod_lt _ this
  refine spec_bind (cell_spec low i3 (by omega)) fun a ea => ?_
  step as ⟨i4, e4⟩
  have w64 : System.Platform.numBits = 64 := W
  step as ⟨i5, e5⟩
  have e5 : i5.val = U.val / 2 ^ half.val := by rw [e5, e4, cast_set, Nat.shiftRight_eq_div_pow]
  have lt' := high_lt (h := half.val) (by omega) hU
  refine spec_bind (cell_spec high i5 (by omega)) fun b eb => ?_
  refine spec_mono (of_rows_spec a b) fun r hr => ?_
  have := (eb ▸ hh _ (e5 ▸ lt')).times m8 (ea ▸ hlow _ lt) hr
  refine ⟨this.1, fun w hw => (this.2 w hw).trans ?_⟩
  rw [phi_halves _ _ (h := half.val) _ (by omega) (by omega) hU, e3, e5]; rfl

end Refine.Frazil.Draw
