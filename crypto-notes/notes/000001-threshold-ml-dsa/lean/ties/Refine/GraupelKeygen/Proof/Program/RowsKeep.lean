import Refine.GraupelKeygen.Proof.Program.RowsTies
/-! # What a party keeps of the rows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
variable [graupel_keygen.Ext] {R : Prog.Run} {p : program.Program} {ls : List Line} {h c n w first : ℕ} {S : mac.Placed}
namespace Rows
theorem none_val : mac.NONE.val = U32.max := by unfold mac.NONE; simp [U32.rMax, U32.max_eq]
variable (s : St R p ls h c)
include s
theorem share_stack {v j : ℕ} (hv : v < 98304) (hj : j < 6) {y : U32} (e : y.val = stack v j) :
    p.share y ⦃ z => Word z (R.σ (stack v j)) ⦄ := by
  have := stack_lt hv hj
  rw [← e]
  exact share_base s.good (by rw [s.one]; unfold Layout.one; omega)
variable (f : Fit n w first) (a : Sited S n w first)
include f a
theorem mac_value {r i l : Usize} (hr : r.val < n) (hi : i.val < w) (hl : l.val < 3) {x : Fp} (hx : S.link p r i l ⦃ y => Word y x ⦄) :
    S.mac p r i l ⦃ y => let v := first + (w / 3 * r.val + i.val / 3)
      Word y (R.σ (prod (stack v l.val) (stack v (3 + i.val % 3))) + x * R.σ (stack v (3 + i.val % 3))) ⦄ := by
  have pl := f.place hr hi
  have m := meets_row (j := l.val) (j' := i.val % 3) pl hl (by omega)
  have lt := m.lt
  obtain ⟨j, hj, j1, -, e⟩ := m
  unfold mac.Placed.mac mac.Placed.held
  simp only [Std.lift, bind_tc_ok, bind_assoc]
  refine spec_bind (key_beside_spec f a hr hi hl) fun x hx => ?_
  refine spec_bind (mask_spec f a hr hi) fun y hy => ?_
  refine spec_bind (product_spec s.layout (by rw [castSize, castSize, hx, hy]; exact j1)) fun z hz => ?_
  rw [castSize, hx, ← e] at hz
  refine spec_bind (slot_spec (by unfold Layout.one at lt; omega)) fun u hu => ?_
  refine spec_bind (share_base s.good (by rw [s.one]; omega)) fun f0 h0 => ?_
  refine spec_bind ‹S.link p r i l ⦃ y => Word y _ ⦄› fun f1 h1 => ?_
  refine spec_bind (mask_spec f a hr hi) fun y' hy' => ?_
  refine spec_bind (share_stack s pl (by omega) hy') fun f2 h2 => ?_
  refine spec_bind (fp_mul h1 h2) fun f3 h3 => spec_mono (fp_add h0 h3) fun f4 h4 => h4.congr ?_
  rw [hu, hz]
theorem placed_keep {least : Bool} (hl : R.σ Layout.one = least.toNat) (K : RowsOf n w) (L : ℕ → ℕ → Fp)
    (hkey : ∀ r (l : Fin 3), coords (K.key r) l = R.σ (stack (first + w / 3 * r.val) l.val))
    (hmask : ∀ r i, K.mask r i = R.σ (stack (first + (w / 3 * r.val + i.val / 3)) (3 + i.val % 3)))
    (hmac : ∀ r i (l : Fin 3), coords (K.mac r i) l = let v := first + (w / 3 * r.val + i.val / 3)
      R.σ (prod (stack v l.val) (stack v (3 + i.val % 3))) + L i.val l.val * R.σ (stack v (3 + i.val % 3)))
    (htie : ∀ (r i : Usize) hr hi, S.tie p r i ⦃ y => Word y (K.tie ⟨r.val, hr⟩ ⟨i.val, hi⟩) ⦄)
    (hlink : ∀ r i l : Usize, r.val < n → i.val < w → l.val < 3 → S.link p r i l ⦃ y => Word y (L i.val l.val) ⦄) :
    S.keep p ⦃ y => Stores y least K ⦄ := by
  have rows := a.rows; have wide := a.masks
  have fit : n * w ≤ Usize.max := a.carried ▸ S.carried.property
  have few : n ≤ 98304 := by
    have := f.1; have := f.2.1; have := f.2.2
    have := Nat.le_mul_of_pos_right n (show 0 < w / 3 by omega); omega
  unfold mac.Placed.keep mac.Placed.keep_loop0 mac.Placed.keep_loop1
  refine spec_bind (Usize.mul_spec (by rw [rows, wide]; exact fit)) fun count hc => ?_
  rw [rows, wide] at hc
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (push_loop Elt (fun u : alloc.vec.Vec moulin_core.field.F3 => u.val) K.key _ rows rfl
    (fun r it it' u hr e hu => ?_) fun it it' u e => ?_) fun keys hk => ?_
  · have pl : first + w / 3 * r.val < 98304 := by have := f.place hr f.2.1; omega
    simp only [mac.Placed.keep_loop0.body, e, bind_tc_ok]
    refine spec_bind (key_spec f a hr (by decide)) fun x0 h0 => spec_bind (share_stack s pl (by decide) h0) fun f0 g0 => ?_
    refine spec_bind (key_spec f a hr (by decide)) fun x1 h1 => spec_bind (share_stack s pl (by decide) h1) fun f1 g1 => ?_
    refine spec_bind (key_spec f a hr (by decide)) fun x2 h2 => spec_bind (share_stack s pl (by decide) h2) fun f2 g2 => ?_
    refine spec_bind (secret_push _ _ _ (by scalar_tac)) fun u' h' => spec.ret ⟨u', _, rfl, h', Elt.make ?_ ?_ ?_⟩
    all_goals rw [hkey]; assumption
  · simp only [mac.Placed.keep_loop0.body, e, bind_tc_ok]; rfl
  refine spec_bind (index_loop _ (fun t (z : alloc.vec.Vec U64 × alloc.vec.Vec moulin_core.field.F3 × alloc.vec.Vec U64) =>
      Upto Word t z.1.val (flat K.mask) ∧ Upto Elt t z.2.1.val (flat K.mac) ∧ Upto Word t z.2.2.val (flat K.tie))
    (fun z => Upto Word (n * w) z.1.val (flat K.mask) ∧ Upto Elt (n * w) z.2.1.val (flat K.mac) ∧
      Upto Word (n * w) z.2.2.val (flat K.tie)) _ _ _ (by simp) ⟨.nil, .nil, .nil⟩ ?_ ?_) ?_
  · rintro t it it' ⟨u0, u1, u2⟩ ht e ⟨b0, b1, b2⟩
    rw [hc] at ht
    have pos : 0 < w := f.2.1
    have l0 := b0.1; have l1 := b1.1; have l2 := b2.1
    dsimp only at b0 b1 b2 l0 l1 l2
    simp only [mac.Placed.keep_loop1.body, e, bind_tc_ok]
    refine spec_bind (Pl.div_is wide pos) fun r hr => spec_bind (Pl.rem_is wide pos) fun i hi => ?_
    have r_lt : r.val < n := hr ▸ (Nat.div_lt_iff_lt_mul pos).2 ht
    have i_lt : i.val < w := hi ▸ Nat.mod_lt _ pos
    have at' {α : Type} (f : Fin n → Fin w → α) : flat f ⟨t, ht⟩ = f ⟨r, r_lt⟩ ⟨i, i_lt⟩ :=
      flat_eq f ht _ _ (by simp only [hr, hi]; exact (Nat.div_add_mod' _ _).symm)
    have mac (l : Usize) (hl : l.val < 3) := mac_value s f a r_lt i_lt hl (hlink r i l r_lt i_lt hl)
    refine spec_bind (mask_spec f a r_lt i_lt) fun x hx => spec_bind (share_stack s (f.place r_lt i_lt) (by omega) hx) fun g hg => ?_
    refine spec_bind (secret_push _ _ _ (by omega)) fun v0 e0 => ?_
    refine spec_bind (mac 0#usize (by decide)) fun f0 g0 => ?_
    refine spec_bind (mac 1#usize (by decide)) fun f1 g1 => ?_
    refine spec_bind (mac 2#usize (by decide)) fun f2 g2 => ?_
    refine spec_bind (secret_push _ _ _ (by omega)) fun v1 e1 => ?_
    refine spec_bind (htie r i r_lt i_lt) fun f4 g4 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 e2 => spec.ret ⟨(v0, v1, v2), rfl, ?_, ?_, ?_⟩
    · exact e0 ▸ b0.push ht (by rw [at', hmask]; exact hg)
    · refine e1 ▸ b1.push ht ?_
      rw [at']
      refine Elt.make ?_ ?_ ?_
      all_goals rw [hmac]; assumption
    · exact e2 ▸ b2.push ht (by rw [at']; exact g4)
  · rintro it it' ⟨u0, u1, u2⟩ e b
    simp only [mac.Placed.keep_loop1.body, e, bind_tc_ok]
    rw [hc] at b
    exact spec.ret ⟨_, rfl, b⟩
  rintro ⟨u0, u1, u2⟩ ⟨b0, b1, b2⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (one_spec s.good.toFormed) fun x hx => spec_bind (share_base s.good hx.le) fun f hf => spec.ret
    ⟨wide, ?_, b2.below, hk.elts, b0.below, b1.elts⟩
  rw [hx, s.one, hl] at hf
  rw [show f.val = _ from hf]
  cases least
  · simp
  · exact ZMod.val_one _
omit f a s
theorem links_mem : Line.links ∈ order := by decide
theorem keep_long (s : St R p order (total order) c) (a : Carried S order) {least : Bool} (hl : R.σ Layout.one = least.toNat) :
    S.keep p ⦃ y => Stores y least (kept R.vals R.σ).1 ⦄ := by
  have small : shown.length + total order < 2 ^ 31 := s.count ▸ s.good.toFormed.count_lt
  refine placed_keep s fit_long a.toSited hl _ (fun i l => if i < 3 then 0 else told R.vals .links (3 * (i / 3 - 1) + l))
    (fun r l => ?_) (fun r i => ?_) (fun r i l => ?_) (fun r i hr hi => ?_) fun r i l hr hi hl => ?_
  · simp only [kept, LinearEquiv.apply_symm_apply, Fin.val_eq_zero r, Nat.mul_zero]
  · simp only [kept, longMask, Fin.val_eq_zero r, Nat.mul_zero, Nat.zero_add]
  · simp only [kept, longMask, LinearEquiv.apply_symm_apply, Fin.val_eq_zero r, Nat.mul_zero, Nat.zero_add]
  · unfold mac.Placed.tie
    refine carried_cell a.toSited hr hi fun x hx lt => spec_bind (index_at _ lt) fun y hy => ?_
    have hx : x.val = i.val := by rw [hx, show r.val = 0 by omega]; simp
    have e := a.tie i hi
    rw [← hx, ← hy, hx] at e
    show _ ⦃ y => Word y ((carrier i.val).elim 0 fun y => told R.vals y.1 y.2) ⦄
    rcases q : carrier i.val with _ | ⟨l, j⟩ <;> rw [q] at e
    · rw [if_pos (UScalar.eq_of_val_eq (e.trans none_val.symm))]
      exact spec.ret fp_zero
    · obtain ⟨m, f, k, rfl, x1, x2, rfl⟩ := carrier_some q
      have top : (Line.tie f k).start + k ≤ _ := start_le List.prefix_rfl m
      have e : y.val = (Line.tie f k).start + (i.val - f) := by simpa only [Option.elim, if_pos m] using e
      rw [if_neg fun z => by rw [z, none_val, U32.max_eq] at e; omega]
      simp only [Std.lift, bind_tc_ok]
      exact told_spec s (l := .tie f k) (i := i.val - f) ((castSize y).trans e) (by omega)
  · have top : Line.links.start + 256971 ≤ _ := start_le List.prefix_rfl links_mem
    unfold mac.Placed.link
    refine spec_bind (width_spec fit_long a.toSited hr) fun x hx => ?_
    by_cases z : i.val < 3
    · rw [if_pos (show i < x by show i.val < x.val; omega), if_pos z]; exact spec.ret fp_zero
    · rw [if_neg (show ¬ i < x by show ¬ i.val < x.val; omega), if_neg z]
      refine spec_bind (slot_spec' fit_long a.toSited hr hi) fun y hy => ?_
      have hy : y.val = i.val / 3 := by rw [hy, show r.val = 0 by omega]; simp
      refine spec_bind (index_at _ (by rw [hy, a.links]; omega)) fun u hu => ?_
      have e := a.link links_mem (i.val / 3) (by omega) (by omega)
      rw [← hy, ← hu, hy] at e
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (Pl.add_is (n := Line.links.start + (3 * (i.val / 3 - 1) + l.val)) (by rw [castSize, e]; omega) (by omega))
        fun t ht => told_spec s ht (by omega)
theorem keep_small (s : St R p ls h c) (a : Bare S) {least : Bool} (hl : R.σ Layout.one = least.toNat) :
    S.keep p ⦃ y => Stores y least (kept R.vals R.σ).2 ⦄ := by
  have cut (i : Fin 3) : i.val / 3 = 0 ∧ i.val % 3 = i.val := by have := i.2; omega
  refine placed_keep s fit_small a.1 hl _ (fun _ _ => 0)
    (fun r l => ?_) (fun r i => ?_) (fun r i l => ?_) (fun r i hr hi => ?_) fun r i l hr hi hl => ?_
  · simp only [kept, small, LinearEquiv.apply_symm_apply, Nat.reduceDiv, Nat.one_mul]
  · simp only [kept, small, Nat.reduceDiv, Nat.one_mul, (cut i).1, (cut i).2, Nat.add_zero]
  · simp only [kept, small, LinearEquiv.apply_symm_apply, Nat.reduceDiv, Nat.one_mul, (cut i).1, (cut i).2, Nat.add_zero, zero_mul,
      add_zero]
  · unfold mac.Placed.tie
    refine carried_cell a.1 hr hi fun x hx lt => spec_bind (index_at _ lt) fun y hy => ?_
    have e : y.val = U32.max := by rw [hy, getElem!_pos S.carried.val _ lt]; exact a.2 _ (List.getElem_mem lt)
    rw [if_pos (UScalar.eq_of_val_eq (e.trans none_val.symm))]
    exact spec.ret fp_zero
  · unfold mac.Placed.link
    refine spec_bind (width_spec fit_small a.1 hr) fun x hx => ?_
    rw [if_pos (show i < x by show i.val < x.val; omega)]; exact spec.ret fp_zero
end Rows
theorem keep_spec {x : graupel_keygen.program.Secrets} (s : St R p order (total order) c) (a : SetsAre x.sets.val order)
    {least : Bool} (hl : R.σ one = least.toNat) :
    graupel_keygen.program.Secrets.keep x p ⦃ y => Keeps least y (kept R.vals R.σ) ⦄ := by
  obtain ⟨A, B, e, hA, hB⟩ := a
  have long : graupel_keygen.layout.LONG.val = 0 := by unfold graupel_keygen.layout.LONG; rfl
  have short : graupel_keygen.layout.SMALL.val = 1 := by unfold graupel_keygen.layout.SMALL; rfl
  unfold graupel_keygen.program.Secrets.keep
  refine spec_bind (index_at _ (by rw [long, e]; simp)) fun A' ha => ?_
  rw [long, e] at ha
  obtain rfl : A' = A := ha
  refine spec_bind (Rows.keep_long s hA hl) fun y hy => ?_
  refine spec_bind (index_at _ (by rw [short, e]; simp)) fun B' hb => ?_
  rw [short, e] at hb
  obtain rfl : B' = B := hb
  exact spec_bind (Rows.keep_small s hB hl) fun z hz => spec.ret ⟨hy, hz⟩
end Refine.GraupelKeygen.Program
