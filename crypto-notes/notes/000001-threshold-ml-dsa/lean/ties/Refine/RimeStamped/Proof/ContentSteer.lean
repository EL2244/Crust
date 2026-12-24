import Refine.RimeStamped.Abs
/-! # steer.rs at one choice -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime Steer
theorem admissible_at (level : params.Level) (filter : I64) (c : Poly) (hl : Is87 level) {F : ℕ} (hf : filter.val = F)
    (hc : In1 (-1) 2 c) : rime.steer.admissible level filter c ⦃ r => r = admissible F (pz c) ⦄ := by
  have one (k : Fin 256) : |pz c k| ≤ 1 := by have := hc k k.isLt; rw [abs_le]; unfold pz; omega
  have one' (k : Fin 256) : |conj (pz c) k| ≤ 1 := by
    unfold conj; split_ifs
    · exact one _
    · rw [abs_neg]; exact one _
  unfold rime.steer.admissible
  refine spec_bind (turns_spec c) fun t ht => spec_bind (conj_spec c fun k hk => by have := hc k hk; omega) fun p hp => ?_
  have hs (k) : |times (pz c) (pz p) k| ≤ 256 := hp ▸ sum_flat _ one _ one' k
  refine spec_bind (mul_turns_spec t p ht one (fun k hk => ?_) fun k => (hs k).trans_lt (by norm_num)) fun a ha => ?_
  · have := abs_le.1 (one' ⟨k, hk⟩)
    rw [← hp] at this; unfold pz at this; dsimp only at this; omega
  rw [← ha] at hs
  have : rime.steer.admissible_loop { start := 1#usize, «end» := 128#usize } a 0#i64 ⦃ s =>
      s.val = ∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, pz a m ^ 2 ⦄ := by
    unfold rime.steer.admissible_loop
    refine range_loop _ 128 (fun i (x : I64) => 1 ≤ i ∧ x.val = ∑ k : Fin 256 with k.val < i, (if 1 ≤ k.val then pz a k ^ 2 else 0) ∧
      x.val.natAbs ≤ i * 65536) _ _ _ rfl (by decide) ⟨le_rfl, ?z, Nat.zero_le _⟩ ?_ ?_
    case z => exact (sum_eq_zero fun k hk => if_neg (by have : k.val < 1 := (mem_filter.1 hk).2; omega)).symm
    · rintro i it it' s hi e ⟨h2, h3, h4⟩
      have hi' : i.val < 256 := by omega
      unfold rime.steer.admissible_loop.body
      dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
      refine spec_bind (array_index a i hi') fun x hx => spec_bind (array_index a i hi') fun y hy => ?_
      have ex : x.val = pz a ⟨_, hi'⟩ := by rw [hx]; rfl
      have ey : y.val = pz a ⟨_, hi'⟩ := by rw [hy]; rfl
      have h49 := abs_le.1 (hs ⟨_, hi'⟩)
      have hm : 0 ≤ x.val * y.val ∧ x.val * y.val ≤ 65536 := by
        rw [ex, ey]; exact ⟨mul_self_nonneg _, by nlinarith [h49.1, h49.2]⟩
      have cx : (IScalar.cast .I64 x).val = x.val := by simp
      have cy : (IScalar.cast .I64 y).val = y.val := by simp
      refine spec_bind (times64 _ _ (by rw [cx, cy]; omega)) fun v hv => ?_
      rw [cx, cy] at hv
      refine spec_bind (add64 _ _ (by omega)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, by omega, ?_, by omega⟩
      rw [sum_below_succ _ _ hi', ← h3, if_pos h2, hs', hv, ex, ey, sq]
    · rintro it s e ⟨_, h3, _⟩
      unfold rime.steer.admissible_loop.body
      dsimp only; rw [e]; simp only [bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h3, ← sum_filter, filter_filter]
      exact sum_congr (filter_congr fun k _ => by omega) fun _ _ => rfl
  refine spec_bind this fun s hs' => ?_
  rw [ha, hp] at hs'
  unfold admissible
  rw [← hs', ← ht.count, decide_eq_true one, Bool.true_and]
  have := hl.tau
  split
  · rename_i w
    refine (spec_ok _).2 ?_
    rw [w, this, decide_eq_true rfl, Bool.true_and, ← hf]; rfl
  · rename_i w
    refine (spec_ok _).2 ?_
    rw [decide_eq_false fun h => w (UScalar.eq_of_val_eq (h.trans this.symm)), Bool.false_and]
/-- The first candidate of the masked form is the one cell of this form. -/
theorem cells_first (A : Mat) (hidden : ℕ) (W : Vec 8 Fq) : (MaskedForm.cells A hidden W).w1 0 = (cells A hidden W).w1 ∧
    (MaskedForm.cells A hidden W).shift = (cells A hidden W).shift :=
  ⟨funext fun p => by
    simp only [MaskedForm.cells, cells, MaskedForm.flip, Fin.val_zero, Nat.zero_testBit, Bool.false_eq_true, false_and, exists_false, if_false,
      Int.cast_zero, add_zero, ofFn_get], rfl⟩
/-- The pick on the point of the cells C, when FIPS 204's hash is F. -/
def pickOn (F : Bytes → Out) (filt : ℕ) (mu : Bytes) (w1 : Vec 8 (ZMod 16)) : Option Pick :=
  if admissible filt (pickOf F mu w1).c then some (pickOf F mu w1) else none
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
theorem steer_one (hX : Computes φ O) (level : params.Level) (t : rime.steer.Table) (hidden : U64) (filter : I64)
    (choices : Usize) (mu : Array U8 64#usize) (w : Slice Poly) {A : Mat} {key W : Vec 8 Fq} (hl : Is87 level)
    (ht : IsTable t A key) (hh : hidden.val < 2 ^ 16) (hf : filter.val = ρ.filt) (hc : choices.val = 1) (hw : IsVq 8 w.val W) :
    rime.steer.steer level t hidden filter choices mu w ⦃ r =>
      Option.Rel (fun x y => IsPick (ρ := ρ) x (cells A hidden.val W) (bytes mu.val) y) r
        (pickOn (fipsAt O) ρ.filt (bytes mu.val) (cells A hidden.val W).w1) ⦄ := by
  unfold rime.steer.steer
  refine spec_bind (vec_phases_spec w hw) fun ph hph => ?_
  have hph' : Phased ph.deref.val (phase W) := by rwa [deref_val]
  refine spec_bind (best_offset_spec level hl t ht hidden hh _ hph') fun kappa hk => ?_
  have hκ := ((phases A W).best hidden.val).isLt
  refine spec_bind (UScalar.cast_inBounds_spec .Usize kappa (by clear * -; scalar_tac)) fun k ek => ?_
  refine spec_bind (cells_spec t ht _ hph' k _ (ek.trans hk)) ?_
  rintro ⟨w1, off⟩ ⟨⟨l1, l2⟩, h1, h2⟩
  refine spec_bind (nearest_spec off.deref (by rwa [deref_val])) fun near hn => ?_
  have hQ := steer_q
  refine spec_bind (U64.mul_spec (by clear * - hh; scalar_tac)) fun i1 e1 => ?_
  refine spec_bind (U64.div_spec _ (by decide)) fun i2 e2 => ?_
  refine spec_bind (Pₘ := fun x : U64 => x.val = 2 ^ 19) (by clear * -; step as ⟨x, e⟩; rw [e]; simp [U64.size, U64.numBits]) fun i3 e3 => ?_
  replace e1 : i1.val = hidden.val * 24 := e1
  replace e2 : i2.val = i1.val / 10 := e2
  refine spec_bind (U64.mul_spec (by clear * - hh e1 e2 e3; scalar_tac)) fun i4 e4 => ?_
  refine spec_bind (U64.div_spec _ (by rw [hQ]; decide)) fun i5 e5 => ?_
  rw [e4, e3, e2, e1, hQ] at e5
  refine spec_bind (UScalar.cast_inBounds_spec .U16 i5 (by clear * - hh e5; scalar_tac)) fun reach hr => ?_
  rw [e5] at hr
  have hC := cells_eq A hidden.val W _ _ h1 h2
  have hv (p) : cellV (phases A W) ((phases A W).best hidden.val) p < 65536 := ZMod.val_lt _
  rw [deref_val] at hn
  obtain ⟨c1, c2⟩ := cells_first A hidden.val W
  generalize cells A hidden.val W = D at c1 c2 ⊢
  generalize MaskedForm.cells A hidden.val W = C at hC c1 c2
  unfold rime.steer.steer_loop
  refine index_loop _ (fun n (x : I64 × Option rime.steer.Pick) => if n = 0 then x.2 = none ∧ x.1.val = 2 ^ 63 - 1 else
    Option.Rel (fun x y => IsPick (ρ := ρ) x D (bytes mu.val) y) x.2 (pickOn (fipsAt O) ρ.filt (bytes mu.val) D.w1)) _ _ _ _
    (Nat.zero_le _) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨best, pick⟩ hi e hI
    have i0 : i.val = (0 : Fin 8).val := by show i.val = 0; omega
    rw [if_pos (show i.val = 0 from i0)] at hI
    obtain ⟨rfl, eb⟩ : pick = none ∧ best.val = 2 ^ 63 - 1 := hI
    unfold rime.steer.steer_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (flipped_spec w1.deref off.deref near i (by rwa [deref_val]) (by rwa [deref_val]) _ 0 hn i0
      (fun p => by have := hv p; rw [deref_val, h1]; omega) fun p => by rw [deref_val, h2]; omega) ?_
    rintro ⟨w', o'⟩ ⟨⟨g0, g0'⟩, g1, g2⟩
    simp only [deref_val] at g1 g2
    have ew (i : Fin (8 * 256)) : coef w'.val i = (C.w1 0 i).val := by
      have r16 : 0 ≤ vz 8 w'.val i ∧ vz 8 w'.val i < 16 := by rw [g1]; omega
      have : ((vz 8 w'.val i : ℤ) : ZMod 16) = C.w1 0 i := by
        rw [g1, hC]
        refine (ZMod.intCast_mod _ 16).trans ?_
        push_cast; exact add_eq_left.2 rfl
      rw [← this, ZMod.val_intCast]; exact (Int.emod_eq_of_lt r16.1 r16.2).symm
    have eo : off6 o'.val = C.o 0 := by rw [hC]; exact funext g2
    rw [c1] at ew
    refine spec_bind (Pₘ := fun x : rime.steer.Pick => x.shift = kappa ∧ x.w1 = w' ∧ Chal 60 x.c ∧ pz x.c = (pickOf (fipsAt O) (bytes mu.val) D.w1).c ∧
      bytes x.ctilde.val = (pickOf (fipsAt O) (bytes mu.val) D.w1).ctilde) ?_ fun x ⟨x1, x2, hb, hz, hd⟩ => ?_
    · unfold rime.steer.candidate
      refine spec_bind (commitment_hash_spec hX hl mu w'.deref (x := D.w1) (by rw [deref_val]; exact ⟨g0, ew⟩)) fun d hd => ?_
      refine spec_bind (sample_in_ball_spec hX d.deref _ hl.tau) fun z ⟨hz, hb⟩ => (spec_ok _).2 ?_
      rw [← take_cut] at hd
      rw [deref_val, hd] at hz
      exact ⟨rfl, rfl, hb, by rw [hz]; simp only [pickOf, fipsAt], by rw [hd]; simp only [pickOf, fipsAt]⟩
    refine spec_bind (turns_spec x.c) fun u hu => ?_
    have sc := hint_score_spec t.low.deref (key := key) (by rw [deref_val]; exact ht.rows.2) (by rw [deref_val]; exact ht.low) u hu hb.1
      o'.deref (by rwa [deref_val]) reach (hidden := hidden.val) hr (by omega) best
    refine spec_bind sc fun s ⟨s1, _, s3⟩ => ?_
    rw [if_pos (show s < best by show s.val < best.val; omega)]
    refine spec_bind (admissible_at level filter x.c hl hf fun k hk => by
      have := abs_le.1 (hb.1 ⟨k, hk⟩); unfold pz at this; dsimp only at this; omega) fun b eb => ?_
    rw [hz] at eb
    split
    · rename_i a
      rw [eb] at a
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_neg (Nat.succ_ne_zero _), pickOn, if_pos a]
      refine .some ⟨by rw [x1, hk, ← c2, hC], ⟨x2 ▸ g0, x2 ▸ ew, rfl⟩, ⟨hd, ?_⟩, hz, a⟩
      rw [← Rust.bytes_length, hd, pickOf, take, List.length_take, List.length_ofFn]; rfl
    · rename_i a
      rw [eb] at a
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_neg (Nat.succ_ne_zero _), pickOn, if_neg a]; exact .none
  · rintro it it' ⟨best, pick⟩ e hI
    unfold rime.steer.steer_loop.body
    simp only [e, bind_tc_ok]
    rw [if_neg (by omega)] at hI
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
end Rime.Mldsa87.StampedTie
