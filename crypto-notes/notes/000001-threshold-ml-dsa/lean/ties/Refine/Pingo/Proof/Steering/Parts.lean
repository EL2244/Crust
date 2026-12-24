import Refine.Pingo.Proof.Steering.Offset
/-! # The parts of the point, and the six places -/
noncomputable section
namespace Refine.Pingo.St
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow Finset
open Common (Bytes Fq q)
open _root_.JointTest (Rules bestOffset largest offsetVec)
open Refine.Glaze.Steer (Has Upto u32 row_set rows_spec)
open Refine.Glaze.Play (key65 Cols)
open Refine.Glaze.Steering (phase coarse turn sign grid)
open Refine.Mldsa (Poly read_spec set_get)
open Refine.Glaze.Ans (get_set q_eq)
open Ch
open Common (highBits lowBits)
variable {T : steer.Table} {k : Pub} {dev : ℕ}

theorem turned_spec (a : Poly) (f : ℕ → ℤ) (ha : ∀ i < 256, u32 a.val[i]! = f i ∧ f i < q) (e i : Usize) (he : e.val < 512) (hi : i.val < 256) :
    steer.turned a e i ⦃ r => r.val < q ∧ (r.val : Fq) = (sign e.val * turn f (e.val % 256) i.val : ℤ) ⦄ := by
  obtain ⟨j, ej, hj⟩ := plus i 512#usize (by simp; omega)
  have hj : j.val = i.val + 512 := hj
  obtain ⟨m, em, hm⟩ := minus j e (by omega)
  unfold steer.turned
  simp only [ej, em, bind_tc_ok]
  step as ⟨t, ht⟩
  have v (n : ℕ) (hn : n < 256) : (a.val[n]!).val < q ∧ ((a.val[n]!).val : Fq) = (f n : ℤ) := by
    obtain ⟨x, y⟩ := ha n hn
    exact ⟨by rw [← x] at y; exact_mod_cast y, by rw [← x]; simp⟩
  split <;> rename_i d
  · have d : t.val < 256 := d
    rw [rd (N := 256#usize) a t d, spec_ok]
    refine ⟨(v _ d).1, (v _ d).2.trans (congrArg _ ?_)⟩
    unfold sign turn
    split_ifs <;> first | (exfalso; omega) | (simp only [one_mul, neg_mul, neg_neg]; exact congrArg f (by omega))
  · have d : ¬ t.val < 256 := d
    obtain ⟨n, en, hn⟩ := minus t 256#usize (by simp; omega)
    have hn : n.val = t.val - 256 := hn
    rw [en, bind_tc_ok, rd (N := 256#usize) a n (by simp; omega), bind_tc_ok]
    refine spec_mono (Mldsa.sub_spec _ _ (by decide) (v _ (by omega)).1) fun r h => ⟨h.1, ?_⟩
    rw [h.2, (v _ (by omega)).2, show ((0#u32 : U32).val : Fq) = 0 by simp, zero_sub, ← Int.cast_neg]
    refine congrArg _ ?_
    unfold sign turn
    split_ifs <;> first | (exfalso; omega) | (simp only [one_mul, neg_mul, neg_inj]; exact congrArg f (by omega))

abbrev s32 (x : I32) : ℤ := x.val
theorem parts_rows (h : TableIs T k dev) (w : Slice Poly) (W : ℕ → ℕ → ℤ) (hw : Has u32 w.val 6 W) (hW : ∀ r i, W r i < q) (b e : Usize)
    (hb : b.val < 8) (he : e.val < 512) (D : ℕ → ℕ → ℤ × ℤ)
    (hD : ∀ r i, D r i = Fips204.decompose Fips204.ml65 ((W r i + sign e.val * turn (col k 0 r) (e.val % 256) i + turn (col k 1 r) b.val i : ℤ) : Fq)) :
    steer.parts T w b e ⦃ hi lo => Has u32 hi.val 6 (fun r i => (D r i).1) ∧ Has s32 lo.val 6 fun r i => (D r i).2 ⦄ := by
  unfold steer.parts
  simp only [K_eq, bind_tc_ok]
  step with rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 6#usize as ⟨v, lv, _⟩
  unfold steer.parts_loop0
  refine index_loop _ (fun r (y : steer.Table × alloc.vec.Vec Poly × Std.Array (Std.Array I32 256#usize) 6#usize) => y.1 = T ∧
    Upto u32 6 (fun r i => (D r i).1) r y.2.1.val ∧ Upto s32 6 (fun r i => (D r i).2) r y.2.2.val) _ _ _ _ (by simp) ⟨rfl, ⟨lv, nofun⟩, Std.Array.property _, nofun⟩ ?_ ?_
  · rintro r it it' ⟨T', hi, lo⟩ hr e1 ⟨eT, a1, a2⟩
    obtain rfl : T = T' := eT.symm
    have hr : r.val < 6 := hr
    simp only [steer.parts_loop0.body, e1, bind_tc_ok, uncurry_apply_pair]
    have : steer.parts_loop0_loop0 ⟨0#usize, 256#usize⟩ T w b e hi lo r ⦃ y => y.1 = T ∧
        Upto u32 6 (fun r i => (D r i).1) (r.val + 1) y.2.1.val ∧ Upto s32 6 (fun r i => (D r i).2) (r.val + 1) y.2.2.val ⦄ := by
      unfold steer.parts_loop0_loop0
      refine index_loop _ (fun n (y : alloc.vec.Vec Poly × Std.Array (Std.Array I32 256#usize) 6#usize) =>
        (Upto u32 6 (fun r i => (D r i).1) r.val y.1.val ∧ ∀ i < n, u32 (y.1.val[r.val]!).val[i]! = (D r.val i).1) ∧
        Upto s32 6 (fun r i => (D r i).2) r.val y.2.val ∧ ∀ i < n, s32 (y.2.val[r.val]!).val[i]! = (D r.val i).2) _ _ _ _ (by simp) ⟨⟨a1, nofun⟩, a2, nofun⟩ ?_ ?_
      · rintro i it it' ⟨x, y⟩ hi e2 ⟨⟨b1, b2⟩, b3, b4⟩
        have hi : i.val < 256 := hi
        dsimp only at b1 b2 b3 b4
        have c (s : ℕ) (hs : s < 2) (n) (hn : n < 256) := And.intro ((h.cols s hs).2 r.val hr n hn) (col_range k s r.val n).2
        simp only [steer.parts_loop0_loop0.body, e2, bind_tc_ok, uncurry_apply_pair, rd T.columns 0#usize (by simp), rd T.columns 1#usize (by simp),
          rdv _ r ((h.cols 0 (by omega)).1 ▸ hr), rdv _ r ((h.cols 1 (by omega)).1 ▸ hr), rds w r (hw.1 ▸ hr), params.FORMAT, glaze.params.Format.set,
          show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl]
        step with turned_spec _ _ (c 0 (by omega)) e i he hi as ⟨t1, l1, v1⟩
        step with turned_spec _ _ (c 1 (by omega)) b i (by omega) hi as ⟨t2, l2, v2⟩
        step with Mldsa.add_spec t1 t2 l1 l2 as ⟨s, l3, v3⟩
        rw [rd (N := 256#usize) _ i hi, bind_tc_ok]
        have g := hw.2 _ hr _ hi
        step with Mldsa.add_spec _ s (by have := hW r.val i.val; rw [← g] at this; exact_mod_cast this) l3 as ⟨z, l4, v4⟩
        step with Mldsa.decompose_spec _ z l4 as ⟨r1, r0, hd⟩
        have hd : ((r1.val : ℤ), r0.val) = D r.val i.val := by
          rw [hd, hD, v4, v3, v1, v2, ← g, Nat.mod_eq_of_lt (show b.val < 256 by omega), show sign b.val = 1 from if_pos (by omega)]
          congr 1; push_cast; ring
        obtain ⟨k1, x1, y1⟩ := poke_vec x r (b1.1 ▸ hr)
        obtain ⟨k2, x2, y2⟩ := poke_arr y r hr
        simp only [x1, x2, bind_tc_ok, uncurry_apply_pair]
        rw [upd (N := 256#usize) _ i _ hi, bind_tc_ok, upd (N := 256#usize) _ i _ hi, bind_tc_ok, spec_ok]
        have g1 := poked_get x.val (r := r.val) (i := i) r1 (b1.1 ▸ hr) hi
        have g2 := poked_get y.val (r := r.val) (i := i) r0 (by rw [b3.1]; exact hr) hi
        refine ⟨_, rfl, ⟨by rw [y1, poked_length, b1.1], fun r' hr' j hj => ?_⟩, fun j hj => ?_, ⟨Std.Array.property _, fun r' hr' j hj => ?_⟩, fun j hj => ?_⟩
        · rw [y1, g1, if_neg (by omega)]; exact b1.2 r' hr' j hj
        · rw [y1, g1]
          by_cases c : j = i.val
          · rw [if_pos ⟨rfl, c⟩, c, ← hd]
          · rw [if_neg (fun h => c h.2)]; exact b2 j (by omega)
        · rw [y2, g2, if_neg (by omega)]; exact b3.2 r' hr' j hj
        · rw [y2, g2]
          by_cases c : j = i.val
          · rw [if_pos ⟨rfl, c⟩, c, ← hd]
          · rw [if_neg (fun h => c h.2)]; exact b4 j (by omega)
      · rintro it it' ⟨x, y⟩ e2 ⟨⟨b1, b2⟩, b3, b4⟩
        simp only [steer.parts_loop0_loop0.body, e2, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, rfl, ⟨b1.1, fun r' hr' j hj => ?_⟩, b3.1, fun r' hr' j hj => ?_⟩ <;> by_cases c : r' = r.val
        · rw [c]; exact b2 j hj
        · exact b1.2 r' (by omega) j hj
        · rw [c]; exact b4 j hj
        · exact b3.2 r' (by omega) j hj
    refine spec_bind this ?_
    rintro ⟨_, x, y⟩ g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  · rintro it it' ⟨_, x, y⟩ e1 ⟨-, a⟩
    simp only [steer.parts_loop0.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩

theorem high_val (r : Fq) : (((Common.useHint false r).val : ℕ) : ℤ) = (Common.decompose r).1 := by
  have := Fips204.decompose_range (p := Fips204.ml65) (Mldsa.par_stock .MlDsa65) r
  rw [Fips204.decompose_eq rfl, show (q - 1) / (2 * Fips204.ml65.gamma2) = 16 from rfl] at this
  simp only [Common.useHint_form, Bool.false_eq_true, if_false, ZMod.val_intCast]
  exact Int.emod_eq_of_lt this.1 this.2.1
theorem parts_spec (h : TableIs T k dev) (w : Slice Poly) (W : ℕ → ℕ → ℤ) (hw : Has u32 w.val 6 W) (hW : ∀ r i, W r i < q) (b e : Usize)
    (hb : b.val < 8) (he : e.val < 512) (p : Common.Vec 6 Fq) (hp : ∀ y : Place6, ((W (y.val / 256) (y.val % 256) +
      sign e.val * turn (col k 0 (y.val / 256)) (e.val % 256) (y.val % 256) + turn (col k 1 (y.val / 256)) b.val (y.val % 256) : ℤ) : Fq) = p y) :
    steer.parts T w b e ⦃ hi lo => HighIs hi.val (highBits p) ∧ LowIs lo (lowBits p) ⦄ := by
  refine spec_mono (parts_rows h w W hw hW b e hb he _ fun _ _ => rfl) ?_
  rintro ⟨hi, lo⟩ ⟨g1, g2⟩
  refine ⟨⟨g1.1, fun y => ?_⟩, fun y => ?_⟩
  · have := g1.2 (y.val / 256) (by omega) (y.val % 256) (by omega)
    beta_reduce at this
    rw [hp, Fips204.decompose_eq rfl, ← high_val] at this
    exact Int.natCast_inj.1 this
  · have := g2.2 (y.val / 256) (by omega) (y.val % 256) (by omega)
    beta_reduce at this
    rw [hp, Fips204.decompose_eq rfl] at this
    exact this
/-- The first lines of steer: the sum, the offset and the parts are those of the rules. -/
theorem front_spec (h : TableIs T k dev) (cells : Slice (Std.Array U16 256#usize)) (t : Usize) (x : Common.Pad 10) (ht : t.val < 2 ^ 16)
    (hc : cells.val.flatMap (nats ·.val) = List.ofFn (x · |>.val)) : let ρ := Rules.spec t.val dev
    glaze.steer.summed params.CELL cells t ⦃ w => steer.Table.best_offset T w.deref ⦃ b e =>
      (e.val, b.val) = ((ρ.offset k x).1.val, (ρ.offset k x).2.val) ∧ steer.parts T w.deref b e ⦃ hi lo =>
        HighIs hi.val (highBits (ρ.point k x)) ∧ LowIs lo (lowBits (ρ.point k x)) ⦄ ⦄ ⦄ := by
  intro ρ
  have hx : Glaze.cellsOf cells.val = Glaze.Play.padList x := hc
  have l6 : cells.val.length = 6 := by
    have := Glaze.Steer.cells_length cells.val
    rw [hx, Glaze.Play.padList, List.length_ofFn] at this; omega
  refine spec_mono (Glaze.Steer.summed_spec (key65 dev (col k) []) _ (by simp [params.CELL]) cells t ht) fun w hw => ?_
  rw [l6, hx, ← deref_val] at hw
  refine spec_mono (best_spec (t0 := []) _ h _ hw) ?_
  rintro ⟨b, e⟩ hb
  rw [Glaze.Play.best_eq (cols k)] at hb
  have o : ρ.offset k x = bestOffset t.val dev k.1.2 x := by simp only [ρ, Rules.spec]
  obtain ⟨e1, e2⟩ : b.val = (bestOffset t.val dev k.1.2 x).2.val ∧ e.val = (bestOffset t.val dev k.1.2 x).1.val := Prod.mk.inj hb
  have pt (y : Place6) := Glaze.Play.moved_eq (dev := dev) (t0 := []) (cols k) (Glaze.Steering.image (key65 dev (col k) []) (Glaze.Play.padList x) t.val) (bestOffset t.val dev k.1.2 x) y
  simp only [Glaze.Steering.moved, Glaze.Play.offsetOf, ZMod.intCast_mod, ← e1, ← e2] at pt
  have pt2 (y : Place6) := (pt y).trans (show _ = ρ.point k x y by
    rw [Glaze.Play.image_eq, Int.cast_natCast, ZMod.natCast_zmod_val, Glaze.Play.point_spec, Pi.add_apply])
  have rg (r i : ℕ) := (Glaze.Steer.image_range (key65 dev (col k) []) (Glaze.Play.padList x) t.val r i).2
  have l1 : b.val < 8 := e1 ▸ Fin.isLt _
  have l2 : e.val < 512 := e2 ▸ ZMod.val_lt _
  refine ⟨by rw [o, e1, e2], ?_⟩
  generalize ρ.point k x = p at pt2 ⊢
  generalize Glaze.Steering.image (key65 dev (col k) []) (Glaze.Play.padList x) t.val = W at pt2 rg hw
  exact parts_spec h _ W hw rg b e l1 l2 p pt2

end Refine.Pingo.St
