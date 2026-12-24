import Refine.GlazeJoined.Proof.Keys.Newton
import Refine.Glaze.Proof.Nonce.Centres
import Refine.Glaze.Proof.Steer.Base
/-! # The steps of Newton in the code

A copy of Refine.Glaze.Proof.Shape.Ring on the centred game. -/
noncomputable section
namespace Refine.Glaze.Play.Steps
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (set_get read_spec)
open _root_.Glaze.Game.Spec (wide less inverted rooted nearest)
open Nonce (Wide wideOf get_fin sq_range fits128 wide_val wide_ext mass mass_le wideMass wideMass_le mul_wide_spec shl_spec shr_eq)
variable {A B : ℝ}

def fn (a : Wide) : Fin 256 → ℤ := ((wideOf a)[·])
theorem fn_val (a : Wide) (t : Fin 256) : fn a t = (a.val[t.val]!).val := by rw [fn, get_fin, wide_val a t t.isLt]
theorem fn_ext {a : Wide} {f : Fin 256 → ℤ} (h : ∀ t : Fin 256, (a.val[t.val]!).val = f t) : fn a = f :=
  funext fun t => (fn_val a t).trans (h t)
theorem Bd.int {a} (h : Bd a A) {c : ℤ} (le : A ≤ c) (t : Fin 256) : |a t| ≤ c * 2 ^ 96 := by
  have := (h.get t).trans (mul_le_mul_of_nonneg_right le (by positivity))
  exact_mod_cast this
theorem mulw (x y : Wide) (hx : Bd (fn x) A) (hy : Bd (fn y) B) (h : A * B ≤ 2 ^ 30) :
    ring.mul_wide x y ⦃ r => fn r = wide (fn x) (fn y) ⦄ := by
  have sq (z : Wide) : ((Glaze.sq (wideOf z).toList : ℤ) : ℝ) = ∑ t, ((fn z t : ℤ) : ℝ) ^ 2 := by
    rw [sq_range, ← Fin.sum_univ_eq_sum_range (fun e => (wideOf z)[e]! ^ 2)]
    push_cast
    exact sum_congr rfl fun t _ => by rw [fn, get_fin]
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hx 0)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hy 0)
  have both : (1 : ℤ) ^ 2 * (Glaze.sq (wideOf x).toList * Glaze.sq (wideOf y).toList) ≤ (2 ^ 222) ^ 2 := by
    have : ((Glaze.sq (wideOf x).toList : ℤ) : ℝ) * (Glaze.sq (wideOf y).toList : ℤ) ≤ (2 ^ 222) ^ 2 := by
      rw [sq, sq]
      refine (mul_le_mul hx.sum hy.sum (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc _ = A * B * 2 ^ 192 := by ring
        _ ≤ 2 ^ 30 * 2 ^ 192 := by gcongr
        _ = _ := by norm_num
    rw [one_pow, one_mul]
    exact_mod_cast this
  refine spec_mono (mul_wide_spec x y fun k hk => ?_) fun r e => funext fun t => ?_
  · have a := wideMass_le (wideOf x) (wideOf y) k
    have b := mass_le k hk (by positivity) both
    omega
  · rw [fn, e, Nonce.wide, Fin.getElem_fin, Vector.getElem_ofFn]; rfl

abbrev It := core.slice.iter.IterMut I128
/-- A loop that maps each entry through iter_mut. -/
theorem map_loop {β : Type} (f : I128 → Result I128) (s : Slice I128) (P : ℕ → I128 → Prop)
    (hf : ∀ j < s.val.length, f s.val[j]! ⦃ P j ⦄)
    (last : It → (It → It) → β) (body : It × (It → It) → Result (ControlFlow (It × (It → It)) β))
    (hs : ∀ it back v it1 nb, core.slice.iter.IteratorIterMut.next it = ok (some v, it1, nb) →
      body (it, back) = do let v1 ← f v; ok (cont (it1, fun im => back (nb im (some v1)))))
    (hd : ∀ it back it1 nb, core.slice.iter.IteratorIterMut.next it = ok (none, it1, nb) →
      body (it, back) = ok (done (last it1 fun im => back (nb im none)))) :
    loop body (⟨s, 0⟩, fun im => im) ⦃ r => ∃ it back, r = last it back ∧ it.slice = s ∧ Wrote s.val.length s.val.length P back ⦄ := by
  refine loop.spec_decr_nat (fun x => s.val.length - x.1.i)
    (fun x => x.1.slice = s ∧ x.1.i ≤ s.val.length ∧ Wrote s.val.length x.1.i P x.2) _ _ _ ?_ ⟨rfl, Nat.zero_le _, Wrote.start _ _⟩
  rintro ⟨it, back⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases c : it.i < it.slice.val.length
  · obtain ⟨nb, e, hnb⟩ := iterMut_next_some it c
    rw [hs _ _ _ _ _ e]
    rw [h1] at c ⊢
    refine spec_bind (hf _ c) fun v hv => ?_
    exact (spec_ok _).2 ⟨⟨rfl, c, h3.next c hv hnb⟩, by dsimp only; omega⟩
  · rw [hd _ _ _ _ (iterMut_next_none it (by omega))]
    rw [h1] at c
    exact (spec_ok _).2 ⟨it, back, rfl, h1, (by omega : it.i = s.val.length) ▸ h3⟩
theorem wrote {d : Wide} {P back} {it : core.slice.iter.IterMut I128} (h : it.slice = d.to_slice)
    (w : Wrote d.to_slice.val.length d.to_slice.val.length P back) (t : Fin 256) :
    P t (d.from_slice (back it).slice).val[t.val]! := by
  obtain ⟨l, a, -⟩ := w it (by rw [h])
  rw [Array.from_slice_val _ _ (by simpa using l)]
  exact a _ (by simp)
theorem neg_ok (d : Wide) {c : ℤ} (hd : ∀ t, |fn d t| ≤ c * 2 ^ 96) (hc : c ≤ 2 ^ 30) (j : ℕ) (hj : j < 256) :
    -. d.val[j]! ⦃ v => v.val = -(d.val[j]!).val ⦄ := by
  have := abs_le.1 (fn_val d ⟨j, hj⟩ ▸ hd ⟨j, hj⟩)
  have := fits128 (x := -(d.val[j]!).val) (by rw [abs_lt]; dsimp only at this; omega)
  step as ⟨v, e⟩
  exact e
/-- The constant n is added at place 0 of the negated element. -/
theorem lifted (d1 : Wide) (a : Fin 256 → ℤ) (n : ℕ) (hn : n ≤ 3) (i : I128) (hi : i.val = n * 2 ^ 96) (e : ∀ t, fn d1 t = -a t)
    (ha : |a 0| ≤ 2 ^ 30 * 2 ^ 96) : (do
      let i1 ← Array.index_usize d1 0#usize
      let i2 ← i1 + i
      Array.update d1 0#usize i2) ⦃ r => fn r = less n a ⦄ := by
  step with read_spec d1 0#usize (by simp) as ⟨u, eu⟩
  have e0 : u.val = -a 0 := by rw [eu, ← e, fn_val]; rfl
  have := abs_le.1 ha
  have := fits128 (x := u.val + i.val) (by rw [abs_lt]; omega)
  step as ⟨v, ev⟩
  step as ⟨r, er⟩
  refine fn_ext fun t => ?_
  rw [er, set_get d1 0#usize v t (by simp), less]
  by_cases c : t = 0
  · subst c; rw [if_pos rfl, if_pos (by rfl), ev, e0, hi]; ring
  · rw [if_neg c, if_neg (show ¬ t.val = (0#usize).val from fun z => c (Fin.ext z)), ← fn_val, e, zero_sub]
theorem shl_wide (n : I128) (h : |n.val| ≤ 3) : n <<< ring.WIDE ⦃ z => z.val = n.val * 2 ^ 96 ⦄ := by
  have hW : ring.WIDE.val = 96 := by simp [ring.WIDE]
  have := abs_le.1 h
  exact hW ▸ shl_spec n ring.WIDE (by omega) (by rw [hW, abs_lt]; omega)

theorem inverse_step (a x : Wide) (ha : Bd (fn a) 3) (hx : Bd (fn x) (2 ^ 11)) :
    ring.inverse_step_wide a x ⦃ r => fn r = wide (fn x) (less 2 (wide (fn a) (fn x))) ⦄ := by
  have b1 := ha.wide hx
  unfold ring.inverse_step_wide ring.inverse_step_wide_loop
  step with mulw a x ha hx (by norm_num) as ⟨d, ed⟩
  rw [← ed] at b1 ⊢
  have c1 := b1.int (c := 2 ^ 13) (by norm_num)
  simp only [lift, Array.to_slice_mut, core.slice.Slice.iter_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (map_loop (-. ·) d.to_slice (fun j v => v.val = -(d.val[j]!).val) (fun j hj => by simpa using neg_ok d c1 (by norm_num) j (by simpa using hj))
    (fun it back => back it) _ (fun _ _ _ _ _ e => by simp only [ring.inverse_step_wide_loop.body, e, bind_tc_ok]; rfl)
    fun _ _ _ _ e => by simp only [ring.inverse_step_wide_loop.body, e, bind_tc_ok]; rfl) ?_
  rintro _ ⟨it, back, rfl, h, w⟩
  step with shl_wide 2#i128 (by decide) as ⟨i, ei⟩
  rw [← bind_assoc, ← bind_assoc]
  refine spec_bind (Pₘ := fun r => fn r = less 2 (fn d)) ?_ fun r er => ?_
  · rw [bind_assoc]
    exact lifted _ (fn d) 2 (by norm_num) i ei (fun t => by rw [fn_val, wrote h w t, fn_val]) ((c1 0).trans (by norm_num))
  · have b2 := b1.less 2
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, ← er] at b2
    rw [← er]
    exact mulw x r hx b2 (by norm_num)
theorem root_step (b r : Wide) (hb : Bd (fn b) 2) (hr : Bd (fn r) 9) :
    ring.inverse_sqrt_step_wide b r ⦃ y => fn y = half (fn b) (fn r) ⦄ := by
  have b0 := hr.wide hr
  have b1 := hb.wide b0
  unfold ring.inverse_sqrt_step_wide ring.inverse_sqrt_step_wide_loop0 ring.inverse_sqrt_step_wide_loop1 half
  step with mulw r r hr hr (by norm_num) as ⟨a, ea⟩
  rw [← ea] at b0 b1 ⊢
  step with mulw b a hb b0 (by norm_num) as ⟨d, ed⟩
  rw [← ed] at b1 ⊢
  have c1 := b1.int (c := 2 ^ 13) (by norm_num)
  simp only [lift, Array.to_slice_mut, core.slice.Slice.iter_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (map_loop (-. ·) d.to_slice (fun j v => v.val = -(d.val[j]!).val) (fun j hj => by simpa using neg_ok d c1 (by norm_num) j (by simpa using hj))
    (fun it back => back it) _ (fun _ _ _ _ _ e => by simp only [ring.inverse_sqrt_step_wide_loop0.body, e, bind_tc_ok]; rfl)
    fun _ _ _ _ e => by simp only [ring.inverse_sqrt_step_wide_loop0.body, e, bind_tc_ok]; rfl) ?_
  rintro _ ⟨it, back, rfl, h, w⟩
  step with shl_wide 3#i128 (by decide) as ⟨i, ei⟩
  rw [← bind_assoc, ← bind_assoc]
  refine spec_bind (Pₘ := fun r => fn r = less 3 (fn d)) ?_ fun z ez => ?_
  · rw [bind_assoc]
    exact lifted _ (fn d) 3 (by norm_num) i ei (fun t => by rw [fn_val, wrote h w t, fn_val]) ((c1 0).trans (by norm_num))
  have b2 := b1.less 3
  rw [show ((3 : ℕ) : ℤ) = 3 from rfl, ← ez] at b2
  step with mulw r z hr b2 (by norm_num) as ⟨out, eo⟩
  rw [← ez, ← eo]
  refine spec_bind (map_loop (· >>> 1#i32) out.to_slice (fun j v => v.val = (out.val[j]!).val / 2) (fun j hj => ?_)
    (fun it back => (it, back)) _ (fun _ _ _ _ _ e => by simp only [ring.inverse_sqrt_step_wide_loop1.body, e, bind_tc_ok]; rfl)
    fun _ _ _ _ e => by simp only [ring.inverse_sqrt_step_wide_loop1.body, e, bind_tc_ok]; rfl) ?_
  · step as ⟨v, e⟩
    rw [e, shr_eq]; simp
  rintro _ ⟨it, back, rfl, h, w⟩
  exact (spec_ok _).2 (fn_ext fun t => by rw [wrote h w t, fn_val])

/-- A loop of two turns. -/
theorem twice (f : Wide → Result Wide)
    (body : core.ops.range.Range I32 × Wide → Result (ControlFlow (core.ops.range.Range I32 × Wide) Wide))
    (hs : ∀ it s i it1, core.iter.range.IteratorRange.next core.iter.range.StepI32 it = ok (some i, it1) →
      body (it, s) = do let s1 ← f s; ok (cont (it1, s1)))
    (hd : ∀ it s it1, core.iter.range.IteratorRange.next core.iter.range.StepI32 it = ok (none, it1) → body (it, s) = ok (done s))
    (s : Wide) {P Q : Wide → Prop} (h1 : f s ⦃ P ⦄) (h2 : ∀ x, P x → f x ⦃ Q ⦄) :
    loop body (⟨0#i32, 2#i32⟩, s) ⦃ Q ⦄ := by
  refine Steer.signed_loop Steer.steps32 body (fun k x => match k with | 0 => x = s | 1 => P x | _ => Q x) Q 2 _ rfl ?_ ?_ _ rfl s rfl
  · intro k i it it' x _ hk e hx
    rw [hs _ _ _ _ e]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact spec_bind (hx ▸ h1) fun y hy => (spec_ok _).2 (.inl ⟨y, rfl, hy⟩)
    · exact spec_bind (h2 x hx) fun y hy => (spec_ok _).2 (.inl ⟨y, rfl, hy⟩)
  · intro it it' x e hx
    rw [hd _ _ _ e]
    exact (spec_ok _).2 ⟨x, rfl, hx⟩

end Refine.Glaze.Play.Steps
