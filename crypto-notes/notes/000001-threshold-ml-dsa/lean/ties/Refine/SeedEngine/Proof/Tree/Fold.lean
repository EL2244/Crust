import Refine.SeedEngine.Proof.Tree.Sums
import Refine.SeedEngine.Proof.Tree.Pairs
/-! # A round on a layer, in place -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

namespace InPlace
theorem up_to_spec (m n : Usize) : link.tree.up_to m n ⦃ r => r.val = min m.val n.val ⦄ := by
  unfold link.tree.up_to
  split <;> simp only [spec_ok] <;> scalar_tac
theorem wipe_each (l : List k.K) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket.zeroize k.K.Insts.ZeroizeDefaultIsZeroes) l = .ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x l ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨y, hy, -⟩ := spec_imp_exists defaultK_spec
    have hy' : zeroize.Zeroize.Blanket.zeroize k.K.Insts.ZeroizeDefaultIsZeroes x = .ok y := hy
    exact ⟨⟨y :: m.val, by simp [m.property]⟩, by simp only [zeroize.each, hy', hm, bind_tc_ok]⟩
theorem wipeK_spec (s : Slice k.K) :
    Slice.Insts.ZeroizeZeroize.zeroize k.K.Insts.ZeroizeDefaultIsZeroes s ⦃ r => r.val.length = s.val.length ⦄ := by
  obtain ⟨m, hm⟩ := wipe_each s.val
  simp [Slice.Insts.ZeroizeZeroize.zeroize, hm, m.property]
theorem vec_set {T : Type} (v : alloc.vec.Vec T) (i : ℕ) (l : List T) : (v.setSlice! i l).val = v.val.setSlice! i l := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
theorem fill_ones (s : Slice k.K) : core.slice.Slice.fill k.K.Insts.CoreCloneClone s k.K.ONE ⦃ r =>
    r.val.length = s.val.length ∧ ∀ j < s.val.length, elK r.val[j]! = 1 ⦄ := by
  refine spec_mono (core.slice.Slice.fill.spec k.K.Insts.CoreCloneClone s k.K.ONE ((spec_ok _).2 rfl)) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, fun j hj => ?_⟩
  rw [h2, getElem!_pos _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate, elK_one]
theorem run_val : link.tree.RUN.val = 64 := by simp [link.tree.RUN]
theorem bindAt_shift (s : K) (f g : ℕ → K) (first count n : ℕ) (h : ∀ j < 4 * count, g j = f (4 * first + j)) (hn : n < 2 * count) :
    bindAt s g n = bindAt s f (2 * first + n) := by
  unfold bindAt
  rw [h _ (by omega), h _ (by omega), show (2 * first + n) / 2 = first + n / 2 by omega, show (2 * first + n) % 2 = n % 2 by omega]
  rw [show 4 * first + (4 * (n / 2) + n % 2) = 4 * (first + n / 2) + n % 2 by omega,
    show 4 * first + (4 * (n / 2) + 2 + n % 2) = 4 * (first + n / 2) + 2 + n % 2 by omega]
theorem bindAt_ones (s : K) {f : ℕ → K} {len : ℕ} (h : ∀ n, len ≤ n → f n = 1) (n : ℕ) (hn : 2 * ((len + 3) / 4) ≤ n) :
    bindAt s f n = 1 := by
  unfold bindAt
  rw [h _ (by omega), h _ (by omega), CharTwo.add_self_eq_zero, mul_zero, add_zero]

/-- The sums of the next round after the first groups of F. -/
def Next (u : List K) (o : Option ℕ) (A B : K) (F : ℕ → K) (groups : ℕ) (next next' : Option link.tree.Sums) : Prop :=
  (next = none → next' = none) ∧ (next ≠ none → ∃ S', next' = some S' ∧
    IsSums S' u 6 o (A + ∑ x ∈ range groups, eqAt u x * squareOf F x) (B + ∑ x ∈ range groups, eqAt u x * sideOf o F x))

set_option maxHeartbeats 1000000 in
theorem fold_body {f u o A B} (len V : ℕ) (hV : len + 4 ≤ V) (ones : ∀ n, len ≤ n → f n = 1) (s : k.K) (next : Option link.tree.Sums)
    (hl : next ≠ none → len ≤ 8 * 2 ^ u.length) (groups : Usize) (hg : groups.val = (len + 3) / 4)
    (r : Usize) (it it' : Span) (e : nextOf it = ok (some r, it')) (hr : 128 * r.val < groups.val)
    (v : alloc.vec.Vec k.K) (now : Option link.tree.Sums) (a : Array k.K 256#usize) (hv : v.val.length = V)
    (done : ∀ n < 2 * min (128 * r.val) groups.val, elK v.val[n]! = bindAt (elK s) f n)
    (rest : ∀ n, 512 * r.val ≤ n → n < len + 4 → elK v.val[n]! = f n)
    (hn : Next u o A B (bindAt (elK s) f) (min (64 * r.val) ((groups.val + 1) / 2)) next now) :
    link.tree.Layer.fold_loop.body s groups it v now a ⦃ x => ∃ v' now' a', x = .cont (it', v', now', a') ∧ v'.val.length = V ∧
      (∀ n < 2 * min (128 * (r.val + 1)) groups.val, elK v'.val[n]! = bindAt (elK s) f n) ∧
      (∀ n, 512 * (r.val + 1) ≤ n → n < len + 4 → elK v'.val[n]! = f n) ∧
      Next u o A B (bindAt (elK s) f) (min (64 * (r.val + 1)) ((groups.val + 1) / 2)) next now' ⦄ := by
  have hm : V ≤ Usize.max := hv ▸ v.property
  have hR := run_val
  have big := usize_big
  simp only [link.tree.Layer.fold_loop.body, e, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨first, hf⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with up_to_spec as ⟨count, hc⟩
  have hf : first.val = 128 * r.val := by rw [hf, hi, hR]
  have hc : count.val = min 128 (groups.val - 128 * r.val) := by rw [hc, hi1, hi4, hi3, hi2, hR]
  clear hi hi1 hi2 hi3 hi4
  step as ⟨i5, hi5⟩
  step as ⟨s1, back, hs1, hs1', hback⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨s2, hs2, hs2'⟩
  have l1 : s1.val.length = 2 * count.val := by rw [← hi5]; exact hs1'
  have l2 : s2.val.length = 4 * count.val := by have : s2.val.length = i8.val - i6.val := hs2'; omega
  step with bind_spec 256#usize s1 s2 s count.val l1 (by show _ ≤ 256; omega) l2.ge as ⟨s3, hs3, hs3'⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  have hb : ∀ n < 2 * count.val, elK (back s3).val[n]! = bindAt (elK s) f (2 * first.val + n) := fun n h => by
    rw [hback, List.getElem!_setSlice!_middle _ _ _ _ ⟨Nat.zero_le _, by omega, by rw [a.property]; show _ < 256; omega⟩, Nat.sub_zero,
      hs3' n h]
    refine bindAt_shift _ _ _ _ count.val _ (fun j hj => ?_) h
    rw [hs2, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, hi6]
    exact rest _ (by omega) (by omega)
  refine spec_bind (Pₘ := fun x => x.2.1 = back s3 ∧ x.2.2 = it' ∧ x.1.val.length = V ∧
    ∀ n, n < 2 * first.val ∨ 4 * (first.val + count.val) ≤ n → x.1.val[n]! = v.val[n]!) ?_ ?_
  · split
    · step as ⟨i11, hi11⟩
      have h10 : groups.val < i10.val := by scalar_tac
      refine spec_bind (Pₘ := fun x => x.1 = back s3 ∧ 2 * first.val ≤ x.2.val ∧ x.2.val ≤ 4 * (first.val + count.val)) ?_ ?_
      · split
        · step as ⟨j, hj⟩
          exact ⟨by omega, by omega⟩
        · step as ⟨j, hj⟩
          exact ⟨by omega, by omega⟩
      rintro ⟨a2, fr⟩ ⟨rfl, h1, h2⟩
      dsimp only at h1 h2 ⊢
      step as ⟨i12, hi12⟩
      step as ⟨i13, hi13⟩
      step as ⟨s4, back1, hs4, hs4', hback1⟩
      step with wipeK_spec as ⟨s5, hs5⟩
      have l5 : s5.val.length = i13.val - fr.val := hs5.trans hs4'
      rw [hback1, vec_set]
      refine ⟨by rw [List.length_setSlice!, hv], fun n h => ?_⟩
      rcases h with h | h
      · exact List.getElem!_setSlice!_prefix _ _ _ _ (by omega)
      · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
    · simp [hv]
  rintro ⟨v1, a1, it2⟩ ⟨rfl, rfl, hv1, same⟩
  dsimp only at hv1 same ⊢
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨s4, back1, hs4, hs4', hback1⟩
  step as ⟨i14, hi14⟩
  step as ⟨s5, hs5, hs5'⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s4 s5 (by rw [hs4', hs5']; show i13.val - i11.val = i14.val; omega)
    as ⟨s6, hs6⟩
  subst hs6
  have l6 : s6.val.length = 2 * count.val := by rw [← hi14]; exact hs5'
  have la : (back s3).val.length = 256 := (back s3).property
  have hv2 : (back1 s6).val.length = V := by rw [hback1, vec_set, List.length_setSlice!, hv1]
  have done2 : ∀ n < 2 * min (128 * (r.val + 1)) groups.val, elK (back1 s6).val[n]! = bindAt (elK s) f n := fun n h => by
    rw [hback1, vec_set]
    by_cases c : n < 2 * first.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), same n (.inl c)]
      exact done n (by omega)
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, hs5,
        List.getElem!_slice _ _ _ _ ⟨by rw [Array.val_to_slice]; omega, by omega⟩, Array.val_to_slice, Nat.zero_add, hb _ (by omega)]
      congr 1; omega
  have rest2 : ∀ n, 512 * (r.val + 1) ≤ n → n < len + 4 → elK (back1 s6).val[n]! = f n := fun n h h' => by
    rw [hback1, vec_set, List.getElem!_setSlice!_suffix _ _ _ _ (by omega), same n (.inr (by omega))]
    exact rest n (by omega) h'
  cases now with
  | none =>
    refine ⟨_, _, _, rfl, hv2, done2, rest2, fun _ => rfl, fun c => ?_⟩
    obtain ⟨_, c, -⟩ := hn.2 c
    cases c
  | some sums =>
    have hne : next ≠ none := fun c => by cases hn.1 c
    obtain ⟨_, c, hS⟩ := hn.2 hne
    cases c
    have hl := hl hne
    dsimp only
    step as ⟨i15, hi15⟩
    step as ⟨s7, back2, hs7, hs7', hback2⟩
    step with fill_ones as ⟨s8, hs8, hs8'⟩
    step as ⟨i16, hi16⟩
    step as ⟨i17, hi17⟩
    have l7 : s7.val.length = 256 - i15.val := hs7'
    have l8 : s8.val.length = 256 - i15.val := hs8.trans hs7'
    have lb : (back2 s8).val.length = 256 := (back2 s8).property
    have hi16 : i16.val = (count.val + 1) / 2 := hi16
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i17⟩ (back2 s8).to_slice
      (by show i17.val ≤ (back2 s8).to_slice.val.length; rw [Array.val_to_slice]; omega) as ⟨s9, hs9, hs9'⟩
    have h9 : ∀ j < 4 * i16.val, elK s9.val[j]! = bindAt (elK s) f (4 * (2 ^ 6 * r.val) + j) := by
      intro j hj
      rw [hs9, List.getElem!_slice _ _ _ _ ⟨by rw [Array.val_to_slice]; omega, by omega⟩, Array.val_to_slice, Nat.zero_add, hback2]
      by_cases c : j < 2 * count.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hb j c]
        congr 1; omega
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, hs8' _ (by omega),
          bindAt_ones _ ones _ (by omega)]
    step with addSums_spec hS r s9 (bindAt (elK s) f) i16.val (by rw [← hi17]; exact hs9') (by omega) (by omega) (by omega) h9
      as ⟨S', hS'⟩
    refine ⟨_, _, _, rfl, hv2, done2, rest2, fun c => absurd c hne, fun _ => ⟨_, rfl, ?_⟩⟩
    rw [show min (64 * (r.val + 1)) ((groups.val + 1) / 2) = 64 * r.val + i16.val by omega, sum_range_add, sum_range_add,
      ← add_assoc, ← add_assoc]
    rwa [show min (64 * r.val) ((groups.val + 1) / 2) = 64 * r.val by omega] at hS'
end InPlace
open InPlace

theorem fold_spec {L f u o A B} (h : IsLayer L f) (h1 : L.len.val ≠ 1) (s : k.K) (next : Option link.tree.Sums)
    (hS : ∀ S, next = some S → IsSums S u 6 o A B ∧ L.len.val ≤ 8 * 2 ^ u.length) :
    link.tree.Layer.fold L s next ⦃ L' next' => IsLayer L' (bindAt (elK s) f) ∧ L'.len.val = 2 * ((L.len.val + 3) / 4) ∧
      L'.v.val.length = L.v.val.length ∧ (next = none → next' = none) ∧ (next ≠ none → ∃ S', next' = some S' ∧
        IsSums S' u 6 o (A + extendIndex u (squareOf (bindAt (elK s) f))) (B + extendIndex u (sideOf o (bindAt (elK s) f)))) ⦄ := by
  have hm : L.v.val.length ≤ Usize.max := L.v.property
  have hR := run_val
  have room := h.room
  have hl : next ≠ none → L.len.val ≤ 8 * 2 ^ u.length := fun c => by
    obtain ⟨S, rfl⟩ := Option.ne_none_iff_exists'.1 c
    exact (hS S rfl).2
  unfold link.tree.Layer.fold
  step as ⟨groups, hg⟩
  have hg : groups.val = (L.len.val + 3) / 4 := hg
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1 : i1.val = (groups.val + 127) / 128 := by rw [hi1, hi, hR]; rfl
  refine spec_bind (Pₘ := fun x => x.1.val.length = L.v.val.length ∧ (∀ n < 2 * groups.val, elK x.1.val[n]! = bindAt (elK s) f n) ∧
    Next u o A B (bindAt (elK s) f) ((groups.val + 1) / 2) next x.2) ?_ ?_
  · unfold link.tree.Layer.fold_loop
    refine index_loop (σ := alloc.vec.Vec k.K × Option link.tree.Sums × Array k.K 256#usize) _
      (fun r x => x.1.val.length = L.v.val.length ∧ (∀ n < 2 * min (128 * r) groups.val, elK x.1.val[n]! = bindAt (elK s) f n) ∧
        (∀ n, 512 * r ≤ n → n < L.len.val + 4 → elK x.1.val[n]! = f n) ∧
        Next u o A B (bindAt (elK s) f) (min (64 * r) ((groups.val + 1) / 2)) next x.2.1) _ _ _ _ (by simp) ?_ ?_ ?_
    · refine ⟨rfl, fun n hn => by simp at hn, fun n _ hn => h.holds n hn, id, fun c => ?_⟩
      obtain ⟨S, rfl⟩ := Option.ne_none_iff_exists'.1 c
      exact ⟨S, rfl, by simpa using (hS S rfl).1⟩
    · rintro r it it' ⟨v, now, a⟩ hr e ⟨h1, h2, h3, h4⟩
      refine spec_mono (fold_body L.len.val _ room h.ones s next hl groups hg r it it' e (by omega) v now a h1 h2 h3 h4) ?_
      rintro _ ⟨v', now', a', rfl, h⟩
      exact ⟨_, rfl, h⟩
    · rintro it it' ⟨v, now, a⟩ e ⟨h1, h2, -, h4⟩
      simp only [link.tree.Layer.fold_loop.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, h1, fun n hn => h2 n (by omega), ?_⟩
      rwa [show min (64 * i1.val) ((groups.val + 1) / 2) = (groups.val + 1) / 2 by omega] at h4
  rintro ⟨v, now⟩ ⟨hv, done, hn⟩
  dsimp only at hv done hn ⊢
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨s1, back, hs1, hs1', hback⟩
  step with fill_ones as ⟨s2, hs2, hs2'⟩
  have l1 : s1.val.length = 4 := by have : s1.val.length = i3.val - i2.val := hs1'; omega
  have ones := bindAt_ones (elK s) h.ones
  refine ⟨⟨?_, fun n hn => ?_, fun n hn => ones n (by rw [← hg, ← hi2]; exact hn)⟩, by omega, ?_, hn.1, fun c => ?_⟩
  · show i2.val + 4 ≤ (back s2).val.length
    rw [hback, vec_set, List.length_setSlice!]; omega
  · show elK (back s2).val[n]! = _
    have hn : n < i2.val + 4 := hn
    rw [hback, vec_set]
    by_cases c : n < i2.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c]
      exact done n (by omega)
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, hs2' _ (by omega), ones n (by omega)]
  · rw [hback, vec_set, List.length_setSlice!, hv]
  · obtain ⟨S', e, hS'⟩ := hn.2 c
    have := hl c
    obtain ⟨e1, e2⟩ := sums_of_ones (groups := (groups.val + 1) / 2) u o ones (by omega) (by omega)
    exact ⟨S', e, e1 ▸ e2 ▸ hS'⟩

end Refine.SeedEngine.Proof
