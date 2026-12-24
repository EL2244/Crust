import Refine.Rime87.Proof.SteerFloor
import Refine.Gauss.Proof.Base
/-! # arith.rs: zero rows, the conjugate, and products with a challenge -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime Steer

@[step] theorem zeros_spec (n : Usize) : arith.zeros n ⦃ r => r.val = List.replicate n.val (Array.repeat 256#usize 0#i32) ⦄ := by
  unfold arith.zeros
  dsimp only
  generalize Array.repeat 256#usize 0#i32 = a
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 a fun x _ => rfl)
  exact spec_mono (alloc.vec.from_elem_spec _ _ n e) fun v h => h.1
@[step] theorem conj_spec (p : Poly) (h : In1 (-(2 ^ 31 - 1)) (2 ^ 31) p) : arith.conj p ⦃ r => pz r = conj (pz p) ⦄ := by
  unfold arith.conj arith.conj_loop
  refine spec_mono (fill_loop _ (fun k (x : I32) => x.val = -co1 p (256 - k)) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' o h1 hi e _ _
    have h1 : 1 ≤ i.val := h1
    have hi' : i.val < 256 := hi
    unfold arith.conj_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (array_index p j (by simp; omega)) fun x hx => ?_
    have hx' : x.val = co1 p (256 - i.val) := by rw [hx, ← show j.val = 256 - i.val by omega]; rfl
    have := h _ (show 256 - i.val < 256 by omega)
    refine spec_bind (HNeg.hNeg.step x fun e => by scalar_tac) fun y hy => ?_
    exact spec_bind (Array.update_spec o i y (by simpa using hi)) fun o1 h1 => (spec_ok _).2 ⟨y, by rw [hy, hx'], by rw [h1]⟩
  · intro it it' o e
    unfold arith.conj_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
  · funext k
    unfold conj pz
    split_ifs with c
    · subst c; exact congrArg IScalar.val (hr.2 0 (.inl (by decide)))
    · have : k.val ≠ 0 := fun e => c (Fin.ext e)
      have e : (-k).val = 256 - k.val := by rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
      rw [e]; exact hr.1 k (by show 1 ≤ _; omega) k.isLt
theorem add_turned_spec (turned : Slice I32) (ht : turned.val.length = 32) (o : Array I32 32#usize) : arith.add_turned turned o
    ⦃ r => ∀ k < 32, (r.val[k]!).val ≡ (o.val[k]!).val + (turned.val[k]!).val [ZMOD 2 ^ 32] ⦄ := by
  unfold arith.add_turned arith.add_turned_loop
  refine spec_mono (fill_loop _ (fun k (x : I32) => x.val ≡ (o.val[k]!).val + (turned.val[k]!).val [ZMOD 2 ^ 32])
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' u _ hi e _ old
    have hi' : i.val < 32 := hi
    unfold arith.add_turned_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (array_index u i hi) fun x hx => spec_bind (slice_index turned i (by omega)) fun y hy => ?_
    refine spec_bind (Array.update_spec u i _ (by simpa using hi)) fun u' hu => (spec_ok _).2 ⟨_, ?_, congrArg (fun z => cont (it', z)) hu⟩
    rw [core.num.I32.wrapping_add_val_eq, hx, hy, old _ (.inr le_rfl)]
    exact (Int.bmod_emod : _ % _ = _ % _)
  · intro it it' o e
    unfold arith.add_turned_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem mul_part_spec (c : arith.Turns) (hc : c.count.val ≤ 256) (hs : ∀ m < c.count.val, (c.starts.val[m]!).val ≤ 512)
    (x : Array I32 768#usize) (a : Usize) (ha : a.val + 32 ≤ 256) (out : Poly) : arith.mul_part c x a out ⦃ r => ∀ k < 256,
      if a.val ≤ k ∧ k < a.val + 32 then
        co1 r k ≡ ∑ m ∈ range c.count.val, (x.val[(c.starts.val[m]!).val + k]!).val [ZMOD 2 ^ 32] else co1 r k = co1 out k ⦄ := by
  unfold arith.mul_part arith.mul_part_loop
  refine spec_bind (range_loop _ c.count.val (fun n (o : Array I32 32#usize) => ∀ k < 32,
      (o.val[k]!).val ≡ ∑ m ∈ range n, (x.val[(c.starts.val[m]!).val + (a.val + k)]!).val [ZMOD 2 ^ 32])
    (fun o : Array I32 32#usize => ∀ k < 32,
      (o.val[k]!).val ≡ ∑ m ∈ range c.count.val, (x.val[(c.starts.val[m]!).val + (a.val + k)]!).val [ZMOD 2 ^ 32]) _ _ rfl
    (Nat.zero_le _) (fun k hk => by rw [repeat_get _ _ hk]; rfl) ?_ ?_) ?_
  · intro m it it' o hm e h
    unfold arith.mul_part_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index c.starts m (by simp; omega)) fun s es => ?_
    have := hs _ hm
    refine spec_bind (UScalar.cast_inBounds_spec .Usize s (by scalar_tac)) fun s' es' => ?_
    rw [← es] at this
    step as ⟨f, ef⟩
    step as ⟨g, eg⟩
    refine spec_bind (part_spec x f g 32 (by simp; omega) eg) fun z ⟨z1, z2⟩ => spec_bind (add_turned_spec z z1 o) fun o' ho => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun k hk => (ho k hk).trans ?_⟩
    rw [sum_range_succ, z2 k hk, ef, es', es, Nat.add_assoc]
    exact (h k hk).add_right _
  · intro it o e h
    unfold arith.mul_part_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · intro o ho
    step as ⟨b, eb⟩
    step as ⟨s, back, s1, s2, s3⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    intro k hk
    have lo : out.val.length = 256 := out.property
    have lu : v.val = o.val := by rw [ev, eu]; simp
    have lv : o.val.length = 32 := o.property
    rw [co1, s3, lu]
    split_ifs with c'
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
      have := ho (k - a.val) (by omega)
      rwa [show a.val + (k - a.val) = k by omega] at this
    · by_cases c2 : k < a.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ c2]; rfl
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]; rfl
/-- c p over the integers, where its values fit 32 bits. -/
@[step] theorem mul_turns_spec (t : arith.Turns) (p : Poly) {c : Fin 256 → ℤ} (ht : IsTurns t c) (hc : ∀ k, |c k| ≤ 1)
    (hp : In1 (-(2 ^ 31 - 1)) (2 ^ 31) p) (hb : ∀ k, |times c (pz p) k| < 2 ^ 31) :
    arith.mul_turns t p ⦃ r => pz r = times c (pz p) ⦄ := by
  unfold arith.mul_turns arith.mul_turns_loop0 arith.mul_turns_loop1
  have hneg (y : I32) (h : -(2 ^ 31 - 1) ≤ y.val) : core.num.I32.wrapping_neg y ⦃ z => z.val = -y.val ⦄ := by
    refine (spec_ok _).2 ?_
    show (-y.bv).toInt = -y.bv.toInt
    have : y.bv.toInt = y.val := rfl
    have h2 : y.val < 2 ^ 31 := by scalar_tac
    rw [BitVec.toInt_neg]; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine spec_bind (range_loop _ 256 (fun i (x : Array I32 768#usize) => ∀ k < i, ∀ j < 3,
      (x.val[256 * j + k]!).val = if j = 1 then co1 p k else -co1 p k)
    (fun x : Array I32 768#usize => ∀ k < 256, ∀ j < 3, (x.val[256 * j + k]!).val = if j = 1 then co1 p k else -co1 p k)
    _ _ rfl (Nat.zero_le _) none_yet ?_ ?_) fun x hx => ?_
  · intro i it it' o hi e h3
    unfold arith.mul_turns_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have hb := (hp _ hi).1
    refine spec_bind (array_index p i hi) fun y hy => spec_bind (hneg y (hy ▸ hb)) fun z hz => ?_
    refine spec_bind (Array.update_spec o i z (by scalar_tac)) fun o1 h1 => spec_bind (array_index p i hi) fun y1 hy1 => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (Array.update_spec o1 i1 y1 (by scalar_tac)) fun o2 h2 => spec_bind (array_index p i hi) fun y2 hy2 => ?_
    refine spec_bind (hneg y2 (hy2 ▸ hb)) fun z' hz' => ?_
    step as ⟨i2, hi2⟩
    refine spec_bind (Array.update_spec o2 i2 z' (by scalar_tac)) fun o3 h4 => (spec_ok _).2 ⟨_, rfl, fun m hm j hj => ?_⟩
    rw [h4, array_set _ _ (by scalar_tac), h2, array_set _ _ (by scalar_tac), h1, array_set _ _ (by scalar_tac)]
    by_cases c : m = i.val
    · subst c
      have e0 : y.val = co1 p i.val := by rw [hy]; rfl
      have e1 : y1.val = co1 p i.val := by rw [hy1]; rfl
      have e2 : y2.val = co1 p i.val := by rw [hy2]; rfl
      split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h3 m (by omega) j hj
  · intro it o e h3
    unfold arith.mul_turns_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩
  refine spec_bind (range_loop _ 8 (fun n (o : Poly) => ∀ k : Fin 256, k.val < 32 * n → pz o k = times c (pz p) k)
    (fun o : Poly => pz o = times c (pz p)) _ _ rfl (Nat.zero_le _) (fun k hk => absurd hk (Nat.not_lt_zero _)) ?_ ?_) fun o ho => ?_
  · intro m it it' o hm e h
    unfold arith.mul_turns_loop1.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨a, ea⟩
    refine spec_bind (mul_part_spec t ht.count_le ht.le x a (by omega) o) fun o' ho => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    have g := ho k k.isLt
    split_ifs at g with c'
    · rw [ht.times hc (x := fun i => (x.val[i]!).val) (f := pz p) (fun k j hj => hx k k.isLt j hj) k] at g
      have := abs_lt.1 (hb k)
      have : -2 ^ 31 ≤ co1 o' k ∧ co1 o' k < 2 ^ 31 := by unfold co1; scalar_tac
      unfold Int.ModEq at g
      show co1 o' k = _
      omega
    · exact g.trans (h k (by omega))
  · intro it o e h
    unfold arith.mul_turns_loop1.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, funext fun k => h k k.isLt⟩
  · exact spec_bind (Refine.Gauss.wipe_array _ (fun _ => (spec_ok _).2 trivial) x) fun _ _ => (spec_ok _).2 ho
end Rime.Mldsa87.MaskedForm.Tie
