import Refine.MoulinMajorityFull.Proof.SpongeFourWords
open moulin_majority_full
namespace Refine.MoulinMajorityFull.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full_hash Refine.MoulinMajorityFull.Turns
open Refine.MoulinMajorityFull.Keccak.Spec (keccakF readByte lane stream)

theorem lay_spec (s : moulin_majority_full_hash.hash.Sponge) (hs : s.state.val.length = 25) (ha : s.at.val = 136) (a : Slice U64) (hl : a.val.length = 100)
    (l : Usize) (h4 : l.val < 4) : hash.Sponge.lay s a l ⦃ r => r.val.length = 100 ∧
      ∀ j < 100, r.val[j]! = if j % 4 = l.val then s.state.val[j / 4]! else a.val[j]! ⦄ := by
  unfold hash.Sponge.lay hash.Sponge.lay_loop
  rw [show massert (s.at = 136#usize) = ok () from if_pos (UScalar.eq_of_val_eq ha), bind_tc_ok]
  refine span_loop _ (fun k (r : Slice U64) => r.val.length = 100 ∧
    ∀ j < 100, r.val[j]! = if j % 4 = l.val ∧ j / 4 < k then s.state.val[j / 4]! else a.val[j]!) _ _ _ _ (Nat.zero_le _)
    ⟨hl, fun j _ => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 25 := hi
    simp only [hash.Sponge.lay_loop.body, e, deref_eq, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, h1], fun j hj => ?_⟩
    rw [er, Slice.set_val_eq]
    by_cases c : j = i3.val
    · rw [if_pos (by omega), show j / 4 = i.val by omega, getElem!_pos s.state.val _ (by omega), ← hx, c,
        getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, h2 j hj]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [hash.Sponge.lay_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, fun j hj => (h2 j hj).trans (if_congr (and_iff_left (show j / 4 < 25 by omega)) rfl rfl)⟩
theorem coming_eq {s : moulin_majority_full_hash.hash.Sponge} (h : s.rate.val = 136) : coming s = Xof.past (stream (lanes s.state.val)) 136 := by
  rw [stream_past]
  funext i
  rw [coming, h, Function.iterate_succ_apply]
  rfl
def Laid (start : ℕ) (t : ℕ → Xof) (k : ℕ) (v : alloc.vec.Vec U64) : Prop :=
  v.val.length = 203 ∧ ∀ l < k, Xof.past (stream (heldAt v.val start l)) 136 = t l
theorem lay_room {x : moulin_majority_full_hash.hash.Stream} (hx : Formed x) (ha : x.sponge.at.val = 136) {start l : Usize} (hs : start.val < 4) (hl : l.val < 4)
    {t : ℕ → Xof} {v : alloc.vec.Vec U64} (h : Laid start.val t l.val v) (e : coming x.sponge = t l.val) (it : Span) : (do
      let i ← start + 100#usize
      let (s1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) v ⟨start, i⟩
      let s2 ← hash.Sponge.lay x.sponge s1 l
      ok (cont (it, back s2) : ControlFlow (Span × alloc.vec.Vec U64) (alloc.vec.Vec U64))) ⦃ r =>
    ∃ v', r = cont (it, v') ∧ Laid start.val t (l.val + 1) v' ⦄ := by
  obtain ⟨h1, h2⟩ := h
  step as ⟨i, hi⟩
  step as ⟨s, back, e1, e2, e3⟩
  have ls : s.val.length = 100 := e2.trans (by omega)
  refine spec_bind (lay_spec _ hx.1 ha s ls l hl) fun r ⟨c1, c2⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
  have at_ (j : ℕ) (hj : j < 100) : (back r).val[start.val + j]! =
      if j % 4 = l.val then x.sponge.state.val[j / 4]! else v.val[start.val + j]! := by
    rw [e3, vec_set_val, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left, c2 j hj, e1,
      List.getElem!_slice _ _ _ _ (by omega)]
  refine ⟨by rw [e3, vec_set_val, List.length_setSlice!, h1], fun m hm => ?_⟩
  by_cases c : m = l.val
  · rw [c, ← e, coming_eq (by have := hx.2.2.2.2.2; omega)]
    refine congrArg (fun A => Xof.past (stream A) 136) (congrArg Vector.ofFn (funext fun j => ?_))
    have := j.isLt
    rw [Nat.add_assoc, at_ _ (by omega), if_pos (by omega), show (4 * j.val + l.val) / 4 = j.val by omega]
  · rw [← h2 m (by omega), heldAt_congr fun j hj => ?_]
    rw [Nat.add_assoc, at_ _ (by omega), if_neg (by omega)]

variable [X : MoulinMajority.Rust.Ext]
theorem idle_spec (hS : Streams X) (h : X.shake256 [] = shake256 []) :
    hash.idle ⦃ s => Formed s ∧ s.sponge.at.val = 136 ∧ coming s.sponge = X.shake256 [] ⦄ := by
  unfold hash.idle
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hS.2.2.2.1 136#usize _ rfl h) fun s ⟨c1, c2⟩ => ⟨c1, ?_⟩
  rw [moulin_majority_full.hash.shake, if_pos (by decide), Result.ok.injEq, X.calls.shake256_eq] at c2
  exact ⟨(congrArg (·.sponge.place) c2).symm, (congrArg (·.sponge.out) c2).symm.trans rfl⟩
theorem four_join (hS : Streams X) (s : Slice moulin_majority_full_hash.hash.Stream) (hn : s.val.length ≤ 4) (hf : ∀ x ∈ s.val, Formed x ∧ x.sponge.at.val = 136)
    (hi : s.val.length < 4 → X.shake256 [] = shake256 []) :
    moulin_majority_full_hash.hash.Four.join s ⦃ f => FourFormed f ∧ moulin_majority_full.hash.Four.join (readAll s) = ok (readFour f) ⦄ := by
  let t : ℕ → Xof := fun l => ((readAll s).val[l]?.map (·.sponge.out)).getD (X.shake256 [])
  unfold moulin_majority_full_hash.hash.Four.join hash.aligned
  step as ⟨v, hv, lv⟩
  simp only [new_eq, deref_eq, bind_tc_ok]
  generalize hs : (Usize.ofNatCore (X.align % 4) _) = start
  have h4 : start.val < 4 := by rw [← hs]; simpa using Nat.mod_lt X.align (show 0 < 4 by decide)
  refine spec_bind (Pₘ := Laid start.val t s.val.length) ?_ fun v1 h1 => spec_bind (Pₘ := Laid start.val t 4) ?_ ?_
  · unfold hash.Four.join_loop0
    refine span_loop _ (Laid start.val t) _ _ _ _ (Nat.zero_le _) ⟨lv, nofun⟩ ?_ ?_
    · intro i it it' r hi e h
      have hi : i.val < s.val.length := hi
      simp only [hash.Four.join_loop0.body, e, deref_mut_eq, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨x, hx⟩
      have m := hf x (hx ▸ List.getElem_mem _)
      exact lay_room m.1 m.2 h4 (by omega) h (by simp [t, readAll, hi, hx, read]) it'
    · intro it it' r e h
      simp only [hash.Four.join_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
  · unfold hash.Four.join_loop1
    refine span_loop _ (fun k r => s.val.length ≤ k ∧ Laid start.val t k r) _ _ _ _ hn ⟨le_rfl, h1⟩ ?_ ?_
    · rintro i it it' r hi' e ⟨k, h⟩
      have hi' : i.val < 4 := hi'
      simp only [hash.Four.join_loop1.body, e, deref_mut_eq, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (idle_spec hS (hi (by omega))) fun x m => ?_
      exact spec_mono (lay_room m.1 m.2.1 h4 hi' h (by simp [t, readAll, List.getElem?_eq_none k, m.2.2]) it')
        fun _ ⟨v', c1, c2⟩ => ⟨v', c1, by omega, c2⟩
    · intro it it' r e h
      simp only [hash.Four.join_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h.2⟩
  · rintro v2 ⟨c1, c2⟩
    refine (spec_ok _).2 ⟨⟨c1, h4, le_rfl⟩, ?_⟩
    rw [moulin_majority_full.hash.Four.join, if_pos ⟨by simpa [readAll] using hn, by simpa [readAll, read] using fun x hx => (hf x hx).2⟩,
      X.calls.shake256_eq]
    refine congrArg ok (congrArg moulin_majority_full.hash.Four.mk (funext fun l => ?_))
    split
    · next hl => exact (c2 l hl).symm
    · rfl
end Refine.MoulinMajorityFull.Keccak
