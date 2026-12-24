import Refine.SeedEngine.Proof.Tree.Fold
import Refine.SeedEngine.Proof.Tree.Math
/-! # The dealer's state from part to part -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

open _root_.SeedEngine.Proof _root_.SeedEngine.Proof.TreeAt Stage Classical

variable (T : ℕ → K) (d : ℕ) (g : Common.Bytes) (p : ℕ) (m : List K)

/-- P and c are the state of the honest dealer after i parts. -/
structure IsProver (P : link.tree.Prover) (c : link.tree.Coins) (i : ℕ) : Prop where
  out : elsK P.out.val = honestList g p (byBits T) d m i
  claim : elK P.c = (stage T d g p m i).c
  u : elsK P.u.val = (stage T d g p m i).u
  s : elsK P.s.val = 0 :: (stage T d g p m i).s
  both : (stage T d g p m i).s = [] → (stage T d g p m i).u ≠ [] → i < parts d →
    elK P.both = (hon d g p (byBits T) m i).1 + (hon d g p (byBits T) m i).2
  coins : Chained c g p (hon d g p (byBits T) m + pair m) i

/-- S holds the sums of the round at the stage t. -/
def Ready (S : link.tree.Sums) (t : Stage K) : Prop := ∃ bits o,
  IsSums S (t.u.drop (t.s.length + 1)) bits o (extendIndex (t.u.drop (t.s.length + 1)) (squareOf (remains T d t)))
    (extendIndex (t.u.drop (t.s.length + 1)) (sideOf o (remains T d t))) ∧
  (t.s ≠ [] → o = some (if t.u.getD t.s.length 0 = 0 then 2 else 0))

variable {T d g p m}

theorem masks_at (masks : List k.K) (i : ℕ) (h : 2 * i + 2 ≤ masks.length) :
    pair (elsK masks) i = (elK (masks.drop (2 * i))[0]!, elK (masks.drop (2 * i))[1]!) := by
  rw [pair, elsK_get (by omega), elsK_get (by omega)]
  simp_lists

theorem part_spec {P c i S} (h : IsProver T d g p m P c i) (hi : i < parts d) (e : ¬ (stage T d g p m i).Ends) (j : Usize)
    (hj : j.val = (stage T d g p m i).s.length) (hS : Ready T d S (stage T d g p m i)) :
    (if j = 0#usize then link.tree.Sums.first_part S P.both else do
      let k1 ← P.u.index_usize j
      link.tree.Sums.later_part S P.c k1) ⦃ r => (elK r.val[0]!, elK r.val[1]!) = hon d g p (byBits T) m i ⦄ := by
  obtain ⟨bits, o, hS, ho⟩ := hS
  have lt : (stage T d g p m i).s.length < (stage T d g p m i).u.length := not_le.1 e
  have hl : P.u.val.length = (stage T d g p m i).u.length := by rw [← h.u, elsK_length]
  have h2 := (part_inside T d e).1
  rw [← stage_part] at h2
  have fin : ∀ a b x : K, a = x + b → x = (hon d g p (byBits T) m i).1 + (hon d g p (byBits T) m i).2 →
      b = (hon d g p (byBits T) m i).2 → (a, b) = hon d g p (byBits T) m i := fun a b x e1 e2 e3 =>
    Prod.ext (by rw [e1, e2, e3]; linear_combination (hon d g p (byBits T) m i).2 * two_K) e3
  split
  · rename_i z
    have z : (stage T d g p m i).s = [] := List.eq_nil_of_length_eq_zero (by rw [← hj, z]; rfl)
    refine spec_mono (first_part_spec hS _) fun r ⟨r0, r1⟩ => fin _ _ (elK P.both) (by rw [r0, r1]) ?_ (r1.trans h2.symm)
    exact h.both z (List.ne_nil_of_length_pos (by omega)) hi
  · rename_i z
    have z : (stage T d g p m i).s ≠ [] := fun c => z (UScalar.eq_of_val_eq (by rw [hj, c]; rfl))
    step as ⟨a, ha⟩
    have ha : elK a = (stage T d g p m i).u.getD (stage T d g p m i).s.length 0 := by
      rw [← h.u, ← hj, elsK_get (by omega), ha]; simp_lists
    have := gap_eq T d e (after_lt _ _ _ _ hi) (stage_true T d g p m hi.le)
    dsimp only at this
    rw [← stage_part, ← ho z, ← h.claim, ← ha] at this
    exact spec_mono (later_part_spec hS _ _) fun r ⟨r0, r1⟩ => fin _ _ _ (by rw [r0, r1]) this (r1.trans h2.symm)

theorem elsK_two (a : Array k.K 2#usize) : elsK a.val = [elK a.val[0]!, elK a.val[1]!] := by
  have h : a.val.length = 2 := by simpa using a.property
  obtain ⟨x, y, e⟩ := List.length_eq_two.1 h
  rw [e]; rfl
theorem elsK_append (a b : List k.K) : elsK (a ++ b) = elsK a ++ elsK b := List.map_append
theorem stage_inside {i : ℕ} (e : ¬ (stage T d g p m i).Ends) : stage T d g p m (i + 1) =
    ⟨(stage T d g p m i).u, (stage T d g p m i).s ++ [coinOf d g p (byBits T) m i], (stage T d g p m i).c +
      ((stage T d g p m i).u.getD (stage T d g p m i).s.length 0 + coinOf d g p (byBits T) m i) * (hon d g p (byBits T) m i).1 +
      ((stage T d g p m i).u.getD (stage T d g p m i).s.length 0 + coinOf d g p (byBits T) m i ^ 2) * (hon d g p (byBits T) m i).2⟩ := by
  rw [stage_succ, step_first, if_neg e]
theorem stage_ends {i : ℕ} (e : (stage T d g p m i).Ends) : stage T d g p m (i + 1) =
    ⟨coinOf d g p (byBits T) m i :: (stage T d g p m i).s, [], (hon d g p (byBits T) m i).1 +
      coinOf d g p (byBits T) m i * ((hon d g p (byBits T) m i).1 + (hon d g p (byBits T) m i).2)⟩ := by
  rw [stage_succ, step_first, if_pos e]
theorem remains_inside {i : ℕ} (e : ¬ (stage T d g p m i).Ends) : remains T d (stage T d g p m (i + 1)) =
    bindAt (coinOf d g p (byBits T) m i) (remains T d (stage T d g p m i)) := by
  rw [stage_inside e, remains, remains, List.foldl_concat]

theorem round_spec {P c i S} {masks : Slice k.K} (h : IsProver T d g p (elsK masks.val) P c i) (hi : i < parts d) (hd : d ≤ 48)
    (hm : d * (d + 1) ≤ masks.val.length) (e : ¬ (stage T d g p (elsK masks.val) i).Ends) (j : Usize)
    (hj : j.val = (stage T d g p (elsK masks.val) i).s.length) (hS : Ready T d S (stage T d g p (elsK masks.val) i)) :
    link.tree.Prover.round P j S masks c ⦃ z P' c' => elK z = coinOf d g p (byBits T) (elsK masks.val) i ∧
      IsProver T d g p (elsK masks.val) P' c' (i + 1) ⦄ := by
  have lt : (stage T d g p (elsK masks.val) i).s.length < (stage T d g p (elsK masks.val) i).u.length := not_le.1 e
  have hl : P.u.val.length = (stage T d g p (elsK masks.val) i).u.length := by rw [← h.u, elsK_length]
  have ho : P.out.val.length = 2 * i := by rw [← honest_length d g p (byBits T) (elsK masks.val) i, ← h.out, elsK_length]
  have hs : P.s.val.length = j.val + 1 := by rw [hj, ← elsK_length, h.s]; rfl
  have hu : (stage T d g p (elsK masks.val) i).u.length < d := after_lt _ _ _ _ hi
  have := two_parts d
  have := masks.property
  have := @usize_big
  unfold link.tree.Prover.round
  step with part_spec h hi e j hj hS as ⟨part, hp⟩
  step as ⟨s, hs1, hs2⟩
  step as ⟨a, ha⟩
  have hp' := hp.symm
  step with list_spec h.coins (by omega) part s P.c (some a) (by rw [hs1, List.length_drop]; scalar_tac)
    (by rw [Pi.add_apply, hp', masks_at _ _ (by omega), hs1, vec_len_val, ho]; rfl) as ⟨sent, z, c', h1, hz, hc⟩
  step as ⟨s1, hs1'⟩
  step with extend_spec' k.K.Insts.CoreCloneClone cloneK as ⟨v, hv⟩
  step as ⟨s2, hs2'⟩
  step as ⟨a2, ha2⟩
  step with advance_spec as ⟨x, hx⟩
  step as ⟨v1, hv1⟩
  have ha2 : elK a2 = (stage T d g p (elsK masks.val) i).u.getD (stage T d g p (elsK masks.val) i).s.length 0 := by
    rw [← h.u, ← hj, elsK_get (by omega), ha2]; simp_lists
  have hz : elK z = coinOf d g p (byBits T) (elsK masks.val) i := hz
  refine ⟨hz, ?_, ?_, ?_, ?_, fun c => ?_, hc⟩
  · rw [honest_succ, hv, elsK_append, h.out, hs1', h1, to_slice_val, elsK_two, hp']
  · rw [stage_inside e, hx, hs2', to_slice_val, h.claim, ha2, hz, hp']
  · rw [stage_inside e]; exact h.u
  · rw [stage_inside e, hv1, elsK_append, h.s, ← hz]; rfl
  · rw [stage_inside e] at c; simp at c

theorem elsK_drop (l : List k.K) (n : ℕ) : elsK (l.drop n) = (elsK l).drop n := List.map_drop
theorem ready_later {S} {t : Stage K} {u s : List k.K} {f : ℕ → K} (hu : elsK u = t.u) (hs : s = u.drop t.s.length)
    (lt : t.s.length < t.u.length) (hf : remains T d t = f)
    (h : IsSums S (elsK s).tail 6 (some (if elK s[0]! = 0 then 2 else 0)) (0 + extendIndex (elsK s).tail (squareOf f))
      (0 + extendIndex (elsK s).tail (sideOf (some (if elK s[0]! = 0 then 2 else 0)) f))) : Ready T d S t := by
  have l : u.length = t.u.length := by rw [← hu, elsK_length]
  have e : elK s[0]! = t.u.getD t.s.length 0 := by rw [← hu, elsK_get (by omega), hs]; simp_lists
  rw [zero_add, zero_add, e, hs, elsK_drop, hu, List.tail_drop, ← hf] at h
  exact ⟨6, _, h, fun _ => rfl⟩

/-- What the rounds from number j on need of the layer and the sums. -/
def Armed (T : ℕ → K) (d : ℕ) (t : Stage K) (k j : ℕ) (v : link.tree.Layer) (sums : Option link.tree.Sums) : Prop :=
  IsLayer v (remains T d t) ∧ (j < k → v.len.val ≠ 1 ∧ v.len.val ≤ 2 ^ (k + 1 - j) ∧ ∃ S, sums = some S ∧ Ready T d S t)

theorem rest_loop_spec (W : Words64) {masks : Slice k.K} {P c v sums k} (a b : Usize) (hb : b.val = k) (ha : a.val ≤ k) (hk : k < d)
    (hd : d ≤ 48) (hm : d * (d + 1) ≤ masks.val.length) (h : IsProver T d g p (elsK masks.val) P c (parts k + a.val))
    (hv : Armed T d (stage T d g p (elsK masks.val) (parts k + a.val)) k a.val v sums) :
    link.tree.Prover.rest_loop ⟨a, b⟩ P v masks c b sums ⦃ P' v' c' => IsProver T d g p (elsK masks.val) P' c' (parts k + k) ∧
      IsLayer v' (remains T d (stage T d g p (elsK masks.val) (parts k + k))) ∧ v'.v.val.length = v.v.val.length ⦄ := by
  unfold link.tree.Prover.rest_loop
  refine index_loop _ (fun j (x : link.tree.Prover × link.tree.Layer × link.tree.Coins × Option link.tree.Sums) =>
    IsProver T d g p (elsK masks.val) x.1 x.2.2.1 (parts k + j) ∧
      Armed T d (stage T d g p (elsK masks.val) (parts k + j)) k j x.2.1 x.2.2.2 ∧ x.2.1.v.val.length = v.v.val.length)
    _ a b _ (by omega) ⟨h, hv, rfl⟩ ?_ ?_
  · rintro j it it' ⟨P, v', c, sums⟩ hj e ⟨h, ⟨hL, hv⟩, hl⟩
    obtain ⟨h1, h2, S, rfl, hS⟩ := hv (by omega)
    dsimp only at h hL h1 h2 hl
    obtain ⟨lu, ls⟩ := stage_lengths T d g p (elsK masks.val) (show j.val ≤ k by omega)
    have ne : ¬ (stage T d g p (elsK masks.val) (parts k + j.val)).Ends := by unfold Ends; omega
    have := LinkTree.parts_mono (show k + 1 ≤ d from hk)
    rw [LinkTree.parts_succ] at this
    have := @usize_big
    simp only [link.tree.Prover.rest_loop.body, e, bind_tc_ok]
    step with round_spec h (by omega) hd hm ne j ls.symm hS as ⟨z, P1, c1, hz, hP⟩
    step as ⟨j1, hj1⟩
    have hu : elsK P1.u.val = (stage T d g p (elsK masks.val) (parts k + j.val)).u := by rw [hP.u, stage_inside ne]
    have hul : P1.u.val.length = k := by rw [← lu, ← hu, elsK_length]
    have p2 : 2 ^ (k + 1 - j.val) = 4 * 2 ^ (k - 1 - j.val) := by
      rw [show k + 1 - j.val = k - 1 - j.val + 2 by omega, pow_add]; omega
    by_cases c : j1 < b
    · rw [if_pos c]
      step as ⟨j2, hj2⟩
      step as ⟨s, hs1, hs2⟩
      step with later_spec W as ⟨S1, hS1⟩
      step with fold_spec (A := 0) (B := 0) hL h1 z (some S1) (fun S e => by
        cases e; refine ⟨hS1, ?_⟩
        rw [List.length_tail, elsK_length, hs1, List.length_drop, hul, hj2]
        rwa [show k + 1 - j.val = k - (j.val + 1) - 1 + 3 by scalar_tac, pow_add, mul_comm] at h2) as ⟨v1, S2, f1, f2, f3, _, f5⟩
      obtain ⟨S3, rfl, hS3⟩ := f5 (by simp)
      have r : remains T d (stage T d g p (elsK masks.val) (parts k + (j.val + 1))) = _ := (remains_inside ne).trans (by rw [← hz])
      obtain ⟨lu', ls'⟩ := stage_lengths T d g p (elsK masks.val) (show j.val + 1 ≤ k by omega)
      refine ⟨_, rfl, hP, ⟨r ▸ f1, fun _ => ⟨by dsimp only; omega, ?_, S3, rfl, ?_⟩⟩, f3.trans hl⟩
      · rw [show k + 1 - (j.val + 1) = k - 1 - j.val + 1 by omega, pow_succ]; dsimp only; omega
      · exact ready_later hP.u (by rw [hs1, hj2]; exact congrArg (List.drop · _) ls'.symm) (by scalar_tac) r hS3
    · rw [if_neg c]
      step with fold_spec (u := []) (o := none) (A := 0) (B := 0) hL h1 z none (fun S e => by cases e) as ⟨v1, S2, f1, f2, f3, _, _⟩
      refine ⟨_, rfl, hP, ⟨?_, fun c' => absurd c' (by scalar_tac)⟩, f3.trans hl⟩
      rw [← add_assoc, remains_inside ne, ← hz]; exact f1
  · rintro it it' ⟨P, v', c, sums⟩ e ⟨h, ⟨hL, -⟩, hl⟩
    simp only [link.tree.Prover.rest_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hb ▸ h, hb ▸ hL, hl⟩
theorem rest_spec (W : Words64) {masks : Slice k.K} {P c v sums k} (a : Usize) (ha : a.val ≤ k) (hk : k < d)
    (hd : d ≤ 48) (hm : d * (d + 1) ≤ masks.val.length) (h : IsProver T d g p (elsK masks.val) P c (parts k + a.val))
    (hv : Armed T d (stage T d g p (elsK masks.val) (parts k + a.val)) k a.val v sums) :
    link.tree.Prover.rest P a sums v masks c ⦃ P' v' c' => IsProver T d g p (elsK masks.val) P' c' (parts (k + 1)) ∧
      v'.v.val.length = v.v.val.length ⦄ := by
  have hb : (alloc.vec.Vec.len P.u).val = k := by
    rw [vec_len_val, ← elsK_length, h.u]; exact (stage_lengths T d g p _ ha).1
  unfold link.tree.Prover.rest
  step with rest_loop_spec W a _ hb ha hk hd hm h hv as ⟨P1, v1, c1, hP, hL, hl⟩
  obtain ⟨lu, ls⟩ := stage_lengths T d g p (elsK masks.val) (le_refl k)
  have e : (stage T d g p (elsK masks.val) (parts k + k)).Ends := by unfold Ends; omega
  have := LinkTree.parts_mono (show k + 1 ≤ d from hk)
  rw [LinkTree.parts_succ] at this ⊢
  have ho : P1.out.val.length = 2 * (parts k + k) := by
    rw [← honest_length d g p (byBits T) (elsK masks.val), ← hP.out, elsK_length]
  have hs : P1.s.val.length = k + 1 := by rw [← ls, ← elsK_length, hP.s]; rfl
  have := two_parts d
  have := masks.property
  have := hL.room
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hp : hon d g p (byBits T) (elsK masks.val) (parts k + k) = (elK x, elK y) := by
    rw [stage_part, part_ends T d e, ← hL.holds 0 (by omega), ← hL.holds 1 (by omega), hx, hy]; simp_lists
  step as ⟨s, hs1, hs2⟩
  have e2 : (Array.make 2#usize [x, y]).val = [x, y] := rfl
  have q1 : 2 ≤ s.val.length := by rw [hs1, List.length_drop, vec_len_val]; omega
  have q2 : (hon d g p (byBits T) (elsK masks.val) + pair (elsK masks.val)) (parts k + k) =
      (elK (Array.make 2#usize [x, y]).val[0]! + elK s.val[0]!, elK (Array.make 2#usize [x, y]).val[1]! + elK s.val[1]!) := by
    rw [Pi.add_apply, hp, masks_at _ _ (by omega), hs1, vec_len_val, ho, e2]; rfl
  step with list_spec hP.coins (by omega) (Array.make 2#usize [x, y]) s P1.c none q1 q2 as ⟨sent, z, c', h1, hz, hc⟩
  step as ⟨s1, hs1'⟩
  step with extend_spec' seed_engine.k.K.Insts.CoreCloneClone cloneK as ⟨v2, hv2⟩
  step as ⟨k4, h4⟩
  step as ⟨k5, h5⟩
  step as ⟨k6, h6⟩
  step as ⟨k7, h7⟩
  step as ⟨k8, h8⟩
  step as ⟨k9, h9⟩
  step as ⟨_, back, _, hback⟩
  simp only [core.mem.swap, alloc.vec.Vec.clear, bind_tc_ok]
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new seed_engine.k.K) seed_engine.k.K.ZERO (by have := @usize_big; simp; omega) as ⟨w, hw⟩
  have hz : elK z = coinOf d g p (byBits T) (elsK masks.val) (parts k + k) := hz
  obtain rfl : k4 = x := h4
  obtain rfl : k5 = y := h5
  obtain rfl : k7 = k4 := h7
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ lt => ?_, hc⟩, hl⟩
  · rw [honest_succ, hv2, elsK_append, hP.out, hs1', h1, to_slice_val, hp, e2]; rfl
  · rw [stage_ends e, h9, h8, h6, hp, hz]; ring
  · have := hP.s
    rw [stage_ends e, hback, ← hz]
    simp only [elsK, alloc.vec.Vec.set_val_eq, List.map_set] at this ⊢
    rw [this]; rfl
  · rw [stage_ends e, hw]; simp [elsK]
  · have : k + 1 < d := by
      by_contra c
      have := LinkTree.parts_mono (show d ≤ k + 1 by omega)
      rw [LinkTree.parts_succ] at this; omega
    rw [stage_part T d g p _ (parts k + k + 1), stage_ends e, ← both_eq T d e (by omega) (by omega), ← stage_part, hp]
    exact h6

end Refine.SeedEngine.Proof
