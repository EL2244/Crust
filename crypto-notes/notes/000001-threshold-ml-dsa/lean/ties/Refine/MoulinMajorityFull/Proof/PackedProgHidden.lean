import Refine.MoulinMajorityFull.Proof.PackedDeal
import Refine.MoulinMajorityFull.Proof.PackedProgNamedBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.Program
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

def hiddenAt (t : MoulinMajority.Task G) (x s : ℕ) : ℕ :=
  (count t true).1 - rest t true + tieAt t (x - Packed.width t * mixing t) s
theorem hiddenWires_nil : hiddenWires t [] = [] := by simp [hiddenWires]
theorem hiddenWires_cons (hk : 0 < t.slots) (x : ℕ) (xs : List ℕ) :
    hiddenWires t (x :: xs) = (List.range t.slots).map (hiddenAt t x) ++ hiddenWires t xs := by
  unfold hiddenWires
  rw [List.length_cons, show t.slots * (xs.length + 1) = t.slots + t.slots * xs.length by ring, List.range_add, List.map_append,
    List.map_map]
  congr 1
  · refine List.map_congr_left fun y hy => ?_
    have hy' := List.mem_range.1 hy
    simp [hiddenAt, Nat.div_eq_of_lt hy', Nat.mod_eq_of_lt hy']
  · refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply]
    rw [show (t.slots + y) / t.slots = y / t.slots + 1 by rw [Nat.add_comm, Nat.add_div_right _ hk], Nat.add_mod_left]
    simp
theorem hiddenWires_append (hk : 0 < t.slots) (xs : List ℕ) (x : ℕ) :
    hiddenWires t (xs ++ [x]) = hiddenWires t xs ++ (List.range t.slots).map (hiddenAt t x) := by
  induction xs with
  | nil => simp [hiddenWires_cons hk, hiddenWires_nil]
  | cons y xs ih => rw [List.cons_append, hiddenWires_cons hk, hiddenWires_cons hk, ih, List.append_assoc]
theorem hiddenWires_length (xs : List ℕ) : (hiddenWires t xs).length = t.slots * xs.length := by simp [hiddenWires]

theorem hiddenAt_lt (ht : Ok t) {x s : ℕ} (hx : Packed.width t * mixing t ≤ x)
    (hx' : x < Packed.width t * (mixing t + tied t)) (hs : s < t.slots) :
    (count t true).1 - rest t true ≤ hiddenAt t x s ∧ hiddenAt t x s < (count t true).1 ∧
      hiddenAt t x s - ((count t true).1 - rest t true) = tieAt t (x - Packed.width t * mixing t) s := by
  obtain ⟨⟨-, hk2, -, hd, -, -⟩, -⟩ := sized ht
  have hW : 0 < Packed.width t := by unfold Packed.width; unfold deg at hd; omega
  have hrest : rest t true = Packed.width t * (t.slots * tied t) := by simp [rest]
  have hcnt : rest t true ≤ (count t true).1 := by simp only [count, if_true]; omega
  set N := x - Packed.width t * mixing t with hNdef
  have hN : N < Packed.width t * tied t := by rw [Nat.mul_add] at hx'; omega
  have hq : N / Packed.width t < tied t := Nat.div_lt_of_lt_mul hN
  have hr : N % Packed.width t < Packed.width t := Nat.mod_lt _ hW
  have h1 : t.slots * (N / Packed.width t) + s + 1 ≤ t.slots * tied t := by nlinarith
  have h2 : tieAt t N s < rest t true := by
    unfold tieAt
    rw [hrest]
    calc Packed.width t * (t.slots * (N / Packed.width t) + s) + N % Packed.width t
        < Packed.width t * (t.slots * (N / Packed.width t) + s) + Packed.width t := by omega
      _ = Packed.width t * (t.slots * (N / Packed.width t) + s + 1) := by ring
      _ ≤ Packed.width t * (t.slots * tied t) := Nat.mul_le_mul_left _ h1
  unfold hiddenAt
  rw [← hNdef]
  refine ⟨by omega, by omega, by omega⟩

theorem hidden_inner (ht : Ok t) (k width mixing first number : Usize) (wires : alloc.vec.Vec program.Wire)
    (hk : k.val = t.slots) (hw : width.val = Packed.width t) (hm : mixing.val = Packed.mixing t)
    (hf : first.val = (count t true).1 - rest t true)
    (hx : Packed.width t * Packed.mixing t ≤ number.val) (hx' : number.val < Packed.width t * (Packed.mixing t + tied t))
    (hroom : wires.val.length + t.slots ≤ Usize.max) :
    packed.program.Packed.hidden_loop0_loop0 { start := 0#usize, «end» := k } k width mixing first wires number
      ⦃ w => w.val.map (·.val) = wires.val.map (·.val) ++ (List.range t.slots).map (hiddenAt t number.val) ⦄ := by
  have hz := sized ht
  have hcnt : (count t true).1 ≤ 2 ^ 21 := hz.counts.2.1
  unfold packed.program.Packed.hidden_loop0_loop0
  refine Loop.range_loop _ t.slots (fun j w => w.val.length = wires.val.length + j ∧
      w.val.map (·.val) = wires.val.map (·.val) ++ (List.range j).map (hiddenAt t number.val)) _ _ _
    (by simp [hk]) (by simp) (by simp) ?_ ?_
  · rintro i it it' w hi e ⟨hl, hI⟩
    dsimp only
    simp only [packed.program.Packed.hidden_loop0_loop0.body, e, bind_tc_ok]
    obtain ⟨hlo, hhi, hsub⟩ := hiddenAt_lt ht hx hx' hi
    step with hidden_place_spec ht width k mixing number i hw hk hm hx hx' hi as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨q32, hq32⟩
    step as ⟨w1, hw1⟩
    refine ⟨w1, rfl, ?_, ?_⟩
    · simp [hw1, hl]; omega
    · have hqv : q.val = hiddenAt t number.val i.val := by rw [hq, hf, hp]; omega
      have hc : q32.val = q.val := by
        rw [hq32, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp [UScalarTy.numBits]; omega
      rw [hw1]
      simp [hI, List.range_succ, hc, hqv]
  · rintro it w e ⟨hl, hI⟩
    dsimp only
    simp only [packed.program.Packed.hidden_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨w, rfl, hI⟩

theorem hidden_outer (ht : Ok t) (L : packed.program.Layout) (hL : LayoutIs L t) {p : program.Program}
    (hp : Prog.Is p ms) (covers : Slice U32) (first : Usize) (hf : first.val = (count t true).1 - rest t true)
    (hc : ∀ x ∈ covers.val, Packed.width t * mixing t ≤ x.val ∧ x.val < Packed.width t * (mixing t + tied t))
    (pre : ms.PreList (hiddenWires t (covers.val.map (·.val)))) (wires : alloc.vec.Vec program.Wire) (hw : wires.val = []) :
    packed.program.Packed.hidden_loop0 { start := 0#usize, «end» := Slice.len covers } p L.k L.attempts L.width L.mixing
      L.tied L.cx L.covers L.plain L.kept L.signs covers first wires
      ⦃ r => Prog.Is r.2 (ms.list (hiddenWires t (covers.val.map (·.val)))).2 ∧
        IsW r.2 r.1 (ms.list (hiddenWires t (covers.val.map (·.val)))).1 ∧ Ext p r.2 ⦄ := by
  have hz := sized ht
  have hR := room_of_ok ht
  have hk0 : 0 < t.slots := by have := hz.sizes.2.1; omega
  unfold packed.program.Packed.hidden_loop0
  refine Loop.range_loop _ covers.val.length (fun j w => w.val.length = t.slots * j ∧
      w.val.map (·.val) = hiddenWires t ((covers.val.take j).map (·.val))) _ _ _
    (by simp) (by simp) (by simp [hw, hiddenWires]) ?_ ?_
  · rintro i it it' w hi e ⟨hl, hI⟩
    dsimp only
    simp only [packed.program.Packed.hidden_loop0.body, e, bind_tc_ok]
    obtain ⟨hx, hx'⟩ := hc _ (List.getElem_mem hi)
    step as ⟨x, hxp⟩
    step as ⟨num, hnum⟩
    have hnv : num.val = covers.val[i.val].val := by
      rw [hnum, UScalar.cast_val_eq, hxp]; apply Nat.mod_eq_of_lt
      have hb : covers.val[i.val].val < 2 ^ 32 := by scalar_tac
      exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by
        simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega))
    have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
    have hR1 := hR.1
    have hR2 := hR.2.2.2.2
    simp only [coverCount] at hR1
    have hWm : Packed.width t * mixing t ≤ Packed.width t * (mixing t + tied t) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold packed.program.Layout.mixing_values packed.program.Layout.first_zero
    step*
    · rw [hL.width, hL.mixing]; omega
    · show num.val ≥ i8.val
      rw [i8_post, hL.width, hL.mixing, hnv]; exact hx
    · rw [hL.mixing, hL.tied]; omega
    · rw [x_post, hL.width, hL.mixing, hL.tied]; omega
    · show num.val < i9.val
      rw [i9_post, x_post, hL.width, hL.mixing, hL.tied, hnv]; exact hx'
    · have hroom : w.val.length + t.slots ≤ Usize.max := by
        rw [hl]
        have : t.slots * (i.val + 1) ≤ t.slots * covers.val.length := Nat.mul_le_mul_left _ hi
        have hlen := hiddenWires_length (t := t) (covers.val.map (·.val))
        simp only [List.length_map] at hlen
        have := pre
        simp only [Prog.PreList, hlen] at this
        have ub32 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
        have h1 : t.slots * (i.val + 1) ≤ t.slots * covers.val.length := Nat.mul_le_mul_left _ hi
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      step with hidden_inner ht L.k L.width L.mixing first num w hL.k hL.width hL.mixing hf (hnv ▸ hx) (hnv ▸ hx') hroom
        as ⟨w', hw'⟩
      refine ⟨w', rfl, ?_, ?_⟩
      · have := congrArg List.length hw'
        simp only [List.length_map, List.length_append, List.length_range] at this
        rw [this, hl]; ring
      · rw [hw', hI, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
          List.map_singleton, hiddenWires_append hk0, hnv]
  · rintro it w e ⟨hl, hI⟩
    dsimp only
    simp only [packed.program.Packed.hidden_loop0.body, e, bind_tc_ok]
    rw [List.take_length] at hI
    have hs : (alloc.vec.Vec.deref w).val.map (·.val) = hiddenWires t (covers.val.map (·.val)) := by
      simpa [alloc.vec.Vec.deref] using hI
    have pre' : ms.PreList ((alloc.vec.Vec.deref w).val.map (·.val)) := by rw [hs]; exact pre
    step with Prog.list_spec hp (alloc.vec.Vec.deref w) pre' as ⟨w1, p1, hr1, hr2, hr3⟩
    refine ⟨(w1, p1), rfl, ?_⟩
    rw [← hs]
    exact ⟨hr1, hr2, hr3⟩

theorem hidden_core (ht : Ok t) (hL : LayoutIs c.layout t) (hsum : Prog.Is c.summed ms) (hfine : ms.Fine (ptsS t V))
    (hdl : ms.dealt false = 0 ∧ ms.dealt true = (count t true).1) (covers : Slice U32)
    (hc : ∀ x ∈ covers.val, Packed.width t * mixing t ≤ x.val ∧ x.val < Packed.width t * (mixing t + tied t))
    (pre : ms.PreList (hiddenWires t (covers.val.map (·.val)))) :
    c.hidden covers ⦃ r => let l := ms.list (hiddenWires t (covers.val.map (·.val)))
      r.2 = { c with summed := r.2.summed } ∧ Prog.Is r.2.summed l.2 ∧ IsW r.2.summed r.1 l.1 ∧
      Ext c.summed r.2.summed ∧ ms.Grows l.2 (t.slots * covers.val.length) ∧ l.2.Has l.1 (t.slots * covers.val.length) fun _ y =>
        V true (tieAt t ((covers.val.getD (y / t.slots) 0#u32).val - Packed.width t * mixing t) (y % t.slots)) ⦄ := by
  have hz := sized ht
  have hR := room_of_ok ht
  have hk0 : 0 < t.slots := by have := hz.sizes.2.1; omega
  have hcnt : (count t true).1 ≤ 2 ^ 21 := hz.counts.2.1
  have hrest : rest t true ≤ (count t true).1 := by simp only [count, if_true]; omega
  have hlenL : (hiddenWires t (covers.val.map (·.val))).length = t.slots * covers.val.length := by
    rw [hiddenWires_length, List.length_map]
  unfold packed.program.Packed.hidden packed.program.Layout.tied_values
  have ub32 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hw128 : Packed.width t ≤ 128 := by have := hz.sizes.2.2.2.2.1; unfold Packed.width; omega
  have hk63 : t.slots ≤ 63 := hz.sizes.2.2.1
  have hrv : rest t true = Packed.width t * t.slots * tied t := by simp [rest]; ring
  have hpre := pre
  simp only [Prog.PreList, hlenL] at hpre
  step*
  · rw [hL.width, hL.k]; have : Packed.width t * t.slots ≤ 128 * 63 := Nat.mul_le_mul hw128 hk63; omega
  · rw [x_post, hL.width, hL.k, hL.tied, ← hrv]; omega
  · rw [i_post, x_post, hL.width, hL.k, hL.tied, ← hrv, hL.kept]; exact hrest
  · have hcl : (Slice.len covers).val = covers.val.length := by simp [Slice.len]
    rw [hL.k, hcl]; omega
  · have hf : first.val = (count t true).1 - rest t true := by
      rw [first_post, i_post, x_post, hL.width, hL.k, hL.tied, ← hrv, hL.kept]
    step with hidden_outer ht c.layout hL hsum covers first hf hc pre (alloc.vec.Vec.with_capacity U32 i2) (by simp [alloc.vec.Vec.with_capacity]) as ⟨w, p, hp1, hp2, hp3⟩
    have hadd := Prog.list_adds hfine (hiddenWires t (covers.val.map (·.val)))
    rw [hlenL] at hadd
    refine ⟨?_, hp2, hp3, hadd.grows, ?_⟩
    · exact hp1
    · refine Prog.list_has hlenL fun y hy => ?_
      have hq : y / t.slots < covers.val.length := by
        rw [Nat.div_lt_iff_lt_mul hk0]; rw [Nat.mul_comm] at hy; exact hy
      have hr : y % t.slots < t.slots := Nat.mod_lt _ hk0
      obtain ⟨hx, hx'⟩ := hc _ (List.getElem_mem hq)
      obtain ⟨hlo, hhi, hsub⟩ := hiddenAt_lt ht hx hx' hr
      have hget : (hiddenWires t (covers.val.map (·.val))).getD y 0 = hiddenAt t (covers.val[y / t.slots]).val (y % t.slots) := by
        simp [hiddenWires, List.getD_eq_getElem?_getD, hy, hiddenAt, List.getElem?_eq_getElem hq]
      rw [hget]
      have hone : ms.one = (count t true).1 := by simp [Prog.one, hdl.1, hdl.2]
      have hwl := hfine.one
      refine ⟨by omega, fun ys => ?_⟩
      rw [(hfine.dealt _ (by omega)).2 ys]
      simp only [Prog.dealtVal, hdl.1, hdl.2, ptsS, if_true, List.getD_eq_getElem _ _ hq]
      rw [if_neg (by omega), if_pos (by omega), lastFirst, if_neg (by omega), Nat.sub_zero, hsub]

theorem hidden_spec (h : Is c t seat keeps V vq cov γ n mw ms) (covers : Slice U32)
    (hc : ∀ x ∈ covers.val, Packed.width t * mixing t ≤ x.val ∧ x.val < Packed.width t * (mixing t + tied t))
    (pre : ms.PreList (hiddenWires t (covers.val.map (·.val)))) :
    c.hidden covers ⦃ r => let l := ms.list (hiddenWires t (covers.val.map (·.val)))
      r.2 = { c with summed := r.2.summed } ∧ Is r.2 t seat keeps V vq cov γ n mw l.2 ∧ IsW r.2.summed r.1 l.1 ∧
      Ext c.summed r.2.summed ∧ ms.Grows l.2 (t.slots * covers.val.length) ∧ l.2.Has l.1 (t.slots * covers.val.length) fun _ y =>
        V true (tieAt t ((covers.val.getD (y / t.slots) 0#u32).val - Packed.width t * mixing t) (y % t.slots)) ⦄ := by
  refine spec_mono (hidden_core h.okT h.layout h.summed.1 h.summed.2.1 ⟨h.dealt.2.2.1, h.dealt.2.2.2⟩ covers hc pre) ?_
  rintro r ⟨hr, hp, hw, he, hg, hh⟩
  have hadd := Prog.list_adds h.summed.2.1 (hiddenWires t (covers.val.map (·.val)))
  have hgl : ms.Grows (ms.list (hiddenWires t (covers.val.map (·.val)))).2 (t.slots * covers.val.length) := hg
  have h2 : Is { c with summed := r.2.summed } t seat keeps V vq cov γ n mw (ms.list (hiddenWires t (covers.val.map (·.val)))).2 :=
    Is.withSummed h hp (Keeps.of_grows hgl) hadd.fine
  refine ⟨hr, ?_, hw, he, hg, hh⟩
  rw [hr]; exact h2
end Refine.MoulinMajorityFull.Packed
