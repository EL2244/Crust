import Refine.MoulinMajorityFull.Proof.CheckSizes
import Refine.MoulinMajorityFull.Proof.PackedProgCheckBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.ProgramPackedCalls
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
open Refine.MoulinMajorityFull.Check (Is4 Is8)
variable {G : Setup} {t : MoulinMajority.Task G} {v : Dealt} {vq : ℕ → Fq} {l : List SlotRelation} {l' : List OpenedRelation}
  {seat keeps : Bool} {c c0 : packed.program.Packed}

theorem counts_same {c : program.Program} {m m' : Prog} (h : Prog.Is c m) (h' : Prog.Is c m') :
    m'.taken = m.taken ∧ m'.dealt = m.dealt := by
  refine ⟨funext fun b => ?_, funext fun b => ?_⟩ <;> cases b
  · exact h'.taken.1.symm.trans h.taken.1
  · exact h'.taken.2.symm.trans h.taken.2
  · exact h'.dealt.1.symm.trans h.dealt.1
  · exact h'.dealt.2.symm.trans h.dealt.2

theorem take_other {c : program.Program} {m m' : Prog} {k : program.Dealt} {n : Usize}
    {res : program.Wires × program.Program} (h : Prog.Is c m) (h' : Prog.Is c m')
    (pre : m.PreTake (dealtKind k) n.val) (he : c.take k n = ok res) : Prog.Is res.2 (m'.take (dealtKind k) n.val).2 := by
  obtain ⟨ht, hd⟩ := counts_same h h'
  have pre' : m'.PreTake (dealtKind k) n.val := by simp only [Prog.PreTake] at pre ⊢; rw [ht, hd]; exact pre
  obtain ⟨r', e', h1, -⟩ := spec_imp_exists (take_full h' k n pre')
  rw [he] at e'
  simp only [Result.ok.injEq] at e'
  subst e'
  exact h1
theorem to_vecQ_spec (s : Slice field.Fq) :
    alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec field.Fq.Insts.CoreCloneClone s fun _ _ => rfl)
  rw [e]; simp only [spec_ok]; rfl
theorem pointsAt_run {m : Prog} (ys : ℕ → Moulin.Fp) (hf : m.follows = false) (a n : ℕ) (hw : ∀ j < n, m.wait (a + j) = false) :
    m.pointsAt ys (Wv.run a n) = (List.range n).map fun j => m.val (m.path ys) (a + j) := by
  simp only [Prog.pointsAt, hf, Bool.false_eq_true, if_false, Wv.all, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hg : Wv.get m.lists (Wv.run a n) j = a + j := by simp [Wv.get, Wv.run]
  simp only [Function.comp_apply, hg, hw j (List.mem_range.1 hj)]
  rfl

theorem take_check_spec (ht : Ok t) (hr : ReadyCheck c t v vq l l' seat keeps) (k1 k2 : Usize)
    (hk1 : k1.val = (plan t).k1) (hk2 : k2.val = (plan t).k2) :
    c.take_check (Array.make 2#usize [k1, k2] (by simp)) ⦃ r =>
      OkP r.1.1 ∧ wordsP r.1.1 = (if keeps then (List.range (ownCount t)).map fun j => keptAt t v (2816 + 256 * t.attempts + j)
        else []) ∧
      OkP r.1.2.1 ∧ wordsP r.1.2.1 = (if seat then (List.range 16).map fun j => plainAt t v (start t 11 + j) else []) ∧
      OkQ r.1.2.2 ∧ wordsQ r.1.2.2 = (if keeps then ((List.range (count t true).2).map vq).drop ((count t true).2 - 16)
        else []) ∧
      AfterTake r.2 c t ⦄ := by
  have hz := sized ht
  have hk12 : (plan t).k1 + (plan t).k2 ≤ 3880 := hz.check.2.2.2
  obtain ⟨mw, hwI, hwf, hwv, hwd1, hwd0, hwt0, hwt1, hwwait, hwseat⟩ := hr.wide
  obtain ⟨ms, hsI, hsf, hsv, hsd0, hsd1, hst0, hst1, hswait, hskeep⟩ := hr.summed
  have hct : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 := by
    simp [count]
  have hcf : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  unfold packed.program.Packed.take_check
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  have ea1 : a1.val = (plan t).k1 := by rw [ha1, ← hk1]; rfl
  have ea2 : a2.val = (plan t).k2 := by rw [ha2, ← hk2]; rfl
  have hb1 : a1.val ≤ 3880 := by rw [ea1]; omega
  have hb2 : a2.val ≤ 3880 := by rw [ea2]; omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = ownCount t := by simp only [hi3, hi1, hi2, hi, ea1, ea2, ownCount]
  have hpre1 : ms.PreTake (dealtKind .Kept) i3.val := by
    simp only [Prog.PreTake, dealtKind, hi3v, hst1, hsd1, hct, ownCount]; omega
  have hpre2 : mw.PreTake (dealtKind .Plain) (16#usize).val := by
    simp only [Prog.PreTake, dealtKind, hwt0, hwd0, hcf]; simp; omega
  obtain ⟨⟨own, p⟩, es, hp1, hp2, hp3, hp4⟩ := spec_imp_exists (take_full hsI .Kept i3 hpre1)
  obtain ⟨⟨wide, p1⟩, ew, hq1, hq2, hq3, hq4⟩ := spec_imp_exists (take_full hwI .Plain 16#usize hpre2)
  simp only [es, ew, bind_tc_ok]
  have hkQ := hr.keptQ
  have hQ : (count t true).2 = 2816 * t.candidates + 32 := by simp [count]
  have hmade_s : (ms.take true i3.val).2.Made (ms.take true i3.val).1 := by
    intro j hj
    have := hsI.wires.2
    simp only [Prog.take, Prog.first, Wv.run, Wv.get, Prog.one] at hj this ⊢
    simp only [if_true] at hj ⊢
    rw [hsd0, hsd1] at this
    rw [hsd0, hst1]
    rw [hi3v] at hj
    simp only [hct, ownCount] at this
    omega
  have hmade_w : (mw.take false (16#usize).val).2.Made (mw.take false (16#usize).val).1 := by
    intro j hj
    have := hwI.wires.2
    simp only [Prog.take, Prog.first, Wv.run, Wv.get, Prog.one] at hj this ⊢
    simp only [Bool.false_eq_true, if_false] at hj ⊢
    rw [hwd0, hwd1] at this
    rw [hwt0]
    simp only [hcf] at this
    simp at hj
    simp only [if_true]
    omega
  step as ⟨kq, hkq⟩
  subst hkq
  have hlenq : c.kept_q.val.length = if keeps then (count t true).2 else 0 := by
    have := congrArg List.length hkQ.2
    simp only [wordsQ, List.length_map] at this
    rw [this]; split_ifs <;> simp
  have hpts := Prog.points_at_spec hp1 hp2 hmade_s
  have hptw := Prog.points_at_spec hq1 hq2 hmade_w
  obtain ⟨s, es2, hs1, hs2⟩ := spec_imp_exists hpts
  obtain ⟨s1, es3, hs3, hs4⟩ := spec_imp_exists hptw
  have hcf12 : start t 11 + 16 ≤ (count t false).1 := by rw [hcf]; omega
  have hW1 : wordsP s1 = if seat then (List.range 16).map (fun j => plainAt t v (start t 11 + j)) else [] := by
    cases hse : seat
    · have hf' : (mw.take (dealtKind .Plain) (16#usize).val).2.follows = true := by simp [Prog.take, hwf, hse]
      have := hs3 (fun _ => 0); simp only [Prog.pointsAt, hf', if_true] at this; simpa [wordsP] using this
    · obtain ⟨y, V, -, -, hval⟩ := hwseat hse
      have hf' : (mw.take (dealtKind .Plain) (16#usize).val).2.follows = false := by simp [Prog.take, hwf, hse]
      have hrun : (mw.take (dealtKind .Plain) (16#usize).val).1 = Wv.run (start t 11) 16 := by
        simp [Prog.take, Prog.first, dealtKind, hwt0, Wv.run]
      have := hs3 y
      rw [hrun, pointsAt_run y hf' _ _ (fun j hj => by simp only [Prog.take]; exact hwwait _ (by omega))] at this
      simp only [wordsP, this, if_true]
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.1 hj
      simp only [Prog.take, Prog.path, Prog.val] at hval ⊢
      exact hval _ (by omega)
  have hafter : AfterTake { c with wide := p1, summed := p } c t := by
    have hq4' : p1 = { c.wide with taken := p1.taken } := hq4
    have hp4' : p = { c.summed with taken := p.taken } := hp4
    refine ⟨rfl, fun m hm => ?_, fun m hm => ?_, ⟨by show p1.claims = _; rw [hq4'], by show p.claims = _; rw [hp4']⟩⟩
    · have := take_other hwI hm hpre2 ew; simpa [dealtKind] using this
    · have := take_other hsI hm hpre1 es; simpa [dealtKind, hi3v] using this
  cases hk : keeps
  · have hlt : alloc.vec.Vec.len c.kept_q < 16#usize := by
      show (alloc.vec.Vec.len c.kept_q).val < 16; simp [hlenq, hk]
    simp only [if_pos hlt, bind_tc_ok]
    step as ⟨rq, hrq⟩
    simp only [es2, es3, bind_tc_ok, spec_ok]

    have hsf' : (ms.take (dealtKind .Kept) i3.val).2.follows = true := by simp [Prog.take, hsf, hk]
    have hw0 : wordsP s = [] := by
      have := hs1 (fun _ => 0); simp only [Prog.pointsAt, hsf', if_true] at this; simpa [wordsP] using this
    refine ⟨fun x hx => hs2 x hx, by rw [hw0]; rfl, fun x hx => hs4 x hx, hW1, by simp [hrq, OkQ, alloc.vec.Vec.new], by simp [hrq, wordsQ, alloc.vec.Vec.new], hafter⟩
  · have hge : ¬ alloc.vec.Vec.len c.kept_q < 16#usize := by
      show ¬ (alloc.vec.Vec.len c.kept_q).val < 16; simp [hlenq, hk, hQ]
    simp only [if_neg hge]
    step as ⟨v2, hv2⟩
    step as ⟨i4, hi4⟩
    step as ⟨sl, hsl⟩
    step with to_vecQ_spec as ⟨v1, hv1⟩
    step as ⟨rq, hrq⟩
    simp only [es2, es3, bind_tc_ok, spec_ok]
    obtain ⟨y, hseen, hval⟩ := hskeep hk
    have hsf' : (ms.take (dealtKind .Kept) i3.val).2.follows = false := by simp [Prog.take, hsf, hk]
    have hrun : (ms.take (dealtKind .Kept) i3.val).1 = Wv.run (2816 + 256 * t.attempts) (ownCount t) := by
      simp [Prog.take, Prog.first, dealtKind, hsd0, hst1, Wv.run, hi3v]
    have hS1 : wordsP s = (List.range (ownCount t)).map fun j => keptAt t v (2816 + 256 * t.attempts + j) := by
      have := hs1 y
      rw [hrun, pointsAt_run y hsf' _ _ (fun j hj => by
        simp only [Prog.take]; exact hswait _ (by simp only [hct, ownCount] at hj ⊢; omega))] at this
      simp only [wordsP, this]
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.1 hj
      simp only [Prog.take, Prog.path, Prog.val] at hval ⊢
      exact hval _ (by simp only [hct, ownCount] at hj' ⊢; omega)
    have hlq : c.kept_q.val.length = (count t true).2 := by simpa [hk] using hlenq
    have hrqv : rq.val = c.kept_q.val.drop ((count t true).2 - 16) := by
      rw [hrq, hv1, hsl, hv2, hi4, ← hlq]; simp
    refine ⟨fun x hx => hs2 x hx, by rw [hS1]; rfl, fun x hx => hs4 x hx, hW1, fun w hw => ?_, ?_, hafter⟩
    · rw [hrqv] at hw; exact hkQ.1 w (List.mem_of_mem_drop hw)
    · have h2 := hkQ.2
      simp only [hk, if_true] at h2
      simp only [wordsQ, if_true] at h2 ⊢
      rw [hrqv, List.map_drop, h2]

theorem close_spec (ht : Ok t) (hr : ReadyCheck c0 t v vq l l' seat keeps) (ha : AfterTake c c0 t) :
    c.close ⦃ c' => AfterClose c' c0 t ⦄ := by
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  have hz := sized ht
  have hR := room_of_ok ht
  have hL := hr.layout
  obtain ⟨hcl, hnext, hfly, hties, hzeros⟩ := hr.served
  obtain ⟨mw, hwI, hwf, hwv, hwd1, hwd0, hwt0, hwt1, hwwait, -⟩ := hr.wide
  obtain ⟨ms, hsI, hsf, hsv, hsd0, hsd1, hst0, hst1, hswait, -⟩ := hr.summed
  have hw1 := ha.wide mw hwI
  have hs1 := ha.summed ms hsI
  have hsh := ha.shape
  have hcn : c.next = c0.next := by rw [hsh]
  have hcnm : c.named = c0.named := by rw [hsh]
  have hcf : c.in_transit = c0.in_transit := by rw [hsh]
  have hct : c.ties = c0.ties := by rw [hsh]
  have hcz : c.zeros = c0.zeros := by rw [hsh]
  have hcL : c.layout = c0.layout := by rw [hsh]
  have hfl : c.in_transit.val = [] := by rw [hcf]; exact hfly
  have hLc : LayoutIs c.layout t := hcL ▸ hL
  have hk2 := hz.sizes.2.1
  have hT16 : attemptGroups t ≤ 16 := hz.units.2.2.2.1
  have hR1 := hR.1
  simp only [coverCount] at hR1
  have hWmt : Packed.width t * mixing t ≤ Packed.width t * (mixing t + tied t) := Nat.mul_le_mul_left _ (by omega)
  have hrf : rest t false = Packed.width t * mixing t := by simp [rest]
  have hrt : rest t true = Packed.width t * t.slots * tied t := by simp [rest]; ring
  have hctv : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 := by
    simp [count]
  have hcfv : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
  have hcnt1 := hz.counts.2.1
  have hcnt0 := hz.counts.2.2.2.2.1
  have hnx : c.next = alloc.vec.Vec.len c.named := by
    apply UScalar.eq_of_val_eq; rw [hcn, hnext, hcnm]; simp
  have hper : Check.ceilDiv c.layout.attempts.val c.layout.k.val = attemptGroups t := by
    rw [hLc.attempts, hLc.k]; rfl
  have hk0 : 0 < c.layout.k.val := by rw [hLc.k]; omega
  unfold packed.program.Packed.close
  simp only [alloc.vec.Vec.is_empty, hfl, List.isEmpty_nil]
  step*
  have hRm := hR.2.2.2.2
  have hw128 : Packed.width t ≤ 128 := by have := hz.sizes.2.2.2.2.1; unfold Packed.width; omega
  have hk63 : t.slots ≤ 63 := hz.sizes.2.2.1
  have hrt0 : rest t true ≤ (count t true).1 := by rw [hctv]; omega
  have hrtb : rest t true ≤ 2 ^ 21 := by omega
  have b1 : c.layout.mixing.val + c.layout.tied.val ≤ Usize.max := by rw [hLc.mixing, hLc.tied]; omega
  have b2 : c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) ≤ Usize.max := by
    rw [hLc.width, hLc.mixing, hLc.tied]; omega
  have b3 : c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) ≤ c.layout.covers.val := by
    rw [hLc.width, hLc.mixing, hLc.tied, hLc.covers]; omega
  have b4 : c.layout.width.val * c.layout.mixing.val + 8 ≤ Usize.max := by rw [hLc.width, hLc.mixing]; omega
  have b5 : c.layout.width.val * c.layout.k.val ≤ 128 * 63 := by rw [hLc.width, hLc.k]; exact Nat.mul_le_mul hw128 hk63
  have b6 : c.layout.width.val * c.layout.k.val * c.layout.tied.val + 8 ≤ Usize.max := by
    rw [hLc.width, hLc.k, hLc.tied, ← hrt]; omega
  unfold packed.program.Layout.first_zero packed.program.Layout.mixing_values
    packed.program.Layout.tied_values
  simp only [field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE]
  step as ⟨x, hx⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hz3 : c.zeros = i3 := by
    apply UScalar.eq_of_val_eq; rw [hi3, hi2, hx, hcz, hcL, hL.width, hL.mixing, hL.tied]; omega
  step
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hi5v : i5.val = 8 + rest t false := by rw [hi5, hi4, hLc.width, hLc.mixing, hrf]
  have hpW : (mw.take false 16).2.PreTake (dealtKind .Plain) i5.val := by
    simp only [Prog.PreTake, Prog.take, dealtKind, Function.update_self, hi5v, hwd0, hwt0, hcfv]; omega
  obtain ⟨⟨w1, p⟩, ew1, hp1, -, hp3, hp4⟩ := spec_imp_exists (take_full hw1 .Plain i5 hpW)
  simp only [ew1, bind_tc_ok]
  step as ⟨x2, hx2⟩
  have b7 : x2.val * c.layout.tied.val ≤ Usize.max := by rw [hx2]; omega
  step as ⟨i6, hi6⟩
  have b8 : 8 + i6.val ≤ Usize.max := by rw [hi6, hx2]; omega
  step as ⟨i7, hi7⟩
  have hi7v : i7.val = 8 + rest t true := by rw [hi7, hi6, hx2, hLc.width, hLc.k, hLc.tied, hrt]
  have hpS : (ms.take true (ownCount t)).2.PreTake (dealtKind .Kept) i7.val := by
    simp only [Prog.PreTake, Prog.take, dealtKind, Function.update_self, hi7v, hsd1, hst1, hctv, ownCount]; omega
  obtain ⟨⟨w2, p1⟩, es1, hq1, -, hq3, hq4⟩ := spec_imp_exists (take_full hs1 .Kept i7 hpS)
  simp only [es1, bind_tc_ok]
  have hC1 : ((mw.take false 16).2.take (dealtKind .Plain) i5.val).2.Closed := by
    refine ⟨by simpa [Prog.take, Prog.count] using hwv, funext fun b => ?_⟩
    cases b <;> simp [Prog.take, dealtKind, Function.update, hi5v, hwt0, hwt1, hwd0, hwd1, hcfv, hrf] <;> omega
  have hC2 : ((ms.take true (ownCount t)).2.take (dealtKind .Kept) i7.val).2.Closed := by
    refine ⟨by simpa [Prog.take, Prog.count] using hsv, funext fun b => ?_⟩
    cases b <;> simp [Prog.take, dealtKind, Function.update, hi7v, hst0, hst1, hsd0, hsd1, hctv, ownCount] <;> omega
  step with Prog.closed_spec hp1 hC1
  step with Prog.closed_spec hq1 hC2
  have hp4' : p = { c.wide with taken := p.taken } := hp4
  have hq4' : p1 = { c.summed with taken := p1.taken } := hq4
  refine ⟨?_, fun m hm => ?_, fun m hm => ?_, ⟨?_, ?_⟩⟩
  · rw [hsh]
  · have := take_other hw1 (ha.wide m hm) hpW ew1; simpa [dealtKind, hi5v] using this
  · have := take_other hs1 (ha.summed m hm) hpS es1; simpa [dealtKind, hi7v] using this
  · show p.claims = _; rw [hp4', ← ha.claims.1]
  · show p1.claims = _; rw [hq4', ← ha.claims.2]

end Refine.MoulinMajorityFull.Packed
