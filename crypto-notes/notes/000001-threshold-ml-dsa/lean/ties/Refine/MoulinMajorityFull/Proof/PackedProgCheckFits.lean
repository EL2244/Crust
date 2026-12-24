import Refine.MoulinMajorityFull.Proof.CheckCalls
import Refine.MoulinMajorityFull.Proof.PackedProgCheckFitsLists
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.Program
open Common _root_.Rust MoulinMajority moulin_majority_full.field
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
open Refine.MoulinMajorityFull.Check (Is4 Is8)
variable {G : Setup} {t : MoulinMajority.Task G} {v : Dealt} {vq : ℕ → Common.Fq} {l : List Packed.SlotRelation} {l' : List OpenedRelation}
  {seat keeps : Bool} {c c0 : packed.program.Packed}

def BeforeFits (c c0 : packed.program.Packed) (t : MoulinMajority.Task G) (v : Dealt) (keeps : Bool) : Prop :=
  ∃ c1, AfterClose c1 c0 t ∧ ((keeps = false ∧ c = c1) ∨ (keeps = true ∧ c = { c1 with summed := c.summed, kept := c.kept } ∧
    OkP c.kept ∧ wordsP c.kept = (List.range (Packed.count t true).1).map (keptAt t v)))

set_option maxHeartbeats 2000000 in
theorem fits_spec (ht : Packed.Ok t) (hr : ReadyCheck c0 t v vq l l' seat keeps) (ha : BeforeFits c c0 t v keeps) (r0 : Kp)
    (rq : field.Kq) {ρ : Check.Kp × MoulinMajority.Kq} (h4 : Is4 r0 ρ.1) (h8 : Is8 rq ρ.2) :
    c.fits r0 rq ⦃ out =>
      bytes (out.val.getD 0 default).val = (if seat then pack [(false, 8)]
        (fitSum ((Packed.count t false).1 - 8 + givenCount t false, 0) ρ (fitIn t v false)) else []) ∧
      bytes (out.val.getD 1 default).val = (if keeps then pack [(false, 8)]
        (fitSum ((Packed.count t true).1 - 8 + givenCount t true, 0) ρ (fitIn t v true)) else []) ∧
      bytes (out.val.getD 2 default).val = (if keeps then pack [(true, 16)]
        (fitSum (0, (Packed.count t true).2 - 32) ρ fun k => (0, vq k)) else []) ⦄ := by
  have ub32 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨c1, hac, hk⟩ := ha
  have hL := hr.layout
  obtain ⟨mw, hwI, hwf, hwv, hwd1, hwd0, hwt0, hwt1, hwwait, hwseat⟩ := hr.wide
  have hsh := hac.shape
  have hc1 : c.wide = c1.wide ∧ c.layout = c1.layout ∧ c.given = c1.given ∧ c.given_kept = c1.given_kept ∧
      c.kept_q = c1.kept_q := by
    rcases hk with ⟨-, rfl⟩ | ⟨-, e, -⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hc10 : c1.layout = c0.layout ∧ c1.given = c0.given ∧ c1.given_kept = c0.given_kept ∧ c1.kept_q = c0.kept_q := by
    rw [hsh]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hLc : LayoutIs c.layout t := by rw [hc1.2.1, hc10.1]; exact hL
  obtain ⟨M, hMdef⟩ : ∃ M, M = ((mw.take false 16).2.take false (8 + Packed.rest t false)).2 := ⟨_, rfl⟩
  have hM : Prog.Is c.wide M := by rw [hc1.1, hMdef]; exact hac.wide mw hwI
  have hMf : M.follows = !seat := by rw [hMdef]; simp [Prog.take, hwf]
  have hMd : M.dealt false = (Packed.count t false).1 := by rw [hMdef]; simp [Prog.take, hwd0]
  unfold packed.program.Packed.fits
  simp only [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step with Prog.plain_spec hM as ⟨plain, hp1, hp2, hp3⟩
  cases hse : seat
  · have hke : keeps = false := by
      cases hkk : keeps
      · rfl
      · have := hr.indexed hkk; rw [hse] at this; cases this
    have hpl : plain.val = [] := hp2 (by rw [hMf, hse]; rfl)
    have hemp : core.slice.Slice.is_empty plain = ok true := by simp [core.slice.Slice.is_empty, hpl]
    simp only [hemp, bind_tc_ok, if_true, spec_ok, hke]
    simp [bytes, alloc.vec.Vec.new]
  · obtain ⟨y, V, -, -, hval⟩ := hwseat hse
    have hz := Packed.sized ht
    have hR := room_of_ok ht
    have hcfv : (Packed.count t false).1 = Packed.rest t false + Packed.start t 11 + 24 := by simp [Packed.count]
    have hrf : Packed.rest t false = Packed.width t * Packed.mixing t := by simp [Packed.rest]
    have hpw : plain.val.map fpOf = (List.range (Packed.count t false).1).map (plainAt t v) := by
      rw [hp1 (by rw [hMf, hse]; rfl) y, hMd]
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.1 hj
      rw [hMdef] at *
      simp only [Prog.take, Prog.path] at hval ⊢
      exact hval j hj'
    have hpt : Check.Tab Check.IsP plain.val (Packed.count t false).1 (plainAt t v) := by
      have := tab_of_words hpw hp3
      simp only [List.length_map, List.length_range] at this
      exact this.congr fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
    have hplen : plain.val.length = (Packed.count t false).1 := hpt.1
    have hne : core.slice.Slice.is_empty plain = ok false := by
      simp only [core.slice.Slice.is_empty, spec_ok]
      have : plain.val ≠ [] := fun e => by rw [e] at hplen; simp at hplen; omega
      simpa using this
    simp only [hne, bind_tc_ok, Bool.false_eq_true, if_false]
    have hFR : Packed.rest t false + 24 ≤ (Packed.count t false).1 := by rw [hcfv]; omega
    have hFb : (Packed.count t false).1 ≤ 2 ^ 31 := by have := hR.1; omega
    unfold packed.program.Layout.mixing_values
    simp only [field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE]
    have hW : c.layout.width.val * c.layout.mixing.val = Packed.rest t false := by rw [hLc.width, hLc.mixing, hrf]
    step as ⟨i1, hi1⟩
    step as ⟨rest, hrest⟩
    step as ⟨s3, hs3⟩
    step as ⟨i2, hi2⟩
    step as ⟨s4, hs4⟩
    step as ⟨gv, hgv⟩
    have hrv : rest.val = (Packed.count t false).1 - Packed.rest t false := by
      rw [hrest, hi1, hW]; simp [hplen]
    have hgiv := hr.given
    rw [if_pos hse] at hgiv
    have hgc : c.given = c0.given := hc1.2.2.1.trans hc10.2.1
    have TG : Check.Tab Check.IsP gv.val (givenCount t false) (fun j => v false ((Packed.count t false).1 + j)) := by
      rw [hgv, hgc]
      have := tab_of_words hgiv.2 hgiv.1
      simp only [List.length_map, List.length_range] at this
      exact this.congr fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
    obtain ⟨Tfa, T7a⟩ := fit_tabs (t := t) (v := v) (b := false) hpt TG hFR
    have Tfirst : Check.Tab Check.IsP (s3.val ++ s4.val ++ gv.val) ((Packed.count t false).1 - 8 + givenCount t false)
        (fun k => (fitIn t v false k).1) := by rw [hs3, hs4, hi2, hrv]; exact Tfa
    have hgb : givenCount t false ≤ 2 ^ 22 := by
      have h := hz.counts.2.2.2.2.2.2 false
      show Packed.place t false 11 - (Packed.count t false).1 ≤ 2 ^ 22
      omega
    have hlens : s3.val.length + s4.val.length + (alloc.vec.Vec.deref gv).val.length ≤ Usize.max := by
      have := Tfirst.1; simp only [List.length_append] at this; rw [Check.deref_val]; omega
    step with in_order_spec s3 s4 (alloc.vec.Vec.deref gv) hlens as ⟨first, hfirst⟩
    step as ⟨v1, hv1⟩
    step as ⟨i3, hi3⟩
    step as ⟨s7, hs7⟩
    have T7 : Check.Tab Check.IsP s7.val (0 + 8)
        (fun k => (fitIn t v false ((Packed.count t false).1 - 8 + givenCount t false + k)).1) := by
      rw [hs7, hi3, hrv]; exact T7a
    have Tf : Check.Tab Check.IsP (alloc.vec.Vec.deref v1).val ((Packed.count t false).1 - 8 + givenCount t false)
        (fun k => (fitIn t v false k).1) := by
      rw [Check.deref_val, hv1, hfirst, Check.deref_val]; exact Tfirst
    step with Check.fit_sum_p (m' := 0) h4 Tf T7 as ⟨s8, hs8⟩
    have h03 : (0#usize : Usize) < 3#usize := by show (0#usize).val < (3#usize).val; simp
    refine spec_bind (massert_spec _ h03) fun _ _ => ?_
    step as ⟨s9, back, hs9, hback⟩
    step as ⟨s10, back1, hs10, hback1⟩
    step as ⟨kq, hkq⟩
    have hkqc : c.kept_q = c0.kept_q := hc1.2.2.2.2.trans hc10.2.2.2
    have hkQ := hr.keptQ
    cases hke : keeps
    · have hkq0 : kq.val = [] := by
        rw [hkq, hkqc]; have := hkQ.2; rw [hke, if_neg (by simp)] at this
        simpa [wordsQ] using this
      have hemp : alloc.vec.Vec.is_empty Global kq = ok true := by simp [alloc.vec.Vec.is_empty, hkq0]
      simp only [hemp, bind_tc_ok, if_true, spec_ok]
      rw [hback1, hs9, hback]
      have h8' := hs8; simp only [Nat.add_zero] at h8'
      simp only [bytes] at h8'
      simp [h8', bytes, alloc.vec.Vec.new]
    · obtain ⟨-, hcK, hOkK, hwK⟩ : keeps = true ∧ c = { c1 with summed := c.summed, kept := c.kept } ∧ OkP c.kept ∧
          wordsP c.kept = (List.range (Packed.count t true).1).map (keptAt t v) := by
        rcases hk with ⟨h0, -⟩ | h1
        · rw [hke] at h0; cases h0
        · exact h1
      have hQ : (Packed.count t true).2 = 2816 * t.candidates + 32 := by simp [Packed.count]
      have hkqw : kq.val.map fqOf = (List.range (Packed.count t true).2).map vq := by
        rw [hkq, hkqc]; have := hkQ.2; rw [hke, if_pos rfl] at this; exact this
      have hkqlen : kq.val.length = (Packed.count t true).2 := by
        have := congrArg List.length hkqw; simpa using this
      have hne1 : alloc.vec.Vec.is_empty Global kq = ok false := by
        simp only [alloc.vec.Vec.is_empty]
        have : kq.val ≠ [] := fun e => by rw [e] at hkqlen; simp at hkqlen; omega
        simpa using this
      simp only [hne1, bind_tc_ok, Bool.false_eq_true, if_false]
      have hKlen : c.kept.val.length = (Packed.count t true).1 := by
        have := congrArg List.length hwK; simpa [wordsP] using this
      have hct : (Packed.count t true).1 = Packed.rest t true + 2856 + 256 * t.attempts + 16 * (Packed.plan t).k1 + 16 * (Packed.plan t).k2 := by
        simp [Packed.count]
      step as ⟨v3, hv3⟩
      have hne2 : alloc.vec.Vec.is_empty Global v3 = ok false := by
        simp only [alloc.vec.Vec.is_empty]
        have : v3.val ≠ [] := fun e => by rw [hv3] at e; rw [e] at hKlen; simp at hKlen; omega
        simpa using this
      simp only [hne2, bind_tc_ok, Bool.false_eq_true, if_false, secret_fp_clone]
      unfold packed.program.Layout.tied_values
      have hrt : Packed.rest t true = Packed.width t * t.slots * Packed.tied t := by simp [Packed.rest]; ring
      have hW2 : c.layout.width.val * c.layout.k.val * c.layout.tied.val = Packed.rest t true := by
        rw [hLc.width, hLc.k, hLc.tied, hrt]
      have hKb : (Packed.count t true).1 ≤ 2 ^ 21 := hz.counts.2.1
      have hTk : Check.Tab Check.IsP c.kept.val (Packed.count t true).1 (keptAt t v) := by
        have := tab_of_words hwK hOkK
        simp only [List.length_map, List.length_range] at this
        exact this.congr fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
      have hw128 : Packed.width t ≤ 128 := by have := hz.sizes.2.2.2.2.1; unfold Packed.width; omega
      have hk63 : t.slots ≤ 63 := hz.sizes.2.2.1
      have b5 : c.layout.width.val * c.layout.k.val ≤ 128 * 63 := by
        rw [hLc.width, hLc.k]; exact Nat.mul_le_mul hw128 hk63
      have hRtK : Packed.rest t true + 24 ≤ (Packed.count t true).1 := by rw [hct]; omega
      step as ⟨v4, hv4⟩
      step as ⟨x4, hx4⟩
      have b6 : x4.val * c.layout.tied.val ≤ Usize.max := by rw [hx4, hW2]; omega
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = Packed.rest t true := by rw [hi5, hx4, hW2]
      have hv4l : v4.val.length = (Packed.count t true).1 := by rw [hv4]; exact hKlen
      step as ⟨rest1, hrest1⟩
      step as ⟨v5, hv5⟩
      step as ⟨s10, hs10⟩
      step as ⟨v6, hv6⟩
      step as ⟨i6, hi6⟩
      step as ⟨s11, hs11⟩
      step as ⟨v7, hv7⟩
      have hr1v : rest1.val = (Packed.count t true).1 - Packed.rest t true := by
        rw [hrest1, hi5v]; simp [hv4l]
      have hgk := hr.givenKept
      rw [hke, if_pos rfl] at hgk
      have hgkc : c.given_kept = c0.given_kept := hc1.2.2.2.1.trans hc10.2.2.1
      have TGK : Check.Tab Check.IsP v7.val (givenCount t true) (fun j => v true ((Packed.count t true).1 + j)) := by
        rw [hv7, hgkc]
        have := tab_of_words hgk.2 hgk.1
        simp only [List.length_map, List.length_range] at this
        exact this.congr fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
      obtain ⟨Tfa2, T14a⟩ := fit_tabs (t := t) (v := v) (b := true) hTk TGK hRtK
      have Tfirst2 : Check.Tab Check.IsP (s10.val ++ s11.val ++ v7.val) ((Packed.count t true).1 - 8 + givenCount t true)
          (fun k => (fitIn t v true k).1) := by rw [hs10, hv5, hs11, hv6, hi6, hr1v]; exact Tfa2
      have hgkb : givenCount t true ≤ 2 ^ 22 := by
        have h := hz.counts.2.2.2.2.2.2 true
        show Packed.place t true 11 - (Packed.count t true).1 ≤ 2 ^ 22
        omega
      have hlens2 : s10.val.length + s11.val.length + (alloc.vec.Vec.deref v7).val.length ≤ Usize.max := by
        have := Tfirst2.1; simp only [List.length_append] at this; rw [Check.deref_val]; omega
      step with in_order_spec s10 s11 (alloc.vec.Vec.deref v7) hlens2 as ⟨first1, hf1⟩
      step as ⟨v8, hv8⟩
      step as ⟨v9, hv9⟩
      step as ⟨i7, hi7⟩
      step as ⟨s14, hs14⟩
      have T14 : Check.Tab Check.IsP s14.val (0 + 8)
          (fun k => (fitIn t v true ((Packed.count t true).1 - 8 + givenCount t true + k)).1) := by
        rw [hs14, hi7, hr1v, hv9]; exact T14a
      have Tf2 : Check.Tab Check.IsP (alloc.vec.Vec.deref v8).val ((Packed.count t true).1 - 8 + givenCount t true)
          (fun k => (fitIn t v true k).1) := by
        rw [Check.deref_val, hv8, hf1, Check.deref_val]; exact Tfirst2
      step with Check.fit_sum_p (m' := 0) h4 Tf2 T14 as ⟨s15, hs15⟩
      have h13 : (1#usize : Usize) < 3#usize := by show (1#usize).val < (3#usize).val; simp
      refine spec_bind (massert_spec _ h13) fun _ _ => ?_
      step as ⟨s16, back2, hs16, hback2⟩
      step as ⟨out3, hout3⟩
      have hTQ : Check.Tab Check.IsQ kq.val (Packed.count t true).2 vq := by
        have hok : ∀ w ∈ kq.val, FqOk w := by rw [hkq, hkqc]; exact hkQ.1
        have := tab_of_wordsQ hkqw hok
        simp only [List.length_map, List.length_range] at this
        exact this.congr fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
      step as ⟨v10, hv10⟩
      step as ⟨v11, hv11⟩
      step as ⟨i9, hi9⟩
      step as ⟨q, hq⟩
      step as ⟨i11, hi11⟩
      step as ⟨s17, hs17⟩
      step as ⟨i13, hi13⟩
      step as ⟨s18, hs18⟩
      have hQ16 : 32 ≤ (Packed.count t true).2 := by rw [hQ]; omega
      have hv10' : v10.val = kq.val := by rw [hv10, hkq]
      have hv11l : v11.val.length = (Packed.count t true).2 := by rw [hv11, ← hkq]; exact hkqlen
      have hqv : q.val = kq.val.take ((Packed.count t true).2 - 16) := by
        rw [hq, hi9, hv10', List.slice]; simp [hv11l]
      have hql : q.val.length = (Packed.count t true).2 - 16 := by rw [hqv, List.length_take, hkqlen]; omega
      have hqlen : (Slice.len q).val = (Packed.count t true).2 - 16 := by simp [hql]
      have hs17v : s17.val = kq.val.take ((Packed.count t true).2 - 32) := by
        rw [hs17, hi11, hqlen, List.slice]; simp only [Nat.sub_zero, List.drop_zero]
        rw [hqv, List.take_take]; congr 1; omega
      have hs18v : s18.val = (kq.val.take ((Packed.count t true).2 - 16)).drop ((Packed.count t true).2 - 32) := by
        rw [hs18, hi13, hqlen, hqv]; congr 1
      have TQ1 : Check.Tab Check.IsQ s17.val ((Packed.count t true).2 - 32) (fun k => vq k) := by
        rw [hs17v]; exact hTQ.take (by omega)
      have TQ2 : Check.Tab Check.IsQ s18.val (0 + 16) (fun k => vq ((Packed.count t true).2 - 32 + k)) := by
        rw [hs18v]
        have := (hTQ.take (m := (Packed.count t true).2 - 16) (by omega)).drop ((Packed.count t true).2 - 32)
        rw [show (Packed.count t true).2 - 16 - ((Packed.count t true).2 - 32) = 0 + 16 by omega] at this
        exact this
      step with Check.fit_sum_q (m' := 0) (v := fun k => (0, vq k)) h8 TQ1 TQ2 as ⟨s19, hs19⟩
      have h23 : (2#usize : Usize) < 3#usize := by show (2#usize).val < (3#usize).val; simp
      refine spec_bind (massert_spec _ h23) fun _ _ => ?_
      step as ⟨s20, back3, hs20, hback3⟩
      step as ⟨fin, hfin⟩
      have hfinv : fin.val = [s8, s15, s19] := by
        simp [hfin, hback3, hs20, hout3, hback2, hs16, hback1, hs9, hback, Std.Array.set_val_eq, Std.Array.make]
      simp only [hfinv, List.getD_cons_zero, List.getD_cons_succ, if_true]
      have e8 := hs8; have e15 := hs15; have e19 := hs19
      simp only [Nat.add_zero] at e8 e15 e19
      exact ⟨e8, e15, e19⟩
end Refine.MoulinMajorityFull.Packed
