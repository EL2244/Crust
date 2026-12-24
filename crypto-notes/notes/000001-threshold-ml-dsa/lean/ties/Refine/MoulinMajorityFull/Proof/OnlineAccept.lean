import Refine.MoulinMajorityFull.Proof.OnlinePure
open Moulin
open moulin_majority_full.pick moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)

theorem one_iff {f : field.Fp} {v : Fp} (hf : IsP f v) : f = 1#u64 ↔ v = 1 := by
  have h1 : FpOk (1#u64 : U64) ∧ fpOf (1#u64 : U64) = 1 := ⟨by unfold FpOk; simp, by unfold fpOf; simp⟩
  constructor
  · rintro rfl; exact hf.2.symm.trans h1.2
  · intro hv; exact fpOf_inj hf.1 h1.1 (hf.2.trans (hv.trans h1.2.symm))

theorem accepts_eq {f : field.Fp} {v : Fp} (hf : IsP f v) : accepts f = ok (decide (v = 1)) := by
  unfold accepts field.Fp.Insts.CoreCmpPartialEqFp.eq
  have e : field.Fp.ONE = 1#u64 := by unfold field.Fp.ONE; rfl
  simp [e, one_iff hf]

def onesIdx (accs : ℕ → Fp) (count : ℕ) : List ℕ := (List.range count).filter fun j => accs j = 1

theorem run_loop2_spec {opened : alloc.vec.Vec field.Fp} {count : ℕ} {accs : ℕ → Fp}
    (hacc : Tab IsP opened.val count accs) (hsmall : count ≤ Usize.max) :
    run_loop2 ⟨0#usize, opened.len⟩ opened 0#usize ⦃ r => r.val = (onesIdx accs count).length ⦄ := by
  unfold run_loop2
  refine Fips.range_loop _ count (fun c (n : Usize) => n.val = (onesIdx accs c).length) _ _ _
    (by simp [alloc.vec.Vec.len, hacc.1]) (by simp) (by simp [onesIdx]) ?_ ?_
  · intro c it it' n hc en hn
    simp only [run_loop2.body, en, bind_tc_ok]
    have hc' : c.val < opened.val.length := by rw [hacc.1]; exact hc
    step as ⟨f, hf⟩
    have hfv : IsP f (accs c.val) := by rw [hf]; exact hacc.2 c.val hc'
    step as ⟨i1, hi1⟩
    subst hi1
    have hlen : (onesIdx accs (c.val + 1)).length = (onesIdx accs c.val).length + if accs c.val = 1 then 1 else 0 := by
      simp only [onesIdx, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.length_append]
      split_ifs <;> simp_all
    by_cases h1 : accs c.val = 1
    · rw [if_pos ((one_iff hfv).2 h1)]
      have : (onesIdx accs c.val).length ≤ c.val := by
        simp only [onesIdx]; exact (List.length_filter_le _ _).trans (by simp)
      step as ⟨m, hm⟩
      exact ⟨m, rfl, by rw [hm, hn, hlen, if_pos h1]⟩
    · rw [if_neg (fun e => h1 ((one_iff hfv).1 e))]
      exact (spec_ok _).2 ⟨n, rfl, by rw [hn, hlen, if_neg h1]; rfl⟩
  · intro it n en hn
    simp only [run_loop2.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨n, rfl, hn⟩

theorem run_loop1_spec {R : pick.Pick × Attempt → ℕ → Prop} {live : alloc.vec.Vec (Option (pick.Pick × Attempt))}
    {n : ℕ} (hlen : live.val.length = n) (hL : ∀ j < n, ∃ x, live.val[j]? = some (some x) ∧ R x j)
    {acc : alloc.vec.Vec field.Fp} {accs : ℕ → Fp} (hacc : Tab IsP acc.val n accs) {count : Usize} (hc : count.val = n)
    (hsmall : n ≤ Usize.max) :
    run_loop1 ⟨0#usize, count⟩ live acc (alloc.vec.Vec.new _) ⦃ r => List.Forall₂ R r.val (onesIdx accs n) ⦄ := by
  unfold run_loop1
  refine Fips.range_loop _ n (fun c (st : alloc.vec.Vec (Option (pick.Pick × Attempt)) × alloc.vec.Vec (pick.Pick × Attempt)) =>
    st.1.val.length = n ∧ (∀ j, c ≤ j → st.1.val[j]? = live.val[j]?) ∧ List.Forall₂ R st.2.val (onesIdx accs c)) _ _ _
    hc (by simp) ⟨hlen, fun _ _ => rfl, by simp [onesIdx]⟩ ?_ ?_
  · rintro c it it' ⟨lv, ac⟩ hcn en ⟨h1, h2, h3⟩
    simp only [run_loop1.body, en, bind_tc_ok]
    have hca : c.val < acc.val.length := by rw [hacc.1]; exact hcn
    step as ⟨f, hf⟩
    have hfv : IsP f (accs c.val) := by rw [hf]; exact hacc.2 c.val hca
    rw [accepts_eq hfv, bind_tc_ok]
    have hidx : onesIdx accs (c.val + 1) = onesIdx accs c.val ++ if accs c.val = 1 then [c.val] else [] := by
      simp only [onesIdx, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      split_ifs <;> simp_all
    have hlvl : c.val < lv.val.length := by rw [h1]; exact hcn
    by_cases ha : accs c.val = 1
    · simp only [ha, decide_true, if_true]
      obtain ⟨x, hx, hR⟩ := hL c.val hcn
      step as ⟨o1, back, ho1, hback⟩
      have ho : o1 = some x := by
        rw [ho1, ← Option.some_inj, ← List.getElem?_eq_getElem hlvl, h2 c.val le_rfl]; exact hx
      rw [ho]
      have hacl : ac.val.length < Usize.max := by
        have e1 : ac.val.length = _ := h3.length_eq
        have e2 : (onesIdx accs c.val).length ≤ c.val := by
          simp only [onesIdx]; exact (List.length_filter_le _ _).trans (by simp)
        omega
      step as ⟨ac1, hac1⟩
      refine ⟨(back none, ac1), rfl, ?_, ?_, ?_⟩
      · rw [hback]; simp [alloc.vec.Vec.set_val_eq, h1]
      · intro j hj; rw [hback]; simp only [alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_ne (by omega), h2 j (by omega)]
      · rw [hidx, if_pos ha, hac1]
        exact List.rel_append h3 (List.Forall₂.cons hR List.Forall₂.nil)
    · simp only [ha, decide_false]
      refine (spec_ok _).2 ⟨(lv, ac), rfl, h1, fun j hj => h2 j (by omega), ?_⟩
      rw [hidx, if_neg ha, List.append_nil]; exact h3
  · rintro it ⟨lv, ac⟩ en ⟨h1, h2, h3⟩
    simp only [run_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨ac, rfl, h3⟩
end Refine.MoulinMajorityFull.Online
