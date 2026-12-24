import Refine.MoulinMajorityFull.Proof.DealCalls
import Refine.MoulinMajorityFull.Proof.DealMath
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def totalsSeq {K : Type} [_root_.Field K] (x : K) (w : ℕ) (own : List K) (n : ℕ) : K := x ^ (n % w) * own.getD (n / w) 0

omit X in
theorem totalsSeq_step {K : Type} [_root_.Field K] (x : K) (w : ℕ) (own : List K) {k m : ℕ} (hm : m < w) :
    totalsSeq x w own (k * w + m) = x ^ m * own.getD k 0 := by
  have h1 : (k * w + m) % w = m := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  have h2 : (k * w + m) / w = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hm, Nat.zero_add]
  simp [totalsSeq, h1, h2]

omit X in
theorem range_min_succ {K : Type} (f : ℕ → K) {t n : ℕ} (h : n < t) :
    (List.range (min t (n + 1))).map f = (List.range (min t n)).map f ++ [f n] := by
  rw [min_eq_right (by omega), min_eq_right (by omega), List.range_succ, List.map_append]; rfl

@[step] theorem deal_totals_spec {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (ok : G.Ok)
    {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok) (hs : Small H.l.task)
    (hnp : NewPoints H.l.task) {d : engine.deal.Deal} {b : Bool} (hd : DealIs d H.l.task b) (own : Slice F)
    (hg : Goods L own.val) (hm : m = Moulin.P ∨ m = q) (hol : own.val.length * H.l.task.width ≤ Usize.max) :
    d.totals I x own ⦃ r => Goods L r.val ∧ r.val.map L.val =
      totalsL ((G.point H.l.party : ℕ) : ZMod m) H.l.task.width (dealCount H.l.task b m) (own.val.map L.val) ⦄ := by
  have p128 := (ok.1 H.l.party).2
  unfold engine.deal.Deal.totals
  step with link_party_spec ok hx hnp as ⟨pt, hpt⟩
  step as ⟨i1, hi1⟩
  step with L.small i1 as ⟨x0, hx0, ex0⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with deal_width_spec ok ht hx.group hs d as ⟨w, hw⟩
  step with points_powers_spec L x0 hx0 w as ⟨pw, hpw, epw⟩
  step with deal_count_spec L hd hm as ⟨tot, htot⟩
  have hpl0 : pw.val.length = w.val := by simpa [powL_length] using congrArg List.length epw
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hxv : L.val x0 = ((G.point H.l.party : ℕ) : ZMod m) := by
    have hb : ((G.point H.l.party : ℤ)).bmod 18446744073709551616 = (G.point H.l.party : ℤ) := by
      simp only [Int.bmod]; split <;> omega
    rw [ex0, hi1]; simp [hpt, hb]
  have hpl : pw.val.length = w.val := by simpa [powL_length] using congrArg List.length epw
  set seq := totalsSeq (L.val x0) w.val (own.val.map L.val) with hseq
  have e0 : (alloc.vec.Vec.with_capacity F i6).val = [] := by simp [alloc.vec.Vec.with_capacity]
  simp only [secret.Secret.new, bind_tc_ok]
  unfold engine.deal.Deal.totals_loop0
  refine spec_mono (span_loop _ (fun k (out : secret.Secret (alloc.vec.Vec F)) => Goods L out.val ∧
      out.val.map L.val = (List.range (min tot.val (k * w.val))).map seq) (fun out : secret.Secret (alloc.vec.Vec F) =>
      Goods L out.val ∧ out.val.map L.val = (List.range (min tot.val (own.val.length * w.val))).map seq) _ _ _
      (by simp) ⟨by simp [Goods, e0], by simp [e0]⟩ ?_ ?_) ?_
  · intro k it it' out hk en I0
    simp only [engine.deal.Deal.totals_loop0.body, en, bind_tc_ok]
    unfold engine.deal.Deal.totals_loop0_loop0
    have hk' : k.val < own.val.length := by simpa using hk
    refine spec_bind (span_loop _ (fun j (o : secret.Secret (alloc.vec.Vec F)) => Goods L o.val ∧
        o.val.map L.val = (List.range (min tot.val (k.val * w.val + j))).map seq) (fun o : secret.Secret (alloc.vec.Vec F) =>
        Goods L o.val ∧ o.val.map L.val = (List.range (min tot.val ((k.val + 1) * w.val))).map seq) _ _ _
        (by simp) ⟨I0.1, by simpa using I0.2⟩ ?_ ?_) ?_
    · intro j jt jt' o hj ej J0
      simp only [engine.deal.Deal.totals_loop0_loop0.body, ej, bind_tc_ok, secret_deref]
      have hj' : j.val < w.val := by simpa [hpl] using hj
      have hlen : o.val.length = min tot.val (k.val * w.val + j.val) := by
        simpa using congrArg List.length J0.2
      split
      · rename_i hlt
        have hlt' : k.val * w.val + j.val < tot.val := by simp at hlt; omega
        step as ⟨pj, epj⟩
        step as ⟨oj, eoj⟩
        step with L.mul pj oj (by rw [epj]; exact hpw _ (List.getElem_mem _)) (by rw [eoj]; exact hg _ (List.getElem_mem _)) as ⟨y, hy, ey⟩
        step with Check.secret_push _ o y (by have := hlen; scalar_tac) as ⟨o', eo'⟩
        refine ⟨_, rfl, ?_, ?_⟩
        · intro z hz; rw [eo', List.mem_append] at hz
          rcases hz with hz | hz
          · exact J0.1 z hz
          · simp at hz; exact hz ▸ hy
        · rw [eo', List.map_append, J0.2, show k.val * w.val + (j.val + 1) = (k.val * w.val + j.val) + 1 by omega,
            range_min_succ _ hlt']
          congr 1
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          have e1 : L.val pj = L.val x0 ^ j.val := by
            rw [epj]
            have := congrArg (·[j.val]?) epw
            simp [powL, hpl, hj'] at this
            exact this
          have e2 : L.val oj = (own.val.map L.val).getD k.val 0 := by
            rw [eoj]; simp [List.getD_eq_getElem?_getD, hk']
          rw [ey, e1, e2, hseq, totalsSeq_step _ _ _ hj']
      · rename_i hge
        refine ⟨_, rfl, J0.1, ?_⟩
        have hge' : tot.val ≤ k.val * w.val + j.val := by
          simp at hge; omega
        rw [J0.2, min_eq_left hge', min_eq_left (by omega)]
    · intro jt jt' o ej J0
      simp only [engine.deal.Deal.totals_loop0_loop0.body, ej, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, J0.1, ?_⟩
      have hl2 : (pw.len.val : ℕ) = w.val := by simp [hpl]
      rw [J0.2, hl2, Nat.succ_mul]
    · intro o J
      refine (spec_ok _).2 ⟨_, rfl, J.1, ?_⟩
      rw [J.2, Nat.succ_mul]
  · intro it it' out en I0
    simp only [engine.deal.Deal.totals_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0.1, by simpa using I0.2⟩
  · intro out hout
    refine ⟨hout.1, ?_⟩
    rw [hout.2, totalsL, ← hxv, htot, List.length_map, ← hw]
    simp only [hseq]
    rfl

end Refine.MoulinMajorityFull
