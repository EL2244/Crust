import Honest.RGen
/-! The Sum of an honest resharing, and the new shares. -/
namespace E2E.Hon
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {R : Par} (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side) (h : AllHonest R) (hk : R.kind = .reshare)
  {κ : Sec} (hl : ∀ i ∈ R.S, (key i).Len (2944, 1280)) (hf : FitS R.f R.S (fun i => (key i).sec) κ)
theorem stored_p (o : Sec) (d : Vec) (n : Nat) : (stored .reshare o d).sec.p n = if n < 2944 then o.p n + d.p.getD n 0 else 0 := by
  unfold stored Vec.sec; rw [if_neg (by decide)]; dsimp only; rw [PR.tab_getD]
theorem stored_q (o : Sec) (d : Vec) (n : Nat) : (stored .reshare o d).sec.q n = if n < 1280 then o.q n + d.q.getD n 0 else 0 := by
  unfold stored Vec.sec; rw [if_neg (by decide)]; dsimp only; rw [PR.tab_getD]
include h hk in
theorem old_R {m : Nat} (hm : 0 < m) : (∀ i ∈ R.S, ∀ t, t < 16 + 16 →
      PR.sh R ptP (vw ω i).s.p (PR.delP ((play R A ω key sd m).tr i)) i (.inl t) = dealt R (stP ω) false t (ptP i)) ∧
    ∀ i ∈ R.S, ∀ t, t < 32 + 32 →
      PR.sh R ptQ (vw ω i).s.q (PR.delQ ((play R A ω key sd m).tr i)) i (.inl t) = dealt R (stQ ω) false t (ptQ i) := by
  have hb : R.kind ≠ .batch := by rw [hk]; decide
  refine ⟨fun i hi t ht => ?_, fun i hi t ht => ?_⟩
  · rw [← PR.shP_eq]; exact shP_true A ω key sd h hb hm false (by simp [Par.cntP, hk]; omega) (by simp [Par.recv, hk, hi])
  · rw [← PR.shQ_eq]; exact shQ_true A ω key sd h hb hm false (by simp [Par.cntQ, hk]; omega) (by simp [Par.recv, hk, hi])
include h hk in
theorem new_sh {m : Nat} (hm : 0 < m) : (∀ i ∈ R.N, ∀ t, t < 2944 + 16 →
      PR.sh R ptP (vw ω i).s.p (PR.delP ((play R A ω key sd m).tr i)) i (.inr t) = dealt R (stP ω) true t (ptP i)) ∧
    ∀ i ∈ R.N, ∀ t, t < 1280 + 32 →
      PR.sh R ptQ (vw ω i).s.q (PR.delQ ((play R A ω key sd m).tr i)) i (.inr t) = dealt R (stQ ω) true t (ptQ i) := by
  have hb : R.kind ≠ .batch := by rw [hk]; decide
  refine ⟨fun i hi t ht => ?_, fun i hi t ht => ?_⟩
  · rw [← PR.shP_eq]; exact shP_true A ω key sd h hb hm true (by simp [Par.cntP, hk]; omega) (by simp [Par.recv, hk, hi])
  · rw [← PR.shQ_eq]; exact shQ_true A ω key sd h hb hm true (by simp [Par.cntQ, hk]; omega) (by simp [Par.recv, hk, hi])
include hk in
theorem msg_old {r : Nat} (hr : r ≤ 4) {i : Id} (hi : i ∈ R.S) :
    msg R A ω key sd r i = R.send (vw ω i) (key i) i ((play R A ω key sd r).tr i) := by
  unfold msg
  refine if_pos ⟨List.mem_append_left _ hi, ?_⟩
  rw [PR.stop_old hk hi]
  by_cases c : r = 4
  · exact .inr ⟨c, fun x => x.1.elim (fun y => y hk) fun y => y hi⟩
  · exact .inl (by omega)
include hk in
theorem msg_new {r : Nat} (hr : r ≤ 4) {i : Id} (hi : i ∈ R.places) (hs : i ∉ R.S) :
    msg R A ω key sd r i = R.send (vw ω i) (key i) i ((play R A ω key sd r).tr i) := by
  unfold msg
  exact if_pos ⟨hi, .inl (by rw [PR.stop_new hk hs]; omega)⟩
include hk in
theorem msg_all {r : Nat} (hr : r ≤ 4) {i : Id} (hi : i ∈ R.places) :
    msg R A ω key sd r i = R.send (vw ω i) (key i) i ((play R A ω key sd r).tr i) := by
  by_cases c : i ∈ R.S
  · exact msg_old A ω key sd hk hr c
  · exact msg_new A ω key sd hk hr hi c
include h hk hl hf
/-- The Sum is the old value less the new mask; beyond the key, the old blind less the new one. -/
theorem sum_R : (∀ n, n < 2960 → (comAt R A ω key sd 2).sum.p.getD n 0 =
      (if n < 2944 then κ.p n else dealt R (stP ω) false (16 + (n - 2944)) 0) - dealt R (stP ω) true n 0) ∧
    ∀ n, n < 1312 → (comAt R A ω key sd 2).sum.q.getD n 0 =
      (if n < 1280 then κ.q n else dealt R (stQ ω) false (32 + (n - 1280)) 0) - dealt R (stQ ω) true n 0 := by
  have e : R.sumLen 2 = (2960, 1312) := by simp [Par.sumLen, hk]
  have z : ∀ j ∈ R.N, msg R A ω key sd 2 j = {} := fun j hj => by
    have c := not_S_of_N h.1 hk hj
    rw [msg_new A ω key sd hk (by omega) (List.mem_append_right _ hj) c]
    exact PR.sendE hk (by rw [tr_len]; omega) fun x => absurd x c
  have o := old_R A ω key sd h hk (m := 2) (by omega)
  rw [com_sum, e]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [← sum_gen h.1 hk PE.Snd.hpP (stP ω) (fun i => (vw ω i).s.p) (reads_p ω) (fun i => PR.delP ((play R A ω key sd 2).tr i))
      (n := 2944) o.1 (k := fun i => ((key i).p.getD · 0)) hf.1 hn]
    dsimp only [sumV]
    rw [PR.tab_getD, if_pos hn, Par.places, lsum_append, lsum_eq_zero (l := R.N) fun j hj => by rw [z j hj]; rfl]
    rw [Semiring.add_zero]
    refine lsum_congr fun i hi => ?_
    rw [msg_old A ω key sd hk (by omega) hi, PR.send2 hk (tr_len ..) hi]
    dsimp only
    rw [PR.tab_getD, if_pos hn]
  · rw [← sum_gen h.1 hk PE.Snd.hpQ (stQ ω) (fun i => (vw ω i).s.q) (reads_q ω) (fun i => PR.delQ ((play R A ω key sd 2).tr i))
      (n := 1280) o.2 (k := fun i => ((key i).q.getD · 0)) hf.2 hn]
    dsimp only [sumV]
    rw [PR.tab_getD, if_pos hn, Par.places, lsum_append, lsum_eq_zero (l := R.N) fun j hj => by rw [z j hj]; rfl]
    rw [Semiring.add_zero]
    refine lsum_congr fun i hi => ?_
    rw [msg_old A ω key sd hk (by omega) hi, PR.send2 hk (tr_len ..) hi]
    dsimp only
    rw [PR.tab_getD, if_pos hn]
theorem new_R : FitS R.f' R.N (fun j => (stored .reshare (shr R A ω key sd j) ((play R A ω key sd 5).cs.getD 2 .nil).sum).sec) κ := by
  have s := sum_R A ω key sd h hk hl hf
  have o := new_sh A ω key sd h hk (m := 5) (by omega)
  have len : R.f + 1 ≤ R.S.length := by have := h.1.S_len; omega
  have e : ∀ j ∈ R.N, shr R A ω key sd j =
      Par.outR (R.shP (vw ω j) j ((play R A ω key sd 5).tr j)) (R.shQ (vw ω j) j ((play R A ω key sd 5).tr j)) := fun j hj => by
    simp only [shr, hk, PR.stop_new hk (not_S_of_N h.1 hk hj)]
  rw [cs_get R A ω key sd (by omega : 2 < 5)]
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_cases c : n < 2944
    · have a := (fit_new h.1 hk (stP ω) (fun i => (vw ω i).s.p) (fun i => PR.delP ((play R A ω key sd 5).tr i)) o.1 (m := n)
        (by omega)).add (Fit.const ptP R.f' R.N ((comAt R A ω key sd 2).sum.p.getD n 0))
      rw [show dealt R (stP ω) true n 0 + (comAt R A ω key sd 2).sum.p.getD n 0 = κ.p n by rw [s.1 n (by omega), if_pos c]; grind] at a
      refine a.congr fun j hj => ?_
      rw [stored_p, if_pos c, e j hj, PR.shP_eq]
      dsimp only [Par.outR]
      rw [if_pos c]
    · have a : κ.p n = 0 := (hf.1 n).unique (PR.ptsP h.1 hk).S len ((Fit.const ptP R.f R.S 0).congr fun i hi => by
        show (key i).p.getD n 0 = 0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [(hl i hi).1]; omega)]; rfl)
      rw [a]
      refine (Fit.const ptP R.f' R.N 0).congr fun j _ => ?_
      rw [stored_p, if_neg c]
  · by_cases c : n < 1280
    · have a := (fit_new h.1 hk (stQ ω) (fun i => (vw ω i).s.q) (fun i => PR.delQ ((play R A ω key sd 5).tr i)) o.2 (m := n)
        (by omega)).add (Fit.const ptQ R.f' R.N ((comAt R A ω key sd 2).sum.q.getD n 0))
      rw [show dealt R (stQ ω) true n 0 + (comAt R A ω key sd 2).sum.q.getD n 0 = κ.q n by rw [s.2 n (by omega), if_pos c]; grind] at a
      refine a.congr fun j hj => ?_
      rw [stored_q, if_pos c, e j hj, PR.shQ_eq]
      dsimp only [Par.outR]
      rw [if_pos c]
    · have a : κ.q n = 0 := (hf.2 n).unique (PR.ptsQ h.1 hk).S len ((Fit.const ptQ R.f R.S 0).congr fun i hi => by
        show (key i).q.getD n 0 = 0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [(hl i hi).2]; omega)]; rfl)
      rw [a]
      refine (Fit.const ptQ R.f' R.N 0).congr fun j _ => ?_
      rw [stored_q, if_neg c]
end
end E2E.Hon
