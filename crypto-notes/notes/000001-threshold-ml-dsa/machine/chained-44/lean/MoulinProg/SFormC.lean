import MoulinProg.SFormB
/-! The form of the awaited reply after the outputs. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {U : Setup} {P : SP}
open Pl Fm

namespace Fm
/-- What j_postform gives. -/
def PostForm (U : Setup) (P : SP) (n r : Nat) (pl nm : Vec) : Prop := r = bit (Spreads U P n) ∧ nm.toList = encTn (postName U P n) ∧
  ∃ p, stepPlan U P = some p ∧ IsPlan p pl ∧ p.roots = false ∧ p.key = 48 ∧ p.rc = (listed U P.hd P.round).length ∧
    p.ent P.i = (if Spreads U P n ∨ (P.hd.kind = .keygen ∧ n = 22) then (0, 0) else postLen U P n) ∧
    ∀ j, p.tag j ↔ ¬ (P.hd.kind = .keygen ∧ n = 22) ∧ j ∈ (P.at U).G ∧ j ≠ P.i
theorem echo_form {n : Nat} {pl nm : Vec} {len : Nat × Nat} (hi : P.i ∈ (P.at U).G) (h1 : ¬ Spreads U P n) (h2 : ¬ (P.hd.kind = .keygen ∧ n = 22))
    (h3 : nm.toList = encTn (postName U P n)) (h4 : len = postLen U P n)
    (h5 : stepPlan U P = some (echoPlan U P len 48 (listed U P.hd P.round).length)) (h6 : IsPlan (echoPlan U P len 48 (listed U P.hd P.round).length) pl) :
    PostForm U P n 0 pl nm :=
  ⟨(bit_neg h1).symm, h3, _, h5, h6, rfl, rfl, rfl, by
    rw [if_neg fun z => z.elim h1 h2, ← h4]; exact if_pos hi, fun _ => ⟨fun z => ⟨h2, z⟩, fun z => z.2⟩⟩
theorem spread_form {n : Nat} {pl nm : Vec} {len : Nat × Nat} (h1 : Spreads U P n) (h2 : ¬ (P.hd.kind = .keygen ∧ n = 22))
    (h3 : nm.toList = encTn (postName U P n))
    (h5 : stepPlan U P = some (spreadPlan U P len 48 (listed U P.hd P.round).length)) (h6 : IsPlan (spreadPlan U P len 48 (listed U P.hd P.round).length) pl) :
    PostForm U P n 1 pl nm :=
  ⟨(bit_pos h1).symm, h3, _, h5, h6, rfl, rfl, rfl, by rw [if_pos (.inl h1)]; rfl, fun _ => ⟨fun z => ⟨h2, z⟩, fun z => z.2⟩⟩
theorem at_S (h : P.hd.kind ≠ .reshare) : (P.at U).G = span (U.par P.hd) 0 (U.par P.hd).S.length ∧ (P.at U).f = (U.par P.hd).f := by
  rw [span_S]; exact ⟨if_neg h, if_neg h⟩
theorem at_N (h : P.hd.kind = .reshare) : (P.at U).G = span (U.par P.hd) (U.par P.hd).S.length (U.par P.hd).N.length := by
  rw [span_N]; exact if_pos h
end Fm

theorem postform_run {o : Ops} {rid : Y} {cs : List Common} {px sx kt : Vec} (pl nm hd : Vec) (hz : pl = Lang.zeros 2320) (hn : nm.size = 1)
    (h : Params (U.par P.hd) P.i hd) (ok : (U.par P.hd).Ok) (hs : (U.par P.hd).places.Pairwise (· < ·)) (hr : P.rid = some rid)
    (hp : Post o U P rid cs px sx kt) (hc : rd hd 9 = cs.length + 2 ∧ P.round = cs.length + 2) (hi : P.i ∈ (P.at U).G) :
    j_postform.Does O [] [pl, nm, hd] fun r out => PostForm U P cs.length r (out 0) (out 1) := by
  revert hc hn
  intro s0 hu
  obtain ⟨r1, r2⟩ := hu
  have s4 := h.size; have s5 := h.bnd
  have sp : pl.size = 2320 := by rw [hz]; exact size_zeros
  obtain ⟨p1, p2, p3, -, p5, -, p7, p8, p10⟩ := h.par
  have ls := length_sorted hs
  have lp := length_places (U.par P.hd)
  have c := kind_iff (U.par P.hd)
  have f1 := ok.f_pos
  have kd : (U.par P.hd).kind = P.hd.kind := rfl
  rw [kd] at c
  have ln := hp.len
  have ce := hp.cs_eq
  have dv : ∀ a, a ≤ 2048 → (a + rd hd 3) / (rd hd 3 + 1) ≤ 4000 := fun a ha => by
    have := s5 3
    have := Nat.div_le_self (a + rd hd 3) (rd hd 3 + 1)
    omega
  have d1 := dv 1024 (by omega)
  have d2 := dv 2048 (by omega)
  have d3 : (1024 * rd hd 5 + rd hd 3) / (rd hd 3 + 1) ≤ 400000 := by
    have := s5 3
    have := s5 5
    have := Nat.div_le_self (1024 * rd hd 5 + rd hd 3) (rd hd 3 + 1)
    omega
  have b5 := s5 5
  have b3 := s5 3
  have p5' : rd hd 5 = P.hd.K := p5
  vc_start
  vc_step 2
  have en : n = cs.length := by omega
  subst hf
  vc_call j_listed.spec O U P.hd hd _ h ok
  rw [r1, ← r2] at h_j_listed
  obtain ⟨l1, l2, -⟩ := h_j_listed
  vc_step 3
  vc_split
  · have k : P.hd.kind = .reshare := c.2.1.1 (by omega)
    vc_call j_form.spec O _ _ _ _ _ _ _ _ _ _ _ h hs hz (by omega) (.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
    vc
    rw [if_pos rfl, p7, p8, ← at_N k] at h_j_form
    refine echo_form hi (by simp [Spreads, k]) (by simp [k]) (by rw [one_list s0]; simp [postName, k, encTn]) (len := (0, 0)) (by simp [postLen, k])
      (by simp [stepPlan, hr, ce, k]) (by rw [← l1]; simpa only [echoPlan] using h_j_form)
  · have k0 : P.hd.kind ≠ .reshare := fun z => hc (by have := c.2.1.2 z; omega)
    obtain ⟨g1, g2⟩ := at_S (U := U) k0
    vc_split
    · have k : P.hd.kind = .keygen := c.1.1 (by omega)
      rw [k] at ln
      vc_split
      · vc
        have e : cs.length = 22 := by omega
        subst hz
        refine ⟨(bit_neg (by simp [Spreads, k, e])).symm, by rw [one_list s0]; simp [postName, k, e, encTn],
          { sum := (2097, 2097), rc := (listed U P.hd P.round).length }, by simp [stepPlan, hr, ce, k, e],
          by rw [← l1]; exact sum_plan (by omega), rfl, rfl, rfl, by simp [k, e], fun j => by simp [k, e]⟩
      · vc_split
        · vc_step 1
          vc_call j_form.spec O _ _ _ _ _ _ _ _ _ _ _ h hs hz (by omega) (.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
          vc
          have e : cs.length = 23 := by omega
          rw [if_pos rfl, p7, ← g1] at h_j_form
          refine echo_form hi (by simp [Spreads, k, e]) (by simp [e]) (by rw [one_list (by simp [s0])]; simp [postName, k, e, encTn]) (len := (12, 0))
            (by simp [postLen, k, e]) (by simp [stepPlan, hr, ce, k, e]) (by rw [← l1]; simpa only [echoPlan] using h_j_form)
        · vc_split
          · vc_step 2
            vc_call j_form.spec O _ _ _ _ _ _ _ _ _ _ _ h hs hz (by omega) (.inr rfl) ⟨by omega, by omega, by omega, by omega⟩
            vc
            have e : cs.length = 24 := by omega
            rw [if_neg (by omega), p7, ← g1, p3, ← g2] at h_j_form
            refine spread_form (by simp [Spreads, k, e]) (by simp [e]) (by rw [one_list (by simp [s0])]; simp [postName, k, e, encTn])
              (len := (0, MM.Share.groups (P.at U).f 1024)) (by simp [stepPlan, hr, ce, k, e]) (by rw [← l1]; simpa only [spreadPlan, MM.Share.groups] using h_j_form)
          · vc_split
            · vc_step 1
              vc_call j_form.spec O _ _ _ _ _ _ _ _ _ _ _ h hs hz (by omega) (.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
              vc
              have e : cs.length = 25 := by omega
              rw [if_pos rfl, p7, ← g1, p3, ← g2] at h_j_form
              refine echo_form hi (by simp [Spreads, k, e]) (by simp [e]) (by rw [one_list (by simp [s0])]; simp [postName, k, e, encTn])
                (len := (51, MM.Share.groups (P.at U).f 1024 + 49)) (by simp [postLen, k, e]) (by simp [stepPlan, hr, ce, k, e])
                (by rw [← l1]; simpa only [echoPlan, MM.Share.groups] using h_j_form)
            · vc_call j_form.spec O _ _ _ _ _ _ _ _ _ _ _ h hs hz (by omega) (.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
              vc
              have e : cs.length = 26 := by simp only at ln; omega
              rw [if_pos rfl, p7, ← g1] at h_j_form
              refine echo_form hi (by simp [Spreads, k, e]) (by simp [e]) (by rw [one_list s0]; simp [postName, k, e, encTn]) (len := (0, 0))
                (by simp [postLen, k, e]) (by simp [stepPlan, hr, ce, k, e]) (by rw [← l1]; simpa only [echoPlan] using h_j_form)
    · have k : P.hd.kind = .batch := by
        have := mt c.1.2 (fun z => by omega)
        cases z : P.hd.kind <;> simp_all
      rw [k] at ln
      vc_call j_k.spec O hd h ok
      obtain ⟨q1, q2⟩ := h_j_k
      vc_split
      · vc_step 2
        vc_call j_form.spec O _ _ _ _ _ _ _ _ _ _ _ h hs hz (by omega) (.inr rfl) ⟨by omega, by omega, by omega, by omega⟩
        vc
        have e : cs.length = (U.par P.hd).k + 7 := by omega
        rw [if_neg (by omega), p7, ← g1, p3, ← g2, p5'] at h_j_form
        refine spread_form (by simp [Spreads, k, e]) (by simp [k]) (by rw [one_list (by simp [s0])]; simp [postName, k, e, encTn])
          (len := (MM.Share.groups (P.at U).f 2048, MM.Share.groups (P.at U).f (1024 * P.hd.K))) (by simp [stepPlan, hr, ce, k, e]) (by rw [← l1]; simpa only [spreadPlan, MM.Share.groups] using h_j_form)
      · vc_step 1
        vc_call j_form.spec O _ _ _ _ _ _ _ _ _ _ _ h hs hz (by omega) (.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
        vc
        have e : cs.length = (U.par P.hd).k + 8 := by simp only at ln; omega
        rw [if_pos rfl, p7, ← g1, p3, ← g2, p5'] at h_j_form
        refine echo_form hi (by simp [Spreads, k, e]) (by simp [k]) (by rw [one_list (by simp [s0])]; simp [postName, k, e, encTn])
          (len := (MM.Share.groups (P.at U).f 2048, MM.Share.groups (P.at U).f (1024 * P.hd.K))) (by simp [postLen, k]) (by simp [stepPlan, hr, ce, k, e])
          (by rw [← l1]; simpa only [echoPlan, MM.Share.groups] using h_j_form)
end Threshold.JPf
