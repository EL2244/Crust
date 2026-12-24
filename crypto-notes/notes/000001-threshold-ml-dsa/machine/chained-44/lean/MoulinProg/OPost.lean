import MoulinProg.OPost6
/-! The contracts of the steps after the outputs. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} (T : Tied O o) {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {cs : List Common} {ep es mx : Nat} {px sx res kt hd ks : Vec}
include T

/-- hd holds the round of P and the next th. -/
theorem post_spec {pl : Plan} {y : Got} {th : Y} {rc : List Y} {inp ix : Vec} (c : Ctx U P rid ep es mx hd px sx ks kt)
    (hs : (U.par P.hd).places.Pairwise (· < ·)) (hw : Writes U W P) (h : Post o U P rid cs px sx kt) (hn : rd hd 9 = cs.length + 2)
    (ht : Has hd 544 (bytesOf th)) (hx : Has sx (holdAt hd) (body (ownOf U P cs.length))) (hp : stepPlan U P = some pl) (hl : Located pl y inp ix)
    (hr : res.size = 4 ∧ rd res 0 ≤ 40000) :
    j_post.Does O [] [px, sx, res, kt, hd, ks, inp, ix] fun r out => Hdr (U.par P.hd) P.i ep es mx hd (out 0) (out 1) ∧ (out 2).size = 4 ∧
      (out 3).size = 4384 ∧ Bnd (out 3) 256 ∧ r = bit (Tests U P cs y.1) ∧ (P.hd.kind ≠ .keygen → out 3 = kt ∧
        (∀ n, n < 16416 ∨ 147488 ≤ n → rd (out 0) n = rd px n) ∧ (P.hd.kind = .batch → ∃ w, W4 (out 0) 16416 (1024 * P.hd.K) w) ∧
        (¬ (P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 8) → out 0 = px)) ∧
      (cs.length = 26 → out 3 = kt) ∧ (Tests U P cs y.1 →
        let nx := Next o U P rid cs y.1 { y.1.x.com with aux := [rc] } th
        if P.hd.kind = .reshare ∨ (P.hd.kind = .keygen ∧ cs.length = 26) then True
        else if P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 8 then Readies o U P rid th nx (out 0) (out 1)
        else Sends o U W P rid th nx (cs.length + 1) (rd res 0) hd (out 0) (out 1) (out 2) (out 3)) ∧ Spares hd sx (out 1) := by
  have F : Finds o W U P rid th cs ep es mx pl y px sx res kt hd ks inp ix := ⟨c, hs, hw, h, ht, hx, hp, hl, hr⟩
  have H := c.hdr
  have sh := H.size
  have bh := H.bnd
  have sk := c.ks_ok.1
  have si := hl.size
  have sr := hr.1
  have kd := kind_of H.toParams
  have ln := h.len
  obtain ⟨st, bt, -⟩ := c.kt_ok
  have t0 : P.hd.kind = .reshare ∨ (P.hd.kind = .keygen ∧ cs.length = 26) → Tests U P cs y.1 := fun z =>
    ⟨by rcases z with z | z <;> simp only [postLen, z, Nat.reduceEqDiff, if_false] <;> exact fitV_zero .., fun a b => by rcases z with z | z <;> simp_all⟩
  vc_start
  vc_step 1
  vc_split
  · have kg : P.hd.kind = .keygen := kd.1.1 (by simpa using hc)
    simp only [kg] at ln
    vc_split
    · have cn : cs.length = 22 := by have : rd hd 9 = 24 := by simpa using hc
                                     omega
      vc_call k22_spec O T (rc := rc) F kg cn
      obtain ⟨a0, a1, a2⟩ := h_j_k22
      have t : Tests U P cs y.1 := ⟨by simp only [postLen, kg, cn, Nat.reduceEqDiff, if_false]; exact fitV_zero .., fun _ b => by omega⟩
      vc
      exact ⟨a1, by assumption, st, bt, by rw [bit_pos t]; first | done | assumption, fun z => absurd kg z, fun _ => rfl, fun _ => (by simpa [kg, cn] using a2), a0⟩
    have c22 : ¬ rd hd 9 = 24 := by simpa using hc
    vc_split
    · have cn : cs.length = 23 := by have : rd hd 9 = 25 := by simpa using hc
                                     omega
      vc_call k23_spec O T (rc := rc) F kg cn
      obtain ⟨a0, a1, a2, a3⟩ := h_j_k23
      vc
      exact ⟨a1, by assumption, st, bt, a2, fun z => absurd kg z, fun _ => rfl, fun t => (by simpa [kg, cn] using a3 t), a0⟩
    have c23 : ¬ rd hd 9 = 25 := by simpa using hc
    vc_split
    · have cn : cs.length = 24 := by have : rd hd 9 = 26 := by simpa using hc
                                     omega
      vc_call spread_spec O T (rc := rc) F kg cn
      obtain ⟨a0, a1, a2, a3, a4⟩ := h_j_spread
      vc
      exact ⟨a1, a2, st, bt, a3, fun z => absurd kg z, fun _ => rfl, fun t => (by simpa [kg, cn] using a4 t), a0⟩
    have c24 : ¬ rd hd 9 = 26 := by simpa using hc
    vc_split
    · have cn : cs.length = 25 := by have : rd hd 9 = 27 := by simpa using hc
                                     omega
      vc_call k25_spec O T (rc := rc) F kg cn
      obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := h_j_k25
      vc
      exact ⟨a1, a2, a3, a4, a5, fun z => absurd kg z, fun _ => by omega, fun t => (by simpa [kg, cn] using a6 t), a0⟩
    have c25 : ¬ rd hd 9 = 27 := by simpa using hc
    have cn : cs.length = 26 := by omega
    vc
    exact ⟨H, hr.1, st, bt, by rw [bit_pos (t0 (.inr ⟨kg, cn⟩))]; first | done | assumption, fun z => absurd kg z, fun _ => rfl, fun _ => (by simp [kg, cn]), fun _ _ _ => rfl⟩
  have n1 : P.hd.kind ≠ .keygen := mt kd.1.2 (by simpa using hc)
  vc_split
  · have n3 : P.hd.kind ≠ .reshare := mt kd.2.1.2 (by simpa using hc)
    have kb : P.hd.kind = .batch := by cases z : P.hd.kind <;> simp_all
    have k9 := kd.2.2 kb
    simp only [kb] at ln
    vc_split
    · have cn : cs.length = (U.par P.hd).k + 7 := by have : rd hd 9 = 17 + rd hd 1 / 2 ^ 1 := by simpa using hc
                                                     omega
      vc_call unload_spec O T (rc := rc) F kb cn
      obtain ⟨a0, a1, a2, a3, a4⟩ := h_j_unload
      obtain ⟨-, k, -, kp⟩ := h.kept kb
      vc
      exact ⟨a1, a2, st, bt, a3, fun _ => ⟨rfl, fun _ _ => rfl, fun _ => ⟨_, (kp.1 kb).2⟩, fun _ => rfl⟩, fun _ => rfl, fun t => (by simpa [kb, cn] using a4 t), a0⟩
    · have cn : cs.length = (U.par P.hd).k + 8 := by have : ¬ rd hd 9 = 17 + rd hd 1 / 2 ^ 1 := by simpa using hc
                                                     omega
      vc_call loaded_spec O T (rc := rc) F kb cn
      obtain ⟨a0, a1, a2, b1, b2, a3⟩ := h_j_loaded
      vc
      exact ⟨a1, hr.1, st, bt, a2, fun _ => ⟨rfl, b1, fun _ => b2, fun z => absurd ⟨kb, cn⟩ z⟩, fun _ => rfl, fun t => (by simpa [kb, cn] using a3 t), a0⟩
  · have kr : P.hd.kind = .reshare := kd.2.1.1 (by simpa using hc)
    vc
    exact ⟨H, hr.1, st, bt, by rw [bit_pos (t0 (.inl kr))]; first | done | assumption, fun _ => ⟨rfl, fun _ _ => rfl, fun z => absurd (kr.symm.trans z) (by decide), fun _ => rfl⟩, fun _ => rfl, fun _ => (by simp [kr]), fun _ _ _ => rfl⟩
end Threshold.JPf
