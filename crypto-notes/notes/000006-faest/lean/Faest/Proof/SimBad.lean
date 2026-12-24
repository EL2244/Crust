import Faest.Proof.SimBadSign
import Faest.Proof.SimCount
/-! The probability of the failure events of the signing simulation. -/
namespace Faest
open Prog
namespace SimBad
variable {C : Ctx}

/-- The forger followed by verification, as one program. -/
def withVerify (A : C.Forger) (pk : PK C.P) : Prog C.AdvSig (Bits × Signature C.P × Bool) :=
  (A pk).bind fun ms => ((C.verify pk ms.1 ms.2).lift fun q => ask (S := C.AdvSig) (.ro q)).bind
    fun ok => .pure (ms.1, ms.2, ok)

theorem simGame_eq (A : C.Forger) (pk : PK C.P) :
    C.simGame A pk = (withVerify A pk).simulate (C.simOracles (ask (S := C.O)) pk (body C pk)) {} := by
  unfold Ctx.simGame Ctx.simRun withVerify
  simp only [bind_eq, pure_eq, simulate_bind]
  congr 1; funext ⟨⟨msg, σ⟩, st⟩
  have : (fun (q : C.O.Q) => simulate (C.simOracles (ask (S := C.O)) pk (body C pk))
      (ask (S := C.AdvSig) (.ro q))) = C.logged (ask (S := C.O)) := by
    funext q s; simp [ask, simulate, Ctx.simOracles]; exact bind_pure (m := Prog C.O) _
  simp only [simulate_lift, this]
  rfl

def budget (q : Tag → Nat) (qs : Nat) : Cl → Nat
  | .sg => qs
  | .r1 => q .H21 + 1
  | .r2 => q .H22 + 1
  | .r3 => q .H23 + 1

theorem withVerify_atMost {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) (i : Cl) :
    AtMost (cls C i) (withVerify A pk) (budget q qs i) := by
  have hv : ∀ t, t = .H21 ∨ t = .H22 ∨ t = .H23 → AtMost (C.isRO t) (withVerify A pk) (q t + 1) :=
    fun t ht => ((hA pk).1 t).bind fun ms => AtMost.map (AtMost.lift (p := fun x : Query => x.tag = t)
      (fun x => atMost_ask (S := C.AdvSig) (p := C.isRO t) (.ro x)) (verify_atMost ht pk ms.1 ms.2)) _
  cases i
  · exact AtMost.bind (m := 0) (hA pk).2 fun ms => AtMost.map (atMost_lift_zero
      (fun x => atMost_ask (S := C.AdvSig) (p := C.isSign) (.ro x)) _) _
  · exact hv _ (by simp)
  · exact hv _ (by simp)
  · exact hv _ (by simp)

theorem bad_chain (hP : Ctx.ParamsOK C.P) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    wp (C.simGame A pk) [] (fun r => ind (B r.1.2 r.2)) ≤
      2 ^ (2 * C.P.lam + 128) / (Ctx.fact (C.P.lam + 1) : Rat)
        + lsum allCl fun i => budget q qs i * eps C (budget q qs) i := by
  have h := potential_wp (S := C.AdvSig) (h := C.simOracles (ask (S := C.O)) pk (body C pk)) allCl (cls C)
    (eps C (budget q qs)) (eps_nonneg _) (Inv (budget q qs)) Phi
    (fun x s c n hI hn => by
      cases x with
      | ro x => exact ro_inv x hI hn
      | sign msg rho => exact sign_inv pk msg rho hI (hn .sg rfl))
    (fun x s c n hI _ => by
      cases x with
      | ro x => exact ro_phi x hI
      | sign msg rho =>
        have := sign_phi hP pk msg rho hI
        refine Rat.le_trans this ?_
        simp [allCl, cls, Ctx.isRO, Ctx.isSign, lsum])
    (withVerify_atMost hA pk) (s := {}) (c := [])
    ⟨⟨fun _ h => (by cases h), Nat.le_refl _, fun _ h => (by cases h), fun _ h => (by cases h)⟩,
      by simp, by simp [lc], by simp [lc], by simp [lc], by simp [count], by simp [count]⟩
  rw [simGame_eq]
  refine Rat.le_trans (wp_mono _ _ fun r => le_avgFun fun H _ => ind_mono Or.inr) (Rat.le_trans h ?_)
  refine add_le_add' ?_ Rat.le_refl
  unfold Phi
  rw [avgFun_nil]
  refine Rat.le_trans (avg_mono fun H => ind_mono fun h => h.resolve_right ?_) (avg_fat hP)
  rintro (h | ⟨_, h, _⟩) <;> cases h

theorem coll {α} {p : Prog C.O α} {n : Nat} (hp : AtMost (S := C.O) (fun q : Query => q.tag = .H20) p n) :
    wp p [] (fun r => ind (C.Coll r.2)) ≤ (n : Rat) * n / 2 ^ (2 * C.P.lam) := by
  have h := potential_ro' [.H20] (by simp) (fun c => ind (C.Coll c)) (fun _ => n)
    (fun _ => (n : Rat) / 2 ^ (2 * C.P.lam)) (fun _ => nd_nonneg _ _)
    (fun c q _ _ hc _ => by
      let L := (c.filter (·.1.tag = .H20)).map (·.2.setWidth (2 * C.P.lam))
      have step : ∀ a, ind (C.Coll ((q, a) :: c)) ≤
          ind (C.Coll c) + ind (q.tag = .H20 ∧ a.setWidth (2 * C.P.lam) ∈ L) := by
        intro a
        refine Rat.le_trans (ind_mono ?_) (ind_or_le _ _)
        rintro ⟨e, he, e', he', t, t', hne, h⟩
        rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
        · exact (hne rfl).elim
        · exact .inr ⟨t, List.mem_map.2 ⟨e', List.mem_filter.2 ⟨he', by simp [t']⟩, h.symm⟩⟩
        · exact .inr ⟨t', List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [t]⟩, h⟩⟩
        · exact .inl ⟨e, he, e', he', t, t', hne, h⟩
      refine Rat.le_trans (avg_mono step) ?_
      rw [avg_add, avg_const]
      refine add_le_add' Rat.le_refl ?_
      by_cases t : q.tag = .H20
      · have := Rat.le_trans (avg_ind_setWidth_mem (m := C.P.M) (by unfold Params.M; omega) L)
          (nd_le (b := n) (by
            have := hc .H20 (by simp)
            simpa [L, count, List.countP_eq_length_filter] using this) _)
        simpa [t] using this
      · simp [t, ind_false not_false])
    (p := p) (n := fun _ => n) (fun t ht => by simp at ht; subst ht; exact hp) (c := []) List.nodup_nil
    (fun t _ => by simp [count])
  rw [ind_false (by rintro ⟨_, h, _⟩; cases h)] at h
  simp only [lsum] at h
  grind

end SimBad

namespace Ctx
variable {C : Ctx}
open SimBad

theorem sim_bad (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    wp (C.simGame A pk) [] (fun r => ind (r.1.2.bad = true ∨ C.Coll r.2 ∨ C.Chain r.1.2 r.2))
      ≤ C.epsSim (C.qhat q qs) qs := by
  have h1 := bad_chain hC.params hA pk
  have h2 := coll (simGame_QB hA pk .H20)
  refine Rat.le_trans (wp_mono _ _ (g := fun r => ind (B r.1.2 r.2) + ind (C.Coll r.2)) fun r =>
    Rat.le_trans (ind_mono fun h => ?_) (ind_or_le _ _)) ?_
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  rw [wp_add]
  refine Rat.le_trans (add_le_add' h1 h2) ?_
  have s1 := nd_nonneg (qs * (q .H21 + 1)) (8 * C.P.lam + 64)
  have s2 := nd_nonneg (qs * (q .H22 + 1)) (3 * C.P.lam + 64)
  have p1 : (2 : Rat) ^ (C.P.lam + 128) = 2 ^ C.P.lam * 2 ^ 128 := Lean.Grind.Semiring.pow_add _ _ _
  simp only [epsSim, allCl, lsum, budget, eps, qhat, p1, Rat.natCast_add, Rat.natCast_mul, Rat.div_def,
    Rat.inv_mul_rev] at *
  generalize ((2 : Rat) ^ (8 * C.P.lam + 64))⁻¹ = x1 at *
  generalize ((2 : Rat) ^ (3 * C.P.lam + 64))⁻¹ = x2 at *
  generalize ((2 : Rat) ^ C.P.ell)⁻¹ = x3 at *
  generalize ((2 : Rat) ^ C.P.lam)⁻¹ = x4 at *
  generalize ((2 : Rat) ^ 128)⁻¹ = x5 at *
  clear h1 h2
  grind

end Ctx
end Faest
