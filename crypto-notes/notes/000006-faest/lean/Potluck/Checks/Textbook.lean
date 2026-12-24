import Potluck.Checks.Basic
/-! The textbook games are special cases of `preGame`. -/
namespace Faest.Checks
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

def encAll (s : C.Signed) : List (Bits × Option Bits) := s.map fun e => (e.1, e.2.map Signature.toBits)

theorem simulate_pickRho {S S' : Sig} {σ : Type} (h : Handler S S' σ) (det s) :
    (C.pickRho det).simulate h s = (C.pickRho det).bind fun a => .pure (a, s) := by
  cases det <;> rfl

theorem cma_simulate {α : Type} (det k pk) (X : Prog C.WSig α) (s : PreState C) :
    X.simulate (cmaOracles C det k pk) (encAll s.signed) =
      ((X.lift (ofCmaQuery C det)).simulate (C.preOracles k pk) s).bind fun r =>
        .pure (r.1, encAll r.2.signed) := by
  induction X generalizing s with
  | pure a => rfl
  | unif n f ih => simp only [simulate_unif, lift_unif, unif_bind, ih]
  | query q f ih =>
    cases q with
    | ro q =>
      simp only [simulate_query, lift_query, simulate_bind, ofCmaQuery, bind_assoc']
      rw [simulate_ask (S := C.PreSig)]
      simp only [cmaOracles, preOracles, bind_eq, pure_eq, bind_assoc', pure_bind']
      congr 1; funext a; exact ih a _
    | sign m =>
      simp only [simulate_query, lift_query, simulate_bind, ofCmaQuery, cmaOracles, bind_eq, pure_eq,
        bind_assoc', pure_bind', simulate_pickRho]
      congr 1; funext rho
      rw [simulate_ask (S := C.PreSig)]
      simp only [preOracles, bind_eq, pure_eq, bind_assoc', pure_bind']
      congr 1; funext σ; exact ih _ { s with signed := (m, σ) :: s.signed }

theorem isFresh_eq (strong : Bool) (s : C.Signed) (msg σ : Bits) : C.isFresh strong s msg σ =
    if strong then !(encAll s).contains (msg, some σ) else !((encAll s).map (·.1)).contains msg := by
  unfold isFresh encAll
  cases strong
  · rw [ite_eq_right (by simp)]; congr 1; rw [Bool.eq_iff_iff]; simp
  · rw [ite_eq_left rfl]; congr 1; rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.contains_iff_mem, List.mem_map, Prod.mk.injEq, Bool.and_eq_true,
      beq_iff_eq, Bool.not_true, Bool.false_or]

theorem atMost_ofCmaQuery (det : Bool) {p : WQ → Bool} {p' : PreQ C → Bool}
    (h1 : ∀ q, p' (.ro q) = p (.ro q)) (h2 : ∀ m r, p' (.sign m r) = p (.sign m)) (q : WQ) :
    AtMost (S := C.PreSig) p' (ofCmaQuery C det q) (if p q then 1 else 0) := by
  cases q with
  | ro q => rw [← h1]; exact atMost_ask (S := C.PreSig) (p := p') (.ro q)
  | sign m =>
    have h0 : AtMost (S := C.PreSig) p' (C.pickRho det) 0 := by
      unfold pickRho; split
      · trivial
      · exact atMost_bits _ _
    have := h0.bind (m := if p (.sign m) then 1 else 0) fun rho =>
      (h2 m rho ▸ atMost_ask (S := C.PreSig) (p := p') (.sign m rho)).map
        (fun σ => σ.map Signature.toBits)
    rw [Nat.zero_add] at this; exact this

theorem textbookIsSpecialCase : TextbookIsSpecialCase := fun C strong det A => by
  constructor
  · unfold cmaGame preGame ofCma
    simp only [bind_eq, pure_eq]
    congr 1; funext kp
    have e := cma_simulate det kp.1 kp.2 (A kp.2) {}
    simp only [show encAll (C := C) [] = [] from rfl] at e
    simp only [e, bind_assoc', pure_bind', isFresh_eq]
  · exact fun q qs hA pk =>
      ⟨fun t => AtMost.lift (S := C.WSig) (S' := C.PreSig)
          (atMost_ofCmaQuery det (fun _ => rfl) (fun _ _ => rfl)) ((hA pk).1 t),
        AtMost.lift (S := C.WSig) (S' := C.PreSig)
          (atMost_ofCmaQuery det (fun _ => rfl) (fun _ _ => rfl)) (hA pk).2,
        atMost_lift_zero (S := C.WSig) (S' := C.PreSig)
          (atMost_ofCmaQuery (p := fun _ => false) det (fun _ => rfl) (fun _ _ => rfl)) _⟩

theorem vidValues : VidValues := fun s _ _ => by
  rename_i T b
  unfold Ctx.vid
  rw [show (faest s T b).P = s.params from rfl]
  clear T; cases s <;> decide +kernel

end Faest.Checks
