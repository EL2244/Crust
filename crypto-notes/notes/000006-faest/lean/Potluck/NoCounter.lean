import Potluck.Spec.NoCounter
import Potluck.Checks.Fail
import Faest.Proof.NoCounter
/-! The theorem of `Potluck/Spec/NoCounter.lean`. -/
namespace Faest
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

theorem grind'_eq (ch2 : C.Ch2) (a : List C.K) (mu) (fuel ctr : Nat) :
    C.grind' ch2 a mu fuel ctr = C.search (toBits ch2 ++ bitsK a ++ toBits mu) fuel ctr := by
  induction fuel generalizing ctr with
  | zero => rfl
  | succ fuel ih => simp only [grind', search, z3', ih]

theorem finish_eq (p : Presig C) (mu) : ∃ f : C.Key × BitVec 32 → Signature C.P, C.finish p mu =
    (C.full (toBits p.pub.ch2 ++ bitsK p.a.toList ++ toBits mu)).bind fun o => .pure (o.map f) :=
  ⟨_, by rw [finish, challenge, grind'_eq, full_eq]; rfl⟩

theorem touch_finish (p : Presig C) (mu) : Touch (C.finish p mu) 1 := by
  obtain ⟨f, e⟩ := finish_eq p mu
  rw [e, ← full_eq]
  exact Touch.bind (n' := 0) (touch_search _ _ _) fun _ => touch_pure _ _

theorem finish_jams (p : Presig C) (mu c) :
    All (fun r => r.1 = none → C.Jammed (12 * C.P.lam + 64) r.2) (run (C.finish p mu) c) := by
  obtain ⟨f, e⟩ := finish_eq p mu
  have nc : NoCoin (C.full (toBits p.pub.ch2 ++ bitsK p.a.toList ++ toBits mu)) := by
    rw [← full_eq]; exact noCoin_search _ _ _
  rw [e]
  exact all_run_bind.2 ((run_evalIn nc c).mono fun r hr h =>
    ⟨_, by simp; omega, show evalIn _ _ = _ from Option.map_eq_none_iff.1 h ▸ hr⟩)

theorem pre_jams (k pk) {α} (A : Prog C.PreSig α) :
    All (fun r => r.1.2.signed.any (·.2.isNone) = true → C.Jammed (12 * C.P.lam + 64) r.2)
      (run (A.simulate (C.preOracles k pk) {}) []) := by
  refine jammed_simulate (bad := fun s : PreState C => s.signed.any (·.2.isNone) = true) (fun q s c => ?_) A (by simp)
  have last {σ : Option (Signature C.P)} {c msg} (hr : σ = none → C.Jammed (12 * C.P.lam + 64) c)
      (h : ((msg, σ) :: s.signed).any (·.2.isNone) = true) :
      s.signed.any (·.2.isNone) = true ∨ C.Jammed (12 * C.P.lam + 64) c := by
    simp only [List.any_cons, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
    exact h.elim (fun e => .inr (hr e)) .inl
  cases q with
  | ro q => exact after fun _ _ => .inl
  | pre => exact after fun _ _ => .inl
  | sign msg rho =>
    simp only [preOracles, sign', bind_eq, pure_eq, bind_assoc']
    exact after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ =>
      all_run_bind.2 ((finish_jams _ _ _).mono fun _ hr => last hr)
  | fin j msg =>
    simp only [preOracles]
    split
    · exact after fun _ _ => all_run_bind.2 ((finish_jams _ _ _).mono fun _ hr => last hr)
    · exact .inl

/-- Presignatures that can still be finished. -/
def spare (s : PreState C) : Nat := (List.range s.presigs.length).countP (· ∉ s.used)

theorem spare_use {n j : Nat} {u : List Nat} (hj : j < n) (hu : j ∉ u) :
    (List.range n).countP (· ∉ j :: u) + 1 ≤ (List.range n).countP (· ∉ u) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases e : j = n
    · subst e
      have := List.countP_mono_left (l := List.range j) (p := (· ∉ j :: u)) (q := (· ∉ u)) fun x _ => by simp
      simp [hu] at this ⊢; omega
    · have := ih (by omega)
      have : n ≠ j := Ne.symm e
      simp_all; omega

theorem pre_touch (k pk) {α} {A : Prog C.PreSig α} {q qs qp} (h1 : A.AtMost (PreQ.isRO .H23) q) (h2 : A.AtMost PreQ.isSign qs)
    (h3 : A.AtMost PreQ.isPre qp) :
    All (fun r => (stems r.2).length ≤ q + qs + qp) (run (A.simulate (C.preOracles k pk) {}) []) := by
  let cls : Option Bool → PreQ C → Bool | none => PreQ.isRO .H23 | some false => PreQ.isSign | some true => PreQ.isPre
  refine (budget_run (S := C.PreSig) cls
    (fun s c n => (stems c).length + spare s + n none + n (some false) + n (some true) ≤ q + qs + qp) (fun x s c n hi h => ?_)
    (n := fun | none => q | some false => qs | some true => qp) (fun | none => h1 | some false => h2 | some true => h3)
    (by simp [stems, spare])).mono fun _ ⟨_, h⟩ => by omega
  have a := h none; have b := h (some false); have d := h (some true)
  simp only [decBudget, cls] at a b d ⊢
  cases x with
  | ro x =>
    refine all_run_bind.2 ((touch_ask x c).mono fun r hr => ?_)
    show (stems r.2).length + spare s + _ + _ + _ ≤ _
    by_cases e : x.tag = .H23 <;> simp [PreQ.isRO, PreQ.isSign, PreQ.isPre, e] at a hr ⊢ <;> omega
  | sign msg rho =>
    have t : Touch (C.sign' k pk msg rho) 1 := by
      simp only [sign', digest, bind_eq]
      exact .skip (atMost_hash ..) fun _ => .skip (atMost_hash ..) fun _ => .skip (atMost_hash ..) fun _ =>
        .skip (Checks.pre_noLast _ _ _ _) fun _ => touch_finish _ _
    refine all_run_bind.2 ((t c).mono fun r hr => ?_)
    show (stems r.2).length + spare s + _ + _ + _ ≤ _
    simp [PreQ.isRO, PreQ.isSign, PreQ.isPre] at b ⊢; omega
  | pre =>
    have t : Touch (C.freshPresig k pk) 0 := by
      simp only [freshPresig, bind_eq]
      exact .skip (atMost_bits _ _) fun _ => .skip (atMost_bits _ _) fun _ => .of_atMost (Checks.pre_noLast _ _ _ _)
    refine all_run_bind.2 ((t c).mono fun r hr => ?_)
    have : spare { s with presigs := s.presigs ++ [r.1] } ≤ spare s + 1 := by
      simp only [spare, List.length_append, List.length_singleton, List.range_succ, List.countP_append, List.countP_singleton]
      split <;> omega
    show (stems r.2).length + spare { s with presigs := s.presigs ++ [r.1] } + _ + _ + _ ≤ _
    simp [PreQ.isRO, PreQ.isSign, PreQ.isPre] at d ⊢; omega
  | fin j msg =>
    simp only [preOracles, PreQ.isRO, PreQ.isSign, PreQ.isPre, Bool.false_eq_true, ite_false]
    split
    · next p hp hu =>
      have t : Touch ((C.digest pk msg).bind (C.finish p)) 1 := .skip (atMost_hash ..) fun _ => touch_finish _ _
      have := spare_use (List.getElem?_eq_some_iff.1 hp).1 (u := s.used) (by simpa using hu)
      simp only [bind_eq, pure_eq, ← bind_assoc']
      refine all_run_bind.2 ((t c).mono fun r hr => ?_)
      simp only [spare] at hi
      show (stems r.2).length + (List.range s.presigs.length).countP (· ∉ j :: s.used) + _ + _ + _ ≤ _
      omega
    · exact hi

theorem preSomeSignFails : PreSomeSignFails := fun s T b =>
  ⟨pow_epsNone_le s T b (show (2 : Rat) ^ (12 * s.params.lam + 64) * _ ≤ _ by clear T; cases s <;> decide +kernel), fun k pk A => by
    have h := fails_le (bad := fun r : _ × PreState _ => r.2.signed.any (·.2.isNone)) (pre_jams k pk (A pk))
    simp only [failsPre, bind_eq, pure_eq]
    exact ⟨fun _ _ _ hA => h.2 _ (pre_touch k pk ((hA pk).1 _) (hA pk).2.1 (hA pk).2.2), h.1⟩⟩

theorem preFailuresAreSeen : PreFailuresAreSeen := fun C k pk A => by
  refine noticing_start (bad := fun s : PreState C => s.signed.any (·.2.isNone)) (fun q s => ?_) _ rfl
  cases q with
  | fin j msg =>
    simp only [preOracles]
    split
    · exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => rfl) _)) _)
    · rfl
  | _ => exact all_bind.2 (all_of_forall (fun _ => rfl) _)

end Faest
