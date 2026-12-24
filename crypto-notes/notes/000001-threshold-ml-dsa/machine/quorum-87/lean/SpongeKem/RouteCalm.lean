import SpongeKem.RouteCalmB
import Model.SK.Eff
import Oracle.Natural
/-! The calls of H that honest parties make, and the heads of their processes. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
open Calm
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {np : Nat} {named : Bool}

theorem pk_length (k : Key) : k.pk.length = 2592 := Orc.length_keyPk k
theorem Calm.NT.asks {α : Type} {T : BP K α} (h : NT T) : Asks calmQ T := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem nt_printed (k st) : NT (printed (K := K) k st) := (nt_runHash ..).map _
theorem nt_hearOn (c d me name pk x) : NT (hearOn (K := K) agrees c d me name pk x) := by
  cases x with
  | row => exact (nt_each (fun _ => (nt_runHash ..).map _) _).bind fun _ => (nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_notes ..).map _
  | accuse st tk =>
    exact nt_ite trivial ((nt_ticketed ..).bind fun _ => nt_ite trivial ((nt_agrees ..).bind fun _ => nt_ite trivial ((nt_printed ..).bind fun _ =>
      nt_ite trivial ((nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_notes ..).map _))))
  | witness i j dg t => exact nt_ite trivial ((nt_hashP _).bind fun _ => (nt_getBit rfl).bind fun _ => nt_ite trivial ((nt_notes ..).map _))
  | held i dg slots => exact nt_ite trivial ((nt_hashP _).bind fun _ => (nt_vouched ..).map _)
  | _ =>
    exact nt_ite trivial ((nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_vouched ..).bind fun _ => nt_ite trivial
      ((nt_printed ..).bind fun _ => nt_ite trivial ((nt_agrees ..).bind fun _ => nt_ite trivial ⟨trivial, fun a => by cases a <;> trivial⟩)))
attribute [local irreducible] hearOn in
theorem calm_ctrl (q : RCmd K) (h : ∀ x, q ≠ .hash x) (h' : ∀ n ms I M, q ≠ .request n ms I M) : Asks calmQ (rctrl U cap E np named s q) := by
  refine NT.asks ?_
  cases e : q.isHear with
  | false => exact nt_step np named q e h h'
  | true =>
    cases q <;> first | cases e | skip
    refine NT.map ?_ _
    unfold rhear rhearBy
    split
    · exact nt_ite (nt_hearOn ..) trivial
    · trivial
attribute [local irreducible] form in
theorem calm_request (n ms I M) : Asks calmQ (rctrl U cap E np named s (.request n ms I M)) ∨ ∃ k f, (heads s)[n]?.bind (·.2.kh) = some k ∧
    rctrl U cap E np named s (.request n ms I M) = (liftB (muProg k M)).bind f ∧ ∀ μ, Asks calmQ (f μ) := by
  simp only [rctrl, rstep]
  split
  · next P hP =>
    split
    · next rid cs k _ _ _ hk =>
      unfold rbegin
      split
      · exact .inl trivial
      · refine .inr ⟨k, _, ?_, rfl, fun μ => NT.asks ((nt_hashP _).bind fun _ => (nt_hashP _).bind fun _ => (nt_tags ..).bind fun _ =>
          (nt_vtags ..).bind fun _ => (nt_getH rfl).bind fun _ => (nt_getBytes rfl).map _)⟩
        rw [heads, List.getElem?_map, show s.procs[n]? = some P from hP]; exact hk
    · exact .inl trivial
  · exact .inl trivial
theorem lift_then {α β : Type} (T : Prog Bytes Y α) (f : α → Prog Bytes Y β) :
    liftB (K := K) (T.bind f) = (liftB T).bind fun a => liftB (f a) := by
  induction T with
  | ret x => rfl
  | ask x k ih => simp only [Prog.bind, liftB, ih, bind_bind]
  | coin d k ih => simp only [Prog.bind, liftB, ih]
theorem calm_verify (k M σ) : liftB (K := K) (verifyProg E k M σ) = .ret false ∨
    ∃ f, liftB (K := K) (verifyProg E k M σ) = (liftB (muProg k M)).bind f ∧ ∀ μ, Asks calmQ (f μ) := by
  unfold verifyProg
  split
  · exact .inl rfl
  · exact .inr ⟨_, lift_then .., fun μ => (nt_liftB (asks_then (plain_ask (plain_w1 ..)) fun _ => by exact trivial)).asks⟩
theorem heads_set {t : RWorld K} {h : Nat} {P P' : RProc K} (a : s.procs[h]? = some P) (f : SK.L.Fix P P') (e : t.procs = s.procs.set h P') :
    heads t = heads s := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 a
  rw [heads, e, List.map_set, f.1, f.2.1, ← List.map_set (f := fun P : RProc K => (P.p, P.hd)), List.set_getElem_self]; rfl
theorem heads_eff {q : RCmd K} {t : RWorld K} (e : SK.L.Eff U named q s t) (h : ∀ p hd nm per seed, q ≠ .task p hd nm per seed)
    (h' : ∀ n, q ≠ .copy n) : heads t = heads s := by
  cases e with
  | put _ _ _ a b c => exact heads_set a b.fix c
  | task _ _ _ a => exact absurd a (h _ _ _ _ _)
  | copy _ _ a => exact absurd a (h' _)
  | first _ _ _ _ _ _ _ a _ b _ _ _ _ c => exact heads_set a b c
  | emit _ _ _ _ _ _ _ a _ b _ _ _ _ _ _ c => exact heads_set a b c
  | fail _ _ _ _ _ a _ b _ _ _ c => exact heads_set a b.fix c
  | begin _ _ _ _ _ _ _ _ _ _ a _ b _ _ _ _ _ _ _ _ _ _ _ c => exact heads_set a b c
  | _ => exact congrArg (List.map _) ‹t.procs = s.procs›
theorem heads_hello {t : RWorld K} (e : t.procs = s.procs) (p hd nm per seed) :
    All (fun r => heads r.2 = next (heads s) (.task p hd nm per seed) r.1) (rhello U t p hd nm per seed) := by
  unfold rhello
  refine .bind' _ fun _ => .bind' _ fun _ => .bind' _ fun _ => .bind' _ fun _ => .bind' _ fun _ => .bind' _ fun _ => ?_
  show List.map _ (t.procs ++ _) = _
  rw [e, List.map_append]; rfl
theorem all_if {Q A α : Type} {p : α → Prop} {c : Prop} {d : Decidable c} {a b : Prog Q A α} (ha : All p a) (hb : All p b) :
    All p (@ite _ c d a b) := by split <;> assumption
attribute [local irreducible] rhello in
theorem heads_ctrl (q : RCmd K) : All (fun r => heads r.2 = next (heads s) q r.1) (rctrl U cap E np named s q) := by
  have w : heads (s.wake q) = heads s := by cases q <;> rfl
  cases q with
  | task p hd nm per seed =>
    refine all_if rfl (all_if (.fail _) (all_if (heads_hello rfl ..) ?_))
    split
    · exact heads_hello (by rfl) ..
    · rfl
  | copy n =>
    simp only [rctrl, rstep, RWorld.wake]
    split
    · next P a => exact all_if (.fail _) (show heads _ = _ by simp only [heads, next, List.getElem?_map, a, List.map_append]; rfl)
    · next a => exact show heads _ = _ by simp only [heads, next, List.getElem?_map, a]; exact (List.append_nil _).symm
  | _ => exact (SK.L.rctrl_all U cap E np named s _).mono fun r e => (heads_eff e (by intro _ _ _ _ _ c; cases c) (by intro _ c; cases c)).trans w
end Threshold.Moulin.Ora.Rt
