import Gyre.Records.Proof.FollowEasy
/-! # Sums, challenges, messages, echoes and votes -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick node pointsOf tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}
variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (nb : ¬ s.Bad)
theorem moved_script {st : State p π} {n : ℕ} {x y : Proc p π} {V e} (h : st.procs[n]? = some x) (hx : x.script = some V)
    (hy : y.script = some (V.push e)) : st.procs.set n y ≠ st.procs :=
  set_ne h fun c => push_ne V e (Option.some.inj (hy.symm.trans (c ▸ hx)))
theorem moved_said {st : State p π} {n : ℕ} {x y : Proc p π} {c} (h : st.procs[n]? = some x) (hy : y.said = c :: x.said) :
    st.procs.set n y ≠ st.procs := set_ne h fun e => by simpa [e] using congrArg List.length hy
variable [Countable π.kem.EK]
include G inj T nb
theorem step_sums (n o) : Couples g z keys ω gf enc Γ H E s s' t (.sums n o) := by
  have sv : sieved s (.sums n o) = .sums n o := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .sums n o) G T nb trivial (fun a b _ => step_idle inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  have idle := step_idle (keys := keys) (mv := .sums n o) (mv' := .sums n o) (Γ := Γ) (H := H) (E := E) inj T (by simp [Move.kind]) rfl (by simp)
  have nd := h.node; have sh := h.shape; have lock := h.lock
  unfold step at eL eR
  generalize place Γ H E s.state x = c at *; generalize place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  cases hl <;> cases sc <;> try exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR)
  cases c <;> cases c' <;> first | exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR) | (simp only [Plan.map, reduceCtorEq] at sh; done) | skip
  rw [sv] at eL eR; dsimp only at eL eR
  rename_i V w k w' k'
  have len : w'.length = w.length := by simpa [Plan.map, Plan.front] using congrArg (fun c : Plan PUnit => c.front.2.1.length) sh
  rw [len] at eR
  by_cases c : o.length = w.length
  · rw [if_pos c] at eL eR
    refine step_after inj T (by simp [Move.kind]) rfl (by simp) (core := pure ()) (fL := fun _ => _) (fR := fun _ => _)
      ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) trivial fun _ u m _ gd _ => ⟨rfl, ?_⟩
    rw [if_pos (moved_script h.right rfl rfl)]
    have := T.next m h rfl gd
    have hi := h.ideal; simp only [Move.proc] at hi
    simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd, c]
    exact this
  · rw [if_neg c] at eL eR; exact idle ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR)
theorem step_message (n o) : Couples g z keys ω gf enc Γ H E s s' t (.message n o) := by
  have sv : sieved s (.message n o) = .message n o := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .message n o) G T nb trivial (fun a b _ => step_idle inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  have idle := step_idle (keys := keys) (mv := .message n o) (mv' := .message n o) (Γ := Γ) (H := H) (E := E) inj T (by simp [Move.kind]) rfl (by simp)
  have nd := h.node; have sh := h.shape; have lock := h.lock
  unfold step at eL eR
  generalize place Γ H E s.state x = c at *; generalize place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  cases hl <;> cases sc <;> try exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR)
  cases c <;> cases c' <;> first | exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR) | (simp only [Plan.map, reduceCtorEq] at sh; done) | skip
  rw [sv] at eL eR; dsimp only at eL eR
  refine step_after inj T (by simp [Move.kind]) rfl (by simp) (core := pure ()) (fL := fun _ => _) (fR := fun _ => _)
    ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) trivial fun _ u m _ gd _ => ⟨rfl, ?_⟩
  rw [if_pos (moved_script h.right rfl rfl)]
  have := T.next m h rfl gd
  have hi := h.ideal; simp only [Move.proc] at hi
  simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd]
  exact this
theorem step_coin (n) : Couples g z keys ω gf enc Γ H E s s' t (.coin n) := by
  have sv : sieved s (.coin n) = .coin n := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .coin n) G T nb trivial (fun a b _ => step_idle inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  have idle := step_idle (keys := keys) (mv := .coin n) (mv' := .coin n) (Γ := Γ) (H := H) (E := E) inj T (by simp [Move.kind]) rfl (by simp)
  have nd := h.node; have sh := h.shape; have lock := h.lock
  unfold step at eL eR
  generalize place Γ H E s.state x = c at *; generalize place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  cases hl <;> cases sc <;> try exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR)
  cases c <;> cases c' <;> first | exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR) | (simp only [Plan.map, reduceCtorEq] at sh; done) | skip
  rw [sv] at eL eR; dsimp only at eL eR
  rename_i V k k'
  refine step_after inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) (.ask _ trivial)
    fun r u m run gd _ => ⟨rfl, ?_⟩
  rw [if_pos (moved_script h.right rfl rfl)]
  have := T.next m h rfl gd
  have hr : r = gHash g ((a, M.1), .inr W) := by
    unfold Reader.Runs ask at run; rw [lawWith_call] at run
    exact ((fixed_support (Tri.readCoin (z := z) (wd := widthOf Γ H E) (D := fun _ => True) T.listed True _ _) _ run).2 _ _ h.sid (h.mirror.script V rfl M h.members).1).2
  have hi := h.ideal; simp only [Move.proc] at hi
  simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd]
  subst hr; exact this
theorem step_vouch (n) : Couples g z keys ω gf enc Γ H E s s' t (.vouch n) := by
  have sv : sieved s (.vouch n) = .vouch n := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .vouch n) G T nb trivial (fun a b _ => step_idle inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  have idle := step_idle (keys := keys) (mv := .vouch n) (mv' := .vouch n) (Γ := Γ) (H := H) (E := E) inj T (by simp [Move.kind]) rfl (by simp)
  have nd := h.node; have sh := h.shape; have lock := h.lock
  unfold step at eL eR
  generalize place Γ H E s.state x = c at *; generalize place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  cases hl <;> cases sc <;> try exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR)
  cases c <;> cases c' <;> first | exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR) | (simp only [Plan.map, reduceCtorEq] at sh; done) | skip
  rw [sv] at eL eR; dsimp only at eL eR
  rename_i V k k'
  refine step_after inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) (.tagsOn ..)
    fun r u m run gd _ => ⟨rfl, ?_⟩
  rw [if_pos (moved_said h.right rfl)]
  have hi := h.ideal; simp only [Move.proc] at hi
  refine T.say m h (c := .vouch V) (c' := .vouch W) (b := false) (by simp [trClaim, (h.mirror.script V rfl M h.members).1]) id (by simp) ?_ gd
  simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd, Move.proc, set_same hi]
  rfl
theorem step_vote (n) : Couples g z keys ω gf enc Γ H E s s' t (.vote n) := by
  have sv : sieved s (.vote n) = .vote n := sieved_eq (by simp) (by simp) (by simp)
  refine at_cases (mv := .vote n) G T nb trivial (fun a b _ => step_idle inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  have idle := step_idle (keys := keys) (mv := .vote n) (mv' := .vote n) (Γ := Γ) (H := H) (E := E) inj T (by simp [Move.kind]) rfl (by simp)
  have nd := h.node; have sh := h.shape; have lock := h.lock
  unfold step at eL eR
  generalize place Γ H E s.state x = c at *; generalize place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  rw [sv] at eL eR; dsimp only at eL eR lock; subst lock
  cases lk'
  · refine step_after inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) (.tagsOn ..)
      fun r u m run gd _ => ⟨rfl, ?_⟩
    rw [if_pos (moved_said h.right rfl)]
    have hi := h.ideal; simp only [Move.proc] at hi
    refine T.say m h (c := .vote) (c' := .vote) (b := true) rfl (fun _ => rfl) (fun _ => rfl) ?_ gd
    simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd, Move.proc]
    rfl
  · exact idle ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR)
end Gyre.Records
