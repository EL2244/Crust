import GyreHelped.Engine.Proof.Carry.Step.RoundKeep
/-! # Rounds outside the planted run

A round of an attempt whose label the signer has not taken does nothing on either side. A round of a run that is not planted is the
game's host on both sides, on tables that agree in that run and with streams that are not shifted. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- The attempt and the signer of a round. -/
def roundAt : Move p L → Option (Name p × Fin p.N)
  | .round1 a j _ | .round2 a j _ | .round3 a j _ _ => some (a, j)
  | _ => none
/-- What a round of attempt `a` leaves of the state: all but its own messages, and the replies of round 3 only grow. -/
structure Frame (a : Name p) (s s' : State p L) : Prop where
  born : s'.born = s.born
  takes : s'.takes = s.takes
  keys : s'.keys = s.keys
  msg : ∀ b, b ≠ a → s'.msg1 b = s.msg1 b ∧ s'.e2 b = s.e2 b
  v3 : ∀ b j, (s.v3 b j).isSome → (s'.v3 b j).isSome
theorem Frame.refl (a : Name p) (s : State p L) : Frame a s s := ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => h⟩
theorem frame_msg1 (a : Name p) (s : State p L) (f : Fin p.N → Option Bytes) : Frame a s { s with msg1 := update s.msg1 a f } :=
  ⟨rfl, rfl, rfl, fun _ hb => ⟨update_of_ne hb _ _, rfl⟩, fun _ _ h => h⟩
theorem frame_e2 (a : Name p) (s : State p L) (f : Fin p.N → Option (Fin 308 → Fq)) : Frame a s { s with e2 := update s.e2 a f } :=
  ⟨rfl, rfl, rfl, fun _ hb => ⟨rfl, update_of_ne hb _ _⟩, fun _ _ h => h⟩
theorem v3_grows (a : Name p) (j : Fin p.N) (s : State p L) (v : Vec 5 Fq × Vec 6 Fq) (b : Name p) (i : Fin p.N)
    (h : (s.v3 b i).isSome) : (update s.v3 a (update (s.v3 a) j (some v)) b i).isSome := by
  by_cases hb : b = a
  · subst hb
    rw [update_self]
    by_cases hi : i = j
    · subst hi; rw [update_self]; rfl
    · rwa [update_of_ne hi]
  · rwa [update_of_ne hb]
theorem frame_v3 (a : Name p) (j : Fin p.N) (s : State p L) (v : Vec 5 Fq × Vec 6 Fq) :
    Frame a s { s with v3 := update s.v3 a (update (s.v3 a) j (some v)) } :=
  ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, v3_grows a j s v⟩

theorem round_not_oracle (mv : Move p L) : (roundAt mv).isSome → ¬ mv matches .oracle _ := by
  cases mv <;> simp [roundAt]

theorem twin_eq {Z α : Type} {V : Z → Type} {c c' : Prog Z V α} (h : TwinD (· = ·) c c') : c = c' := by
  induction h with
  | ret h => rw [h]
  | draw _ ih => exact congrArg _ (funext ih)
  | ask _ ih => exact congrArg _ (funext ih)

section Host
variable {Q : Type} {R : Q → Type} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L)
  {mv : Move p L} {a : Name p} {j : Fin p.N} (s : State p L)
/-- A round keeps the frame of its attempt. -/
theorem round_frame (hm : roundAt mv = some (a, j)) :
    Leaves (fun y => Frame a s y.2) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  cases mv <;> simp only [roundAt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
  all_goals
    obtain ⟨rfl, rfl⟩ := hm
    simp only [answerWith, digest_pure, pure_bind]
    repeat' (first
      | exact leaves_pure' (Frame.refl _ _)
      | exact leaves_pure' (frame_msg1 _ _ _)
      | exact leaves_pure' (frame_e2 _ _ _)
      | exact leaves_pure' (frame_v3 _ _ _ _)
      | refine leaves_bind' _ fun _ => ?_
      | split)
/-- A round reads the table at its run's places alone, and reads no planting. -/
theorem round_agree (hm : roundAt mv = some (a, j)) (plant' : Plant p L) {ω' : Table p L} (h : Table.Agree a.1.rid.run ω ω') :
    answerWith (Q := Q) (R := R) H expandA sl plant ω mv s = answerWith (Q := Q) (R := R) H expandA sl plant' ω' mv s := by
  cases mv <;> simp only [roundAt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
  all_goals
    obtain ⟨rfl, rfl⟩ := hm
    simp only [answerWith, holderKey_agree expandA sl h, h.key_eq]
/-- With no shift at the attempt's label, the shifted round is the round. -/
theorem round_unshifted (hm : roundAt mv = some (a, j)) (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N)
    (h0 : ∀ b, sh a.1 a.2.1 b j = 0) :
    (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl plant ω mv s).via (shiftVia sh) =
      answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl plant ω mv s := by
  have hs : ∀ named, (shareOf (Q := Empty) (R := fun _ => Unit) a j named).via (shiftVia sh) = shareOf a j named := fun named =>
    twin_eq ((twin_shareOf sh a j named).mono fun u v e => by simpa [shareShift, Deal.handoffHeld, h0] using e)
  cases mv <;> simp only [roundAt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
  all_goals
    obtain ⟨rfl, rfl⟩ := hm
    simp only [answerWith, digest_pure, pure_bind]
    split
    · split
      · first
        | (simp only [via_bind, via_pure, hs]; rfl)
        | (split
           · simp only [via_bind, via_pure, via_sample, hs]; rfl
           · rfl)
      · rfl
    · rfl
end Host

section Step
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {gp n : ℕ} {π : State p L} {ω₁ : Table p L} {x : Draws p L n}
  {mv : Move p L} {a : Name p} {j : Fin p.N} {s : State p L} {w : MidState p L}
/-- Outside the planted run the simulator answers a round by the game's host. -/
theorem simAnswer_other (hm : roundAt mv = some (a, j)) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (z : SimState p L)
    (hz : z.s.born[gp]? ≠ some a.1.rid.run) : simAnswer H expandA sl gp n pk ω mv z = simHost H expandA sl gp pk ω mv z := by
  cases mv <;> simp only [roundAt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
  all_goals
    obtain ⟨rfl, rfl⟩ := hm
    simp only [simAnswer, if_neg hz]
/-- A round that the signer has not taken does nothing. -/
theorem round_untaken (hm : roundAt mv = some (a, j)) (plant : Plant p L) (ω ω' : Table p L)
    (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) (ht : s.took a j = none) :
    (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω mv s).via (shiftVia sh) =
      answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl plant ω' mv s := by
  cases mv <;> simp only [roundAt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
  all_goals
    obtain ⟨rfl, rfl⟩ := hm
    simp only [answerWith, ht, via_pure]
/-- **A round outside the planted run.** -/
theorem round_other (hL : Linked H expandA sl gp n π ω₁ x) (hm : roundAt mv = some (a, j)) (hr : Reached H expandA sl ω₁ s)
    (hl : Later H expandA sl ω₁ s π) (hb : Beside expandA sl gp x s w) (hpl : s.born[gp]? ≠ some a.1.rid.run) :
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y.1 = y'.1 ∧ Beside expandA sl gp x y.2 y'.2)
      (hostReal H expandA sl (shiftOf expandA sl gp π ω₁ x) ω₁ mv s) (midHost H expandA sl gp x mv w) := by
  rw [hostReal_eq, midHost, midAnswer_host H expandA sl gp n _ _ _ _ _ _ w (round_not_oracle mv (by rw [hm]; rfl))
    (simAnswer_other hm _ _ _ (hb.sim ▸ hpl)) hb.cache, hb.sim]
  have e : (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω₁ mv s).via
      (shiftVia (shiftOf expandA sl gp π ω₁ x)) = answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl
        (planting gp ((x.2.1, expandA x.2.1), image (expandA x.2.1) x.2.2.1.secret) x.1) x.1 mv s := by
    cases ht : s.took a j with
    | none => exact round_untaken hm _ _ _ _ ht
    | some named =>
      have hπ : π.born[gp]? ≠ some a.1.rid.run := fun h => hpl ((planted_iff (Later.extends H expandA sl ω₁ hl).born
        (Reached.core (Relation.ReflTransGen.trans hr hl)).bornNodup (takes_born hr _ (took_mem ht))).2 h)
      rw [round_unshifted H expandA sl _ ω₁ s hm _ fun b => if_neg fun h => hπ h.1]
      exact round_agree H expandA sl _ ω₁ s hm _ (hL.agree _ hπ)
  rw [e]
  refine twin_map_right _ ((TwinD.refl' _).with_leaves (round_frame H expandA sl _ x.1 s hm) ?_)
  rintro y _ f rfl -
  exact ⟨rfl, keep_still hb f.born f.takes f.keys
    (fun r b hr hb' => f.msg b fun e => hpl (by rw [hr, ← lanes_run hb', e])) f.v3⟩
end Step
end GyreHelped.Engine.Rounds
