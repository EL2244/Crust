import GyreHelped.Engine.Proof.Carry.Step.Host
/-! # The moves that read no secret

A call of the coin hash or of `G` is one call of the same private oracle in both games. Starts of processes, joins, nonces and a
holder's read of the last messages are answered from the state alone, but for the public key of a signing batch, which is the same
on every table (`helperKey_pub`). None of these moves touches a take or a round. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField}

/-- A start of a signing batch is answered alike on every table. -/
theorem answerWith_start {Q : Type} {R : Q → Type} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
    (plant plant' : Plant p L) (ω ω' : Table p L) (j : Fin p.M) (r : Run p) (t : TaskNo p) (s : State p L) :
    answerWith (Q := Q) (R := R) H expandA sl plant ω (.start j r t) s = answerWith H expandA sl plant' ω' (.start j r t) s := by
  have e := helperKey_pub expandA sl ω ω' s j r
  simp only [answerWith]
  cases h : helperKey expandA sl ω s j r <;> cases h' : helperKey expandA sl ω' s j r <;> rw [h, h'] at e
  · cases e
  · cases e
  · simp only [Option.map_some, Option.some.injEq] at e
    simp only [e]

/-- **Quiet moves** are steps of the link. -/
theorem stepQuiet : StepQuiet := by
  intro p L sl H expandA gp n π ω₁ x _ _ mv hq s w hr _ hb
  cases mv with
  | coin z =>
    refine twin_of_host hr hb (by simp) (fun sh => ?_) (fun _ _ => rfl) (leaves_map _ (leaves_all _ fun _ => Frame.refl s))
      ((TwinD.refl' _).mono fun _ _ h _ => h)
    rfl
  | oracle y =>
    obtain ⟨d, j, g⟩ := y
    obtain ⟨⟨s₀, keyed, asked, cache⟩, u⟩ := w
    obtain rfl : s₀ = s := hb.sim
    obtain rfl : cache = fun _ => none := hb.cache
    exact .ask fun r => .ret fun _ => ⟨rfl, hb⟩
  | start j r t =>
    refine twin_of_host hr hb (by simp) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_
    · simp only [answerWith]
      split
      · split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · exact Frame.refl s
    · rw [answerWith_start H expandA sl (planting gp (x.pk expandA) x.1) (fun _ _ _ _ v => v) x.1 ω₁]
      exact (TwinD.refl' _).mono fun _ _ h _ => h
  | keygen y r =>
    refine twin_of_host hr hb (by simp) (fun _ => rfl) (fun _ _ => rfl) ?_ ((TwinD.refl' _).mono fun _ _ h _ => h)
    simp only [answerWith]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | join m ns =>
    refine twin_of_host hr hb (by simp) (fun _ => rfl) (fun _ _ => rfl) ?_ ((TwinD.refl' _).mono fun _ _ h _ => h)
    simp only [answerWith]
    split
    · split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact Frame.refl s
  | nonce i =>
    refine twin_of_host hr hb (by simp) (fun _ => rfl) (fun _ _ => rfl) ?_ ((TwinD.refl' _).mono fun _ _ h _ => h)
    simp only [answerWith]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | receive i r rc =>
    refine twin_of_host hr hb (by simp) (fun _ => rfl) (fun _ _ => rfl) ?_ ((TwinD.refl' _).mono fun _ _ h _ => h)
    simp only [answerWith]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact hq.elim
end GyreHelped.Engine
