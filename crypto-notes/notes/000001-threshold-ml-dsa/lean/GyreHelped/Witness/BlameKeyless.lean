import GyreHelped.Witness.BlameGuess
/-! # Public blame: the coordinator's key test, as a control in the game

`GyreHelped.Witness.BlameGuess.guess_frames` shows that a corrupt holder who moves its tag share for an honest holder
frames an honest coordinator with chance exactly `q^-r`, since it must guess the coordinator's tag. This file removes the
coordinator's test of a corrupt holder's message (`keyless`: the coordinator takes it whatever its tag) and plays the same
adversary in the same game otherwise (`playKeyless`). The honest coordinator is then framed with chance 1
(`keyless_frames`). So the coordinator's key on the whole message, tag shares included, is what holds the chance down to
`q^-r`. -/
noncomputable section
namespace GyreHelped.Witness.BlameKeyless
open Classical Function Common
open Finset hiding image
open GyreHelped.Blame
open GyreHelped.Witness.BlameRun
open GyreHelped.Witness.BlameGuess
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

variable {N r : ℕ}

/-- The parties, but an honest coordinator takes a corrupt holder's due message without testing its tag. -/
def keyless (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) :
    (x : Empty ⊕ Ask N r) → State N r × Hidden →
      Prog Empty (fun _ : Empty => Unit) (Two (fun _ : Empty => Unit) Ask.Reply x × (State N r × Hidden))
  | .inr (.deliver b a row j m), z =>
    if j ∈ Γ.C then
      match find z.1 b a with
      | some (B, t) =>
        if B.honest = true ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none then
          pure ((.taken : Step N r), z.1.set b (B.put a { t with got := update t.got j (update (t.got j) row (some m)) }), z.2)
        else pure ((.nothing : Step N r), z)
      | none => pure ((.nothing : Step N r), z)
    else host Γ A sh (.inr (.deliver b a row j m)) z
  | x, z => host Γ A sh x z

theorem keyless_of (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (x : Empty ⊕ Ask N r) (z : State N r × Hidden)
    (h : ∀ b a row j m, x = .inr (.deliver b a row j m) → j ∉ Γ.C) : keyless Γ A sh x z = host Γ A sh x z := by
  rcases x with e | x
  · exact e.elim
  cases x with
  | deliver b a row j m => simp [keyless, h b a row j m rfl]
  | _ => rfl

theorem keyless_taken (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (st : State N r) (X : Hidden) (b a : ℕ)
    (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t)) (row : Row) (j : Fin N) (m : Msg N r)
    (hj : j ∈ Γ.C) (hh : B.honest = true) (hc : B.cert none = none) (hjS : j ∈ B.S) (hd : t.Due Γ B.S row)
    (hg : t.got j row = none) :
    keyless Γ A sh (.inr (.deliver b a row j m)) (st, X) =
      pure (.taken, st.set b (B.put a { t with got := update t.got j (update (t.got j) row (some m)) }), X) := by
  simp only [keyless, hj, if_true, hf]
  rw [if_pos ⟨hh, hc, hjS, hd, hg⟩]

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- The game of `GyreHelped.Blame.play`, with `keyless` in place of the parties. -/
def playKeyless (T : ℕ) (F : Forger H expandA N r) (goal : Final N r → Prop) : (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s
  let (C, x) ← F.first (a, t)
  if T ≤ C.card then pure False else do
    let coef ← sample (unif (Fin (T - 1) → Vec 5 Fq))
    let share : Fin N → Vec 5 Fq := Layer.shamir (modq s.1) coef
    let Γ : Setting N := ⟨H, a, t, T, C⟩
    let (out, st, X) ← (F.rest x fun j => if j ∈ C then some (share j) else none).serve (keyless Γ a.2 share) ([], 0)
    pure (goal ⟨Γ, s, share, out, st, X⟩)
end Game

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)

set_option maxRecDepth 20000 in
theorem keyless_lo (δ : Tag r) (hδ : δ ≠ 0) :
    1 ≤ law (playKeyless H expandA 2 (guessForger (r := r) H expandA δ) Final.FramesCoord) True := by
  unfold playKeyless
  refine lo_bind fun a _ => ?_
  refine lo_bind fun s _ => ?_
  refine lo_pure_bind (v := (({1} : Finset (Fin 2)), ())) ?_
  dsimp only
  rw [if_neg (by decide)]
  refine lo_bind fun coef _ => ?_
  set Γ : Setting 2 := ⟨H, a, image a.2 s, 2, {1}⟩ with hΓ
  set sh := Layer.shamir (modq s.1) coef with hsh
  have hC0 : (0 : Fin 2) ∉ Γ.C := by simp [Γ]
  have hC1 : (1 : Fin 2) ∈ Γ.C := by simp [Γ]
  refine lo_ask_draw _ _ _ _ _ ((keyless_of Γ a.2 sh _ _ (by simp [hC0])).trans (batch_eq Γ a.2 sh [] 0 univ (by simp [Γ]) true noBatch noCoord)) fun sg₀ _ => ?_
  refine lo_draw_bind _ _ _ fun co₀ _ => ?_
  dsimp only [pure, Prog.bind]
  refine lo_ask_draw _ _ _ _ _ ((keyless_of Γ a.2 sh _ _ (by simp [hC0])).trans (prepare_eq Γ a.2 sh _ _ 0 _ rfl (fun _ => rfl) 0 noAtt 0)) fun sg₁ _ => ?_
  refine lo_draw_bind _ _ _ fun co₁ _ => ?_
  refine lo_draw_bind _ _ _ fun xi _ => ?_
  refine lo_draw_bind _ _ _ fun u _ => ?_
  refine lo_draw_bind _ _ _ fun e _ => ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ ((keyless_of Γ a.2 sh _ _ (by simp [hC0])).trans (request_eq Γ a.2 sh _ _ 0 _ rfl bind₀ rfl rfl (by simp) (fun a t h hs => by
      cases a with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp at hs
      | succ a => simp at h))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ ((keyless_of Γ a.2 sh _ _ (by simp [hC0])).trans (bind_eq Γ a.2 sh _ _ 0 _ rfl 0 bind₀ (Finset.mem_sdiff.2 ⟨mem_univ _, hC0⟩) rfl (fun _ => by simp)
    (by simp) (by simp))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ ((keyless_of Γ a.2 sh _ _ (by simp [hC0])).trans (start_eq Γ a.2 sh _ _ 0 0 _ _ rfl bind₀ rfl rfl rfl rfl (fun j hj => by
      fin_cases j
      · exact List.mem_singleton.2 rfl
      · exact absurd (Finset.mem_sdiff.1 hj).2 (by simp [Γ])) le_rfl)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  set sgB : Fin 2 → SignerBatch 2 r := fun j => if j ∈ Γ.C then noBatch j else sg₀ j with hsgB
  set coB : CoordBatch 2 r := if true = true then co₀ else noCoord with hcoB
  set sgT : Fin 2 → SignerAtt 2 r := fun j => if j ∈ Γ.C then noAtt j else sg₁ j with hsgT
  set Bref := refBatch univ sgB coB (loadPub univ sgB coB sh) with hBref
  set tref := refAtt sgT with htref
  refine lo_ask _ _ _ _ ((keyless_of Γ a.2 sh _ _ (by simp [hC0])).trans (first_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl 0 bind₀ rfl
    (Finset.mem_sdiff.2 ⟨mem_univ _, hC0⟩) rfl rfl le_rfl (fun j hj => by
      fin_cases j
      · exact List.mem_singleton.2 rfl
      · exact absurd (Finset.mem_sdiff.1 hj).2 (by simp [Γ])) (fun _ => rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ ((keyless_of Γ a.2 sh _ _ (by simp [hC0])).trans (deliver_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl .digits 0 0 0
    (X' := drawnRows a.2 0 xi u e) (by rfl) (by rfl) hC0 (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (mem_univ _) (by rfl) (by rfl))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_draw fun g _ => ?_
  refine lo_ask _ _ _ _ (keyless_taken Γ a.2 sh _ _ 0 0 _ _ rfl .digits 1 _ hC1 rfl rfl (mem_univ _) (by rfl) (by rfl)) ?_
  exact lo_pure (frames_after Γ s sh _ _ (X' := drawnRows a.2 0 xi u e) (B₀ := Bref) (t₀ := tref) rfl rfl rfl (by rfl) (by rfl)
    (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by rfl) δ g hδ)

/-- **Control for the coordinator's key test.** Without it, the adversary of `guess_frames` frames the honest coordinator
with chance 1, whatever value it sends in place of the tag, where the game with the test gives exactly `q^-r`. -/
theorem keyless_frames (δ : Tag r) (hδ : δ ≠ 0) :
    (World.plain H expandA).Pr (playKeyless H expandA 2 (guessForger (r := r) H expandA δ) Final.FramesCoord) = 1 ∧
      (World.plain H expandA).Pr (play 2 (guessForger (r := r) H expandA δ) Final.FramesCoord) = 1 / (q : ℝ) ^ r := by
  refine ⟨le_antisymm ?_ ?_, (guess_frames H expandA δ hδ).2⟩
  · change (law _ True).toReal ≤ 1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  · have h := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (keyless_lo H expandA δ hδ)
    rwa [ENNReal.toReal_one] at h
end Game
end GyreHelped.Witness.BlameKeyless
