import Ml87.Glaze.Centred.Proof.Plants.Caller
-- A copy of `Glaze.Centred.Proof.Plants.SplitsProof` at the constants of ML-DSA-87.
/-! # The checks of a party split into public checks and operations -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Primitives} {α : Type}

/-- A loop of calls that keep the state. -/
theorem serve_each_still {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α}
    {g : Fin n → Prog Q' R' α} {s : σ} (e : ∀ l, (f l).serve h s = (·, s) <$> g l) : (each n f).serve h s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, bind_map_left, ih fun l => e l.succ, serve_pure, map_bind, map_pure]
variable (i : Party Γ.ρ)
theorem advance_splits (r : Run π Γ.ρ) (f : Folder) (y : In₅ π Γ) : advance i True True r f y =
    (fun y : (Said₅ π Γ × Option _ × _) × Kept π Γ.ρ => (y.1.1, y.1.2.1.map y.2.fill, y.1.2.2)) <$> (forward i (blank r) f y).serve (coded i) (Kept.of (some r)) := by
  cases y with
  | two cms parcels =>
    simp only [advance, forward]
    show ite _ _ _ = _ <$> Prog.serve _ (ite (r.round = 2 ∧ cms i = r.cm) _ _) _
    split
    · simp only [act, serve_seq, serve_call, coded, map_bind, bind_assoc, pure_bind, serve_ite]
      refine congrArg _ (funext fun got => ?_)
      split
      · simp only [bind_map_left, map_bind, bind_assoc, serve_pure, map_pure, Option.elim_map]; rfl
      · rfl
    · rfl
  | three coins same =>
    simp only [advance, forward]
    show ite _ _ _ = _ <$> Prog.serve _ (ite (r.round = 3) _ _) _
    split
    · rw [serve_seq, serve_each_still (g := fun l => hashed (.coin l (coins l))) fun l => serve_call ..]
      simp only [act, serve_seq, serve_call, coded, map_bind, bind_assoc, pure_bind, serve_ite, bind_map_left]
      refine congrArg _ (funext fun d => congrArg _ (funext fun e => ?_))
      show ite _ _ _ = _ <$> ite ((∀ l, d l = r.cms l) ∧ ∀ j ≠ i, e j = some (same j)) _ _
      split
      · simp only [map_bind]
        refine congrArg _ (funext fun ⟨rho, salt⟩ => ?_)
        simp only [serve_seq, serve_call, coded, map_bind, bind_map_left, serve_ite]
        refine congrArg _ (funext fun A => congrArg _ (funext fun ok => ?_))
        split
        · simp only [map_bind]
          refine congrArg _ (funext fun com => ?_)
          rw [forMembers, serve_each_still (g := fun l => if l ∈ univ.erase i then op₅ (.agree (Kept.fill (Kept.of (some r))
            { blank r with round := 4, salt, a := (rho, A) }) l true) else pure 0) fun l => by split <;> [exact serve_call ..; rfl]]
          simp only [bind_map_left, serve_pure, map_pure]; rfl
        · rfl
      · rfl
    · rfl
  | four coms agree =>
    simp only [advance, forward]
    show ite _ _ _ = _ <$> Prog.serve _ (ite (r.round = 4) _ _) _
    split
    · simp only [act, serve_seq, serve_call, coded, map_bind, serve_ite, bind_map_left, forall_const]
      refine congrArg _ (funext fun e => ?_)
      show ite _ _ _ = _ <$> ite (coms i = r.com ∧ ∀ j ≠ i, e j = agree j) _ _
      split
      · simp only [map_bind, serve_pure, map_pure]; rfl
      · rfl
    · rfl
  | five ops =>
    simp only [advance, forward]
    show ite _ _ _ = _ <$> Prog.serve _ (ite (r.round = 5) _ _) _
    split
    · rw [serve_seq, serve_each_still (g := fun l => hashed (.commit r.sid l (ops l))) fun l => serve_call ..]
      simp only [map_bind, bind_map_left, forall_const]
      refine congrArg _ (funext fun d => ?_)
      show _ = _ <$> Prog.serve _ (match (if ∀ l, d l = r.coms l then outcome r.a.2 ops else none) with | some (u, t) => _ | _ => _) _
      rcases (if ∀ l, d l = r.coms l then outcome r.a.2 ops else none) with _ | ⟨u, t⟩
      · rfl
      · simp only [act, serve_seq, serve_call, coded, map_bind, bind_map_left, serve_pure, map_pure]; rfl
    · rfl
  | _ => rfl
theorem splits : Splits := by
  intro Γ π i x r f
  have back : (r.map blank).map (Kept.of r).fill = r := by cases r <;> rfl
  simp only [control₅, lead, act, serve_seq, serve_call, coded, map_bind, bind_map_left]
  refine congrArg _ (funext fun keys => ?_)
  have inner (kid y) : (if kid ∈ f.loaded then (fun o => (Said₅.inner o, r, f)) <$> op₅ (.session kid y) else pure (.quiet, r, f)) =
      (fun y : (Said₅ π Γ × Option _ × _) × Kept π Γ.ρ => (y.1.1, y.1.2.1.map y.2.fill, y.1.2.2)) <$> Prog.serve (coded i)
        (if kid ∈ f.loaded then (fun o => (Said₅.inner o, r.map blank, f)) <$> call (Act.session kid y) else pure (.quiet, r.map blank, f)) (Kept.of r) := by
    split <;> simp only [serve_map, serve_call, coded, Functor.map_map, serve_pure, map_pure, back]
  have next (y) : r.elim (pure (.quiet, none, f)) (advance i True True · f y) = (fun y : (Said₅ π Γ × Option _ × _) × Kept π Γ.ρ => (y.1.1, y.1.2.1.map y.2.fill, y.1.2.2)) <$>
      Prog.serve (coded i) ((r.map blank).elim (pure (.quiet, none, f)) (forward i · f y)) (Kept.of r) := by
    cases r
    · rfl
    · exact advance_splits ..
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | ⟨kid, sigs⟩ | _)
  · simp only [serve_ite]; split
    · simp only [first, serve_seq, serve_call, serve_map, coded, map_bind, bind_map_left, map_pure]; rfl
    · rfl
  · simp only [serve_pure, map_pure, back]
  · exact inner ..
  · simp only [serve_pure, map_pure, back]
  · simp only [serve_pure, map_pure, back]
  iterate 4 exact next _
  · dsimp only
    cases f.stored kid
    · simp only [Option.elim, serve_pure, map_pure, back]
    · simp only [Option.elim]
      rw [serve_seq, serve_each_still (g := fun l => op₅ (.crypt (.verify l (keys l).1 (text kid l) (sigs l)))) fun l => serve_call ..]
      simp only [map_bind, bind_map_left, serve_ite]
      refine congrArg _ (funext fun ok => ?_)
      split <;> simp only [serve_seq, serve_call, coded, bind_map_left, map_bind, serve_pure, map_pure, back]
  · exact inner ..

end Glaze.Game.Generated.Plants
