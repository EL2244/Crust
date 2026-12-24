import GyreHelped.Proof.Layer.TopInner
/-! # The games, opened

The signing layer's game and the online game with false replies, each written as a mean over the seed, the key and the
forger's first stage, around the runs that the reduction compares. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- A program of the world that calls nothing, called through a map and served, keeps the host's state. -/
theorem law_via_serve_plain {H : Bytes → Out} {expandA : Rho → Mat} {Q' : Type} {R' : Q' → Type} {σ α : Type}
    (g : (y : (W H expandA).Q) → Prog Q' R' ((W H expandA).R y)) (h : (x : Q') → σ → (W H expandA).Prog (R' x × σ))
    (p : (W H expandA).Prog α) (s : σ) : law ((p.via g).serve h s) = (law p).map (·, s) := by
  induction p with
  | ret a =>
    show law (pure (a, s) : (W H expandA).Prog (α × σ)) = (law (pure a : (W H expandA).Prog α)).map _
    rw [lawW_pure, lawW_pure, PMF.pure_map]
  | draw q k ih =>
    have e1 : law (((Prog.draw q k : (W H expandA).Prog α).via g).serve h s) =
        q.bind fun b => law (((k b).via g).serve h s) := LowerBounds.Exact.law_draw _ _
    have e2 : law (Prog.draw q k : (W H expandA).Prog α) = q.bind fun b => law (k b) := LowerBounds.Exact.law_draw _ _
    rw [e1, e2, PMF.map_bind]
    exact congrArg q.bind (funext ih)
  | ask x k ih => exact x.elim

theorem lawW_serve {H : Bytes → Out} {expandA : Rho → Mat} {Q : Type} {R : Q → Type} {σ α : Type}
    (k : (x : Q) → σ → (W H expandA).Prog (R x × σ)) (p : Prog Q R α) (s : σ) :
    law (p.serve k s : (W H expandA).Prog (α × σ)) = lawWith (fun x s => law (k x s)) p s := law_serve k p s

section Open
variable (H : Bytes → Out) (expandA : Rho → Mat) {L : LockField} {N : ℕ} (T : ℕ) (B : Forger H expandA L N)

theorem law_game_true : law (game H expandA T B) True =
    mean (law (W H expandA).matrix) fun a => mean Stock.key fun s =>
      mean (law (B.first (a, image a.2 s))) fun f => if T ≤ f.1.1.card then 0 else
        mean (unif (Fin N → Fin L.ℓ → L.F)) fun K₀ =>
          mean (unif (Fin (T - 1) → Vec 5 Fq)) fun c1 => mean (unif (Fin N → Fin (T - 1) → Fin 256 → L.F)) fun cσ =>
            mean (lawWith (realHost H expandA L T a s f.1.1 (fun i => if i ∈ f.1.1 then f.1.2 i else K₀ i)
                (gameKey L T a s (fun i => if i ∈ f.1.1 then f.1.2 i else K₀ i) c1 cσ))
              (B.rest f.2 (viewOf f.1.1 (gameKey L T a s (fun i => if i ∈ f.1.1 then f.1.2 i else K₀ i) c1 cσ)))
              State.empty) fun r => ind (accP H expandA (PK.of a (image a.2 s)) r.1.1 r.1.2 ∧ ¬ r.2.Signed f.1.1 r.1.1) := by
  rw [← mean_ind_true]
  simp only [game, lawW_bind, lawW_sample, mean_bind]
  congr 1; funext a; congr 1; funext s; congr 1; funext f
  split
  · rw [lawW_pure, mean_pure]; exact ind_neg not_false
  · simp only [lawW_bind, lawW_sample, mean_bind]
    congr 1; funext K₀; congr 1; funext c1; congr 1; funext cσ
    rw [lawW_serve]
    congr 1
    funext r
    erw [law_accepts, mean_pure, lawW_pure, mean_pure]

theorem law_online_true : law (Online.game H expandA (toOnline H expandA T B)) True =
    mean (law (W H expandA).matrix) fun a => mean Stock.key fun s =>
      mean (law (B.first (a, image a.2 s))) fun f => if T ≤ f.1.1.card then
          ind (accP H expandA (PK.of a (image a.2 s)) [] ⟨[], 0, fun _ => false⟩ ∧ ([] : Bytes) ∉ Online.State.empty.log)
        else mean (unif (Fin N → KeyShare L N)) fun held =>
          mean (lawWith (fun x u => law (midParties H expandA L T a s f.1.1 f.1.2 held none x u))
            (B.rest f.2 (viewOf f.1.1 held)) (MidSt.empty L))
            fun r => ind (accP H expandA (PK.of a (image a.2 s)) r.1.1 r.1.2 ∧ r.1.1 ∉ r.2.1.2.log) := by
  rw [← mean_ind_true]
  simp only [Online.game, lawW_bind, lawW_sample, mean_bind]
  congr 1; funext a; congr 1; funext s
  rw [online_run_eq]
  simp only [toOnline, serve_seq, lawW_bind, mean_bind]
  erw [law_via_serve_plain, mean_map]
  congr 1; funext f
  obtain ⟨⟨C, K⟩, x⟩ := f
  dsimp only
  split
  · simp only [serve_pure, lawW_pure, mean_pure, Online.Wins, lawW_bind, mean_bind]
    erw [law_accepts, mean_pure]
  · simp only [serve_seq, serve_sample, lawW_bind, lawW_map, lawW_sample, mean_bind, mean_map, serve_map]
    congr 1; funext held
    erw [law_serve_eq_mid, mean_map]
    congr 1; funext r
    simp only [Online.Wins, lawW_bind, mean_bind]
    erw [law_accepts, mean_pure, lawW_pure, mean_pure]
    rfl

end Open
end GyreHelped.Layer
