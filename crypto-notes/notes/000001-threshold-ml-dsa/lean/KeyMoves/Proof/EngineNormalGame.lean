import KeyMoves.Proof.EnginePlan
import KeyMoves.Proof.EngineMailCells
import MoulinTables.Proof.Engine.Normal

/-! # The game under any world of the moves and any host for the hash -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (KeyTest)
open MoulinTables.Run.Normal (keeps_inl keeps_inr mean_aside)
open scoped ENNReal
variable {T : Sorts} {D : Design T} {g : ℕ} (π : Plan D g) (Q : ℕ) {σ τ α : Type} (h : Act T → σ → Tab T (Reply T × σ))

abbrev Both (T : Sorts) : Bytes ⊕ Act T → Type := Two (fun _ => Out) fun _ => Reply T
/-- The moves on a table, beside the hash. -/
def beside : (x : Bytes ⊕ Act T) → σ → Prog (Bytes ⊕ Pos T) (Two (fun _ => Out) fun _ => Val T) (Both T x × σ)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ : Bytes => Out) fun _ : Pos T => Val T) (.inl z)
  | .inr x, s => (h x s).via fun z => call (R := Two (fun _ : Bytes => Out) fun _ : Pos T => Val T) (.inr z)
def gameBy (s : σ) (A : Public → π.Player (Bytes × Sig)) : P Prop := do
  let key ← sample (KeyOnly.ideal Stock.key)
  let r ← aside (fun _ => unif (Val T)) ((π.signers Q key (A key.pub)).serve (beside h) s)
  pure ((← accepts call 55 key.pub.pk r.1.1.1 r.1.1.2) ∧ KeyTest key.2 ∧ ∀ w, r.1.1.1 ∉ r.1.2 w)
theorem game_eq (C : Picks T) (A) : π.game C Q A = gameBy π Q (keyed (real D C)) ({}, 0) A := by
  refine congrArg (_ >>= ·) (funext fun key => congrArg₂ _ ?_ (funext fun r => rfl))
  congr 2; funext x s; cases x <;> rfl
theorem gameIdeal_eq (C : Picks T) (A) : π.gameIdeal C Q A = gameBy π Q (keyed (ideal D C)) (({}, {}), 0) A := by
  refine congrArg (_ >>= ·) (funext fun key => congrArg₂ _ ?_ (funext fun r => rfl))
  congr 2; funext x s; cases x <;> rfl
variable (G : Bytes → τ → PMF (Out × τ))
/-- Moves, table and hash as one host. -/
def joint : (x : Bytes ⊕ Act T) → σ × Common.Tab (fun _ : Pos T => Val T) × τ → PMF (Both T x × σ × Common.Tab (fun _ : Pos T => Val T) × τ)
  | .inl z, s => (G z s.2.2).map fun r => (r.1, s.1, s.2.1, r.2)
  | .inr x, s => (lawWith (ro fun _ => unif (Val T)) (h x s.1) s.2.1).map fun r => (r.1.1, r.1.2, r.2, s.2.2)
theorem joint_eq : under (under G (keeps fun _ : Pos T => unif (Val T))) (beside h) = joint h G := by
  funext x ⟨s, Tp, t⟩
  rcases x with z | x
  · rw [under, beside, lawWith_map, lawWith_call, keeps_inl]
    simp only [PMF.map_comp]; rfl
  · have e := lawWith_abs (fun Tp => (Tp, t)) (h := ro fun _ : Pos T => unif (Val T))
      (h' := fun z u => lawWith (under G (keeps fun _ : Pos T => unif (Val T))) (call (R := Two (fun _ : Bytes => Out) fun _ : Pos T => Val T) (.inr z)) u)
      (fun z Tp => by rw [lawWith_call, keeps_inr]) (h x s) Tp
    rw [under, beside, lawWith_via, ← e, PMF.map_comp]; rfl
theorem game_law (s : σ) (A) (t : τ) : mean (lawWith G (gameBy π Q h s A) t) (fun r => ind r.1) = mean (KeyOnly.ideal Stock.key) fun key =>
    mean (lawWith (joint h G) (π.signers Q key (A key.pub)) (s, fun _ => none, t)) fun r =>
      mean (lawWith G (accepts call 55 key.pub.pk r.1.1.1 r.1.1.2) r.2.2.2) fun y => ind (y.1 ∧ KeyTest key.2 ∧ ∀ w, r.1.1.1 ∉ r.1.2 w) := by
  rw [gameBy, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  rw [mean_lawWith_seq, mean_aside, mean_lawWith_serve, joint_eq]
  simp only [mean_lawWith_seq, mean_lawWith_pure]

/-- The hash as a fixed function. -/
def byH (H : Bytes → Out) (z : Bytes) (_ : Unit) : PMF (Out × Unit) := .pure (H z, ())
theorem leftNormal : LeftNormal := fun T D C g π Q A H => by
  rw [fixed_eq_lawWith, ← mean_ind_true, mean_map, gameIdeal_eq]
  refine (game_law π Q _ (byH H) _ A ()).trans_le (mean_mono _ fun key _ => ?_)
  have last (pk msg sg) (φ : Prop → Prop) : mean (lawWith (byH H) (accepts call 55 pk msg sg) ()) (fun y => ind (φ y.1)) =
      ind (φ (acc H pk msg sg)) := by
    have := congrArg (mean · fun y => ind (φ y)) ((fixed_eq_lawWith _ _).symm.trans (fixed_accepts (g := H) (h := call) (f := H) (fun _ => rfl) pk msg sg))
    simp only [mean_map, mean_pure] at this
    exact this
  refine (mean_congr _ fun r _ => last _ _ _ fun y => y ∧ KeyTest key.2 ∧ ∀ w, r.1.1.1 ∉ r.1.2 w).trans_le ?_
  split_ifs with k
  swap
  · simp [k, ind, mean_const]
  let J := under (joint (keyed (ideal D C)) (byH H)) (keeps (V' := Plan.Own.Val π) fun z : π.Own => Team.Own.law _ z.2)
  have low : MoulinCores.Sim (fun (a : Common.Tab (Plan.Own.Val π) × Plan.Moves T × Common.Tab (fun _ : Pos T => Val T) × Unit) (b : Plan.Moves T × Common.Tab π.ZV) =>
      a.2.1 = b.1 ∧ (∀ z, b.2 (.inl z) = a.2.2.1 z) ∧ ∀ z, b.2 (.inr z) = a.1 z) J (under (ro π.ν) (π.low C H π.atPos)) := by
    rintro ((z | x) | z) ⟨To, s, Tp, ⟨⟩⟩ ⟨s', Tb⟩ ⟨e, a, b⟩ <;> dsimp only at e a b <;> subst e
    · erw [show J (.inl (.inl z)) (To, s, Tp, ()) = _ from keeps_inl ..]
      simp only [joint, byH, under, Plan.low, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl, a, b⟩
    · erw [show J (.inl (.inr x)) (To, s, Tp, ()) = _ from keeps_inl ..]
      simp only [joint, PMF.map_comp]
      refine Coupled.map ((Cells.embed' π.ν Sum.inl Sum.inl_injective _ a).mono (fun r r' d => ?_) le_rfl le_rfl)
      exact ⟨(congrArg Prod.fst d.1).symm, (congrArg Prod.snd d.1).symm, d.2.1, fun z => (d.2.2 _ (by nofun)).trans (b z)⟩
    · have := Cells.embed' π.ν Sum.inr Sum.inr_injective (call z) b
      rw [via_call, lawWith_call] at this
      erw [show J (.inr z) (To, s, Tp, ()) = _ from keeps_inr ..]
      simp only [under, Plan.low, lawWith_map, PMF.map_comp]
      exact Coupled.map (this.mono (fun r r' d => ⟨d.1.symm, rfl, fun z => (d.2.2 _ (by nofun)).trans (a z), d.2.1⟩) le_rfl le_rfl)
  have top : MoulinCores.Sim (fun (a : ((w : Serving D g) → π.Held w) × _) (b : π.Left × Common.Tab π.ZV) =>
      a.1 = b.1.1 ∧ a.2.2.1 = b.1.2.1 ∧ (∀ z, b.2 (.inl z) = a.2.2.2.1 z) ∧ ∀ z, b.2 (.inr z) = a.2.1 z)
      (under J (π.honest Q key)) (under (ro π.ν) (π.left C Q key H π.plainly)) := by
    rintro c ⟨u, t⟩ ⟨⟨u', s, S⟩, Tb⟩ ⟨e, a⟩
    dsimp only at e a
    subst e
    simp only [under, Plan.left, lawWith_map, lawWith_serve, PMF.map_comp]
    refine Coupled.map ((low.run (π.honest Q key c u) (s := t) (t := (s, Tb)) a).mono (fun r r' d => ?_) le_rfl le_rfl)
    exact ⟨congrArg Prod.fst d.1, congrArg Prod.snd d.1, d.2⟩
  rw [Plan.signers, Plan.onLeft]
  generalize (A key.pub).serve (π.gates Q (π.forms.of key.2) key.pub) {} = B
  rw [mean_aside, mean_lawWith_seq, mean_lawWith_serve, ← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map, mean_lawWith_map, mean_lawWith_serve]
  refine Cells.mean_le (top.run _ (s := (π.first key.pub, fun _ => none, (({}, {}), 0), fun _ => none, ()))
    (t := ((π.first key.pub, (({}, {}), 0), ∅), fun _ => none)) ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩) rfl rfl
    (fun _ => mean_le_one _ fun _ => ind_le_one _) fun a b e => le_of_eq ?_
  simp only [mean_lawWith_pure, Plan.win, k, true_and, e.1, e.2.1]

end KeyMoves.OnEngine
