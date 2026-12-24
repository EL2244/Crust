import Flurry.Proof.RedrawBase
import Flurry.Proof.LineProof
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
import Common.Laws
/-! # The hooks of the two games, compared in the mean over the secrets that wait -/
noncomputable section
open Common
namespace Flurry.Redraw
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type} {A : Mat} {g : (z : Bytes ⊕ Own G) → Plain G z} {Pre : Cond}

abbrev left (A : Mat) : MidCode G := guard (opened A True)
abbrev right (A : Mat) : MidCode G := guard (sampled A false)

/-! ## The parts that the two games share -/
theorem blind_H (x : GIn G) : Blind ((left A).callG x) := fun K f => by
  show _ <$> readWhole x K.toKept = _ <$> _ <$> readWhole x K.toKept
  rw [Functor.map_map]
  exact congrArg (· <$> _) (funext fun v => by cases mark x v <;> rfl)
theorem sure_fips (y : Bytes) : Sure ((left (G := G) A).callH y) := fun K f => by
  show _ <$> fipsCall y = _ <$> _ <$> fipsCall y
  rw [Functor.map_map]; rfl
theorem blind_pads (S st sd d) : Blind ((left (G := G) A).pads S st sd d) :=
  .each fun _ => .ite _ ((blind_H _).bind fun _ => (Blind.test _).bind fun _ => .pure _) (.pure _)
theorem blind_turns (k : Key G) : Blind ((left A).turns k) := (blind_H _).map _
theorem blind_spins (ct : Request G) : Blind ((left A).spins ct) := (blind_H _).map _
theorem sure_mu (pk msg : Bytes) : Sure (muOf (left (G := G) A).callH pk msg) :=
  (sure_fips _).bind fun _ => (sure_fips _).bind fun _ => .pure _
theorem blind_byPair (m : Mem G) (i j x) : Blind (byPair m i j x) := .up _
theorem blind_base (m : Mem G) (k r sum) : Blind (baseOf m k r sum) :=
  Blind.bind (.each fun _ => .ite _ (.up _) (.pure _)) fun _ => .pure _
theorem blind_points (m : Mem G) (grp i d) : Blind (pointsOf m grp i d) :=
  Blind.bind (.each fun _ => .ite _ (.up _) (.up _)) fun _ => (Blind.modify _ fun _ _ => rfl).bind fun _ => .pure _
theorem blind_keep (m : Mem G) (κ k r w sum) : Blind ((left A).keep m κ k r w sum) :=
  (blind_base _ _ _ _).bind fun _ => (Blind.modify _ fun _ _ => rfl).bind fun _ => blind_byPair _ _ _ _
theorem blind_enter (m : Mem G) (κ k r w sum v) : Blind ((left A).enter m κ k r w sum v) :=
  (Blind.test _).bind fun _ => Blind.bind ((blind_base _ _ _ _).bind fun _ => .get (fun _ _ => rfl) fun _ =>
    (blind_byPair _ _ _ _).bind fun _ => (Blind.test _).bind fun _ => (Blind.modify _ fun _ _ => rfl).bind fun _ => .up _)
    fun _ => (Blind.test _).bind fun _ => .pure _
theorem blind_give (m : Mem G) (k j x) : Blind ((left A).give m k j x) := blind_byPair _ _ _ _
theorem blind_checks (m : Mem G) (k tag) : Blind ((left A).checks m k tag) :=
  .each fun _ => .ite _ (((blind_byPair _ _ _ _).bind fun _ => .pure _).bind fun _ => .pure _) (.pure _)
theorem blind_takes (m : Mem G) (k nu J γ tag) : Blind ((left A).takes m k nu J γ tag) :=
  .each fun _ => .ite _ (((blind_byPair _ _ _ _).bind fun _ => .pure _).bind fun _ => .pure _) (.pure _)
theorem sure_reading (W rho) (f : Forgery G) : Sure (reading (α := Prop) (left A) A W rho f) := by
  have d (k : PK) (msg : Bytes) : Sure (digest (left (G := G) A).callH k msg) :=
    (sure_fips _).bind fun _ => (sure_fips _).bind fun _ => .pure _
  have r (k : PK) (msg : Bytes) (s : Sig) : Sure (recompute (left (G := G) A).callH k msg s) :=
    (d _ _).bind fun _ => (sure_fips _).bind fun _ => .pure _
  exact ((r _ _ _).bind fun ⟨_, _, _⟩ => (sure_fips _).bind fun _ => .pure _).bind fun _ => (r _ _ _).bind fun _ => .pure _

/-! ## The parts that differ -/
theorem mean_shift (v : Cover) (F : Dig × Cover → ℝ≥0∞) :
    mean (unif (Dig × Cover)) (fun o => F (o.1, v + o.2)) = mean (unif _) F := by
  have := unif_map_equiv ((Equiv.refl Dig).prodCongr (Equiv.addLeft v)) id
  rw [id_map] at this
  conv_rhs => rw [this]
  exact (mean_map ..).symm
/-- The secret is drawn behind a uniform pad, so it may wait. -/
theorem shut_cmp (m : Mem G) (l : PMF Pair) (v : Pair → Cover) :
    Cmp g Pre (up (sample l) >>= fun x => shutLate m x (v x)) shutBare
      fun a μ' x => a ≠ none ∧ ∃ μ, Pre μ x ∧ μ' = more μ m.next l := fun μ K hK F F' hF => by
  simp only [shutLate, shutBare, act_run_bind, up_run, bind_map_left, modify_run, pure_bind, act_run_pure, fx_bind,
    fx_sample, fx_pure, mean_bind, mean_pure]
  have e (f : ℕ → Pair) (x : Pair) := mean_shift (v x) fun o => F (some o, setx { K with fresh := o.1 :: K.fresh } (update f m.next x))
  refine le_trans (le_of_eq ?_) (mean_mono _ fun o _ =>
    hF (some o) (more μ m.next l) { K with fresh := o.1 :: K.fresh } ⟨nofun, μ, hK, rfl⟩)
  simp only [more, mean_bind, mean_map]
  rw [mean_comm (unif _), mean_comm μ]
  refine mean_congr _ fun x _ => ?_
  rw [mean_comm (unif _)]
  exact mean_congr _ fun f _ => e f x
theorem offer_cmp (m : Mem G) (grp i) : Cmp g Pre ((left A).offer m grp i) ((right A).offer m grp i)
    fun _ μ' x => ∃ μ, Pre μ x ∧ μ' = more μ m.next G.piece := by
  show Cmp g Pre (up _ >>= fun x => shutLate m x _ >>= _) (shutBare >>= _) _
  rw [← LawfulMonad.bind_assoc]
  exact (shut_cmp m _ _).bind (fun sent => .blind ((blind_points _ _ _ _).bind fun _ => .pure _) fun _ _ _ h => h.2)
    fun _ _ h => h.2
theorem commit_cmp (m : Mem G) (k : Key G) : Cmp g Pre ((left A).commit m k) ((right A).commit m k)
    fun a μ' x => a ≠ none ∧ ∃ μ, Pre μ x ∧ μ' = more μ m.next k.row.nonce := shut_cmp m _ _
/-- The piece that waited is drawn at Open. -/
theorem open_cmp (m : Mem G) (o : ℕ) (k : Key G) (free : ∀ μ x, Pre μ x → Free μ o G.piece) :
    Cmp g Pre ((opened A True).open m o k) ((sampled A false).open m o k)
      fun a μ' x => a ≠ none ∧ ∃ μ y, Pre μ x ∧ μ' = μ.map (update · o y) := fun μ K hK F F' hF => by
  simp only [opened, redrawn, act_run_bind, up_run, bind_map_left, modify_run, pure_bind, act_run_pure, fx_bind,
    fx_sample, fx_pure, mean_bind, mean_pure]
  rw [(free μ _ hK).mean, mean_comm (unif Seed)]
  refine mean_mono _ fun y _ => ?_
  rw [mean_comm _ (unif Seed)]
  refine mean_mono _ fun sp _ => le_trans (le_of_eq ?_) (hF _ (μ.map (update · o y)) _ ⟨nofun, μ, y, hK, rfl⟩)
  simp only [mean_map, setx, update_self]; rfl
/-- The nonce that waited is drawn at Reveal. -/
theorem reveal_cmp (m : Mem G) (τ : ℕ) (k : Key G) (a ct) (free : ∀ μ x, Pre μ x → Free μ τ k.row.nonce) :
    Cmp g Pre ((opened A True).reveal m τ k a ct) ((sampled A false).reveal m τ k a ct)
      fun b μ' x' => b ≠ none ∧ ∃ μ x y, Pre μ x ∧ μ' = μ.map (update · τ y) ∧ x' = update x τ y := fun μ K hK F F' hF => by
  simp only [opened, redrawn, act_run_bind, up_run, bind_map_left, modify_run, pure_bind, act_run_pure, fx_bind,
    fx_sample, fx_pure, mean_bind, mean_pure]
  rw [(free μ _ hK).mean, mean_comm (unif Seed)]
  refine mean_mono _ fun y _ => ?_
  rw [mean_comm _ (unif Seed)]
  refine mean_mono _ fun sp _ => le_trans (le_of_eq ?_) (hF _ (μ.map (update · τ y)) _ ⟨nofun, μ, _, y, hK, rfl, rfl⟩)
  simp only [mean_map, setx, update_self]; rfl
/-- Answer reads the nonce of a bound token, which both sides hold. -/
theorem answer_cmp (m : Mem G) (τ : ℕ) (k a ct w c β) (same : ∀ μ x, Pre μ x → ∀ f ∈ μ.support, f τ = x τ) :
    Cmp g Pre ((left A).answer m τ k a ct w c β) ((left A).answer m τ k a ct w c β) fun _ => Pre := by
  refine .first (.each fun _ => .ite _ (blind_byPair _ _ _ _) (.pure _)) (fun v => .first ((Blind.up _).map _) (fun r => ?_)
    fun _ _ h => h) fun _ _ h => h
  intro μ K hK F F' hF
  simp only [act_run_bind, get_run, pure_bind, act_run_ite]
  split_ifs
  · simp only [act_run_pure, fx_pure, mean_pure]
    refine le_trans (le_of_eq (mean_congr _ fun f hf => ?_)) (hF _ μ K hK)
    simp only [setx, same μ _ hK f hf]; rfl
  · simp only [up_run, bind_map_left, set_run, pure_bind, act_run_pure, fx_bind, fx_sample, fx_pure,
      mean_bind, mean_pure]
    rw [mean_comm]
    refine mean_mono _ fun z _ => le_trans (le_of_eq (mean_congr _ fun f hf => ?_)) (hF _ μ _ hK)
    simp only [setx, same μ _ hK f hf]
end Flurry.Redraw
