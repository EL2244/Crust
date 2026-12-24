import Glaze.Game.Quantum.Proof.Sessions.TiedStays
import Glaze.Game.Proof.Sessions.Lift
import Common.Hops.Proof.LawVal
/-! # From random oracles to fixed functions, on both sides of the tie -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open scoped ENNReal

section General
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}
/-- A host and a second family of calls, as draws and calls, and under a fixed function. -/
def drawing (h : (x : Q) → σ → PMF (R x × σ)) : (c : Q ⊕ Z) → σ → Prog Z V (Two R V c × σ)
  | .inl x, s => sample (h x s)
  | .inr z, s => (·, s) <$> call z
def fixing (h : (x : Q) → σ → PMF (R x × σ)) (g : (z : Z) → V z) : (c : Q ⊕ Z) → σ → PMF (Two R V c × σ)
  | .inl x, s => h x s
  | .inr z, s => .pure (g z, s)
theorem fixed_hosted (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => rw [Prog.serve, ← Prog.bind_eq, KeyOnly.fixed_bind, lawWith]; simp only [ih]
theorem fixed_drawing (g : (z : Z) → V z) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    fixed g (p.serve (drawing h) s) = lawWith (fixing h g) p s := by
  rw [fixed_hosted]; congr 1; funext c s
  rcases c with x | z
  · exact KeyOnly.fixed_sample ..
  · rfl
theorem kept_drawing (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (T) :
    (lawWith h (p.serve (keeps ν) T) s).map (fun r => (r.1.1, r.2)) = lazy ν (p.serve (drawing h) s) T := by
  induction p generalizing s T with
  | ret a => exact PMF.pure_map ..
  | draw l k ih => simp only [Prog.serve, lawWith, lazy, PMF.map_bind, ih]
  | ask c k ih =>
    rcases c with x | z
    · exact (PMF.map_bind ..).trans (congrArg (h x s).bind (funext fun r => ih r.1 r.2 T))
    · change _ = lazy ν (.ask z fun v => (k v).serve (drawing h) s) T
      rw [Prog.serve, keeps, lazy]
      cases T z with
      | none => exact (PMF.map_bind ..).trans (congrArg (ν z).bind (funext fun v => ih v s _))
      | some v => exact ih v s T
theorem mean_aside (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ)
    (φ : α × σ → ℝ≥0∞) : mean (lawWith h (aside ν p) s) φ = mean (lazy ν (p.serve (drawing h) s) fun _ => none) φ := by
  rw [← kept_drawing, aside, mean_lawWith_map, mean_map]
theorem mean_lazy (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (φ : α → ℝ≥0∞) :
    mean (lazy ν p fun _ => none) φ = mean (lawWith (ro ν) p fun _ => none) fun r => φ r.1 := by rw [lazy_eq_lawWith, mean_map]; rfl
theorem mean_lazy_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (p' : Prog Z V β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g, mean (fixed g p) φ ≤ mean (fixed g p') φ') : mean (lazy ν p fun _ => none) φ ≤ mean (lazy ν p' fun _ => none) φ' :=
  averaged _ _ _ _ ν p p' φ φ' h
theorem mean_true (p : PMF Bool) : mean p (fun b => ind (b = true)) = p true := mean_ind_eq p true
end General

instance (z : Mine Γ) : Countable z.Ans := by cases z <;> infer_instance

/-! ## The left side -/
/-- The host of the last desk, on the private tables. -/
def lateHost (U : Finset (Party Γ.ρ)) : (x : Desk Γ) → Late Γ → Prog (Mine Γ) Mine.Ans (x.Ans × Late Γ)
  | .ask z, s => (·, s) <$> s.read z
  | .look z, s => (fun v => (v, s.looked z v)) <$> s.read z
  | .seal a, s => (fun x => (x.2, sealAt s a x)) <$> sample (Common.unif (Sown Γ))
  | .open a, s => pure ((s.sealed a).elim 0 (·.1), openAt s a)
  | .pair i l ct n, s => if i ∉ U ∧ l ∉ U ∧ i ≠ l then
      (fun r => (r.1, { s with masks := r.2 })) <$> cell s.masks (min i l, max i l, ct, n) (sample (Common.unif Response)) else pure (0, s)
  | .list a cm, s => pure ((), listAt s a cm)
theorem last_eq (U : Finset (Party Γ.ρ)) : last U = Game.on (V := Mine.Ans) Mine.law (pure ((), ({} : Late Γ))) (lateHost U)
    fun b s => pure (b && decide (¬ s.bad)) := by
  unfold last; congr 1
/-- The desk beside the hash as the function `g`. -/
def hashed (U : Finset (Party Γ.ρ)) (g : Bytes → Out) :
    (x : Desk Γ ⊕ Bytes) → Late Γ → Prog (Mine Γ) Mine.Ans (Two Desk.Ans (fun _ => Out) x × Late Γ)
  | .inl x, s => lateHost U x s
  | .inr x, s => pure (g x, s)
variable (F : Ctx Γ)
theorem fixed_read (D : Late Γ) (z : Ora Γ) : fixed F.M (D.read z) = .pure (rd F D.under z) := by
  cases z <;> simp only [Late.read, rd]
  · cases D.under _ _ <;> rfl
  · cases D.under _ _ <;> rfl
  all_goals rfl
theorem fixed_hashed : (fun x s => fixed F.M (hashed F.U.1 F.g x s)) = deskLaw F := by
  funext x s
  rcases x with (z | z | a | a | ⟨i, l, ct, n⟩ | ⟨a, cm⟩) | x <;> simp only [hashed, lateHost, deskLaw]
  · rw [KeyOnly.fixed_map, fixed_read, PMF.pure_map]
  · rw [KeyOnly.fixed_map, fixed_read, PMF.pure_map]
  · rw [KeyOnly.fixed_map, KeyOnly.fixed_sample]
  · rfl
  · split_ifs
    · rw [KeyOnly.fixed_map, cell]
      cases s.masks (min i l, max i l, ct, n)
      · simp only [Option.elim_none, KeyOnly.fixed_map, KeyOnly.fixed_sample, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun v => ?_); dsimp only [comp]; congr; exact Subsingleton.elim _ _
      · exact PMF.pure_map ..
    · rfl
  · rfl
  · rfl
/-- The verdicts at the end of a run. -/
def WinL (r : Forgery (types Γ) × Sess.Top Γ × LSt Γ) : Prop :=
  (acc F.g F.k.pk r.1.msg r.1.sig ∧ Sess.Unsigned F.k (r.1, r.2.1)) ∧ ¬ r.2.2.2.bad
def WinR (r : Forgery (types Γ) × Sess.Top Γ × RSt Γ) : Prop :=
  (acc F.g F.k.pk r.1.msg r.1.sig ∧ Sess.Unsigned F.k (r.1, r.2.1)) ∨ r.2.2.1.2.stop ≠ none
variable (B : Adversary (scheme Γ) (Forgery (types Γ))) (d : Deal Γ.ρ)
/-- The host of the game above the desk, and its run after the deal. -/
def overHost (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (x : Move (scheme Γ)) (s : Public × Sess.Top Γ × Sess.Real Γ) :
    Over Γ (x.Reply × Public × Sess.Top Γ × Sess.Real Γ) :=
  (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (ruling U Qa Qs s.1 x s.2.1).serve (parties U.1 s.1) s.2.2
def overRun (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public) (K : Sess.Keys Γ) : Over Γ Bool :=
  (B (Sess.given₀ U k d K)).serve (overHost U Qa Qs) (k, Sess.top₀ U k (d.estimate ∅), Sess.real₀ k d K) >>= fun r =>
    (fun ok => decide (ok ∧ Sess.Unsigned r.2.1 (r.1, r.2.2.1))) <$> accepts hash 55 r.2.1.pk r.1.msg r.1.sig
theorem desk_accepts (pk : PK) (m : Bytes) (σ : Sig) (D : Late Γ) :
    lawWith (deskLaw F) (accepts hash 55 pk m σ) D = .pure (acc F.g pk m σ, D) := by
  have e (x) (D : Late Γ) : lawWith (deskLaw F) (hash x) D = .pure (F.g x, D) := lawWith_call ..
  simp only [accepts, verify, recompute, digest, lawWith_seq, e, PMF.pure_bind, lawWith_pure, acc, muOf]
theorem left_fixed : mean (fixed F.M ((overRun B d F.U F.Qa F.Qs F.k F.K).serve (hashed F.U.1 F.g) {}))
    (fun r => ind (r.1 = true ∧ ¬ r.2.bad)) = mean (lawWith (leftMove F) (B (Sess.given₀ F.U F.k d F.K))
      (Sess.top₀ F.U F.k (d.estimate ∅), Sess.real₀ F.k d F.K, {})) fun r => ind (WinL F r) := by
  have e := lawWith_abs (h := leftMove F) (h' := under (deskLaw F) (overHost F.U F.Qa F.Qs))
    (fun s : Sess.Top Γ × LSt Γ => ((F.k, s.1, s.2.1), s.2.2)) (fun x s => by
      simp only [leftMove, leftIn, under, overHost, lawWith_map, PMF.map_comp]
      rw [lawWith_serve, PMF.map_comp]; rfl) (B (Sess.given₀ F.U F.k d F.K))
    (Sess.top₀ F.U F.k (d.estimate ∅), Sess.real₀ F.k d F.K, {})
  rw [fixed_hosted, fixed_hashed, overRun, mean_lawWith_seq, mean_lawWith_serve, ← e, mean_map]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_lawWith_map, desk_accepts, mean_pure]
  exact ind_congr (by simp only [decide_eq_true_eq, WinL])
variable (n : Numbers) (U : PieceSet Γ.ρ)
/-- The left run, with the hash as the calls that are left. -/
def leftAll : P (Bool × Late Γ × Tab (Mine.Ans (Γ := Γ))) :=
  (sample (Common.unif (Rho × Mat)) >>= fun a => sample (Sess.dealing Γ) >>= fun d => sample (Common.unif (Sess.Keys Γ)) >>= fun K =>
    overRun B d U n.Qa n.Qs (Sess.keyOf d a).pub K).serve (drawing (under (ro Mine.law) (lateHost U.1))) ({}, fun _ => none)
theorem left_lazy : ENNReal.ofReal ((last U.1).chance ((above n U).run B)) =
    mean (lazy (fun _ => Common.unif Out) (leftAll B n U) fun _ => none) fun r => ind (r.1 = true ∧ ¬ r.2.1.bad) := by
  rw [last_eq, Hop.chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_true, mean_lazy, leftAll, ← mean_aside]
  simp only [Hop.play, pure_bind, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_serve, Bool.and_eq_true, decide_eq_true_eq]
  rfl
theorem left_under_hash (g : Bytes → Out) : mean (fixed g (leftAll B n U)) (fun r => ind (r.1 = true ∧ ¬ r.2.1.bad)) =
    Sess.overKeys fun d a K => mean (lazy Mine.law ((overRun B d U n.Qa n.Qs (Sess.keyOf d a).pub K).serve (hashed U.1 g) {}) fun _ => none)
      fun r => ind (r.1 = true ∧ ¬ r.2.bad) := by
  have e : fixing (V := fun _ => Out) (under (ro Mine.law) (lateHost U.1)) g = under (ro Mine.law) (hashed U.1 g) := by
    funext c s
    rcases c with x | x
    · rfl
    · simp only [fixing, under, hashed, lawWith_pure, PMF.pure_map]
  rw [leftAll, fixed_drawing, e]
  simp only [mean_lawWith_sample_seq, mean_lazy, mean_lawWith_serve]
  rfl

/-! ## The right side -/
/-- The translator around the adversary, with its private calls open. -/
def belowRun (U : Finset (Party Γ.ρ)) (i : Handed Γ) : Below Γ (Forgery (types Γ)) :=
  ((fun ct => (i, ({ key := i.1.1, pair l j := (i.2 l).elim 0 (·.2.2.pair j), spare := ct } : Notes Γ))) <$>
    theirs (.content 0 0 0 [] (fun _ => none) 0)) >>= fun y => (B y.1).serve (translating U) y.2 >>= fun r => pure r.1
/-- The right run with its verdict. -/
def rightAll : Sess.OnHashes Γ Prop := Sess.watchedRun n U ((translator U.1 _).run B) >>= fun r =>
  accepts (M := Sess.OnHashes Γ) (world Γ).hash 55 r.2.2.pk r.1.1.msg r.1.1.sig >>= fun ok =>
    pure ((ok ∧ Sess.Unsigned r.2.2 r.1) ∨ r.2.1.stop ≠ none)
theorem right_lazy : ended n U ((translator U.1 _).run B) =
    (mean (lazy (fun _ => Common.unif Out) (aside Ora.law (rightAll B n U)) fun _ => none) ind).toReal := by
  rw [← Sess.lazy_laws, mean_ind_true, ← Env.law_random, ← Sess.env_world]; rfl
theorem right_under_hash (g : Bytes → Out) : mean (fixed g (aside Ora.law (rightAll B n U))) ind =
    Sess.overKeys fun d a K => let k := (Sess.keyOf d a).pub
      mean (lazy Mine.law ((belowRun B U.1 (Sess.given₀ U k d K)).serve
        (drawing (under (under (tabled g) (watched U k)) (ruling U n.Qa n.Qs k)))
        (Sess.top₀ U k (d.estimate ∅), (Sess.real₀ k d K, Sess.watch₀ U K), fun _ => none)) fun _ => none)
      fun r => ind ((acc g k.pk r.1.msg r.1.sig ∧ Sess.Unsigned k (r.1, r.2.1)) ∨ r.2.2.1.2.stop ≠ none) := by
  rw [aside, KeyOnly.fixed_map, Sess.fixed_kept, mean_map, rightAll, mean_lawWith_seq]
  have e (r : Sess.Result Γ × Sess.Watch Γ × Public) (t : Sess.Table Γ) : mean (lawWith (tabled g)
      (accepts (M := Sess.OnHashes Γ) (world Γ).hash 55 r.2.2.pk r.1.1.msg r.1.1.sig >>= fun ok =>
        pure ((ok ∧ Sess.Unsigned r.2.2 r.1) ∨ r.2.1.stop ≠ none)) t) (fun a => ind a.1) =
      ind ((acc g r.2.2.pk r.1.1.msg r.1.1.sig ∧ Sess.Unsigned r.2.2 r.1) ∨ r.2.1.stop ≠ none) := by
    rw [mean_lawWith_seq, Sess.tabled_accepts, mean_pure, mean_lawWith_pure]
  simp only [e, Sess.watchedRun, mean_lawWith_sample_seq, ← mean_aside]
  simp only [mean_lawWith_seq, mean_lawWith_pure, Sess.outer, mean_lawWith_serve]
  rfl
/-- A bound for each deal under fixed functions gives the claim. -/
theorem lift_tied (h : ∀ F : Ctx Γ, ∀ d, mean (lawWith (leftMove F) (B (Sess.given₀ F.U F.k d F.K))
      (Sess.top₀ F.U F.k (d.estimate ∅), Sess.real₀ F.k d F.K, {})) (fun r => ind (WinL F r)) ≤
    mean (lawWith (below F) (belowRun B F.U.1 (Sess.given₀ F.U F.k d F.K))
      (Sess.top₀ F.U F.k (d.estimate ∅), (Sess.real₀ F.k d F.K, Sess.watch₀ F.U F.K), fun _ => none)) fun r => ind (WinR F r)) :
    (last U.1).chance ((above n U).run B) ≤ ended n U ((translator U.1 _).run B) := by
  rw [right_lazy, ← ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ ind_le_one), left_lazy]
  refine mean_lazy_le _ _ _ _ _ fun g => ?_
  rw [left_under_hash, right_under_hash]
  refine mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun K _ => mean_lazy_le _ _ _ _ _ fun M => ?_
  let F : Ctx Γ := ⟨U, n.Qa, n.Qs, (Sess.keyOf d a).pub, K, g, M⟩
  have e : fixing (under (under (tabled g) (watched U F.k)) (ruling U n.Qa n.Qs F.k)) M = below F := by
    funext c s; rcases c with x | z <;> rfl
  refine (left_fixed F B d).trans_le ((h F d).trans_eq ?_)
  rw [fixed_drawing, e]; rfl

end Glaze.Game.Quantum.Sessions.Pairing
