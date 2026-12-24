import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftSessionsMiddle
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftSessionsPlain` at the constants of ML-DSA-87.
/-! # Sessions under a shifted key: the simulator on plain draws is the simulator over the game on attempts -/
noncomputable section
namespace Glaze.Game.Generated.Waiting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Sess
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} (U : PieceSet Γ.ρ) (j : Party Γ.ρ) (g : Bytes → Out) (n : Numbers)

theorem secret_shift (d : Deal Γ.ρ) (w : Pair) : (shift d w).secret = d.secret - w := by
  simp only [Deal.secret, shift, update_self]; abel
theorem outer_pretending_from (Z : ℝ) (Qa Qs : ℕ) (k : Public) (B : Adversary (scheme Γ) α) (o : Deal Γ.ρ) (K : PairKeys Γ.ρ) (s : Sim Γ) :
    (·.1.1) <$> (Sess.outer U Qa Qs k B o K).serve (pretending U Z j o K) s = (·.1) <$> (B (given₀ U k o K)).serve
      (simulating U Z j Qa Qs k o K) (⟨(k, o.estimate ∅), U.1.toList.map .corrupt⟩, fun _ => {}, s) := by
  have := serve_abs (fun u : Sess.Top Γ × Sim Γ => (u.1.1, u.1.2, u.2)) (h' := simulating U Z j Qa Qs k o K)
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (ruling U Qa Qs k x u.1).serve (pretending U Z j o K) u.2)
    (fun x u => by rw [Functor.map_map]; exact ruling_pretending ..) (B (given₀ U k o K)) (top₀ U k (o.estimate ∅), s)
  rw [Sess.outer, serve_serve_pair, Functor.map_map]
  exact Eq.trans (by rw [Functor.map_map]) (congrArg ((·.1) <$> ·) this)
variable (d : Deal Γ.ρ) (a : Rho × Mat) (K : PairKeys Γ.ρ)
theorem mean_plain (B : Adversary (scheme Γ) (Forgery (types Γ))) (t) (φ : Forgery (types Γ) → Core U n.Z → ℝ≥0∞) :
    mean (lawWith (Common.under (coreAt U n.Z g n.counts d a) (simulating U n.Z j n.Qa n.Qs (keyOf d a).pub ((Γ.test U n.Z).seen d) K))
      (B (given₀ U (keyOf d a).pub ((Γ.test U n.Z).seen d) K))
      ((⟨((keyOf d a).pub, d.estimate ∅), U.1.toList.map .corrupt⟩, fun _ => {}, { table := t }), core₀ U n.Z)) (fun r => φ r.1 r.2.2) =
      mean (plainFrom U j g K d a n B t) fun r => φ r.1.1 r.2.2.1 := by
  have run := lawWith_abs (fun u : PlainSt U n.Z => (u.1.1, u.2.1)) (host_plain U n.Z j g n.counts d a K)
    (Sess.outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) (({ table := t }, {}), core₀ U n.Z, ())
  have top := congrArg (fun p => mean (lawWith (coreAt U n.Z g n.counts d a) p (core₀ U n.Z)) fun r => φ r.1 r.2)
    (outer_pretending_from U j n.Z n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K { table := t })
  simp only [mean_lawWith_map, mean_lawWith_serve] at top
  exact top.symm.trans ((congrArg (mean · _) run.symm).trans (mean_map ..))

/-- The game on attempts under a shifted key, under the function `g`. -/
def lateAt (x : Bytes ⊕ CoreCall (Γ.test U n.Z)) (s : Option Pair × Core U n.Z) :
    PMF (Two (fun _ => Out) (CoreReply (Γ.test U n.Z)) x × Option Pair × Core U n.Z) :=
  fixed (V := fun _ => Out) g (coreHost (Γ.test U n.Z) shift n.counts a (d, d.secret) x s)
theorem law_lifted (f : (x : Bytes ⊕ (Γ.test U n.Z).Call) → OnLate (Γ.test U n.Z) (Two (fun _ => Out) (Γ.test U n.Z).Reply x))
    (h1 : ∀ z, f (.inl z) = call (R := Two (fun _ => Out) (CoreReply (Γ.test U n.Z))) (.inl z))
    (h2 : ∀ c, f (.inr c) = call (R := Two (fun _ => Out) (CoreReply (Γ.test U n.Z))) (.inr (.inl c))) (p : OnCore U n.Z α) (w c) :
    lawWith (lateAt U g n d a) (p.via f) (some w, c) = (lawWith (coreAt U n.Z g n.counts (shift d w) a) p c).map fun r => (r.1, some w, r.2) := by
  rw [lawWith_via]
  refine (lawWith_abs (fun c => (some w, c)) (fun x c => ?_) p c).symm
  rcases x with x | x
  · rw [h1, lawWith_call, coreAt, Proof.under_hash, lateAt, coreHost, fixed_map, fixed_call, PMF.pure_map, PMF.pure_map]
  · rw [h2, lawWith_call, lateAt, coreHost, fixed_map, ← secret_shift]; rfl
variable (A : Shifter (scheme Γ) (Forgery (types Γ)))
theorem mean_simulate (φ : Bytes × Sig → Option Pair × Core U n.Z → ℝ≥0∞) (h0 : ∀ f, φ f (none, core₀ U n.Z) = 0) :
    mean (lawWith (lateAt U g n d a) (simulateLate n U j A a ((Γ.test U n.Z).seen d)) (none, core₀ U n.Z)) (fun r => φ r.1 r.2) =
      mean (Common.unif (PairKeys Γ.ρ)) fun K => prize (tabled g) (fun w B t => mean (plainFrom U j g K (shift d w) a n B t)
        fun r => φ (r.1.1.msg, r.1.1.sig) (some w, r.2.2.1)) (A (early U.1 U.1 (a, (Γ.test U n.Z).seen d, K))) fun _ => none := by
  rw [simulateLate, mean_lawWith_sample_seq]
  refine mean_congr _ fun K _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_serve]
  refine mean_host (Common.under (lateAt U g n d a) (simulatingLate n U j ((Γ.test U n.Z).seen d) K))
    (fun t : Sess.Table Γ => ((none, ⟨0, []⟩, fun _ => {}, { table := t }), none, core₀ U n.Z)) _
    (fun f _ => (mean_lawWith_pure _ _ (f.msg, f.sig) _).trans (h0 _)) (fun z t => ?_)
    (fun u => ⟨fun _ _ _ => PMF.pure_map .., fun _ => PMF.pure_map .., fun _ _ => PMF.pure_map ..⟩) (fun w k t => ?_) _ fun _ => none
  · rcases z with z | z
    · simp only [Common.under, simulatingLate, idle, simulating, via_map, via_call, lawWith_map, lawWith_call, lateAt, coreHost, fixed_map,
        fixed_call, PMF.pure_map, tabled]
      exact Eq.symm (PMF.pure_map ..)
    · simp only [Common.under, simulatingLate, idle, simulating, via_map, via_ora, lawWith_map, sim_ora g, PMF.map_comp]; rfl
  have start : lateAt U g n d a (.inr (.inr w)) (none, core₀ U n.Z) = .pure (some (keyOf (shift d w) a).pub, some w, core₀ U n.Z) := by
    rw [lateAt, coreHost, ← secret_shift]; rfl
  rw [Common.under, simulatingLate, lawWith_call_seq, start, PMF.pure_bind]
  refine (mean_map ..).trans ((mean_pure ..).trans ?_)
  refine (congrArg (mean · _) (law_after _ (Common.under (coreAt U n.Z g n.counts (shift d w) a)
    (simulating U n.Z j n.Qa n.Qs (keyOf (shift d w) a).pub ((Γ.test U n.Z).seen (shift d w)) K))
    (fun u => ((some ((keyOf (shift d w) a).pub, (Γ.test U n.Z).seen (shift d w)), u.1), some w, u.2))
    (fun y c => ?_) (fun _ _ => PMF.pure_map ..) _ (_, core₀ U n.Z))).trans ((mean_map ..).trans ?_)
  · simp only [Common.under, simulatingLate, lawWith_map]
    rw [law_lifted U g n d a _ (fun _ => rfl) fun _ => rfl]
    simp only [PMF.map_comp]; rfl
  simp only [mean_lawWith_pure]
  exact mean_plain U j g n (shift d w) a K (rest k) t fun f c => φ (f.msg, f.sig) (some w, c)
theorem mean_play (φ : (Bytes × Sig) × (Rho × Mat) × (Deal Γ.ρ × Pair) × Option Pair × Core U n.Z → ℝ≥0∞)
    (h0 : ∀ f a d, φ (f, a, d, none, core₀ U n.Z) = 0) :
    mean (fixed (V := fun _ => Out) g (playLate (Γ.test U n.Z) shift n.counts (keyed Γ.ρ) (simulateLate n U j A))) φ =
      mean (Common.unif (Rho × Mat)) fun a => mean (deal Γ.ρ) fun d => mean (Common.unif (PairKeys Γ.ρ)) fun K =>
        prize (tabled g) (fun w B t => mean (plainFrom U j g K (shift d w) a n B t)
          fun r => φ ((r.1.1.msg, r.1.1.sig), a, (d, d.secret), some w, r.2.2.1)) (A (early U.1 U.1 (a, (Γ.test U n.Z).seen d, K))) fun _ => none := by
  simp only [playLate, fixed_bind, fixed_sample, fixed_pure, keyed, mean_bind, mean_map, mean_pure, fixed_lawWith]
  exact mean_congr _ fun a _ => mean_congr _ fun d _ =>
    mean_simulate U j g n d a A (fun f s => φ (f, a, (d, d.secret), s)) fun _ => h0 ..

variable (pass : Deal Γ.ρ → Prop)
/-- The two games on attempts, as programs. -/
def forgingLate : P Prop := playLate (Γ.test U n.Z) shift n.counts (keyed Γ.ρ) (simulateLate n U j A) >>= fun r =>
  r.2.2.2.1.elim (pure False) fun w => accepts call 75 (Key.pub (r.2.1, r.2.2.1.2 - w)).pk r.1.1 r.1.2 >>= fun ok =>
    pure (ok ∧ r.1.1 ∉ r.2.2.2.2.2 ∧ pass r.2.2.1.1)
def failingLate : P Prop := playLate (Γ.test U n.Z) shift n.counts (keyed Γ.ρ) (simulateLate n U j A) >>= fun r =>
  pure (Failed r.2.2.2.2 ∧ pass r.2.2.1.1)
theorem forgery_eq : forgeryLate (Γ.test U n.Z) shift n.counts (keyed Γ.ρ) (pass ·.1) (simulateLate n U j A) =
    Pr (forgingLate U j n A pass) := rfl
theorem failed_eq : failedLate (Γ.test U n.Z) shift n.counts (keyed Γ.ρ) (pass ·.1) (simulateLate n U j A) =
    Pr (failingLate U j n A pass) := rfl
/-- The chance of an event of the simulator on plain draws. -/
def plainLate (E : Public → Forgery (types Γ) → Core U n.Z → Prop) : ℝ≥0∞ :=
  mean (Common.unif (Rho × Mat)) fun a => mean (deal Γ.ρ) fun d => mean (Common.unif (PairKeys Γ.ρ)) fun K =>
    prize (tabled g) (fun w B t => mean (plainFrom U j g K (shift d w) a n B t)
      fun r => ind (E (keyOf (shift d w) a).pub r.1.1 r.2.2.1 ∧ pass d)) (A (early U.1 U.1 (a, (Γ.test U n.Z).seen d, K))) fun _ => none
theorem fixed_forging : fixed (V := fun _ => Out) g (forgingLate U j n A pass) True = plainLate U j g n A pass (CoreWin U g) := by
  rw [forgingLate, fixed_bind, ← mean_ind_true, mean_bind, mean_play U j g n A _ fun _ _ _ => (mean_pure ..).trans ind_false]
  simp only [plainLate, Option.elim_some, fixed_bind, fixed_accepts (fixed_call g), fixed_pure, mean_bind, mean_pure, CoreWin, keyOf,
    secret_shift, and_assoc]
theorem fixed_failing : fixed (V := fun _ => Out) g (failingLate U j n A pass) True = plainLate U j g n A pass fun _ _ => Failed := by
  rw [failingLate, fixed_bind, ← mean_ind_true, mean_bind,
    mean_play U j g n A _ fun _ _ _ => (mean_pure ..).trans (ind_neg fun ⟨⟨_, _, e, _⟩, _⟩ => nomatch e)]
  simp only [plainLate, fixed_pure, mean_pure]

end Glaze.Game.Generated.Waiting
