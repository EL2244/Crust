import Block.Proof.Core.Plan
import Common.Tools.Prog
import Common.Hops.Proof.LawVia
import Moulin.Proof.CoverAlgebra
/-! # Tools for the steps of the core's proof -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {α β : Type} (O : Table) (Q : Caps)

/-! ## Programs at a fixed table -/
theorem fix_bind (p : Prog Oracle Oracle.Answer α) (f : α → Prog Oracle Oracle.Answer β) :
    fixed O (p >>= f) = (fixed O p).bind fun a => fixed O (f a) := Hop.fixed_bind O p f
theorem fix_map (f : α → β) (p : Prog Oracle Oracle.Answer α) : fixed O (f <$> p) = (fixed O p).map f := Hop.fixed_map O f p
theorem fix_pure (a : α) : fixed O (pure a : Prog Oracle Oracle.Answer α) = PMF.pure a := rfl
theorem fix_sample (p : PMF α) : fixed O (sample p : Prog Oracle Oracle.Answer α) = p := PMF.bind_pure p
theorem fix_call (z : Oracle) : fixed O (call z : Prog Oracle Oracle.Answer z.Answer) = PMF.pure (O z) := rfl
theorem fix_expandA (ρ : Rho) : fixed O (call (Oracle.expandA ρ) : Prog Oracle Oracle.Answer _) = PMF.pure (O (.expandA ρ)) := rfl
theorem fix_weights (a : Dig) (b : LateSeed) :
    fixed O (call (Oracle.weights a b) : Prog Oracle Oracle.Answer _) = PMF.pure (O (.weights a b)) := rfl
theorem fix_each {n : ℕ} (f : Fin n → Prog Oracle Oracle.Answer α) (v : Fin n → α) (h : ∀ i, fixed O (f i) = PMF.pure (v i)) :
    fixed O (each n f) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, fix_bind, h, PMF.pure_bind, fix_bind, ih _ (fun i => v i.succ) fun i => h _, PMF.pure_bind, fix_pure]
    exact congrArg _ (Fin.cons_self_tail v)
/-- The pick on a given matrix and `μ`. -/
theorem fix_pick (A : Mat) (mu : Bytes) (w : Digits) : fixed O (pick (call <| Oracle.hash ·) A mu w) =
    PMF.pure (let ct (j : Fin 16) := take 48 (O (.hash (hashPoint A mu w j))); let c (j : Fin 16) := sampleInBall (O (.hash (ct j)))
      (firstPassing c).map fun j => ⟨ranked A w j, ct j, c j⟩) := by
  rw [pick, fix_bind, fix_each O _ (fun j => take 48 (O (.hash (hashPoint A mu w j)))) fun j => by rw [fix_map, fix_call, PMF.pure_map],
    PMF.pure_bind, fix_bind, fix_each O _ (fun j => sampleInBall (O (.hash (take 48 (O (.hash (hashPoint A mu w j))))))) fun j => by
      rw [fix_map, fix_call, PMF.pure_map], PMF.pure_bind, fix_pure]
theorem fix_digest (pk : PK) (msg : Bytes) : fixed O (digest (call <| Oracle.hash ·) pk msg) =
    PMF.pure (take 64 (O (.hash (take 64 (O (.hash pk.encode)) ++ msg)))) := rfl
theorem fix_pickOn (key : Key) (msg : Bytes) (w : Digits) : fixed O (pickOn call key msg w) = PMF.pure (pickAt O key msg w) := by
  rw [pickOn, fix_bind, fix_call, PMF.pure_bind, fix_bind, fix_digest, PMF.pure_bind, fix_pick]; rfl

/-! ## The simulator's programs on the signer -/
/-- A program of the simulator, run on the signer with the key `s` from the state `σ`. -/
def srv (s : Pair) (p : Boxed α) (σ : MoulinTracked.Signer.State) : PMF (α × MoulinTracked.Signer.State) :=
  fixed O (p.serve (MoulinTracked.Signer.answer Q.signer s) σ)
variable (s : Pair) (σ : MoulinTracked.Signer.State)
theorem srv_pure (a : α) : srv O Q s (pure a) σ = PMF.pure (a, σ) := rfl
theorem srv_bind (p : Boxed α) (f : α → Boxed β) : srv O Q s (p >>= f) σ = (srv O Q s p σ).bind fun r => srv O Q s (f r.1) r.2 := by
  rw [srv, serve_seq, fix_bind]; rfl
theorem srv_map (f : α → β) (p : Boxed α) : srv O Q s (f <$> p) σ = (srv O Q s p σ).map fun r => (f r.1, r.2) := by
  rw [srv, serve_map, fix_map]; rfl
theorem srv_sample (p : PMF α) : srv O Q s (sample p) σ = p.map (·, σ) := by rw [srv, serve_sample, fix_map, fix_sample]
theorem srv_call (x : MoulinTracked.Signer.Call) : srv O Q s (call x) σ = fixed O (MoulinTracked.Signer.answer Q.signer s x σ) := by
  rw [srv, serve_call]
theorem srv_via (z : Oracle) : srv O Q s (viaBox z) σ = PMF.pure (O z, σ) := rfl
theorem srv_weights (a : Dig) (b : LateSeed) : srv O Q s (viaBox (.weights a b)) σ = PMF.pure (O (.weights a b), σ) := rfl
theorem srv_ite (c : Prop) [Decidable c] (p p' : Boxed α) :
    srv O Q s (if c then p else p') σ = if c then srv O Q s p σ else srv O Q s p' σ := by split <;> rfl
theorem srv_each {n : ℕ} (f : Fin n → Boxed α) (v : Fin n → α) (h : ∀ i, srv O Q s (f i) σ = PMF.pure (v i, σ)) :
    srv O Q s (each n f) σ = PMF.pure (v, σ) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, σ)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, srv_bind, h, PMF.pure_bind, srv_bind, ih _ (fun i => v i.succ) fun i => h _, PMF.pure_bind, srv_pure]
    exact congrArg (fun x => PMF.pure (x, σ)) (Fin.cons_self_tail v)
theorem srv_pickOn (key : Key) (msg : Bytes) (w : Digits) :
    srv O Q s (pickOn viaBox key msg w) σ = PMF.pure (pickAt O key msg w, σ) := by
  rw [pickOn, srv_bind, srv_via, PMF.pure_bind, srv_bind, digest, srv_bind, srv_via, PMF.pure_bind, srv_bind, srv_via, PMF.pure_bind,
    srv_pure, PMF.pure_bind, pick, srv_bind, srv_each O Q s σ _ _ fun j => by rw [srv_map, srv_via, PMF.pure_map], PMF.pure_bind,
    srv_bind, srv_each O Q s σ _ _ fun j => by rw [srv_map, srv_via, PMF.pure_map], PMF.pure_bind, srv_pure, pickAt]
theorem srv_checkValue (ok : Prop) : srv O Q s (checkValue ok) σ = (if ok then PMF.pure 0 else unif F).map (·, σ) := by
  unfold checkValue; split_ifs
  · rw [srv_pure, PMF.pure_map]
  · rw [srv_sample]
theorem both_eq (x : Call) (J : Joint) : both O Q x J =
    (srv O Q J.s (simulate Q x (J.p, J.n)) J.box).map fun r => (r.1.1, ⟨r.1.2.1, r.1.2.2, J.s, r.2⟩) := rfl

/-! ## Checks -/
theorem unif_F (a : F) : unif F a = unit := by
  rw [unif_apply, show Fintype.card F = Moulin.P ^ 3 from Cover.fieldSize, unit, Nat.cast_pow]
/-- A uniform check value cancels a named value with chance at most `names · P^-3`. -/
theorem mean_cancels (τ : Finset F) (G G' : F → ℝ≥0∞) (h : ∀ δ, G' δ ≤ 1) (h' : ∀ δ, G δ ≤ 1) :
    mean (unif F) (fun δ => if Cancels Q τ δ then G' δ else G δ) ≤ mean (unif F) G + Q.names * unit := by
  refine (mean_le_add_bad (unif F) (B := Cancels Q τ) (g' := G) (fun δ => by split_ifs; exacts [h δ, h' δ])
    fun δ _ n => by rw [if_neg n]).trans (add_le_add le_rfl ?_)
  by_cases c : #τ ≤ Q.names
  · refine (mean_ind_mono _ (E' := (· ∈ ((τ.image fun x => -x : Finset F) : Set F))) fun δ _ ⟨_, x, hx, e⟩ =>
      mem_coe.2 (mem_image.2 ⟨x, hx, neg_eq_of_add_eq_zero_right e⟩)).trans
      (mean_ind_mem_le _ (fun a => (unif_F a).le) _ Q.names ?_)
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast card_image_le.trans c
  · exact (mean_le _ fun δ _ => (ind_neg fun h => c h.1).le).trans zero_le
/-- An event that holds for one MAC key at most costs `P^-3`. -/
theorem mean_one_key (B : F → Prop) (one : ∀ a b, B a → B b → a = b) (G G' : F → ℝ≥0∞) (h : ∀ χ, G χ ≤ 1)
    (h' : ∀ χ, ¬ B χ → G χ ≤ G' χ) : mean (unif F) G ≤ mean (unif F) G' + unit := by
  refine (mean_le_add_bad (unif F) (B := B) h fun χ _ n => h' χ n).trans (add_le_add le_rfl ?_)
  refine (mean_ind_mem_le _ (fun a => (unif_F a).le) {a | B a} 1 ?_).trans (by simp)
  exact Set.encard_le_one_iff.2 fun a b ha hb => one a b ha hb

/-! ## Sums over all session names -/
/-- Two families that differ at `i` alone. -/
theorem tsum_le_of_at (i : ℕ) {f f' : ℕ → ℝ≥0∞} (h : ∀ j, j ≠ i → f' j = f j) {c d : ℝ≥0∞} (hi : f' i + c ≤ f i + d) :
    ∑' j, f' j + c ≤ ∑' j, f j + d := by
  have e (g : ℕ → ℝ≥0∞) : ∑' j, g j = g i + ∑' j, if j = i then 0 else g j := by convert ENNReal.tsum_eq_add_tsum_ite (f := g) i
  rw [e f', e f, tsum_congr (f := fun j => if j = i then 0 else f' j) (g := fun j => if j = i then 0 else f j) fun j => by
      split_ifs with e; exacts [rfl, h j e], add_right_comm, add_right_comm (f i)]
  exact add_le_add hi le_rfl

/-! ## Agreement -/
theorem _root_.Block.Keying.Same.rfl' (g) (x : Keying) : x.Same g x := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩; split <;> simp
theorem _root_.Block.Try.Same.rfl' (g) (x : Try) : x.Same g x := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩; split <;> simp
theorem Agree.rfl' (p : Public) (u : Secrets) : Agree p u u :=
  ⟨rfl, fun _ g _ => .rfl' g _, fun _ _ _ => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl' _ _⟩, fun _ _ _ => rfl⟩
theorem after_le_one {G : α × Public × Secrets → ℝ≥0∞} (h : Fair G) (ν sid r) : after O G ν sid r ≤ 1 := by
  unfold after; split_ifs; exacts [le_rfl, mean_le_one _ fun _ => h.le _]
/-- A bound against the mean over the noise holds against `after`. -/
theorem le_after {G : α × Public × Secrets → ℝ≥0∞} (h : Fair G) (ν sid) (r : α × Joint) :
    mean (unif (F × Noise)) (fun e => G (r.1, r.2.p, r.2.plus O e.1 (update ν sid e.2))) ≤ after O G ν sid r := by
  unfold after; split_ifs; exacts [mean_le_one _ fun _ => h.le _, le_rfl]
/-- A call that both sides refuse. -/
theorem couples_of_refused {x : Call} (J : Joint) (ν) {G : x.Reply × Public × Secrets → ℝ≥0∞} (h : Fair G) (a : x.Reply)
    (hr : ∀ u, real O Q x (J.p, u) = PMF.pure (a, J.p, u)) (hb : both O Q x J = PMF.pure (a, J)) :
    mean (unif (F × Noise)) (fun e => mean (real O Q x (J.p, J.plus O e.1 (update ν x.sid e.2))) G) ≤
      mean (both O Q x J) (after O G ν x.sid) + cost Q J.p x * unit := by
  simp only [hr, hb, mean_pure]
  exact (le_after O h ν x.sid (a, J)).trans le_self_add
end Block.Core
