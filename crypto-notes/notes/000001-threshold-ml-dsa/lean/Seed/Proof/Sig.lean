import Seed.Statement.Sig
import Seed.Proof.SessionHashedTree
/-! # Coins that enter through a keyed hash -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed
open Classical Common
theorem Tree.chance_run {Ω Q α σ : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → σ → R x × σ)
    (s₀ : σ) (𝒜 : Prog Q R α) (E : α → Ω → σ → Prop) : chance h s₀ 𝒜 E =
      (Tree.prob (fun ω xs x => (h ω x (Tree.run (h ω) s₀ xs)).1) 𝒜 fun a ω xs =>
        E a ω (Tree.run (h ω) s₀ xs)).toReal := by
  unfold chance
  rw [PMF.bind_apply, Tree.toReal_unif _ fun _ => PMF.apply_ne_top _ _, Tree.prob_toReal]
  exact Tree.mean_congr fun y => congrArg _ (Tree.law_before (fun x s => (h y x s).2) s₀ (fun s x => (h y x s).1)
    (fun a s => E a y s) 𝒜 [])

variable {Sd VK SK M Rn Sg Cs Kk : Type} [Fintype Sd] [Nonempty Sd] (core : Sig Sd VK SK M Cs Sg)
  (prf : Kk → VK × M × Rn → Cs) [Fintype Kk] [Nonempty Kk]
/-- The signer of the keyed scheme. -/
def Sig.signer (d : Kk × Sd) : (x : Option (M × Rn)) → List M → Sig.Reply VK Sg x × List M
  | none, log => ((core.keygen d.2).1, log)
  | some y, log => (core.sign (core.keygen d.2).2 y.1 (prf d.1 ((core.keygen d.2).1, y)), y.1 :: log)
theorem Sig.odds_toPrf (B : Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg))) :
    odds prf (fun _ => core.toPrf B) (fun b _ => b = true) = (core.keyed prf).euf B := by
  have e : (core.keyed prf).euf B = chance (core.signer prf) [] B fun o d log =>
      ∃ y ∈ o, core.verify (core.keygen d.2).1 y.1 y.2 ∧ y.1 ∉ log := by
    unfold Sig.euf
    congr 1
    funext d x log
    cases x <;> rfl
  have r : ∀ d xs, (Tree.run (fun x (u : List M × Unit) =>
      ((core.signer prf d x u.1).1, (core.signer prf d x u.1).2, ())) ([], ()) xs).1 =
      Tree.run (core.signer prf d) [] xs := fun d xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (fun l => (core.signer prf d x l).2) ih
  rw [e, Tree.chance_run]
  refine (Tree.chance_joined inferInstance (fun κ x (_ : Unit) => (prf κ x, ())) () (fun _ sd x (log : List M) =>
      match x with
      | none => pure ((core.keygen sd).1, log)
      | some y => (fun c => (core.sign (core.keygen sd).2 y.1 c, y.1 :: log)) <$> call ((core.keygen sd).1, y))
    (fun _ => [])
    (fun sd o => decide (∃ y ∈ o.1, core.verify (core.keygen sd).1 y.1 y.2 ∧ y.1 ∉ o.2))
    (fun d x u => ((core.signer prf d x u.1).1, (core.signer prf d x u.1).2, ())) (fun d x s t => ?_) B
    (core.toPrf B) (fun _ => rfl) fun b _ _ => b = true).trans ?_
  · cases x with
    | none => rfl
    | some y => rw [lawWith_map, lawWith_call, PMF.pure_map]; rfl
  · simp only [r, decide_eq_true_eq]
variable [Fintype VK] [Fintype M] [Fintype Rn] [Fintype Cs] [Nonempty Cs]
theorem Sig.keyedCoins : core.KeyedCoins prf := fun B => by
  rw [odds_toPrf, odds_toPrf, Sig.eufFresh]
  linarith [le_abs_self ((core.keyed prf).euf B - (core.keyed fun T : VK × M × Rn → Cs => T).euf B)]
theorem Tree.law_pure_host {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    (k : (x : Q) → σ → R x × σ) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (p.serve (fun x s => pure (k x s)) s) t = (lawWith (fun x s => .pure (k x s)) p s).map (·, t) := by
  induction p generalizing s with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw q f ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x f ih => exact (ih _ _).trans (by simp only [lawWith, PMF.pure_bind])
theorem Sig.odds_toGen {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] (sig : Sig Sd VK SK M Rn Sg) (g : Ξ → Sd)
    (B : Prog (Option (M × Rn)) (Sig.Reply VK Sg) (Option (M × Sg))) :
    odds (fun ξ _ => g ξ) (fun _ => Sig.toGen B sig) (fun b _ => b = true) = (sig.expanded g).euf B := by
  unfold odds Sig.euf chance Sig.toGen
  congr 3
  funext ξ
  let k : (x : Option (M × Rn)) → List M → Sig.Reply VK Sg x × List M := fun x log => match x with
    | none => ((sig.keygen (g ξ)).1, log)
    | some y => (sig.sign (sig.keygen (g ξ)).2 y.1 y.2, y.1 :: log)
  have e : (fun (x : Option (M × Rn)) (log : List M) => (match x with
      | none => pure ((sig.keygen (g ξ)).1, log)
      | some y => pure (sig.sign (sig.keygen (g ξ)).2 y.1 y.2, y.1 :: log) :
        Prog Unit (fun _ => Sd) (Sig.Reply VK Sg x × List M))) = fun x log => pure (k x log) := by
    funext x log; cases x <;> rfl
  rw [lawWith_call_seq, PMF.pure_bind, lawWith_seq]
  erw [e]
  rw [Tree.law_pure_host]
  simp only [lawWith_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def, decide_eq_true_eq]
  rfl
theorem Sig.shaped {Ξ : Type} [Fintype Ξ] [Nonempty Ξ] (g : Ξ → Kk × Sd) : core.Shaped prf g := fun B => by
  have a := Sig.keyedCoins core prf B
  have b := Sig.odds_toGen (core.keyed prf) g B
  have c : _ = (core.keyed prf).euf B := Sig.odds_toGen (core.keyed prf) id B
  unfold Sig.shapedBound
  rw [b, show (fun d (_ : Unit) => d) = fun (ξ : Kk × Sd) (_ : Unit) => id ξ from rfl, c]
  linarith [le_abs_self (((core.keyed prf).expanded g).euf B - (core.keyed prf).euf B)]
omit [Fintype VK] [Fintype M] [Fintype Rn] in
theorem Sig.labels (sig : Sig Sd VK SK M Rn Sg) (L : Type) : sig.Labels L := by
  refine ⟨fun l B => ?_, fun sig' l l' => ?_⟩
  · unfold Sig.euf chance Sig.unlabel
    congr 3
    funext sd
    rw [show ([] : List M) = id [] from rfl, Tree.law_via (fun x (log : List M) => match x with
      | none => (((sig.labelled l).keygen sd).1, log)
      | some y => ((sig.labelled l).sign ((sig.labelled l).keygen sd).2 y.1 y.2, y.1 :: log)) _ _ id fun x log => ?_]
    · simp only [PMF.map_comp, Function.comp_def, id]
      rfl
    · cases x with
      | none => rw [lawWith_map, lawWith_call, PMF.pure_map]; rfl
      | some y => exact lawWith_call ..
  · unfold Sig.meets share
    gcongr with d
    exact fun h => (Prod.mk.inj h).1
end Seed
