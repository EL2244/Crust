import Sylvanite.Proof.Math.Quantum.ExpDen
import Sylvanite.Proof.Math.Quantum.SeekLazy
/-! The searches have the same value whether typed queries are read lazily or in full. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Final Model Scheme
open Sylvanite.Comp hiding pure

theorem stopAt_mark {X α : Type} {RX : X → Type} {w : X → ℕ} {f : ∀ x, Option (RX x)} (b : X → Bool)
    (h : ∀ x r, f x = some r → w x = 0) (c : Comp X RX α) (n) :
    Option.map Prod.fst <$> stopAt (fun x => w x.1) (c.subst (marked₂ f b)) n =
      (stopAt w c n).subst (marked₂ f b) := by
  induction c generalizing n with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun a => ih a n)
  | query x k ih =>
    rw [subst_query, marked₂]
    cases e : f x with
    | some r =>
      rw [stopAt.eq_def _ (.query x k)]
      dsimp only
      rw [if_pos (h x r e), subst_query, marked₂, e]
      exact ih r n
    | none =>
      show _ <$> stopAt _ (.query (x, b x) _) n = _
      rw [stopAt.eq_def, stopAt.eq_def _ (.query x k)]
      dsimp only
      split_ifs
      · rw [subst_query, marked₂, e]; exact congrArg (Comp.query _) (funext fun r => ih r n)
      · cases n
        · rfl
        · dsimp only
          rw [subst_query, marked₂, e]; exact congrArg (Comp.query _) (funext fun r => ih r _)

namespace Final.QPrf
open Suite.QPrf
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  {E : (C.suite N).cl.Thin} {u : ℕ} {M : Reg Bytes} {α : Type} (d : (C.suite N).ServerKey)

/-- Answers the reads of strings from `O`. -/
noncomputable def fixedE (O : Bytes → Block) :
    ∀ x : EX T E u M, EM T E u M (SumR MOpR (SumR (OutR C N u) fun _ => (C.suite N).P.F) x)
  | .inr (.inl (.inl b)) => .pure (O b)
  | x => ask x

theorem val_fixedE (O τ G) (c : EM T E u M Bool) :
    MProg.val (c.subst (fixedE T O)) (joinH O τ) G = c.val (joinH O τ) G := by
  refine wp_subst_sim (X'' := Unit) (RX'' := fun _ => Unit) _ _ _ (fun x t f ψ => ?_) c _ _ _
  rcases x with o | (b | x) | q
  case inr.inl.inl => simp [fixedE, krausM, wp_map, wp_coin, joinH]; exact (ex_pure (O b, t.2) fun a => f (a.1, t) ψ).symm
  all_goals exact congrArg (wp · f ψ) (sim_ask ..)

variable {ρ ρ' : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {O : Bytes → Block} {okCl okPk shut} {H H' : ∀ q, TR C N q} (z : ProgAlike T.W okCl okPk shut H H')
  (hs : ∀ q, shut q → E.src q = none)
  (aux : ∀ st π, okCl π → (E.aux st π).subst
      (fun q => (.pure (H (.inr (.inl (.inr (.inl q))))) : Comp E.T (fun _ => E.D) _)) =
    (E.aux st π).subst fun q => .pure (H' (.inr (.inl (.inr (.inl q))))))
  (hρ : ∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q)))
  (hρ' : ∀ q, (liftR (ρ' q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H' (.inr q)))

include hρ in
theorem strs_fixed (q) : (strs (u := u) (M := M) T E (ρ q)).subst (fixedE T O) = .pure (H (.inr q)) := by
  have := congrArg (Comp.subst fun _ : E.T => (.pure (Classical.arbitrary _) : EM T E u M E.D)) (hρ q)
  rw [liftR, subst_subst, subst_subst] at this
  rw [strs, subst_subst]
  exact this

open Classical in
/-- The reads that are answered from `H`. -/
noncomputable def shutW (shut : N.cl.Q → Prop) (H : ∀ q, TR C N q) : ∀ x : WF C N u M, Option (WFR x)
  | .inl (_, .inl (.inr q)) => if Shut shut q then some (H q) else none
  | _ => none

/-- The calls on which both ways of reading agree. -/
def CommonW (okCl : N.cl.Proof → Prop) (H H' : ∀ q, TR C N q) : WF C N u M → Prop
  | .inl (_, .inl (.inr q)) => H q = H' q
  | .inl (_, .inr v) => okCl v.2
  | _ => True

theorem shutW_some {x : WF C N u M} {r} (e : shutW shut H x = some r) : ∃ s q, Shut shut q ∧
    (⟨x, r⟩ : Σ x, WFR x) = ⟨.inl (s, .inl (.inr q)), H q⟩ := by
  rcases x with ⟨s, (_ | q) | _⟩ | _ <;> simp only [shutW] at e
  any_goals cases e
  split_ifs at e with a; cases e
  exact ⟨s, q, a, rfl⟩

open Classical in
theorem wire_concur (K) (i : Fin u) : Concur shut H H' (okV okCl)
    (fun _ r s => Comp.pure (some (r, s)))
    (fun x s => (wireF (M := M) K i x s).subst (marked₂ (shutW shut H) fun _ => false))
    fun x s => (wireF K i x s).subst (marked₂ (shutW shut H') fun x => decide ¬ CommonW okCl H H' x) := by
  refine ⟨?_, fun q a => funext fun s => ?_, fun q a => funext fun s => ?_⟩
  · have m : ∀ x : WF C N u M, CommonW okCl H H' x → marked₂ (shutW shut H) (fun _ => false) x =
        marked₂ (shutW shut H') (fun x => decide ¬ CommonW okCl H H' x) x := fun x e => by
      have : shutW shut H x = shutW shut H' x := by
        rcases x with ⟨s, (_ | q) | _⟩ | _ <;> first | rfl | simp only [shutW, show H _ = H' _ from e]
      rw [marked₂, marked₂, this]; congr 3; exact (decide_eq_false (not_not_intro e)).symm
    rintro ((o | q) | v | y) e <;> funext s <;> simp only [wireF]
    · rw [subst_map, subst_map, subst_ask, subst_ask, m _ (by exact trivial)]
    · rw [subst_map, subst_map, subst_ask, subst_ask, m _ (by exact e)]
    · rw [subst_map, subst_map, subst_ask, subst_ask, m _ (by exact e)]
    · split_ifs
      · rfl
      · simp only [subst_map, subst_subst, subst_ask, m (.inr _) trivial]
  all_goals simp only [wireF, subst_map, subst_ask, marked₂, shutW, if_pos a]; rfl

include z hs aux hρ hρ'

theorem tryCheck_fixed (st K) {π : (C.suite N).cl.Proof} (h : okCl π) :
    (E.tryCheck (fun q => strs (u := u) (M := M) T E (ρ (.inl (.inr (.inl q))))) (peekT T E) (measT T E)
      st K π).subst (fixedE T O) =
    (E.tryCheck (fun q => strs T E (ρ' (.inl (.inr (.inl q))))) (peekT T E) (measT T E)
      st K π).subst (fixedE T O) := by
  classical
  simp only [ProofSys.Thin.tryCheck, Comp.subst_bind, Nizk.subst_simE]
  erw [simE_of_mark (c := N.cl.verify st K π)
    (f := fun q => if shut q then some (H (.inr (.inl (.inr (.inl q))))) else none)
    (f' := fun q => if shut q then some (H' (.inr (.inl (.inr (.inl q))))) else none)
    (b := fun q => decide (H (.inr (.inl (.inr (.inl q)))) ≠ H' (.inr (.inl (.inr (.inl q))))))
    (z.verify ⟨fun q e => by
      rw [marked₂, marked₂, e]; congr 3; exact (decide_eq_false (not_not_intro rfl)).symm,
      fun q e => by simp only [marked₂, if_pos e]; rfl,
      fun q e => by simp only [marked₂, if_pos e]; rfl⟩ st K π h) ?_ ?_ ?_]
  · congr 1; funext o
    rcases o with _ | ⟨_ | _, _⟩
    iterate 2 rfl
    have := congrArg (Comp.subst fun _ : E.T => (.pure (Classical.arbitrary _) : EM T E u M E.D))
      (aux st π h)
    rw [subst_subst, subst_subst] at this
    simp only [Comp.subst_bind, subst_subst, strs_fixed T hρ, strs_fixed T hρ']
    exact congrArg (· >>= _) this
  · intro q r s e
    split_ifs at e with a; cases e
    simp only [ProofSys.Thin.tryRead, hs q a, Option.elim, subst_map, strs_fixed T hρ]; rfl
  · intro q r s e
    split_ifs at e with a; cases e
    simp only [ProofSys.Thin.tryRead, hs q a, Option.elim, subst_map, strs_fixed T hρ']; rfl
  · intro q e
    have e : H _ = H' _ := not_not.1 (of_decide_eq_false e)
    funext s
    simp only [ProofSys.Thin.tryRead, subst_map]
    cases E.src q
    · simp only [Option.elim, subst_map, strs_fixed T hρ, strs_fixed T hρ', e]
    · rfl

omit z aux hρ' in
theorem readE_shut (K G s) {q} (a : Shut shut q) :
    (readE (u := u) (M := M) T E K G ρ s q).subst (fixedE T O) = .pure (H q) := by
  rcases q with _ | (q | q | q) | q
  case inr.inl.inr.inl =>
    simp only [readE, ProofSys.Thin.tryOwn, hs q a, Option.elim, subst_map, strs_fixed T hρ]; rfl
  case inr.inl.inr.inr => exact strs_fixed T hρ _
  all_goals exact a.elim

theorem execF_same (K G ctx) (i : Fin u) (x : WF C N u M) (e : CommonW okCl H H' x) (V) :
    (execF T E K G ρ ctx i x V).subst (fixedE T O) = (execF T E K G ρ' ctx i x V).subst (fixedE T O) := by
  rcases x with ⟨s, ((_ | _) | q) | v⟩ | y
  iterate 2 rfl
  · simp only [execF, subst_map]
    congr 1
    have e : H q = H' q := e
    rcases q with _ | (q | q | q) | q
    · rfl
    · simp only [readE, Comp.subst_bind]
      congr 1; funext o; cases o
      exacts [by simp only [Option.elim, strs_fixed T hρ, strs_fixed T hρ', e], rfl]
    · simp only [readE, ProofSys.Thin.tryOwn, subst_map]
      cases E.src q
      exacts [by simp only [Option.elim, subst_map, strs_fixed T hρ, strs_fixed T hρ', e], rfl]
    all_goals simp only [readE, strs_fixed T hρ, strs_fixed T hρ', e]
  · simp only [execF, subst_map]; rw [tryCheck_fixed T z hs aux hρ hρ' _ _ e]
  · cases y <;> rfl

theorem expS_fixed {J : Maker C N} {k} (hJ : J.Alike H H' k) {A : RestS T M α} (h : ∀ m, TameA shut H H' (A m)) (two n) [NeZero n] :
    (expG (u := u) T E ρ d J A two n k).subst (fixedE T O) =
      (expG T E ρ' d J A two n k).subst (fixedE T O) := by
  classical
  have v : ∀ {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)} {H : ∀ q, TR C N q},
      (∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (H (.inr q))) →
      (fun q => (via₂ (fun q => strs (u := u + 1) (M := M) T E (ρ q)) q).subst (fixedE T O)) =
        via₂ fun q => .pure (H (.inr q)) := fun e => funext fun q => by
    rcases q with q | q | q <;> exact strs_fixed T e _
  have w : ∀ {H : ∀ q, TR C N q} (x : WF C N (u + 1) M) r, shutW shut H x = some r → wStop T two x = 0 :=
    fun x r e => by
      obtain ⟨s, q, a, e⟩ := shutW_some e
      cases e
      cases two; swap; · rfl
      rcases q with _ | (q | q | q) | q <;> first | exact a.elim | rfl
  simp only [expG, amongS, Comp.subst_bind, subst_subst, v hρ, v hρ']
  rw [hJ.1]
  congr 1; funext l; congr 1; funext i
  rw [hJ.2]
  congr 1; funext ks; congr 1; funext m; congr 1
  rw [subst_sim, subst_sim]
  refine sim_of_mark (f := shutW shut H) (f' := shutW shut H')
    (b := fun x => decide ¬ CommonW okCl H H' x) ?_ (fun x r V e => ?_) (fun x r V e => ?_)
    (fun x e => funext fun V => execF_same T z hs aux hρ hρ' _ _ _ _ x
      (not_not.1 (of_decide_eq_false e)) V) _
  · rw [← stopAt_mark _ w, ← stopAt_mark _ w, Nizk.subst_simE, Nizk.subst_simE,
      (tame_advF T z d h _ _).simE (wire_concur _ i)]
  all_goals
    obtain ⟨s, q, a, e⟩ := shutW_some e
    cases e
    simp only [execF, subst_map]
  exacts [by rw [readE_shut T hs hρ _ _ _ a]; rfl, by rw [readE_shut T hs hρ' _ _ _ a]; rfl]

theorem val_expS_reads {J : Maker C N} {k} (hJ : J.Alike H H' k) {A : RestS T M α} (h : ∀ m, TameA shut H H' (A m)) (two n) [NeZero n] (τ G) :
    (expG (u := u) T E ρ d J A two n k).val (joinH O τ) G =
      (expG T E ρ' d J A two n k).val (joinH O τ) G := by
  rw [← val_fixedE, expS_fixed T d z hs aux hρ hρ' hJ h, val_fixedE]

end Final.QPrf
end Sylvanite
