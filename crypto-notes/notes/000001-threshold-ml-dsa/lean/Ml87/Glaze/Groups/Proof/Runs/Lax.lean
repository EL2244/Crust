import Ml87.Glaze.Groups.Proof.Honest.Forged
import Ml87.Glaze.Groups.Proof.Runs.Played
import Ml87.Glaze.Groups.Proof.Runs.Split
import Ml87.Glaze.Groups.Statement.Played
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Lax` for keys on small groups.
/-! # The joined form over the argument: the control that forges -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open Game.Witness (only_true)
variable {Γ : Setting} {J : Job Γ}

/-! ## A step reads the approval of its own run alone -/
section Steps
theorem map_elim {Q α β γ : Type} {R : Q → Type} {f : α → β} {o : Option γ} {n s} {n' : Prog Q R α} {s'} (h : n = f <$> n') (h' : ∀ x, s x = f <$> s' x) :
    o.elim n s = f <$> o.elim n' s' := by cases o; exacts [h, h' _]
variable {a a' : ℕ → Option Bytes} {run : ℕ} (h : a run = a' run)
include h
attribute [local irreducible] each steer rebound forMembers digest op in
theorem control_taking (k i) (x : In Γ) (l : Ledger Γ) : control k i run (.inr x) { l with approved := a } =
    (fun r => (r.1, { r.2 with approved := a })) <$> control k i run (.inr x) { l with approved := a' } := by
  cases x <;> simp only [control, h] <;>
    repeat' first
      | rfl | split | refine map_elim ?_ fun _ => ?_ | exact congrArg (· <$> _) (funext fun o => by cases o <;> rfl) | refine congrArg _ (funext fun _ => ?_)
      | simp only [map_bind, map_pure, Functor.map_map]
omit h in
/-- The state with the approvals `a`. -/
def taking (a : ℕ → Option Bytes) (s : State₂ Γ) : State₂ Γ := ((s.1.1, { s.1.2.1 with approved := a }, s.1.2.2), s.2)
theorem inner_taking (i marked) (x : In Γ) (s : State₂ Γ) :
    inner false i run marked (.inr x) (taking a s) = (fun r => (r.1, taking a r.2)) <$> inner false i run marked (.inr x) (taking a' s) := by
  simp only [inner, taking, control_taking h, serve_map, Functor.map_map]
omit h in
/-- A step of the pool, which reads no approval. -/
def pooled (i : Party Γ.ρ) (id : Sid) (x : In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) := (s.2 id).elim (pure (.inner .refused, s)) fun p => do
  let tr ← Common.take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
  (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr i x
omit h in
theorem pooled_taking (i id) (x : In₂ Γ) (s a) : pooled i id x (taking a s) = (fun r => (r.1, taking a r.2)) <$> pooled i id x s := by
  refine map_elim rfl fun p => ?_
  simp only [map_bind, Functor.map_map]
  exact congrArg _ (funext fun _ => congrArg (· <$> _) (funext fun o => by cases o <;> rfl))
theorem step_taking (i) (x : In₂ Γ) (s : State₂ Γ) :
    step₂ false i run (.inr x) (taking a s) = (fun r => (r.1, taking a r.2)) <$> step₂ false i run (.inr x) (taking a' s) := by
  have pool (id x a) := pooled_taking i id x s a
  simp only [pooled] at pool
  cases x <;> simp only [step₂, outer, pool]
  case list => split <;> simp only [via_map, via_call, via_pure, map_pure, inner_taking h, Functor.map_map] <;> rfl
  all_goals simp only [via_map, via_call, via_bind, inner_taking h, Functor.map_map, bind_map_left, map_bind]
  all_goals rfl
end Steps
/-- How the coordinator's acts reach the changed scheme. -/
def naming₃ (M : Bytes) : (x : Act (scheme₃ Γ (early Γ))) → Prog (Act (lax₃ Γ)) Act.Ans x.Ans
  | .oracle x => call (Q := Act (lax₃ Γ)) (.oracle x)
  | .net x => call (Q := Act (lax₃ Γ)) (.net x)
  | .round (.inl _) => pure fun _ => some (.inner .done, none)
  | .round (.inr x) => call (Q := Act (lax₃ Γ)) (.round (.inr (x, M)))
variable (G : Table₄ Γ) (bad : Party Γ.ρ → Prop)
abbrev true₃ (J : Job Γ) := direct (𝒮 := scheme₃ Γ (early Γ)) G bad ((scheme₃ Γ (early Γ)).step · 0) J.S
abbrev loose₃ (J : Job Γ) (x : Act (scheme₃ Γ (early Γ))) := lawWith (direct (𝒮 := lax₃ Γ) G bad ((lax₃ Γ).step · 0) J.S) (naming₃ J.M x)
/-- The same states, where the members on the right hold the approval of run 0. -/
def Named₃ (J : Job Γ) (w w' : Whole (scheme₃ Γ (early Γ))) : Prop :=
  w'.2 = w.2 ∧ ∀ i ∈ J.S, w'.1 i = (taking (update (fun _ => none) 0 (some J.M)) (w.1 i).1, (w.1 i).2)
theorem loose_cpl (x) (w w') (ok : Later (Sent₃ J) x) (e : Named₃ J w w') :
    Cpl (fun r r' => r.1 = r'.1 ∧ Named₃ J r.2 r'.2) (loose₃ G bad J x w) (true₃ G bad J x w') := by
  rcases x with y | y | _ | x
  · rw [loose₃, naming₃, lawWith_call]; exact Coupled.pure ⟨rfl, e⟩
  · rw [loose₃, naming₃, lawWith_call]
    simp only [direct, e.1]
    exact Coupled.map ((Cpl.self _).imp fun _ _ r => r.1 ▸ ⟨trivial, rfl, e.2⟩)
  · cases ok.2
  rw [loose₃, naming₃, lawWith_call]
  refine cpl_each₂ _ _ (fun _ => Named₃ J) (fun i w w' e => ?_) e
  unfold turnAt turn
  split_ifs with hi
  · rw [e.1, e.2 i hi, show desk (𝒮 := lax₃ Γ) G bad i = desk (𝒮 := scheme₃ Γ (early Γ)) G bad i from funext fun y => by cases y <;> rfl]
    have step : step₃ i 0 (.inr x) (taking (update (fun _ => none) 0 (some J.M)) (w.1 i).1, (w.1 i).2) =
        (fun r => (r.1, taking (update (fun _ => none) 0 (some J.M)) r.2.1, r.2.2)) <$> step₃ i 0 (.inr x) (taking (fun _ => some J.M) (w.1 i).1, (w.1 i).2) := by
      simp only [step₃, Sum.map_inr, step_taking (a := update (fun _ => none) 0 (some J.M)) (a' := fun _ => some J.M) (run := 0) rfl, serve_map, Functor.map_map]
    simp only [step, via_map, lawWith_map, ← PMF.map_bind, PMF.map_comp]
    refine Coupled.map ((Cpl.self _).imp ?_)
    rintro r _ ⟨rfl, -⟩
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    by_cases i' : j = i
    · subst i'; simp
    · simpa [update_of_ne i'] using e.2 j hj
  · exact Coupled.pure ⟨rfl, e⟩
theorem sign_round {pub : Public × Pair} {w : Whole (scheme₃ Γ (early Γ))} (h : ∀ i, (w.1 i).1.1.1 = pub.1 ∧ (w.1 i).1.1.2.1.approved = fun _ => none) :
    ∀ r ∈ (true₃ G bad J (.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩))) w).support,
      (r.1 = fun i => if i ∈ J.S then some (.inner .done, none) else none) ∧ Named₃ J w r.2 := fun r hr => by
  obtain ⟨_, c, e⟩ := (cpl_each (turnAt G bad ((scheme₃ Γ (early Γ)).step · 0) J.S (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩))) (fun _ => .pure ())
    (fun i w' => w'.1 i = w.1 i) (fun i _ y w' => (y = if i ∈ J.S then some (.inner .done, none) else none) ∧
      (i ∈ J.S → w'.1 i = (taking (update (fun _ => none) 0 (some J.M)) (w.1 i).1, (w.1 i).2))) (fun w' => w'.2 = w.2) (fun i s s' => ∀ j, j ≠ i → s'.1 j = s.1 j)
    (fun i s a p => by
      unfold turnAt turn
      split_ifs with hi
      · change Cpl _ (PMF.map _ (PMF.bind (PMF.pure ()) _)) _
        have step : (scheme₃ Γ (early Γ)).step i 0 (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩)) () (w.1 i) =
            pure (((.inner .done, none), []), taking (update (fun _ => none) 0 (some J.M)) (w.1 i).1, (w.1 i).2) := by
          simp only [step₃, step₂, outer, inner, Sum.map_inl, via_map, via_call, control, id, (h i).1, (h i).2, if_true, taking]
          rfl
        rw [PMF.pure_bind, p]
        beta_reduce
        rw [step, lawWith_pure, PMF.pure_map]
        exact Coupled.pure ⟨⟨rfl, fun _ => by simp⟩, a, fun j ne => update_of_ne ne ..⟩
      · exact Coupled.pure ⟨⟨rfl, fun f => (hi f).elim⟩, a, fun _ _ => rfl⟩)
    (fun i j s s' ne f p => (f j ne.symm).trans p) (fun i j s s' _ y ne f p => ⟨p.1, fun m => (f j ne.symm).trans (p.2 m)⟩)
    rfl fun _ => rfl).support hr
  exact ⟨funext fun i => (c i).1, e, fun i hi => (c i).2 hi⟩
theorem lead_loose {pub : Public × Pair} {w : Whole (scheme₃ Γ (early Γ))} (h : ∀ i, (w.1 i).1.1.1 = pub.1 ∧ (w.1 i).1.1.2.1.approved = fun _ => none) (last) :
    Cpl (fun r r' => r.1 = r'.1) (lawWith (loose₃ G bad J) (J.lead₃ last pub) w) (lawWith (true₃ G bad J) (J.lead₃ last pub) w) := by
  obtain ⟨k, e, only⟩ := lead₃_eq (J := J) pub last
  have same : k (fun i => if i ∈ J.S then some (.inner .done, none) else none) = k fun _ => some (.inner .done, none) := by
    injection e with _ e
    refine (congrFun e _).symm.trans (.trans ?_ (congrFun e _))
    change Prod.fst <$> Prog.serve opened (OptionT.run (m := Prog _ _) (ite _ _ _ >>= _)) _ = Prod.fst <$> Prog.serve opened (OptionT.run (m := Prog _ _) (ite _ _ _ >>= _)) _
    rw [if_pos fun i hi => by simp only [if_pos hi]; rfl, if_pos fun _ _ => by rfl]
    exact congrArg _ (congrArg _ (funext fun i => by dsimp only; split_ifs <;> rfl))
  rw [e, lawWith_call_seq, lawWith_call_seq]
  change Cpl _ (PMF.bind (PMF.pure _) _) _
  rw [PMF.pure_bind]
  refine Cpl.draw_right _ fun r hr => ?_
  obtain ⟨e, rel⟩ := sign_round G bad h r hr
  rw [e, same]
  exact (cpl_run (loose_cpl G bad) _ (only _) rel).imp fun _ _ e => e.1
omit G bad in
theorem _root_.Glaze.Game.Joined.laxForged₃ : LaxForged₃ := by
  intro Γ Qa Qs C J last fits few M
  have key (G : Table₄ Γ) : fixed G ((model₃ Γ (early Γ) Qa Qs).game C (returns J.M fun ok _ => ok) (J.network₃ last)) True ≤
      fixed G (M.game C (M.unapproved 0) (forging J.M (J.unasked₃ last))) True := by
    have v (k m s) := (reads_fixed G).accepts (H := fun x => G (.inl x)) (hash := (world₃ Γ).hash) (fun _ => rfl) k m s
    rw [show (fun (ok : Prop) (_ : Public) => ok) = fun ok _ => ok ∧ True by simp, Run.returns_eq G _ _ fun _ => v,
      ← mean_map (f := fun r : Option Sig × Config (scheme₃ Γ (early Γ)) => (r.2.log.pub.1, r.1)) (g := fun x => ind (Run.Signed _ J x)), ← fixed_map, play₃_direct G fits]
    refine Run.le_forged G _ _ (fun _ => v) _ _ (fun _ _ => rfl) (fun _ => rfl) id (fun _ => by exact ⟨few, Nat.le_sub_one_of_lt few⟩) ?_
    have play := Run.play_cpl G M C (S := J.S) (code := ((lax₃ Γ).step · 0)) (fun _ => (ite_self _).symm) (ok := fun _ x => x.isRight) (fun _ _ _ _ _ _ => trivial)
      (fun pub => (J.lead₃ last pub).via (naming₃ J.M)) fun pub => .inl (only_via (only_true _) fun
        | .oracle _, _ | .net _, _ => ⟨trivial, fun _ => trivial⟩
        | .round (.inl _), _ => trivial
        | .round (.inr _), _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩)
    refine (play.trans (Rel₂ := fun a b => b = (a.1.1, a.2)) (Cpl.draw _ fun x hx => Coupled.map ?_)).imp ?_
    · rw [lawWith_via]
      refine (lead_loose G (· ∈ C) ?_ last).imp fun _ _ e => congrArg (x.1.1, ·) e.symm
      iterate 4 obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      cases (PMF.mem_support_pure_iff ..).1 hx
      exact fun _ => ⟨rfl, rfl⟩
    · rintro r _ ⟨a, ⟨e, e', bad, tr⟩, rfl⟩
      exact ⟨by rw [e, e'], bad, fun _ _ _ ⟨_, _, m⟩ => by cases (tr _ _ _ _ _ m).2.2⟩
  have := lazy_le_add laws₃ (ψ := ind) (ψ' := ind) (ε := 0) fun G _ => (mean_ind_true _).trans_le ((key G).trans_eq ((add_zero _).trans (mean_ind_true _)).symm)
  rw [add_zero, mean_ind_true, mean_ind_true] at this
  unfold Model.adv Env.Pr
  rw [env₃]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((congrArg (fun l : PMF Prop => l True) (Env.law_random _ _)).trans_le
    (this.trans_eq (congrArg (fun l : PMF Prop => l True) (Env.law_random _ _)).symm))

end Glaze.Game.Joined.Run
