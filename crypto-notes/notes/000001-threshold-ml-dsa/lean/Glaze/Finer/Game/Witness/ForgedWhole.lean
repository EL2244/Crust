import Glaze.Finer.Game.Witness.Forged
import Glaze.Finer.Game.Proof.Honest.WholeFlag
import Glaze.Finer.Game.Proof.Honest.Stuck
-- A copy of `Glaze.Game.Witness.ForgedWhole` for cells of 11 bits and more signers.
/-! # Glaze over the argument: the control that forges -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {J : Job Γ}

section Leaves
open Threshold.Witness (leaves_map leaves_bind leaves_mono leaves_all)
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α}
theorem leaves_served (h : Leaves P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r.1 (h r.1) r.2)
theorem leaves_via (h : Leaves P p) (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via k) := by
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r (h r))
theorem inner_approved (i run sent) (x : In Γ) (s : State₂ Γ) :
    Leaves (·.2.1.2.1.approved = s.1.2.1.approved) (inner i run sent (.inr x) s) :=
  leaves_map _ _ (leaves_served (P := fun r : (Said Γ × List (Note (types Γ))) × State Γ => r.2.2.1.approved = s.1.2.1.approved)
    (leaves_map _ _ (leaves_served (control_approved _ i run x _) _ _)) _ _)
theorem step_approved (i run) (x : In₂ Γ) (s : State₂ Γ) : Leaves (·.2.1.2.1.approved = s.1.2.1.approved) (step₂ i run (.inr x) s) := by
  have pool (id : B32) (x : In₂ Γ) : Leaves (·.2.1.2.1.approved = s.1.2.1.approved) ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (Said₂.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    cases s.2 id
    · rfl
    · exact fun _ => leaves_map _ _ (leaves_all _ fun r => by cases r <;> rfl)
  cases x <;> simp only [step₂, outer, via_map, via_call, via_bind]
  case pool7 =>
    exact leaves_bind _ _ (leaves_mono _ (leaves_via (leaves_via (pool ..) _) _) fun r e => leaves_map _ _ (e ▸ inner_approved ..))
  all_goals first | exact leaves_map _ _ (inner_approved ..) | exact leaves_via (leaves_via (pool ..) _) _
end Leaves
theorem step_sign₃ (i) {r : Threshold.Request (types Γ)} (s : (scheme₃ Γ).State) (h : r.share = holding s.1.1.1) :
    (scheme₃ Γ).step i 0 (.inl (.sign r)) () s = pure (((.inner .done, none), []), approving 0 r.msg s) := by
  simp only [Empty₃, step₂, outer, inner, Sum.map_inl, via_map, via_call, control, id, h, if_true]
  rfl
/-- After the approval the coordinator sends no command. -/
theorem lead₂_shape (pub last) : ∃ (done : Said₂ Γ → Option Unit) (later : Lead (pooled step₂) Sig), done (.inner .done) = some () ∧
    J.lead₂ pub last = (J.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩)) done >>= fun _ => later) ∧
    Only (Run.Later (·.isRight)) later.run := by
  refine ⟨_, _, ?_, rfl, ?_⟩
  · rfl
  refine only_seq ⟨trivial, fun _ => trivial⟩ fun _ => ?_
  iterate 7 refine only_seq (only_round (by exact ⟨rfl, rfl⟩)) fun _ => ?_
  refine only_bind (only_serve (only_blocks (ok := Run.Later (·.isRight)) fun b _ => only_block (fun _ => trivial) (fun _ _ => ⟨rfl, rfl⟩)
    ⟨rfl, rfl⟩ pub) ?_ _) fun _ => trivial
  rintro ((x | x) | x | (x | x)) m h
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · exact nomatch h.1
  · exact only_bind (only_call (P := Run.Later (·.isRight)) ⟨rfl, rfl⟩) fun _ => trivial
theorem only_opened {p : Prog (Act (scheme₂ Γ)) Act.Ans α} (h : Only (Run.Later (·.isRight)) p) (m) :
    Only (Run.Later (·.isRight)) (p.serve opened m) := by
  refine only_serve h ?_ m
  rintro ((x | x) | x | (x | x)) m h
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | trivial
  · exact nomatch h.1
  · exact ⟨⟨rfl, rfl⟩, fun _ => trivial⟩
/-- How the coordinator's acts reach the changed scheme. -/
def naming₃ (M : Bytes) : (x : Act (scheme₃ Γ)) → Prog (Act (lax₃ Γ)) Act.Ans x.Ans
  | .oracle x => call (Q := Act (lax₃ Γ)) (.oracle x)
  | .net x => call (Q := Act (lax₃ Γ)) (.net x)
  | .round (.inl _) => pure fun _ => some (.inner .done, none)
  | .round (.inr x) => call (Q := Act (lax₃ Γ)) (.round (.inr (x, M)))
variable (G : Table₄ Γ) (bad : Party Γ.ρ → Prop)
abbrev true₃ (J : Job Γ) := direct (𝒮 := scheme₃ Γ) G bad ((scheme₃ Γ).step · 0) J.S
abbrev loose₃ (J : Job Γ) (x : Act (scheme₃ Γ)) := lawWith (direct (𝒮 := lax₃ Γ) G bad ((lax₃ Γ).step · 0) J.S) (naming₃ J.M x)
def Named₃ (J : Job Γ) (w w' : Run.Whole (scheme₃ Γ)) : Prop := w'.2 = w.2 ∧ ∀ i ∈ J.S, w'.1 i = approving 0 J.M (w.1 i)
theorem loose_cpl (x) (w w') (ok : Run.Later (·.isRight) x) (e : Named₃ J w w') :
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
  · rw [e.1, e.2 i hi, show desk (𝒮 := lax₃ Γ) G bad i = desk (𝒮 := scheme₃ Γ) G bad i from funext fun y => by cases y <;> rfl]
    refine Coupled.map ((Cpl.self _).imp ?_)
    rintro r _ ⟨rfl, m⟩
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    by_cases i' : j = i
    · subst i'
      obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      have : r.1.2.1.1.2.1.approved = update (w.1 j).1.1.2.1.approved 0 (some J.M) := by
        refine lawWith_leaves (P := (·.2.1.1.2.1.approved = update (w.1 j).1.1.2.1.approved 0 (some J.M))) ?_ _ r m
        dsimp only
        split_ifs
        exacts [rfl, Threshold.Witness.leaves_map _ _ (leaves_served (step_approved j 0 x.1 (approving 0 J.M (w.1 j)).1) _ _)]
      simp only [update_self, approving, this, update_idem]
      rw [← this]
    · simpa only [update_of_ne i'] using e.2 j hj
  · exact Coupled.pure ⟨rfl, e⟩
theorem sign_round {pub : Public × Pair} {w : Run.Whole (scheme₃ Γ)} (h : ∀ i, (w.1 i).1.1.1 = pub.1) :
    ∀ r ∈ (true₃ G bad J (.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩))) w).support,
      (∀ i, r.1 i = if i ∈ J.S then some (.inner .done, none) else none) ∧ Named₃ J w r.2 := fun r hr => by
  obtain ⟨_, c, e⟩ := (cpl_each (turnAt G bad ((scheme₃ Γ).step · 0) J.S (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩))) (fun _ => .pure ())
    (fun i w' => w'.1 i = w.1 i) (fun i _ y w' => (y = if i ∈ J.S then some (.inner .done, none) else none) ∧
      (i ∈ J.S → w'.1 i = approving 0 J.M (w.1 i))) (fun w' => w'.2 = w.2) (fun i s s' => ∀ j, j ≠ i → s'.1 j = s.1 j)
    (fun i s a p => by
      unfold turnAt turn
      split_ifs with hi
      · change Cpl _ (PMF.map _ (PMF.bind (PMF.pure ()) _)) _
        rw [PMF.pure_bind]
        beta_reduce
        rw [step_sign₃ i _ (by rw [p, h]), lawWith_pure, PMF.pure_map]
        exact Coupled.pure ⟨⟨rfl, fun _ => by simp [p]⟩, a, fun j ne => update_of_ne ne ..⟩
      · exact Coupled.pure ⟨⟨rfl, fun f => (hi f).elim⟩, a, fun _ _ => rfl⟩)
    (fun i j s s' ne f p => (f j ne.symm).trans p) (fun i j s s' _ y ne f p => ⟨p.1, fun m => (f j ne.symm).trans (p.2 m)⟩)
    rfl fun _ => rfl).support hr
  exact ⟨fun i => (c i).1, e, fun i hi => (c i).2 hi⟩
theorem opened_round {σ : Type} (h : (x : Act (scheme₃ Γ)) → σ → PMF (x.Ans × σ)) (x m s) : under h opened (.round x) (m, s) =
    (h (.round (x.map id (·, m))) s).map fun r => (fun i => (r.1 i).map (·.1), fun i => (r.1 i).bind (·.2), r.2) := by
  change PMF.map _ (lawWith h (_ <$> call (Q := Act (scheme₃ Γ)) (.round _)) s) = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem lead_loose {pub : Public × Pair} {w : Run.Whole (scheme₃ Γ)} (h : ∀ i, (w.1 i).1.1.1 = pub.1) (last) :
    Cpl (fun r r' => r.1 = r'.1) (lawWith (under (loose₃ G bad J) opened) (J.lead₂ (step := step₂) pub last).run (fun _ => none, w))
      (lawWith (under (true₃ G bad J) opened) (J.lead₂ (step := step₂) pub last).run (fun _ => none, w)) := by
  obtain ⟨done, later, hd, e, only⟩ := lead₂_shape (J := J) pub last
  rw [e, run_round, run_round]
  erw [opened_round, opened_round]
  rw [ PMF.bind_map, PMF.bind_map]
  change Cpl _ (PMF.bind (PMF.pure _) _) _
  rw [PMF.pure_bind]
  refine Cpl.draw_right _ fun r hr => ?_
  obtain ⟨e, rel⟩ := sign_round G bad h r hr
  simp only [Function.comp]
  rw [if_pos fun i _ => by exact congrArg Option.isSome hd, if_pos fun i hi => by rw [e, if_pos hi]; exact congrArg Option.isSome hd,
    show (fun i => (r.1 i).bind (·.2)) = fun _ => none from funext fun i => by rw [e]; split_ifs <;> rfl]
  have := cpl_run (loose_cpl G bad) _ (only_opened only fun _ => none) rel
  rw [lawWith_serve', lawWith_serve'] at this
  exact (Coupled.of_map this).mono (fun _ _ e => (Prod.ext_iff.1 e.1).1) le_rfl le_rfl
theorem prop_cpl {p q : PMF Prop} (h : p True ≤ q True) : Cpl (fun a b => a → b) p q := fun F F' h1 hF => by
  have two (l : PMF Prop) (F : Prop → ℝ≥0∞) : mean l F = l True * F True + l False * F False := by
    simp [mean, tsum_fintype, Fintype.univ_Prop]
  have one (l : PMF Prop) : l True + l False = 1 := by simpa using (two l 1).symm.trans (mean_const l 1)
  obtain ⟨c, e⟩ := exists_add_of_le h
  have e' : p False = c + q False := (ENNReal.add_right_inj (PMF.apply_ne_top p True)).1 (by rw [one, ← add_assoc, ← e, one])
  rw [one_mul, add_zero, two, two, e, e', add_mul, add_mul, add_assoc]
  gcongr
  exacts [hF _ _ id, hF _ _ fun _ => trivial, hF _ _ id]
theorem laxForged₃ : LaxForged₃ := by
  intro Γ Qa Qs Qr C J last fit cap few M
  have e₃ : (world₃ Γ).env = .random laws₃ :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  have key (G : Table₄ Γ) : fixed G ((model₃ Γ Qa Qs Qr).game C (returns J.M fun ok _ => ok ∧ True) (J.network₃ last)) True ≤
      fixed G (M.game C (M.unapproved 0) (forging J.M (J.unasked₃ last))) True := by
    have v (k m s) := (reads_fixed G).accepts (H := fun x => G (.inl x)) (hash := (world₃ Γ).hash) (fun _ => rfl) k m s
    rw [returns_eq G _ _ fun _ => v, ← mean_map (f := fun r : Option Sig × Config (scheme₃ Γ) => (r.2.log.pub.1, r.1))
      (g := fun x => ind (Signed _ J x)), ← Threshold.Witness.fixed_map]
    refine le_forged G _ _ (fun _ => v) _ _ (fun _ _ => rfl) (fun _ => rfl) id (fun _ => by exact ⟨few, Nat.le_sub_one_of_lt few⟩) ?_
    rw [Job.network₃, play_direct G C (code' := ((scheme₃ Γ).step · 0)) (fun _ => (ite_self _).symm) _ fun pub => (fine_map _).2 (fine_opened
      (M₂ := model₂ Γ Qa Qs Qr) (fun _ _ _ => id) (fine_lead (step := step₂) (allows_model J fit cap) fit.1 pub last) (fun w h i r x o n m => by
        obtain ⟨_ | _, m, e⟩ := List.mem_map.1 m
        exacts [h _ _ _ _ _ m, nomatch e]) _)]
    have play := play_cpl G M C (S := J.S) (fun _ _ => rfl) (ok := fun _ x => x.isRight) (fun _ _ _ _ _ _ => trivial)
      (fun pub => (Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none).via (naming₃ J.M))
      fun pub => .inl (only_via (only_true _) fun
        | .oracle _, _ | .net _, _ => ⟨trivial, fun _ => trivial⟩
        | .round (.inl _), _ => trivial
        | .round (.inr _), _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩)
    refine (play.trans (Rel₂ := fun a b => b = (a.1.1, a.2)) (Cpl.draw _ fun x hx => Coupled.map ?_)).imp ?_
    · rw [lawWith_via, lawWith_map, lawWith_map, lawWith_serve', lawWith_serve', PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((lead_loose G (· ∈ C) ?_ last).imp fun _ _ e => congrArg (x.1.1, ·) e.symm)
      obtain ⟨a, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      obtain ⟨d, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      obtain ⟨K, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      cases (PMF.mem_support_pure_iff ..).1 hx
      exact fun _ => rfl
    · rintro r _ ⟨a, ⟨e, e', bad, tr⟩, rfl⟩
      exact ⟨by rw [e, e'], bad, fun _ _ _ ⟨_, _, m⟩ => by cases (tr _ _ _ _ _ m).2.2⟩
  have := cpl_lazy laws₃ (Rel := fun a b : Prop => a → b) fun G _ => (fun F F' h1 hF => ?_ :
    Cpl _ (fixed G ((model₃ Γ Qa Qs Qr).game C (returns J.M fun ok _ => ok ∧ True) (J.network₃ last)))
      (fixed G (M.game C (M.unapproved 0) (forging J.M (J.unasked₃ last)))))
  · have := this ind ind ind_le_one fun _ _ => ind_mono
    rw [one_mul, add_zero, mean_ind_true, mean_ind_true] at this
    unfold Job.signs₃ Model.adv Env.Pr
    rw [e₃]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((congrArg (fun l : PMF Prop => l True) (Env.law_random _ _)).trans_le
      (this.trans_eq (congrArg (fun l : PMF Prop => l True) (Env.law_random _ _)).symm))
  · exact prop_cpl (key G) F F' h1 hF

end Glaze.Game.Witness
