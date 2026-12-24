import Sylvanite.Proof.Math.Quantum.PrfExtReal
import Sylvanite.Proof.Math.Quantum.PrfExtCost
/-! From the real game on slim adversaries to game R1. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Model Scheme Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (d : (C.suite N).ServerKey) {M : Reg (TQ C N)} {α : Type}
  (A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α)

/-- The game after the keys phase, with proofs verified by a call. -/
noncomputable def whole (ks : List (Made C N)) : Comp (QV C N) (RV C N) (α × Unit) :=
  (den (fun q => ask (R := VR C N u Bool) (.inl q)) (Comp.subst
    (trans T (pos u ks) (fun j => (sks u d ks j).pub) (secs u ks) accB) (advV T (A₁ (shown ks))))).sim
    ((C.suite N).cl.serveV (ctxOf fun j => (sks u d ks j).pub) (decSrv (sks u d ks))) ()

theorem calls_newKeys {Q R} {M : Model Q R} (u) :
    Calls (newKeys (M := M) (Leak := ℕ) u) wThin 0 := by
  induction u with
  | zero => exact Cost.pure _ _
  | succ n ih => exact Cost.bind (m := 0) ih fun _ => Cost.map (Cost.ask _) _

theorem real_le_whole (hA : ∀ m, Calls (A₁ m) Srv.wFat 0) (E : α → Prop) :
    Pr ((typ T).fresh.real (newKeys u >>= A₁)) E ≤ Ex (phase T u) fun o =>
      Pr ((whole T (u := u) d A₁ o.1).run (prodH (C.suite N).cl.ro (ro (unif (R₂ C N)))) ([], o.2))
        fun r => E r.1.1 ∨ ¬ Distinct u o.1 := by
  rw [real_eq T _ (Cost.bind (m := 0) (calls_newKeys u) fun m => Cost.mono_weight
    (by rintro (x | (_ | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [wThin, Srv.wFat]) (hA m)),
    Pr_map]
  erw [qrom_run]
  refine (needP (c' := liftR (keysQ T u) >>= fun ks => (ks, ·) <$> whole T (u := u) d A₁ ks)
    (E' := fun r => E r.2.1 ∨ ¬ Distinct u r.1) (fun H => ?_) []).trans ?_
  · erw [eval_den, Local.serve_eq, evalAt_serve]
    rw [Pr_map, advV]
    erw [adv_newKeys, adv_newKeys, run_bind, run_newKeys]
    erw [eval_bind, eval_keysQ, PMF.bind_map, pr_bind_ex, pr_bind_ex]
    refine ex_mono _ fun ks hk => ?_
    by_cases hd : Distinct u ks
    swap
    · exact (Pr_le_one _ _).trans (by rw [eval_map, Pr_map]; simp [hd, Pr, PMF.toOuterMeasure_apply])
    have := congrArg (Pr · E) (eval_play T H d ks (keys_length hk) hd (A := advV T (A₁ (shown ks)))
      (Cost.mono_weight (by rintro (((I | q) | q) | g) <;> exact le_rfl) (advV_calls T (hA _))))
    simp only [Pr_map] at this
    rw [eval_map, Pr_map]
    exact this.le.trans (Pr_mono _ fun _ _ h => .inl h)
  · have := out_join (liftR (keysQ T u) >>= fun ks => (ks, ·) <$> whole T (u := u) d A₁ ks) [] []
    erw [this]
    rw [Pr_map, run_bind, pr_bind_ex]
    have e : (liftR (keysQ T u) : Comp (QV C N) (RV C N) _).run
        (prodH (ro (unif (C.suite N).cl.R)) (ro (unif (R₂ C N)))) ([], []) =
        (phase T u).map fun o => (o.1, [], o.2) := by
      rw [phase, run_map_state' (fun L => (([] : (C.suite N).cl.L), L))
        (h' := fun q => prodH (ro (unif (C.suite N).cl.R)) (ro (unif (R₂ C N))) (.inr q))
        (fun _ _ => rfl)]
      exact run_subst_ask (R := RV C N) Sum.inr _ _ _
    rw [e, ex_map]
    simp only [run_map, Pr_map]
    rfl

/-- Equal ids are equal references. -/
theorem distinct_of_pairwise (hu : u ≤ Fintype.card (C.suite N).H.Kid) {ks : List (Made C N)}
    (h : List.Pairwise (fun x y => ¬ (typ T).Clash x y) ks) : Distinct u ks := by
  let s : Set (Fin u) := {j | (key? ks j).isSome}
  let f : s → (C.suite N).H.Kid := fun j => ((key? ks j).get j.2).1.1.kid
  have hf : Injective f := by
    intro i j e
    by_contra ne
    have key : ∀ i j : s, (i : Fin u) < j → f i = f j → False := fun i j lt e => by
      obtain ⟨x, hx, a⟩ := Option.bind_eq_some_iff.1 (Option.some_get i.2).symm
      obtain ⟨y, hy, b⟩ := Option.bind_eq_some_iff.1 (Option.some_get j.2).symm
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
      exact List.pairwise_iff_getElem.1 h _ _ hi hj lt
        ⟨_, _, Prod.ext a b, congrArg (kref C) e⟩
    rcases lt_or_gt_of_ne (fun h => ne (Subtype.ext h)) with l | l
    exacts [key i j l e, key j i l e.symm]
  classical
  let F : Fin u → (C.suite N).H.Kid := fun j =>
    if h : j ∈ s then f ⟨j, h⟩ else Classical.arbitrary _
  obtain ⟨t, ht, hc⟩ := Finset.exists_superset_card_eq (s := s.toFinset.image F) (n := u)
    (Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp))) hu
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (s := s) (f := F) (t := t)
    (by simp [hc]) (fun j hj => ht (Finset.mem_image_of_mem _ (by simpa using hj)))
    fun i hi j hj e => congrArg Subtype.val (hf (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩)
      (by simpa [F, hi, hj] using e))
  refine ⟨fun j => g j, fun i j e => g.injective (Subtype.ext e), fun j k e => ?_⟩
  have hj : j ∈ s := by simp [s, e]
  exact (hg j hj).trans (by simp [F, hj, f, e])

omit T in
theorem out_of_local {Q Q₁ Q₂ β : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₁]
    [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)]
    [∀ q, Nonempty (R₂ q)] (S : Quantum.Local R R₁ R₂) (law : S.Law) {c : Comp Q R β}
    {c₁ : Comp Q₁ R₁ β} (h : ∀ H₁ H₂, c.eval (S.Φ H₁ H₂) = c₁.eval H₁) :
    Sylvanite.out (unif R) c [] = Sylvanite.out (unif R₁) c₁ [] := by
  let _ : ∀ q, Fintype (SumR R₁ R₂ q) := fun q => by cases q <;> infer_instance
  have : ∀ q, Nonempty (SumR R₁ R₂ q) := fun q => by cases q <;> infer_instance
  rw [← law, ← out_join, out_congr_eval (c' := liftL c₁) (L' := Log.join [] []) fun H => ?_,
    out_join, run_liftL, PMF.map_comp]
  · rfl
  generalize Log.overlay _ H = H
  have e : H = joinH (fun q => H (.inl q)) fun q => H (.inr q) := by funext q; cases q <;> rfl
  rw [Suite.eval_liftL, ← h _ fun q => H (.inr q)]
  exact eval_subst_of _ _ _ (fun q => (congrArg (Comp.eval · (S.link q)) e).trans (S.link_eval _ _ q)) c

theorem phase_fst : (phase T u).map Prod.fst = T.model.run (hon ((typ T).keys u)) := by
  rw [romT_run, flat_hon]
  refine Eq.symm ((out_of_local T.β.toLocal T.β.toLocal_law (c₁ := ((typ T).keys u).subst askZ)
    fun H₁ H₂ => ?_).trans ((out_of_local (toV C N).keep (toV C N).keep_law
      (c₁ := liftR (keysQ T u)) fun H₁ H₂ => ?_).trans ?_))
  · rw [T.eval_subst_lower, eval_subst_of
      (fun | .inl _ => Classical.arbitrary Block | .inr q => H₁ q) H₁ askZ
      (by rintro (q | q) <;> rfl)]
    refine (cost_keys T u).eval_congr ?_
    rintro (x | x) hx
    · cases hx
    · have := (T.eval_lower _ (.inr x)).symm.trans (T.β.eval_read_toLocal H₁ H₂ x)
      simpa using congrArg PMF.support this
  · erw [eval_keysQ, eval_subst_of (pullT H₁) _ askZ (by rintro (q | (q | q | q) | q) <;> rfl)]
    rfl
  · erw [out_join (liftR (keysQ T u)) [] [], run_liftR, PMF.map_comp]
    rfl

/-- Two of the `u` keys have one id with probability at most `ε` per pair. -/
theorem clash_le (hu : u ≤ Fintype.card (C.suite N).H.Kid) {ε}
    (h : (typ T).FreshCore T.model ε) :
    Pr (phase T u) (fun o => ¬ Distinct u o.1) ≤ u.choose 2 * ε := by
  refine le_trans ?_ (keys_fresh T.pointwise h u)
  rw [← phase_fst]
  erw [Pr_map]
  exact Pr_mono _ fun o _ hd hp => hd (distinct_of_pairwise T hu hp)

end Sylvanite.Final.QPrf
