import Sylvanite.Proof.Math.Protocol.Bytes.KeySound
/-! The single-shot form of key soundness and binding, over typed queries. -/
open PMF ENNReal
namespace Sylvanite.Seeding
open Suite Bridge _root_.Sylvanite.Comp Privacy
variable {S : Suite} (Z : Seeding S) {Good : S.P.PkWit → Prop} {cpk cvk : ℕ}

/-- A key with its proof, a key body with a proof digest, and another proof. -/
abbrev Claim := (PubKey S.H × S.pk.Proof) × (PubKey S.H × Z.Sd) × S.pk.Proof

open Classical in
/-- The key is accepted, and it has no witness, or its id names another body or proof digest, or
another proof has the same digest. -/
noncomputable def claimJudge (Good : S.P.PkWit → Prop) (k : Z.Claim) : Z.M Bool := do
  let c ← Z.lift (S.checkKey k.1.1 k.1.2)
  let κ ← Z.kidFrom k.2.1.1 k.2.1.2
  let d ← extra (.kid2 k.1.2)
  let d' ← extra (.kid2 k.2.2)
  Comp.pure (decide (∃ ck, c = some ck ∧ ((¬ ∃ w : S.P.PkWit, w.Encrypts ck.K ∧ Good w) ∨
    κ = ck.kid ∧ k.2.1 ≠ (k.1.1, d) ∨ d' = d ∧ k.2.2 ≠ k.1.2)))

variable {Z}

def digOf' : (Σ q, Z.XR q) → Option (Z.Sd ⊕ S.H.Kid)
  | ⟨.kid1 _, d⟩ => some (.inl d)
  | ⟨.kid2 _, d⟩ => some (.inl d)
  | ⟨.kid0 .., κ⟩ => some (.inr κ)
  | _ => none

theorem get_extra {x : Z.XQ} {L : Z.Logs} {o} (h : o ∈ ((extra x).run Z.rom L).support) :
    L.2.Le o.2.2 ∧ o.2.2.get x = some o.1 := by
  rw [extra] at h; erw [run_ask] at h
  obtain ⟨a, ha, rfl⟩ := (mem_support_map_iff _ _ _).1 h
  exact ⟨ro_le _ ha, ro_get _ ha⟩

theorem qb_checkKey (hv : ∀ st A π, (S.pk.verify st A π).QBound cvk) (pk π) :
    (Z.lift (S.checkKey pk π)).QBound (cvk + 4) := by
  have x1 : ∀ x : Z.XQ, (extra x).QBound 1 := fun x => Cost.ask (Q := Z.Q) (w := fun _ => 1) (.inr x)
  rw [lift_checkKey]
  refine Cost.bind' (n := 1 + cvk) (m := 3) (Cost.liftL ?_) ?_ (by omega)
  · refine Cost.bind (Cost.ask _) fun r => ?_
    cases S.H.toA r
    · exact .pure _ _
    · exact Cost.map ((Client.liftPk_cost (a := 1) (fun _ => le_rfl) (hv ..)).mono (by omega)) _
  · rintro (_ | M)
    · exact .pure _ _
    · exact Cost.map ((x1 (.kid1 _)).bind (m := 2) fun d => (x1 (.kid2 _)).bind fun d' =>
        x1 (.kid0 d d')) _

theorem qb_claimJudge (hv : ∀ st A π, (S.pk.verify st A π).QBound cvk) (k) :
    (Z.claimJudge Good k).QBound (cvk + 8) := by
  have x1 : ∀ x : Z.XQ, (extra x).QBound 1 := fun x => Cost.ask (Q := Z.Q) (w := fun _ => 1) (.inr x)
  exact (qb_checkKey hv ..).bind (m := 4) fun _ => Cost.bind (m := 2)
    ((x1 (.kid1 _)).bind fun d => x1 (.kid0 d _)) fun _ => (x1 _).bind (m := 1) fun _ =>
      (x1 _).bind (m := 0) fun _ => .pure _ _

theorem claimJudge_le (hc : S.pk.Costs cpk cvk) {ext εpk}
    (hx : S.pk.Extracts (S.RelPk Good) ext εpk) {B : Z.M Z.Claim} {T : ℕ} (hB : B.QBound T) :
    Pr ((B >>= Z.claimJudge Good).run Z.rom Z.noLogs) (fun o => o.1 = true) ≤ εpk (T + cvk) +
      (T + 7 : ℕ) ^ 2 * ((Fintype.card Z.Sd : ℝ≥0∞)⁻¹ + (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹) := by
  classical
  let w : Z.Q → ℕ := Sum.elim (fun _ => 0) fun _ => 1
  have x1 : ∀ x : Z.XQ, (extra x).Cost w 1 := fun x => Cost.ask (w := w) (.inr x)
  have cX : (B >>= Z.claimJudge Good).Cost w (T + 7) :=
    (hB.mono_weight (by rintro (q | q) <;> simp [w])).bind fun k => by
      unfold claimJudge
      rw [lift_checkKey]
      refine Cost.bind (n := 3) (m := 4) (Cost.bind' (n := 0) (m := 3) (Cost.liftL (Cost.zero _))
        ?_ le_rfl) fun _ => Cost.bind (m := 2)
        ((x1 (.kid1 _)).bind fun d => x1 (.kid0 d _)) fun _ => (x1 _).bind (m := 1) fun _ =>
          (x1 _).bind (m := 0) fun _ => .pure _ _
      rintro (_ | M)
      · exact .pure _ _
      · exact Cost.map ((x1 (.kid1 _)).bind (m := 2) fun d => (x1 (.kid2 _)).bind fun d' =>
          x1 (.kid0 d d')) _
  have h2 := collides_le (digOf' (Z := Z)) (ε := (Fintype.card Z.Sd : ℝ≥0∞)⁻¹ +
    (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹) (fun q a => by
      cases q
      case kid1 => cases a <;> simp [digOf']
      case kid2 => cases a <;> simp [digOf']
      case kid0 => cases a <;> simp [digOf']
      all_goals exact (pr_eq_zero (by simp [digOf'])).le.trans zero_le)
    (cost_keepR S.rom cX S.noLogs)
  have h1 := proved_le hc hx (fun k : Z.Claim × Log Z.XQ Z.XR => k.1.1)
    (B := B.sim (keepL (ro (unif Z.XR))) []) (cost_keepL _ hB _)
  rw [run_keepR, Pr_map, ← sumH_eq] at h2
  let pre : Z.M _ := B >>= fun k => (k, ·) <$> liftL (proved k.1.1 k.1.2)
  have h1' : Pr (pre.run Z.rom Z.noLogs) (fun o => NoWit Good o.1.1.1.1 o.1.2) ≤ εpk (T + cvk) := by
    have e := run_keepL S.rom (ro (unif Z.XR)) pre S.noLogs []
    rw [← sumH_eq] at e
    refine le_trans (le_of_eq ?_) h1
    refine (Pr_map (pre.run Z.rom Z.noLogs) (fun o => ((o.1, o.2.2), o.2.1))
      fun o => NoWit Good o.1.1.1.1.1 o.1.1.2).symm.trans ?_
    erw [← e]
    simp only [pre, sim_bind, sim_map, sim_keepL_liftL, run_bind, run_map, Pr_bind, Pr_map]
  let rest : Z.Claim × Option S.P.MatA → Z.M Bool := fun x =>
    (x.2.elim (.pure none) fun M => (fun κ => some (⟨κ, ⟨x.1.1.1.mat, M⟩⟩ : S.ClientKey)) <$>
      Z.base (.inl (.kid x.1.1.1 x.1.1.2))) >>= fun c => Z.kidFrom x.1.2.1.1 x.1.2.1.2 >>= fun κ =>
      extra (.kid2 x.1.1.2) >>= fun d => extra (.kid2 x.1.2.2) >>= fun d' =>
      .pure (decide (∃ ck, c = some ck ∧ ((¬ ∃ w : S.P.PkWit, w.Encrypts ck.K ∧ Good w) ∨
        κ = ck.kid ∧ x.1.2.1 ≠ (x.1.1.1, d) ∨ d' = d ∧ x.1.2.2 ≠ x.1.1.2)))
  have eq : B >>= Z.claimJudge Good = pre >>= rest := by
    simp only [pre, rest, bind_assoc, bind_map_left]
    congr 1; funext k
    unfold claimJudge
    rw [lift_checkKey, bind_assoc]
  rw [eq] at h2 ⊢
  refine le_trans ?_ (add_le_add h1' (h2.trans_eq (by rw [sq, mul_assoc])))
  change _ ≤ _ + Pr ((pre >>= rest).run Z.rom Z.noLogs) fun o => Collides digOf' o.2.2
  rw [run_bind]
  generalize pre.run Z.rom Z.noLogs = p
  rw [Pr_bind, Pr_bind, Pr_eq_tsum, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split_ifs with hn
  · exact le_add_right (mul_le_of_le_one_right' (Pr_le_one _ _))
  rw [zero_add]
  gcongr
  refine Pr_mono _ fun o ho e => ?_
  obtain ⟨⟨⟨⟨pk, π⟩, ⟨pk', d'⟩, π'⟩, _ | M⟩, L⟩ := x
  · simp only [rest, Option.elim, run_bind, run_pure, mem_support_bind_iff,
      mem_support_pure_iff] at ho
    obtain ⟨_, rfl, _, -, _, -, _, -, rfl⟩ := ho
    simp at e
  simp only [rest, Option.elim, kidFrom, base, run_bind, run_map, run_pure, mem_support_bind_iff,
    mem_support_map_iff, mem_support_pure_iff] at ho
  obtain ⟨_, ⟨κ, ⟨a, ha, b, hb, hκ⟩, rfl⟩, κ', ⟨c, hc', hκ'⟩, u, hu, v, hv, rfl⟩ := ho
  obtain ⟨_, e, win⟩ := of_decide_eq_true e
  obtain rfl := Option.some.inj e
  have l5 := (get_extra hv).1
  have l4 := (get_extra hu).1.trans l5
  have l3 := (get_extra hκ').1.trans l4
  have l2 := (get_extra hc').1.trans l3
  have l1 := (get_extra hκ).1.trans l2
  have ga := ((get_extra hb).1.trans l1) _ _ (get_extra ha).2
  have gb := l1 _ _ (get_extra hb).2
  have gκ := l2 _ _ (get_extra hκ).2
  have gc := l3 _ _ (get_extra hc').2
  have gκ' := l4 _ _ (get_extra hκ').2
  have gu := l5 _ _ (get_extra hu).2
  have gv := (get_extra hv).2
  have ub : u.1 = b.1 := Option.some.inj (gu.symm.trans gb)
  rcases win with win | ⟨ek, ne⟩ | ⟨ed, ne⟩
  · exact absurd ⟨M, rfl, win⟩ hn
  · by_cases ed : c.1 = a.1
    · by_cases ep : pk' = pk
      · refine ⟨_, Log.mem_of_get gκ', _, Log.mem_of_get gκ, ?_, _, rfl,
          congrArg (some ∘ Sum.inr) ek.symm⟩
        intro h
        exact ne (Prod.ext ep ((XQ.kid0.inj h).2.trans ub.symm))
      · exact ⟨_, Log.mem_of_get gc, _, Log.mem_of_get ga, by simpa using ep, _, rfl,
          congrArg (some ∘ Sum.inl) ed.symm⟩
    · exact ⟨_, Log.mem_of_get gκ', _, Log.mem_of_get gκ, by simp [ed], _, rfl,
        congrArg (some ∘ Sum.inr) ek.symm⟩
  · exact ⟨_, Log.mem_of_get gv, _, Log.mem_of_get gu, by simpa using ne, _, rfl,
      congrArg (some ∘ Sum.inl) ed.symm⟩

/-- Key validation under a fixed function. -/
theorem gives_checkKey (hd : ∀ st A π, (S.pk.verify st A π).Det) (H : ∀ q, Z.R q) (pk π) :
    ∃ o, (Z.lift (S.checkKey pk π)).eval H = PMF.pure o ∧ ∀ ck, o = some ck →
      S.H.toA (H (.inl (.inl (.expA pk.seed)))) = some ck.K.A ∧
      ck.kid = H (.inr (.kid0 (H (.inr (.kid1 pk))) (H (.inr (.kid2 π))))) := by
  simp only [checkKey, checkKeyWith, lift, subst_bind, Suite.hash, subst_ask, base, eval_bind,
    eval_ask, PMF.pure_bind]
  cases hA : S.H.toA (H (.inl (.inl (.expA pk.seed)))) with
  | none => exact ⟨none, rfl, by simp⟩
  | some A =>
    obtain ⟨b, hb⟩ := (((hd pk A π).subst (g := fun q => ask (Q := S.Q) (R := S.R) (.inr (.inr q)))
      fun _ => Det.ask _).subst (g := Z.base) fun q => by
        unfold base; split
        · exact (Det.ask _).bind fun _ => (Det.ask _).bind fun _ => Det.ask _
        · exact Det.ask _).eval_pure (H := H)
    simp only [subst_bind, eval_bind, liftPk, hb, PMF.pure_bind]
    cases b
    · exact ⟨none, rfl, by simp⟩
    · refine ⟨some ⟨_, ⟨pk.mat, A⟩⟩, ?_, by rintro _ ⟨⟩; exact ⟨rfl, rfl⟩⟩
      simp [base, extra]

end Sylvanite.Seeding
