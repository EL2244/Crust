import Sylvanite.Proof.Math.Live.QBlind
import Sylvanite.Proof.Math.Live.EndFinal
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Spec.Final.QCorrect
import Sylvanite.Spec.Final.QClaims
/-! Liveness and correctness for a quantum chooser. -/
open ENNReal Function
namespace Sylvanite
open _root_.Sylvanite.Comp hiding pure
open Privacy

namespace Seeding
open Suite
variable {S : Suite} {Z : Seeding S} {W : S.Codec}

open Classical in
/-- Under a fixed function, an honest session fails only if Blind fails or a point is zero. -/
theorem wRun_false (hW : W.Inj) (hY : Z.Yields) (hN : S.P.NoWrap) {wMax βMax : ℕ}
    (hB : S.Bounded wMax βMax) (hcl : S.cl.Complete fun _ _ _ => True)
    (hpk : S.pk.Complete S.HonPk) {H : ∀ q, Z.R q} {sk} (kf : KeyFacts (induced H) sk) {t xs}
    (hz : ∀ i, ¬ S.IsZero sk.coins.k (induced H (.inl (.ht sk.kid t)))
      (induced H (.inl (.h1 sk.kid t (xs i))))) :
    Pr ((Z.wRun W sk (W.tag t) (W.inputs xs)).eval H) (· = false) ≤
      Pr ((coin (PMF.uniformOfFintype Z.Sd) >>= Z.blindN ⟨sk.kid, sk.full⟩ t xs).eval H)
        (·.2.isSome = false) := by
  simp only [wRun_eq hW, eval_bind, eval_lift, eval_checkKey hpk kf, PMF.pure_bind, Option.elim,
    pr_bind_ex]
  refine ex_mono _ fun rnd _ => ?_
  rw [pr_eq_ex]
  refine ex_mono _ ?_
  rintro ⟨n, _ | ⟨req, st⟩⟩ hr
  · exact (Pr_le_one ..).trans (by simp)
  have bf := facts_blindN hY hr
  obtain ⟨z, h1, h2⟩ := finalize_evaluate hN hB hcl kf.K2 kf.mat bf
  obtain ⟨h, -, -, -, hh, -⟩ := bf
  have hd : ∀ i, ∃ y, (S.direct sk t (xs i)).eval (induced H) = PMF.pure (some y) := fun i => by
    rw [Suite.direct, Suite.prf, Final.eval_hash_bind, hh]
    dsimp only
    rw [Final.eval_hash_bind, if_neg fun c => hz i ⟨h, hh, c⟩]
    exact ⟨_, (eval_map ..).trans (PMF.pure_map ..)⟩
  choose y hy using hd
  have hv := Final.gives_forFin (H := induced H) hy
  rw [directAll, eval_map, hv, PMF.pure_map] at h2
  obtain rfl : some y = z := by
    have := (PMF.mem_support_pure_iff _ _).1 (h2 ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
    simpa using this
  refine (pr_eq_zero fun b hb => ?_).le.trans zero_le
  rw [afterBlind, eval_bind, h1, PMF.pure_bind, eval_bind, hv, PMF.pure_bind] at hb
  simpa using hb

end Seeding

namespace Final
open Suite Seeding Bridge Consts Quantum Model

section generic
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' α : Type} {M : Model Q R}

/-- A program over `Q` as one over `Q'`. -/
noncomputable def upP (ι : ∀ q, Comp Q R (R' q)) (j : ∀ q, Comp Q' R' (R q)) (A : M.Prog α) :
    (M.via ι).Prog α :=
  A.subst fun
    | .inl e => ask (Q := M.E ⊕ Q') (R := SumR M.RE R') (.inl e)
    | .inr q => Model.hon (j q)

variable {ι : ∀ q, Comp Q R (R' q)} {j : ∀ q, Comp Q' R' (R q)}

theorem down_upP (hj : ∀ q, (j q).subst ι = ask q) (A : M.Prog α) : Model.down ι (upP ι j A) = A := by
  rw [upP, Model.down, subst_subst]
  refine Eq.trans ?_ (subst_ask_id A); congr 1; funext q
  rcases q with e | q
  · rfl
  · exact (down_hon ι _).trans (by rw [hj]; rfl)

theorem asks_upP (hj : ∀ q, (j q).QBound 1) {A : M.Prog α} {n} (h : Asks A n) :
    Asks (upP ι j A) n := by
  refine Cost.subst ?_ h
  rintro (e | q)
  exacts [Cost.ask .., cost_hon (hj q)]

theorem Scheme.lower_blinds (S : Scheme Q' R' Leak) (ok c) :
    (S.blinds ok (pure c)).subst ι = (S.lower ι).blinds ok (pure c) := by
  obtain ⟨l, t, xs⟩ := c
  cases l <;> simp only [Scheme.blinds, pure_bind, subst_bind] <;> congr 1 <;> funext ⟨_, o⟩ <;>
    cases o <;> first | rfl | (dsimp only; split_ifs; exacts [subst_map .., rfl])

theorem Scheme.blindsIn_down (S : Scheme Q' R' Leak) (ok) (B : (M.via ι).Prog _) :
    Model.down ι (S.blindsIn ok B) = (S.lower ι).blindsIn ok (Model.down ι B) := by
  simp only [Scheme.blindsIn, down_bind, down_hon, Scheme.lower_blinds]

theorem Scheme.honestIn_down (S : Scheme Q' R' Leak) (ok) (B : _ → _ → (M.via ι).Prog _) :
    Model.down ι (S.honestIn ok B) = (S.lower ι).honestIn ok fun s pk => Model.down ι (B s pk) := by
  simp only [Scheme.honestIn, down_bind, down_hon]
  congr 1; funext s; congr 1; funext ⟨_, o⟩
  rcases o with _ | ⟨sk, pk⟩
  · rfl
  simp only [down_bind, down_hon]
  congr 1; funext ⟨t, xs⟩
  dsimp only; split_ifs
  exacts [congrArg _ (S.lower_checked ..), rfl]

theorem Model.Fixed.run_hon {H} (h : M.Fixed H) (c : Comp Q R α) : M.run (Model.hon c) = c.eval H := by
  simp only [run_def, h.hon, PMF.map_comp, Function.comp_def]
  exact (congrArg _ (funext fun _ => PMF.map_id _)).trans (PMF.bind_const ..)

theorem Model.Fixed.run_hon_bind {H β} (h : M.Fixed H) (c : Comp Q R α) (f : α → M.Prog β) :
    M.run (Model.hon c >>= f) = (c.eval H).bind fun a => M.run (f a) := by
  simp only [run_def, run_bind, h.hon, PMF.bind_map, PMF.map_bind, Function.comp_def]
  exact PMF.bind_comm ..

theorem qrom_hon [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (K : Reg Q)
    (c : Comp Q R α) (E) : Pr ((qrom R K).run (Model.hon c)) E = Pr (out (unif R) c []) E := by
  let N : (qrom R K).Slices := Slices.rom.extend _ _ _
  rw [← N.mean, ← mean_eval]
  exact mean_congr fun H => congrArg (Pr · E) ((N.fixed H).run_hon c)

variable {H} (hM : M.Fixed H) {S S' : Scheme Q R Leak} (ρ : S.Refines S' H) (ok)
include hM ρ

theorem Scheme.Refines.blindsIn (A : M.Prog _) :
    M.run (S.blindsIn ok A) = M.run (S'.blindsIn ok A) := by
  simp only [Scheme.blindsIn, hM.run_bind_hon, ρ.blinds]

theorem Scheme.Refines.honestIn (A : _ → _ → M.Prog _) :
    M.run (S.honestIn ok A) = M.run (S'.honestIn ok A) := by
  simp only [Scheme.honestIn, ← Model.hon_coin (M := M), hM.run_hon_bind, eval_coin, ← ρ.consts.2.2.1]
  refine bind_congr_support _ fun s hs => ?_
  suffices Lift Eq 0 _ _ from
    close_zero (by simpa [PMF.map_id] using this.close (u := _root_.id) (v := _root_.id) fun _ _ e => e)
  refine Lift.bind0 (ρ.keyGen s hs).lift ?_
  rintro ⟨l, o⟩ - ⟨_, o'⟩ ⟨⟨⟩, @⟨⟨a, pk⟩, ⟨b, _⟩, h, ⟨⟩⟩ | _⟩
  · refine Lift.of_eq ?_
    simp only [hM.run_bind_hon]
    congr 1; funext ⟨t, xs⟩
    dsimp only
    split_ifs
    · simp only [Scheme.checked, eval_bind, ρ.session h]
      congr 1; funext r
      split
      · simp only [eval_bind]
        rw [eval_mapM_congr (c' := fun x => Prod.snd <$> S'.evaluate b t x) fun x => by
          rw [eval_map, eval_map, ρ.evaluate a b t x h]]
      · rfl
    · rfl
  · exact Lift.of_eq rfl

omit hM ρ in
theorem Scheme.mapLeak_blindsIn (S : Scheme Q R Leak) (f : Leak → Leak') (A : M.Prog _) :
    (S.mapLeak f).blindsIn ok A = S.blindsIn ok A := by
  simp only [Scheme.blindsIn, Scheme.mapLeak_blinds]

omit hM ρ in
theorem Scheme.mapLeak_honestIn (S : Scheme Q R Leak) (f : Leak → Leak') (A : _ → _ → M.Prog _) :
    (S.mapLeak f).honestIn ok A = S.honestIn ok A := by
  simp only [Scheme.honestIn, Model.hon_map, bind_map_left]
  congr 1; funext s; congr 1; funext ⟨l, o⟩
  rcases o with _ | ⟨sk, pk⟩
  · rfl
  simp only [Prod.map, id_eq]
  congr 1; funext ⟨t, xs⟩
  simp only [Scheme.checked, Scheme.mapLeak_session, bind_map_left, Functor.map_map]
  rfl
end generic

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {M : Reg Bytes}
  {φ : ℕ → ℝ≥0∞} {e εx εT : ℝ≥0∞}

omit T in
/-- `claim_apart` with a second count. -/
theorem claim_apart₂ (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {κ α}
    (B : (qromT β M).Prog κ) {j : κ → Comp (TQ C N) (TR C N) α} (hj : ∀ k, (j k).Cost wStr 0) {h n}
    (hB' : B.Cost (Sum.elim (qromT β M).cost (wFind C N)) h) (hB : Asks B n) :
    ∃ B' : (qromI β M).Prog κ, B'.Cost (Sum.elim (qromI β M).cost (wFind C N)) h ∧ Asks B' n ∧
      (qromT β M).run (B >>= fun k => Model.hon (j k)) =
        (qromI β M).run (B' >>= fun k => Model.hon (j k)) := by
  let B' : (qromI β M).Prog κ := Prod.fst <$> Comp.sim (viaProg (apart β)) B []
  have c : ∀ {w : TQ C N → ℕ} {m}, (∀ q, w q ≤ 1) → (∀ b, w (.inl b) = 1) →
      B.Cost (Sum.elim (qromT β M).cost w) m →
      Cost (R := SumR (qromI β M).RE (TR C N)) (Sum.elim (qromI β M).cost w) B' m := by
    refine fun h1 h2 hB => (Cost.sim ?_ hB _).map _
    rintro (o | q | q) L
    · refine (((apart β).step_cost (.inl o) L).mono_weight ?_).mono ?_
      · rintro ((_ | _) | _); exacts [le_rfl, le_rfl, h1 _]
      · cases o <;> exact le_rfl
    · refine (((apart β).step_cost (M := M) (.inr q) L).mono_weight ?_).mono (h2 _).ge
      rintro ((_ | _) | _); exacts [le_rfl, le_rfl, h1 _]
    · exact (Cost.ask _).map _
  refine ⟨B', c wFind_le (fun _ => rfl) hB', c (fun _ => le_rfl) (fun _ => rfl) hB, ?_⟩
  rw [via_prog (raises_bridge β)]
  congr 1
  erw [sim_bind, _root_.map_bind, bind_map_left]
  congr 1; funext o
  erw [viaProg_hon _ _ (hj _), Functor.map_map]
  exact id_map _

theorem Setting.find_of {α} {B : (T.qmodel M).Prog α} {n} (h : Asks B n) :
    B.Cost (Sum.elim (T.qmodel M).cost (wFind C N)) n :=
  h.mono_weight (by rintro (_ | q); exacts [le_rfl, wFind_le q])

theorem Setting.returns_le (hf : (C.suite N).QFails φ) (ht : (C.suite N).TagFails e)
    (hs : (C.suite N).H.Spread εx εT) {B : (T.qmodel M).Prog (Choice C N)} {h n : ℕ}
    (hB' : B.Cost (Sum.elim (T.qmodel M).cost (wFind C N)) h) (hB : Asks B n) :
    Pr ((T.qmodel M).run (B >>= fun c => Model.hon (returns T.W T.Good (attempts T.W) c))) (· = false) ≤
      qblindErr C N φ T.cp T.ε e εx h n := by
  obtain ⟨B', h', h, eq⟩ := claim_apart₂ T.β B (j := returns T.W T.Good (attempts T.W)) (fun c => by
    unfold returns onCodes; split
    exacts [((free_typed T.W T.Good _).blind ..).map _, .pure _ _]) hB' hB
  exact (congrArg (Pr · _) eq).trans_le (Final.returns_le T.W T.Good T.faithful hf T.costCl ht hs h' h)

theorem Setting.allowed_iff (t xs) : Allowed P.nMain (P.e != 0) t xs ↔ Admissible T.W t xs := by
  rw [Setting.W, admissible_iff, Allowed]; simp

theorem Setting.returns_eq (c : Choice C N) : returns T.W T.Good (attempts T.W) c = open Classical in
    if Allowed P.nMain (P.e != 0) c.2.1 c.2.2 then
      (·.2.isSome) <$> T.sch.blind c.1 c.2.1 c.2.2 else pure true := by
  unfold returns onCodes
  split
  · rename_i a b
    rw [if_pos ((T.allowed_iff ..).2 ⟨⟨_, partialInv_some a⟩, ⟨_, partialInv_some b⟩⟩)]
  · rename_i h
    refine (if_neg fun a => ?_).symm
    obtain ⟨⟨t, et⟩, xs, ex⟩ := (T.allowed_iff ..).1 a
    rcases e1 : partialInv T.W.tag c.2.1 with _ | t'
    · exact partialInv_none.1 e1 ⟨t, et⟩
    rcases e2 : partialInv T.W.inputs c.2.2 with _ | xs'
    · exact partialInv_none.1 e2 ⟨xs, ex⟩
    exact h _ _ e1 e2

/-- A choice on which nothing runs. -/
noncomputable def noChoice : Choice C N := (⟨(default : Digest), ⟨⟨0, 0, 0⟩, 0⟩⟩, [], [])

theorem Setting.returns_no : returns T.W T.Good (attempts T.W) noChoice = pure true :=
  (T.returns_eq _).trans (if_neg fun h => T.W_ok.main.ne' h.2.2.1.symm)

/-- **Blind returns.** -/
theorem Setting.qblinds_le (hf : (C.suite N).QFails φ) (ht : (C.suite N).TagFails e)
    (hs : (C.suite N).H.Spread εx εT) {A : (Qrom M).Prog _} {q : ℕ} (hq : Asks A q) :
    (Qrom M).run ((scheme T.W (attempts T.W) T.Good T.β).blindsIn (Allowed P.nMain (P.e != 0)) A)
      false ≤ qblindErr C N φ T.cp T.ε e εx (q + 3 * (T.cvk + 2)) (q + 3 * (T.cvk + 2)) := by
  let ld : Load → Comp (TQ C N) (TR C N) (ℕ × Option (C.suite N).ClientKey) := fun
    | .full pk ref => T.sch.validate pk ref
    | .short sh ref => T.sch.stored sh ref
  rw [← down_upP (askStr_lower T.β) A, scheme, ← Scheme.blindsIn_down, run_down, ← pr_false_eq]
  refine le_trans (le_of_eq ?_) ((fun h => T.returns_le hf ht hs (T.find_of h) h
    (B := upP T.β.lower askStr A >>= fun c => Model.hon ((·.2.elim noChoice (·, c.2)) <$> ld c.1)))
    ((asks_upP askStr_qbound hq).bind fun c => cost_hon (Cost.map ?_ _)))
  · rw [Scheme.blindsIn, bind_assoc]
    congr 3; funext ⟨l, t, xs⟩
    rw [← Model.hon_bind, bind_map_left]
    cases l <;> simp only [Scheme.blinds, pure_bind, ld] <;> congr 2 <;> funext ⟨_, o⟩ <;> cases o
    exacts [T.returns_no.symm, (T.returns_eq (_, t, xs)).symm, T.returns_no.symm,
      (T.returns_eq (_, t, xs)).symm]
  · rcases c.1 with ⟨pk, r⟩ | ⟨sh, r⟩
    · exact (Cost.liftR ((qb_wValidate T.costPk _).map _)).map _
    · refine ((Cost.liftR (Cost.map ?_ _)).map _).mono (by omega : 3 ≤ _)
      unfold loadShort; split
      · exact .pure _ _
      refine .bind' (m := 2) (Cost.ask _) (fun r => ?_) le_rfl
      split
      · exact .bind' (m := 0) (.query' (n := 1) (fun _ => Cost.ask _) le_rfl) (fun _ => .pure _ _) le_rfl
      · exact .pure _ _

/-- A fresh seed and KeyGen on it. -/
noncomputable def Setting.born : Comp (TQ C N) (TR C N) (Bytes × Option (T.sch.SK × Bytes)) :=
  coin T.sch.seed >>= fun s => (s, ·.2) <$> T.sch.keyGen s

theorem Setting.eval_born (H : ∀ q, TR C N q) : T.born.eval H =
    (PMF.uniformOfFintype Digest).bind fun s => (((C.seeding N).keyGen s).eval (zf H)).map fun o =>
      (encD s, o.map fun x => ((x.2, C.encSk s x.1 (zf H (.inr (.kid2 x.2.π))) x.2.kid),
        T.W.pk (x.2.pk, x.2.π))) := by
  simp only [Setting.born, eval_bind, eval_coin, eval_map]
  erw [PMF.bind_map]
  congr 1; funext s
  obtain ⟨o, ho⟩ := (T.det_keyGen s).eval_pure (zf H)
  simp only [Function.comp, Setting.sch, typed, partialInv_left encD_injective _, attempts]
  erw [eval_zf, eval_bind, eval_map, ho, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
  rcases o with _ | ⟨a, k⟩ <;> exact PMF.pure_map ..

theorem Setting.born_none {a T₀} (ha : (C.suite N).KeyRate T₀ a) (h₀ : P.keyTries * (T.cpk + 1) ≤ T₀) :
    Pr ((T.qmodel M).run (Model.hon T.born)) (·.2 = none) ≤
      (1 - a) ^ P.keyTries + (C.seeding N).keyErr T.ε 0 := by
  let c := coin (PMF.uniformOfFintype Digest) >>= (C.seeding N).keyGen
  have h1 : Pr ((T.qmodel M).run (Model.hon T.born)) (·.2 = none) ≤
      Pr ((T.qmodel M).run (Model.hon (Option.isSome <$> liftR c))) (· = false) + 0 :=
    (T.qpointwise M).pr_le fun H _ _ _ _ => by
      erw [at_run_hon, at_run_hon]
      rw [T.eval_born, eval_map, eval_zf, add_zero]
      rw [Pr_map, show c.eval (zf H) = _ from eval_bind .., eval_coin, pr_bind_ex]
      refine (pr_bind_ex ..).trans_le (ex_mono _ fun s _ => ?_)
      erw [Pr_map]
      refine Pr_mono _ ?_
      rintro (_ | _) - h
      exacts [rfl, nomatch h]
  refine h1.trans (le_trans (le_of_eq ?_) (pr_keyGen_none T.faithful T.costPk ha h₀))
  rw [add_zero, ← run_down, down_hon, qrom_hon]
  have := failure_eq T.β (Option.isSome <$> liftR c)
  rw [failProb, ← Pr_map _ Prod.fst (· = false)] at this
  refine this.trans ?_
  simp only [sim_map, liftR_raise, Functor.map_map]
  rw [Sylvanite.out, run_rom, Pr_map, run_map, Pr_map]
  exact congrArg _ (funext fun o => by cases o.1 <;> simp)

/-- The claims that a point of the session is zero. -/
noncomputable def Setting.claims (a : Option (T.sch.SK × Bytes × Bytes × List Bytes)) :
    List (C.suite N).ZeroClaim :=
  a.elim [] fun a => match partialInv T.W.tag a.2.2.1, partialInv T.W.inputs a.2.2.2 with
    | some t, some xs => List.ofFn fun i => ((a.1.1.pk, a.1.1.π), t, xs i)
    | _, _ => []

/-- **Correctness.** -/
theorem Setting.qhonest_le (u : T.Uncut) (hW : T.W.Inj) (hY : (C.seeding N).Yields) {a T₀} (ha : (C.suite N).KeyRate T₀ a)
    (h₀ : P.keyTries * (T.cpk + 1) ≤ T₀) (hf : (C.suite N).QFails φ) (ht : (C.suite N).TagFails e)
    (hs : (C.suite N).H.Spread εx εT) {cK} (hK : ∀ s, (T.sch.keyGen s).QBound cK)
    {A : _ → _ → (Qrom M).Prog _} {q : ℕ} (hq : ∀ s pk, Asks (A s pk) q) :
    (Qrom M).run ((scheme T.W (attempts T.W) T.Good T.β).honestIn (Allowed P.nMain (P.e != 0)) A)
      false ≤ qblindErr C N φ T.cp T.ε e εx q (cK + q) +
        ((1 - a) ^ P.keyTries + (C.seeding N).keyErr T.ε 0 + Claim.badErr
          (Fintype.card Digest : ℝ≥0∞)⁻¹ εx εT (cK + q + 6 * P.nMain + 3 + 4)) := by
  classical
  let ok := Allowed P.nMain (P.e != 0)
  let G : (T.qmodel M).Prog (Option (T.sch.SK × Bytes × Bytes × List Bytes)) :=
    Model.hon T.born >>= fun o => o.2.elim (.pure none) fun k =>
      (fun c => some (k.1, k.2, c)) <$> upP T.β.lower askStr (A o.1 k.2)
  have hG : Asks G (cK + q) := (cost_hon ((Cost.coin _ 0).bind' (fun _ => (hK _).map _)
    (by simp))).bind fun o => by
      cases o.2
      exacts [.pure _ _, (asks_upP askStr_qbound (hq ..)).map _]
  have hG' : G.Cost (Sum.elim (T.qmodel M).cost (wFind C N)) q := by
    refine Cost.bind' (n := 0) (m := q) (Cost.liftR (w := Sum.elim (T.qmodel M).cost (wFind C N))
      ((Cost.coin _ 0).bind0 fun s => Cost.map ?_ _)) (fun o => ?_) (by simp)
    · simp only [Setting.sch, typed]
      split
      · exact .pure _ _
      refine Cost.liftR (.bind0 ((cost_keyGen_pt _).map _) ?_)
      rintro ⟨_, _ | ⟨_, _⟩⟩
      exacts [.pure _ _, .bind0 (Cost.ask _) fun _ => .pure _ _]
    · cases o.2
      exacts [.pure _ _, (T.find_of (asks_upP askStr_qbound (hq ..))).map _]
  let J : Option (T.sch.SK × Bytes × Bytes × List Bytes) → Comp (TQ C N) (TR C N) Bool := fun a =>
    a.elim (.pure false) fun a =>
      if ok a.2.2.1 a.2.2.2 then T.sch.checked a.1 a.2.1 a.2.2.1 a.2.2.2 else pure true
  let ch : Option (T.sch.SK × Bytes × Bytes × List Bytes) → Choice C N := fun a =>
    a.elim noChoice fun a => (⟨a.1.1.kid, a.1.1.full⟩, a.2.2)
  let Zr : Option (T.sch.SK × Bytes × Bytes × List Bytes) → Comp (TQ C N) (TR C N) Bool := fun a =>
    liftR (firstZero _ T.Good (T.claims a)) >>= fun o => liftR (o.elim (.pure false) fun c =>
      (C.seeding N).lift ((C.suite N).zeroJudge T.Good c))
  have e0 : T.sch.honestIn ok (fun s pk => upP T.β.lower askStr (A s pk)) =
      G >>= fun a => Model.hon (J a) := by
    simp only [Scheme.honestIn, G, Setting.born, Model.hon_bind, Model.hon_map, bind_assoc,
      bind_map_left]
    congr 1; funext s; congr 1; funext ⟨_, o⟩
    rcases o with _ | ⟨sk, pk⟩
    · rfl
    · simp only [Option.elim, bind_map_left]; rfl
  have e1 : A = fun s pk => Model.down T.β.lower (upP T.β.lower askStr (A s pk)) := by
    simp only [down_upP (askStr_lower T.β)]
  rw [e1, scheme, ← Scheme.honestIn_down, run_down, ← pr_false_eq, e0]
  refine ((T.qpointwise M).judge_le G (j₁ := fun a => returns T.W T.Good (attempts T.W) (ch a))
    (E₁ := (· = false)) (j₂ := fun a => (a.isNone || ·) <$> Zr a) (E₂ := (· = true))
    fun H _ τ e t a ha => ?_).trans (add_le_add ?_ ?_)
  · rcases a with _ | ⟨sk, pk, tb, xb⟩
    · exact (Pr_le_one ..).trans (le_add_left (by rw [eval_map, Pr_map]; exact (Pr_true _).ge.trans (Pr_mono _ fun _ _ _ => rfl)))
    erw [at_run_hon_bind] at ha
    rw [T.eval_born] at ha
    obtain ⟨_, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨s, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    rcases o with _ | ⟨n, k⟩
    · erw [at_run_hon (c := .pure none)] at ha
      cases (PMF.mem_support_pure_iff ..).1 ha
    have : sk.1 = k ∧ pk = T.W.pk (k.pk, k.π) := by
      simp only [Option.map_some, Option.elim] at ha
      erw [Model.run_map'] at ha
      obtain ⟨c, -, h⟩ := (PMF.mem_support_map_iff ..).1 ha
      cases h; exact ⟨rfl, rfl⟩
    obtain ⟨k, b⟩ := sk
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨o, ho'⟩ := (T.det_keyGen s).eval_pure (zf H)
    obtain rfl : some (n, k) = o := by simpa [ho'] using ho
    have hv := (T.det_keyGen s).val_of_eval ho'
    have kf := Seeding.keyFacts T.supported hv
    simp only [J, Option.elim]
    split_ifs with al
    swap; · simp
    obtain ⟨⟨t, rfl⟩, xs, rfl⟩ := (T.allowed_iff ..).1 al
    have et := partialInv_left hW.tag t
    have ex := partialInv_left hW.inputs xs
    by_cases z : ∃ c ∈ T.claims (some ((k, b), T.W.pk (k.pk, k.π), T.W.tag t, T.W.inputs xs)),
        Holds T.Good (induced (zf H)) c
    · obtain ⟨d, hd, h⟩ := val_firstZero _ z
      refine (Pr_le_one ..).trans (le_add_left ?_)
      simp only [Zr]
      rw [eval_map, eval_bind, eval_zf, eval_of_val hd, PMF.pure_bind, eval_zf, Option.elim]
      erw [eval_of_val (val_judge _ d)]
      simp [h, PMF.pure_map]
    refine le_add_right ?_
    rw [checked_eq u hv b _ al.2.2.1]
    refine (wRun_false hW hY T.noWrap T.bounded T.completeCl T.completePk kf
      fun i h => z ⟨((k.pk, k.π), t, xs i), ?_, ?_⟩).trans_eq ?_
    · simp [Setting.claims, et, ex]
    · simp only [Holds, kf.hA, Option.getD_some]
      have hk : (C.suite N).keyOf T.Good k.full = _ := T.determined.keyOf kf.cert kf.K2 kf.mat
      rw [← kf.kid]
      exact hk ▸ h
    · simp only [ch, Option.elim, returns, onCodes, et, ex, typed, attempts, wBlind, eval_map,
        eval_bind, eval_coin, eval_zf, Pr_map, pr_bind_ex, Prod.map, Option.isSome_map]
      rfl
  · have := T.returns_le hf ht hs (B := ch <$> G) (hG'.map _) (hG.map _)
    rwa [bind_map_left] at this
  refine ((T.qpointwise M).judge_le G (j₁ := fun a => .pure a) (E₁ := (· = none)) (j₂ := Zr)
    (E₂ := (· = true)) fun H _ τ e t a _ => ?_).trans (add_le_add ?_ ?_)
  · cases a
    · exact (Pr_le_one ..).trans (le_add_right (by simp))
    · exact le_add_left (by simp)
  · refine le_trans ((T.qpointwise M).pr_le (ε := 0) fun H _ τ e t => ?_)
      ((add_zero _).trans_le (T.born_none ha h₀))
    simp only [G, bind_assoc]
    erw [at_run_hon_bind, at_run_hon]
    rw [add_zero, pr_bind_ex, pr_eq_ex]
    refine ex_mono _ ?_
    rintro ⟨s, _ | k⟩ -
    · exact (Pr_le_one ..).trans (by simp)
    · simp only [Option.elim, bind_map_left]
      erw [at_run_bind_hon]
      simp
  · obtain ⟨B, hB, e⟩ := claim_apart T.β
      (G >>= fun a => Model.hon (liftR (firstZero _ T.Good (T.claims a))))
      (j := fun o => liftR (o.elim (.pure false) fun c =>
        (C.seeding N).lift ((C.suite N).zeroJudge T.Good c))) (fun _ => free_liftR _)
      (hG.bind (m := 6 * P.nMain) fun a => cost_hon (Cost.liftR ((qb_firstZero _).mono (by
        rcases a with _ | a
        · simp [Setting.claims]
        · simp only [Setting.claims, Option.elim]; split <;> simp; rfl))))
    simp only [bind_assoc, ← Model.hon_bind] at e
    exact (congrArg (Pr · _) e).trans_le (Claim.zeroGame_le hs hB)

end Final
end Sylvanite
