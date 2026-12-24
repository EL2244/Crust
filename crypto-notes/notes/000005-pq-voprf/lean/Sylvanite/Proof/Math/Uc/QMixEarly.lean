import Sylvanite.Proof.Math.Uc.QMixEarlyRel
import Sylvanite.Proof.Math.Uc.QMixEarlyBad
/-! The real world is, until a reference is named early, the real world under the wrapper. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Early
open Quantum Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α τ : Type} {free : Q → Prop} {S : Scheme Q R Leak}

/-- A value of large mass makes collisions likely. -/
theorem mass_le {β γ : Type} (μ : PMF β) (f : β → γ → Prop) {δ : ℝ≥0∞} (h0 : δ ≠ 0) (ht : δ ≠ ∞) (r : γ) :
    Pr μ (f · r) ≤ δ + δ⁻¹ * Ex μ fun x => Pr μ fun y => ∃ r, f x r ∧ f y r := by
  classical
  rcases le_total (Pr μ (f · r)) δ with h | h
  · exact h.trans le_self_add
  refine le_add_left ?_
  have : Pr μ (f · r) * Pr μ (f · r) ≤ Ex μ fun x => Pr μ fun y => ∃ r, f x r ∧ f y r := by
    conv_lhs => rw [pr_eq_ex μ, ← ex_mul_const]
    refine ex_mono _ fun x _ => ?_
    split_ifs with e
    · rw [one_mul, ← pr_eq_ex]; exact Privacy.Pr_mono _ fun y _ e' => ⟨r, e, e'⟩
    · simp
  calc _ = δ⁻¹ * (δ * Pr μ (f · r)) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
    _ ≤ _ := by gcongr; exact le_trans (by gcongr) this

section
variable {M : Model Q R} (lim : ℕ∞) (Z : Env M free Leak α)

/-- The environment with the clients, against the servers. -/
noncomputable def srvEnv := wrap (cliH S lim) Z ({}, [], [])

theorem real_srvEnv : real S lim Z = (S.real (srvEnv (S := S) lim Z)).map Prod.fst := by
  rw [Scheme.real, srvEnv, serve_cliH, ← run_map', Functor.map_map, Functor.map_map, real,
    serve_eq_drive, serve_eq_drive, run_map', run_map']
  refine close_zero ((run_lift_of (M := M) (Ψ := fun o o' => o.1 = o'.1) fun t =>
    (drive_lift (fun s s' => s = (s'.2, s'.1.1)) (fun q s s' t h => ?_) Z rfl t).mono
      (fun _ _ x => x.1) le_rfl).close fun _ _ x => x)
  subst h
  cases q <;> simp only [parties, left, hon_map, run_map] <;>
    exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩

variable {Z} {cL cS cF qH u qU qE qV qL qS qF : ℕ} [DecidableEq Q]

theorem srvEnv_bound (hC : (Inside.real S).Costs cL cS cF) (h : Bound Z qH u qU qE qV qL qS qF) :
    Model.Hashes (srvEnv (S := S) lim Z) (qH + (qL * cL + qS * cS + qF * cF)) ∧
      Calls (srvEnv (S := S) lim Z) Srv.wKey u := by
  refine ⟨?_, Calls.wrap (fun q s => ?_) h.key _⟩
  · rw [srvEnv, wrap_eq]
    refine (Cost.sim ?_ (h.hash.add (((h.load.smul cL).add (h.start.smul cS)).add (h.finish.smul cF)))
      _).mono (le_of_eq (by ring))
    rintro (q | q) s
    · exact Cost.map (Cost.mono (Cost.ask ..) (by simp)) _
    rcases q with _ | _ | _ | _ | _ | _ | _ | q
    · exact Cost.map (Cost.mono (Hashes.hon (n := 1) (Cost.ask ..)) (by simp)) _
    iterate 6 exact Cost.map (Cost.mono (Hashes.call _) (by simp)) _
    refine Cost.map (Hashes.hon ?_) _
    rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [clients]
    · exact (hC.validate ..).bind' (fun _ => .pure _ 0) (by simp [Cli.wLoad, Cli.wStart, Cli.wFinish])
    · split_ifs
      exacts [(hC.stored ..).bind' (fun _ => .pure _ 0) (by simp [Cli.wLoad, Cli.wStart, Cli.wFinish]),
        .pure _ _]
    · split
      · rename_i ck _
        have : (S.blind ck t xs).QBound cS := by
          have := (hC.start ck t xs).map Prod.fst
          erw [Functor.map_map] at this
          exact id_map (S.blind _ t xs) ▸ this
        exact this.bind' (fun _ => .pure _ 0) (by simp [Cli.wLoad, Cli.wStart, Cli.wFinish])
      · exact .pure _ _
    · split
      · split_ifs
        exacts [.pure _ _, (hC.finish ..).bind' (fun _ => .pure _ 0)
          (by simp [Cli.wLoad, Cli.wStart, Cli.wFinish])]
      · exact .pure _ _
  · cases q <;> first | exact (Calls.alone _ _).map _ | exact (Calls.call _ _).map _
end

theorem keys_fresh_eq (u : ℕ) : S.fresh.keys u = S.keys u := by
  induction u with
  | zero => rfl
  | succ n ih => simp only [Scheme.keys, ih]; rfl

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

theorem serve_keys (lim) (u : ℕ) :
    serve (parties S lim) (Inside.keys (M := M) (free := free) u) ({}, {}) =
      hon ((fun ks => (shown S ks, { keys := ks.map Prod.snd }, {})) <$> S.keys u) := by
  induction u with
  | zero => rfl
  | succ n ih =>
    simp only [Inside.keys, serve_bind, ih, Scheme.keys, hon_map, bind_map_left, serve_map, Inside.out,
      serve_call, parties, servers, newSeed, make, hon_bind, map_bind, bind_assoc]
    simp [shown, map_def]

variable {lim : ℕ∞} {Z : Env (qrom R M) free Leak α} {cL cS cF qH u qU qE qV qL qS qF : ℕ}

/-- **Keys first.** -/
theorem early_le (hl : ∀ H, Laws S H) (hC : (Inside.real S).Costs cL cS cF) {εK εF}
    (hK : S.KdfCore (qrom R M) εK) (hF : S.FreshCore (qrom R M) εF)
    (hZ : Bound Z qH u qU qE qV qL qS qF) {δ : ℝ≥0∞} (h0 : δ ≠ 0) (ht : δ ≠ ∞) (E : α → Prop) :
    Pr (real S lim Z) E ≤
      Pr (real S ⊤ ((Inside.real S).env u lim Z)) (fun o => E o.1 ∧ o.2.early = false) +
        (εK (qH + (qL * cL + qS * cS + qF * cF)) u + u * qL * (δ + δ⁻¹ * εF)) := by
  obtain ⟨b₁, b₂⟩ := srvEnv_bound lim hC hZ
  rw [real_srvEnv, Privacy.Pr_map]
  refine ((hK _ _ _ b₁ b₂ _).1).trans ?_
  refine le_trans (add_le_add ?_ le_rfl) (le_of_eq (add_assoc _ (u * qL * (δ + δ⁻¹ * εF)) _ |>.trans
    (congrArg _ (add_comm ..))))
  have := (Pointwise.qrom R M).pr_le_sum (ι := Bool) Finset.univ
    (B := fun b => cond b (α × (Inside.real S).State) (Option (S.SK × Bytes) × Option (S.SK × Bytes)))
    (c := Prod.fst <$> serve S.fresh.servers (srvEnv (S := S) lim Z) {}) (E := fun o => E o.1)
    (d := fun
      | true => Prod.fst <$> serve (parties S ⊤) ((Inside.real S).env u lim Z) ({}, {})
      | false => hon (S.make >>= fun k => S.make >>= fun k' => pure (k.2, k'.2)))
    (F := fun
      | true => fun o => E o.1 ∧ o.2.early = false
      | false => fun o => ∃ a b, o = (some a, some b) ∧ S.ref a.1 = S.ref b.1)
    (a := fun b => cond b 1 (u * qL * δ⁻¹)) (ε := u * qL * δ) fun H _ τ e t => ?_
  · simp only [Fintype.sum_bool, cond_true, cond_false, one_mul] at this
    refine this.trans ?_
    rw [add_assoc, mul_add, add_comm (u * qL * δ), ← mul_assoc]
    exact add_le_add le_rfl (add_le_add (mul_le_mul_right hF _) le_rfl)
  simp only [Fintype.sum_bool, cond_true, cond_false, one_mul]
  have hL : ((qrom R M).at H e t).run (Prod.fst <$> serve (M := qrom R M) S.fresh.servers (srvEnv (S := S) lim Z) {}) =
      ((S.keys u).eval H).bind fun ks => (((qrom R M).at H e t).run
        (serve (M := qrom R M) (left S (pre S ks) lim) Z (({}, [], []), {}))).map fun o => (o.1, o.2.1) := by
    have := serve_early_at (M := qrom R M) (H := H) e t S.fresh_fresh u (srvEnv (S := S) lim Z) {}
    simp only [at_serve, keys_fresh_eq] at this
    erw [run_map' (M := (qrom R M).at H e t), this, PMF.map_bind]
    congr 1; funext ks
    refine (congrArg (fun c => (((qrom R M).at H e t).run c).map Prod.fst)
      (serve_cliH S (M := qrom R M) (pre S ks) lim Z ({}, [], []) {})).trans ?_
    erw [run_map' (M := (qrom R M).at H e t), PMF.map_comp]; rfl
  have hR : ((qrom R M).at H e t).run
      (Prod.fst <$> serve (M := qrom R M) (parties S ⊤) ((Inside.real S).env u lim Z) ({}, {})) =
      ((S.keys u).eval H).bind fun ks => (((qrom R M).at H e t).run (serve (M := qrom R M) (right S (shown S ks) lim) Z
        ({}, { keys := ks.map Prod.snd }, {}))).map fun o => (o.1, o.2.1) := by
    erw [Inside.env, serve_bind, serve_keys, map_bind, at_run_hon_bind, eval_map, PMF.bind_map]
    congr 1; funext ks
    simp only [Function.comp, at_run]
    erw [run_map, serve_step, run_map]
    simp only [PMF.map_comp]; rfl
  erw [hL, hR, at_run_hon, pr_bind_ex, pr_bind_ex, add_assoc]
  have hb := bad_le (M := qrom R M) (H := H) e t (S := S) lim hZ.key hZ.load
    (mass_le (S.make.eval H) (fun x r => ∃ k, x.2 = some k ∧ S.ref k.1 = r) h0 ht)
  simp only [at_serve] at hb
  refine le_trans (ex_mono _ fun ks hk => ?_) ((ex_add ..).le.trans (add_le_add le_rfl (hb.trans ?_)))
  · rw [Privacy.Pr_map, Privacy.Pr_map]
    have := (left_right (M := qrom R M) e t (hl H) (keys_length hk) lim Z).pr_le
      (E := fun o => E o.1 ∧ ¬ Bad S u ks o.2) (E' := fun o => E o.1 ∧ o.2.1.early = false)
      fun a b x y => (x.resolve_left y.2).imp_left fun z => by rw [← z]; exact y.1
    rw [add_zero] at this
    simp only [at_serve] at this
    refine le_trans ?_ (add_le_add this le_rfl)
    exact (Privacy.Pr_mono _ fun o _ h => (em _).symm.imp_left fun n => ⟨h, n⟩).trans (Privacy.Pr_or ..)
  · rw [mul_add, add_comm, mul_assoc (u * qL : ℝ≥0∞)]
    gcongr
    rw [eval_bind, pr_bind_ex]
    refine ex_mono _ fun x _ => ?_
    rw [eval_bind]
    refine le_trans (Privacy.Pr_mono _ ?_) (Privacy.Pr_map (S.make.eval H) (fun k' : S.Minted => (x.2, k'.2))
      fun o => ∃ a b, o = (some a, some b) ∧ S.ref a.1 = S.ref b.1).ge
    rintro y - ⟨r, ⟨a, ha, e₁⟩, b, hb, e₂⟩
    exact ⟨a, b, by rw [ha, hb], e₁.trans e₂.symm⟩

end Sylvanite.Final.Uc.Early
