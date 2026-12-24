import Sylvanite.Proof.Math.Cost.RateTyped
import Sylvanite.Proof.Math.Protocol.Bytes.Seeds
import Sylvanite.Proof.Math.Protocol.Bytes.Full
/-! One attempt of the code, with its private table inside, against the attempt of the
specification. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Seeding Bridge Sylvanite.Comp
open Privacy
variable {S : Suite} {Z : Seeding S} {β : Bridge Bytes Block Z.Q Z.R} {Y : Parts S}

abbrev Str := Comp Bytes (RB Bytes Block)

/-- Shared strings are asked; the others come from the table `P`. -/
noncomputable def inner (Y : Parts S) (b : Bytes) (P : Table) : Str (Block × Table) :=
  if Y.shared b then (·, P) <$> ask b else coin (ro (unif _) b P)

/-- An attempt as a program over the shared table. -/
noncomputable def att (Y : Parts S) (c : List Word → Str Bool) : Str Bool :=
  coin (Sampler.words num(digestWords)).dist >>= fun ws => Prod.fst <$> (c ws).sim (inner Y) []

theorem eval_keyOnly {α Q' R'} {p : S.M α} (hp : KeyOnly p) {g : ∀ q, Comp Q' R' (S.R q)}
    {F : ∀ q, R' q} {H : ∀ q, S.R q} (h : ∀ q, IsKey q → (g q).eval F = PMF.pure (H q)) :
    (p.subst g).eval F = p.eval H := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hp.of_query
    have hq : IsKey q := by by_contra n; simp [n] at h1
    rw [subst_query, eval_bind, h q hq, PMF.pure_bind]
    exact ih _ (by simpa [KeyOnly] using h2 _)
  | sample p k ih => simp only [subst_sample, eval_sample]; congr 1; funext b; exact ih b (hp.of_sample b)

theorem base_key {q : S.Q} (h : IsKey q) : Z.base q = ask (Q := Z.Q) (R := Z.R) (.inl q) :=
  base_of (by rintro pk π rfl; exact h)

theorem eval_strs {α} {p : S.M α} (hp : KeyOnly p) (H : Bytes → Block) :
    (strs β p).eval H = p.eval fun q => β.typedFn H (.inl q) := by
  rw [strs, lift, subst_subst]
  exact eval_keyOnly hp fun q hq => by rw [base_key hq, subst_ask]; exact β.eval_read H _

/-- The verdict on a tape depends on the key queries only. -/
theorem eval_verdict (t : Z.KT) {Q' R'} {g : ∀ q, Comp Q' R' (S.R q)} {F : ∀ q, R' q}
    {H : ∀ q, S.R q} (h : ∀ q, IsKey q → (g q).eval F = PMF.pure (H q)) :
    (((Z.keyAttempt t).subst g).eval F).map Option.isSome =
      ((Z.keyAttempt t).eval H).map Option.isSome := by
  classical
  simp only [Seeding.keyAttempt, subst_bind, eval_bind, Suite.hash]
  erw [subst_ask, h (.inl (.expA _)) trivial, eval_ask]
  simp only [PMF.pure_bind]
  split
  · split_ifs
    · split
      · simp only [subst_bind, eval_bind, PMF.map_bind]
        rw [eval_keyOnly (H := H) (keyOnly_liftPk _) h]
        congr 1; funext π
        cases π
        · rfl
        · simp [PMF.map_bind, PMF.pure_map]
      · rfl
    · rfl
  · rfl

theorem bool_ext {p q : PMF Bool} (h : p true = q true) : p = q := by
  have e : ∀ p : PMF Bool, p false = 1 - p true := fun p => by
    have := p.tsum_coe
    rw [tsum_bool] at this
    exact ENNReal.eq_sub_of_add_eq (p.apply_ne_top _) this
  ext b; cases b
  · rw [e, e, h]
  · exact h

theorem length_words {n : ℕ} {ws} (h : ws ∈ (Sampler.words n).dist.support) : ws.length = n := by
  induction n generalizing ws with
  | zero => simpa [Sampler.words, Sampler.dist] using h
  | succ n ih =>
    simp only [Sampler.words, Sampler.dist, Sampler.dist_bind, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at h
    obtain ⟨w, -, l, hl, rfl⟩ := h
    simp [ih hl]

theorem eval_attemptOk (H : ∀ q, S.R q) :
    (attemptOk S).eval H = (S.keyAttempt.eval H).map Option.isSome := by
  have e := ex_attempt (fun q (u : Unit) => PMF.pure (H q, u)) () 1 fun _ => 0
  simp only [eval_eq_run, ex_map] at e
  have t : (attemptOk S).eval H true = (S.keyAttempt.eval H).map Option.isSome true := by
    rw [← pr_true_eq, ← pr_true_eq, Pr_map, pr_eq_ex, pr_eq_ex]; convert e.symm
  exact bool_ext t

/-- With a private table of its own, attempt `a` reads a uniform tape. -/
theorem out_succeeds (a) (seed : Z.Sd) {g : ∀ q, Z.M (Z.R q)} {H : ∀ q, S.R q}
    (h : ∀ q, IsKey q → g (.inl q) = .pure (H q)) (h' : ∀ x, g (.inr x) = extra x) :
    out (unif Z.R) ((succeeds Z a seed).subst g) [] =
      (PMF.uniformOfFintype Z.KT).bind fun t => ((Z.keyAttempt t).eval H).map Option.isSome := by
  simp only [succeeds, subst_bind]
  simp only [extra, subst_ask]
  simp only [h', extra, ask_bind, out_query]
  rw [ro_of_none _ rfl, PMF.bind_map]
  refine (bind_congr_support _ fun σ _ => ?_).trans (PMF.bind_const _ _)
  simp only [Function.comp]
  rw [ro_of_none _ (by rw [Log.get_cons_ne (by simp)]; rfl), PMF.bind_map]
  congr 1; funext t
  simp only [Function.comp]
  rw [out_congr_eval _ (c' := coin (((Z.keyAttempt t).eval H).map Option.isSome)) fun F => ?_]
  · rw [out, run_coin, PMF.map_comp]; exact PMF.map_id _
  · rw [subst_map, eval_map, lift, subst_subst, eval_coin]
    exact eval_verdict t fun q hq => by rw [base_key hq, subst_ask, h q hq]; rfl

variable {c : List Word → Str Bool} {sd a c₀ Dcl Dpk} {ε : ℝ≥0∞}

theorem att_close (hc : CodeLaw β c sd a c₀) (hF : Fits β Y) (hZ : Z.Faithful Dcl Dpk ε)
    (H : Bytes → Block) : Close ε ((att Y c).eval H) ((strs β (attemptOk S)).eval H) := by
  classical
  let Ht : ∀ q, S.R q := fun q => β.typedFn H (.inl q)
  let g : ∀ q, Z.M (Z.R q) := fun q =>
    if ∃ q', q = .inl q' ∧ IsKey q' then .pure (β.typedFn H q) else ask q
  have e : (att Y c).eval H = (PMF.uniformOfFintype Z.KT).bind fun t =>
      ((Z.keyAttempt t).eval Ht).map Option.isSome := by
    rw [att, coin_bind, eval_sample]
    refine (bind_congr_support _ fun ws hw => ?_).trans (PMF.bind_const _ _)
    have h1 : (Prod.fst <$> (c ws).sim (inner Y) []).eval H = out (unif _)
        ((c ws).subst fun b => if Y.shared b then (.pure (H b) : Str Block) else ask b) [] := by
      rw [eval_map, eval_sim, out, run_subst]
      congr 2; funext b P
      unfold inner; split <;> simp [PMF.pure_map]
    rw [h1, out_congr_eval _ (c' := ((succeeds Z a (sd ws)).subst g).subst β.read) fun F => ?_,
      ← liftR_lower, out, β.law, liftR_raise, run_map, PMF.map_comp,
      ← out_succeeds a (sd ws) (g := g) (fun q hq => if_pos ⟨q, rfl, hq⟩) fun x => if_neg (by simp)]
    · rfl
    · let M : Bytes → Block := fun b => if Y.shared b then H b else F b
      rw [eval_subst_of M F _ (fun b => by simp only [M]; split <;> rfl),
        hc.eval ws M (length_words hw), eval_subst_of _ M _ (β.eval_read M), subst_subst]
      refine (eval_subst_of _ F _ (fun q => ?_) _).symm
      simp only [g]
      split_ifs with hq
      · refine congrArg PMF.pure (congrArg (fun w => (β.split q w).1) (funext fun i => ?_))
        simp only [M, (hF.shared q i).2 hq, if_true]
      · rw [subst_ask, β.eval_read]
        refine congrArg PMF.pure (congrArg (fun w => (β.split q w).1) (funext fun i => ?_))
        simp only [M, if_neg (mt (hF.shared q i).1 hq)]
  rw [e, eval_strs keyOnly_attemptOk, eval_attemptOk]
  have := (keyAttempt_RC hZ Unit (fun q u => PMF.pure (Ht q, u)) ()).map fun o => o.1.isSome
  simpa only [eval_eq_run, PMF.map_comp, coin_bind, eval_sample, PMF.map_bind, Function.comp_def]
    using this

end Sylvanite.Cost
