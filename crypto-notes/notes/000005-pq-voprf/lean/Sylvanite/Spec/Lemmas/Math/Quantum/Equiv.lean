import Sylvanite.Spec.Lemmas.Math.Quantum.Step
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Block
/-!
A game's expected payoff under the random oracle equals its compressed-oracle value `cval` (`law_eq_cval`); `cval` is
unchanged by equal-entry logs and, for valid states, by dropped-answer reads.
-/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β : Type} {L L' : Log Q R} {ψ : Vec (Bas R M)} {g : α → ℝ≥0∞}

theorem cval_pure (a : α) : cval (M := M) (.pure a) g L ψ = g a * nsq ψ := rfl

theorem cval_query (x k) : cval (.query x k : Game R M α) g L ψ =
    wp (co x L) (fun o φ => cval (k o.1) g o.2 φ) ψ := wp_bind ..

theorem cval_act (I : Instr M.W) (k) : cval (.query (.inl (.act I)) k : Game R M α) g L ψ =
    ∑ j : Fin I.n, cval (k j) g L (onW (I.K j) ψ) := cval_query ..

theorem cval_cquery (q : Query R M) (k) : cval (.query (.inl (.query q)) k : Game R M α) g L ψ =
    cval (k ()) g L (cquery L q ψ) := (cval_query ..).trans (wp_co_query ..)

theorem cval_ask (q : Q) (k) : cval (.query (.inr (.ask q)) k : Game R M α) g L ψ =
    wp (cread q L) (fun o φ => cval (k o.1) g o.2 φ) ψ := cval_query ..

theorem cval_prog (q : Q) (r k) : cval (.query (.inr (.prog q r)) k : Game R M α) g L ψ =
    cval (k ()) g (⟨q, r⟩ :: L) ψ := cval_query ..

theorem cval_sample {γ} (p : PMF γ) (k) : cval (.sample p k : Game R M α) g L ψ =
    Ex p fun b => cval (k b) g L ψ := rfl

theorem cval_smul (c : Game R M α) (a : ℂ) : cval c g L (a • ψ) = ‖a‖ₑ ^ 2 * cval c g L ψ := by
  unfold cval
  generalize c.sim co L = m
  induction m generalizing ψ with
  | pure o => simp [wp, out, nsq, Finset.mul_sum, mul_pow, mul_left_comm]
  | query i k ih => simp only [wp, map_smul, ih, Finset.mul_sum]
  | sample p k ih => simp only [wp, ih, ← ENNReal.tsum_mul_left, mul_left_comm]

/-! ### Tables with the same entries -/

theorem wp_coX_same {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞}
    (hf : ∀ a L L', L.Same L' → f (a, L) = f (a, L')) (c : GameX R M β α) (h : L.Same L') (ψ) :
    wp (c.sim coX L) f ψ = wp (c.sim coX L') f ψ := by
  induction c generalizing L L' ψ with
  | pure a => exact congrFun (hf a _ _ h) ψ
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b h ψ)
  | query x k ih =>
    rw [Comp.sim_query, Comp.sim_query, wp_bind, wp_bind]
    rcases x with ((I | q) | (q | ⟨q, r⟩)) | g
    · exact Finset.sum_congr rfl fun j _ => ih j h _
    · refine (wp_co_query q _).trans (.trans ?_ (wp_co_query q _).symm)
      rw [cquery_of_agree fun c _ => h c]
      exact ih _ h _
    · show wp (cread q L) _ _ = wp (cread q L') _ _
      cases e : L.get q with
      | some r => rw [cread_of_some e, cread_of_some ((h q).symm.trans e)]; exact ih r h ψ
      | none =>
        have e' := (h q).symm.trans e
        by_cases hq : q ∈ M.D
        · rw [wp_cread_in ⟨q, hq⟩ e, wp_cread_in ⟨q, hq⟩ e']
          exact Finset.sum_congr rfl fun r _ => ih r (h.cons q r) _
        · rw [wp_cread_out hq e, wp_cread_out hq e']
          exact ex_congr _ fun r _ => ih r (h.cons q r) _
    · exact ih () (h.cons q r) ψ
    · show wp ((·, L) <$> cmeas g L) _ _ = wp ((·, L') <$> cmeas g L') _ _
      simp only [wp_map, wp_cmeas, view_same h, ih _ h]

/-- A game as one that measures nothing. -/
def toX (β : Type) (c : Game R M α) : GameX R M β α :=
  c.subst fun x => Comp.ask (R := SumR (SumR OpR APR) fun _ : Part R → β => β) (.inl x)

theorem sim_toX (c : Game R M α) (L : Log Q R) : (toX β c).sim coX L = c.sim co L := by
  rw [toX, Comp.sim_subst]; simp only [Comp.sim_ask]; rfl

theorem wp_co_same {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞}
    (hf : ∀ a L L', L.Same L' → f (a, L) = f (a, L')) (c : Game R M α) (h : L.Same L') (ψ) :
    wp (c.sim co L) f ψ = wp (c.sim co L') f ψ := by
  rw [← sim_toX (β := Unit), ← sim_toX (β := Unit), wp_coX_same hf _ h]

theorem cval_same (c : Game R M α) (h : L.Same L') : cval c g L ψ = cval c g L' ψ :=
  wp_co_same (fun _ _ _ _ => rfl) c h ψ

/-! ### A read whose answer is dropped -/

/-- The operator of a new read with answer `r`. -/
noncomputable def rd (q : Q) (r : R q) : Lin (Bas R M) :=
  if h : q ∈ M.D then take ⟨q, h⟩ r ∘ₗ swap ⟨q, h⟩ else vec q (some r) • LinearMap.id

theorem rd_in (x : M.D) (r) : rd x.1 r ψ = take x r (swap x ψ) := by rw [rd, dif_pos x.2]; rfl

theorem rd_out {q} (h : q ∉ M.D) (r) : rd q r ψ = vec q (some r) • ψ := by rw [rd, dif_neg h]; rfl

theorem ex_unif_eq (q : Q) (f : R q → ℝ≥0∞) :
    Ex (unif R q) f = ∑ r, ‖vec q (some r)‖ₑ ^ 2 * f r := by
  simp [Ex, tsum_fintype, enorm_vec_some]

theorem cval_cread {q} (h : L.get q = none) (k : R q → Game R M α) :
    wp (cread q L) (fun o φ => cval (k o.1) g o.2 φ) ψ =
      ∑ r, cval (k r) g (⟨q, r⟩ :: L) (rd q r ψ) := by
  by_cases hq : q ∈ M.D
  · rw [wp_cread_in ⟨q, hq⟩ h]; simp only [rd_in ⟨q, hq⟩]
  · rw [wp_cread_out hq h, ex_unif_eq]; simp only [rd_out hq, cval_smul]

theorem rd_onW (q r K) : rd q r (onW K ψ) = onW K (rd q r ψ) := by
  by_cases hq : q ∈ M.D
  · simp only [rd_in ⟨q, hq⟩, swap_onW, take_onW]
  · simp only [rd_out hq, map_smul]

theorem rd_rd {q q'} (h : q ≠ q') (r r') : rd q r (rd q' r' ψ) = rd q' r' (rd q r ψ) := by
  by_cases hq : q ∈ M.D
  · by_cases hq' : q' ∈ M.D
    · have e : (⟨q, hq⟩ : M.D) ≠ ⟨q', hq'⟩ := fun e => h (congrArg Subtype.val e)
      simp only [rd_in ⟨q, hq⟩, rd_in ⟨q', hq'⟩]
      rw [← take_swap_of_ne e.symm, take_take e, swap_comm, take_swap_of_ne e]
    · simp only [rd_out hq', map_smul]
  · simp only [rd_out hq, map_smul]

theorem rd_cquery {q} (h : L.get q = none) (r qy) :
    rd q r (cquery L qy ψ) = cquery (⟨q, r⟩ :: L) qy (rd q r ψ) := by
  by_cases hq : q ∈ M.D
  · simp only [rd_in ⟨q, hq⟩]; exact read_cquery (x := ⟨q, hq⟩) h r ψ
  · rw [rd_out hq, rd_out hq, map_smul, cquery_of_agree (L := ⟨q, r⟩ :: L) fun c hc =>
      Log.get_cons_ne (fun e : c = q => hq (e ▸ hc)) ..]

theorem rd_cquery_shadow {q} (h : L.get q ≠ none) (r qy) :
    rd q r (cquery L qy ψ) = cquery L qy (rd q r ψ) := by
  by_cases hq : q ∈ M.D
  · have ht : ∀ w, target L qy w ≠ some ⟨q, hq⟩ := fun w e => h (target_eq_some.1 e).2
    funext b
    simp only [rd_in ⟨q, hq⟩]
    rw [← take_cquery (ht _), take_apply, take_apply, swap_cquery (ht _)]
  · simp only [rd_out hq, map_smul]

/-- The register of `q`, if there is one, is valid. -/
def ValidQ (q : Q) (ψ : Vec (Bas R M)) : Prop := ∀ h : q ∈ M.D, ValidAt ⟨q, h⟩ ψ

theorem ValidQ.rd {q q'} (h : ValidQ q ψ) (e : q' ≠ q) (r) : ValidQ q (rd q' r ψ) := fun hq => by
  by_cases hq' : q' ∈ M.D
  · rw [rd_in ⟨q', hq'⟩]; exact (h hq).read (y := ⟨q', hq'⟩) (fun e' => e (congrArg Subtype.val e')) r
  · intro b hb; rw [rd_out hq', map_smul, Pi.smul_apply, h hq b hb, smul_zero]

theorem ValidQ.nsq {q} (h : ValidQ q ψ) : ∑ r, nsq (Quantum.rd q r ψ) = nsq ψ := by
  classical
  by_cases hq : q ∈ M.D
  · have := wsq_take ⟨q, hq⟩ (m := fun _ => 1) (fun _ _ => rfl) (swap ⟨q, hq⟩ ψ)
    rw [show proj (fun b : Bas R M => b.2 ⟨q, hq⟩ = none) (swap ⟨q, hq⟩ ψ) = 0 from
      funext fun b => by rw [proj_apply]; split_ifs with e; exacts [h hq b e, rfl]] at this
    simpa [wsq_one, nsq_swap, rd_in ⟨q, hq⟩, show Quantum.nsq (0 : Vec (Bas R M)) = 0 by
      simp [Quantum.nsq]] using this
  · have : ∀ r : R q, Quantum.nsq (vec q (some r) • ψ) = ‖vec q (some r)‖ₑ ^ 2 * Quantum.nsq ψ :=
      fun r => by simp [Quantum.nsq, Finset.mul_sum, mul_pow]
    simp only [rd_out hq, this]
    rw [← ex_unif_eq, ex_const]

/-- Measuring a shadowed register is invisible. -/
theorem cval_shadow {q} (c : Game R M α) (hL : L.get q ≠ none) (h : ValidQ q ψ) :
    ∑ r, cval c g L (rd q r ψ) = cval c g L ψ := by
  induction c generalizing L ψ with
  | pure a => simp only [cval_pure, ← Finset.mul_sum, h.nsq]
  | sample p k ih =>
    simp only [cval_sample, Ex, ← ih _ hL h, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
  | query x k ih =>
    have hc : ∀ q' r, Log.get (⟨q', r⟩ :: L) q ≠ none := fun q' r => by
      by_cases e : q = q'
      · subst e; simp
      · rwa [Log.get_cons_ne e]
    rcases x with (I | qy) | (q' | ⟨q', r'⟩)
    · simp only [cval_act, ← rd_onW]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => ih j hL fun hq => (h hq).onW _
    · simp only [cval_cquery, ← rd_cquery_shadow hL]
      exact ih _ hL fun hq => (h hq).cquery _ _
    · simp only [cval_ask]
      cases e : L.get q' with
      | some r' => simp only [cread_of_some e]; exact ih r' hL h
      | none =>
        have ne : q' ≠ q := fun e' => hL (e' ▸ e)
        simp only [cval_cread e, rd_rd ne]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r' _ => ih r' (hc _ _) (h.rd ne r')
    · simp only [cval_prog]
      exact ih () (hc _ _) h

theorem cval_rd {q} (c : Game R M α) (hL : L.get q = none) (h : ValidQ q ψ) :
    ∑ r, cval c g (⟨q, r⟩ :: L) (rd q r ψ) = cval c g L ψ := by
  induction c generalizing L ψ with
  | pure a => simp only [cval_pure, ← Finset.mul_sum, h.nsq]
  | sample p k ih =>
    simp only [cval_sample, Ex, ← ih _ hL h, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
  | query x k ih =>
    rcases x with (I | qy) | (q' | ⟨q', r'⟩)
    · simp only [cval_act, ← rd_onW]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => ih j hL fun hq => (h hq).onW _
    · simp only [cval_cquery, ← rd_cquery hL]
      exact ih _ hL fun hq => (h hq).cquery _ _
    · simp only [cval_ask]
      by_cases ne : q' = q
      · subst ne
        rw [cval_cread hL]
        exact Finset.sum_congr rfl fun r _ => by rw [cread_of_some (Log.get_cons_self ..)]; rfl
      have eg : ∀ r, Log.get (⟨q, r⟩ :: L) q' = L.get q' := fun r => Log.get_cons_ne ne ..
      cases e : L.get q' with
      | some r' => simp only [cread_of_some e, cread_of_some ((eg _).trans e)]; exact ih r' hL h
      | none =>
        simp only [cval_cread e, cval_cread ((eg _).trans e), rd_rd ne]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [← ih r' ((Log.get_cons_ne (Ne.symm ne) ..).trans hL) (h.rd ne r')]
        exact Finset.sum_congr rfl fun r _ => cval_same _ (Log.same_swap ne _ _ _)
    · simp only [cval_prog]
      by_cases ne : q' = q
      · subst ne
        rw [← cval_shadow (q := q') _ (by simp) h]
        refine Finset.sum_congr rfl fun r _ => cval_same _ fun x => ?_
        by_cases e : x = q'
        · subst e; simp
        · simp only [Log.get_cons_ne e]
      · rw [← ih () ((Log.get_cons_ne (Ne.symm ne) ..).trans hL) h]
        exact Finset.sum_congr rfl fun r _ => cval_same _ (Log.same_swap ne _ _ _)

/-- A read whose answer is dropped is invisible. -/
theorem cval_read (q : Q) (c : Game R M α) (g) {L ψ} (h : Valid L ψ) :
    wp (cread q L) (fun o φ => cval c g o.2 φ) ψ = cval c g L ψ := by
  cases e : L.get q with
  | some r => rw [cread_of_some e]; rfl
  | none => exact (cval_cread e fun _ => c).trans (cval_rd c e fun hq => h ⟨q, hq⟩ e)

/-! ### The random oracle -/

open Classical in
/-- A vector of the adversary's register beside the empty database. -/
noncomputable def emb (φ : M.W → ℂ) : Vec (Bas R M) := fun b =>
  if b.2 = fun _ => none then φ b.1 else 0

theorem emb_empty (φ : M.W → ℂ) (x : M.D) (b : Bas R M) (hb : b.2 x ≠ none) : emb φ b = 0 :=
  if_neg fun e => hb (by rw [e])

theorem valid_emb (L : Log Q R) (φ : M.W → ℂ) : Valid L (emb φ) := fun x _ =>
  validAt_empty (emb_empty φ x)

theorem emb_smul (a : ℂ) (φ : M.W → ℂ) : emb (R := R) (a • φ) = a • emb φ := by
  funext b; by_cases h : b.2 = fun _ => none <;> simp [emb, h]

theorem onW_emb (K) (φ : M.W → ℂ) : onW K (emb (R := R) φ) = emb (K.mulVec φ) := by
  funext b; by_cases h : b.2 = fun _ => none <;> simp [emb, onW, h, Matrix.mulVec, dotProduct]

theorem nsq_emb (κ : Ket M.W) : nsq (emb (R := R) κ.1) = 1 := nsq_start (M := { M with init := κ })

theorem cval_normalize (c : Game R M α) (φ : M.W → ℂ) (κ : Ket M.W) :
    ENNReal.ofReal (∑ w, ‖φ w‖ ^ 2) * cval c g L (emb (normalize φ κ).1) = cval c g L (emb φ) := by
  rw [← nsq_eq_ofReal]
  exact Homog.normalize (f := fun φ => cval c g L (emb φ))
    (fun a φ => by simp only [emb_smul, cval_smul]) φ κ

theorem ro_cread (q : Q) (k : R q → Game R M α) (φ : M.W → ℂ) :
    Ex (ro (unif R) q L) (fun o => cval (k o.1) g o.2 (emb φ)) =
      wp (cread q L) (fun o ψ => cval (k o.1) g o.2 ψ) (emb φ) := by
  cases e : L.get q with
  | some r => rw [ro_of_some _ e, cread_of_some e, ex_pure]; rfl
  | none =>
    rw [ro_of_none _ e, ex_map, cval_cread e, ex_unif_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hq : q ∈ M.D
    · rw [rd_in ⟨q, hq⟩, take_swap_empty (emb_empty φ _), cval_smul, enorm_neg]
    · rw [rd_out hq, cval_smul]

theorem readAll_cval (c : Game R M α) (φ : M.W → ℂ) (l : List Q)
    {G : (∀ q, R q) × Log Q R → ℝ≥0∞}
    (hG : ∀ H L', L.Le L' → (∀ x ∈ l, L'.get x = some (H x)) → G (H, L') = cval c g L' (emb φ)) :
    Ex ((readAll askP l).run roP L) G = cval c g L (emb φ) := by
  induction l generalizing L G with
  | nil => exact (ex_pure ..).trans (hG _ _ (.refl _) nofun)
  | cons q l ih =>
    rw [← cval_read q c g (valid_emb L φ), ← ro_cread q fun _ => c]
    simp only [readAll, Comp.run_bind, askP, Comp.run_ask, ex_bind]
    refine ex_congr _ fun o ho => ?_
    refine ih fun H L' h₁ h₂ => ?_
    refine (ex_pure ..).trans <| hG _ _ ((ro_le _ ho).trans h₁) fun x hx => ?_
    by_cases e : x = q
    · subst e; rw [update_self]; exact h₁ _ _ (ro_get _ ho)
    · rw [update_of_ne e]; exact h₂ x ((List.mem_cons.1 hx).resolve_left e)

theorem cquery_emb {H : ∀ q, R q} (h : ∀ x ∈ M.D, L.get x = some (H x)) (q : Query R M)
    (φ : M.W → ℂ) : cquery L q (emb φ) = emb fun w => φ ((q.σ H).symm w) := by
  funext b
  rw [cquery_of_none (Option.eq_none_iff_forall_ne_some.2 fun x e => by
    simpa [h x.1 x.2] using (target_eq_some.1 e).2), ctrl_apply, src,
    q.reads_symm (H' := H) fun c e => by simp [Part.total, view_of_get (h c (q.dom _ c e))]]
  rfl

theorem run_eq_cval (c : Game R M α) (g : α → ℝ≥0∞) (L : Log Q R) (κ : Ket M.W) :
    Ex ((c.sim (step askP) κ).run roP L) (fun o => g o.1.1) = cval c g L (emb κ.1) := by
  induction c generalizing L κ with
  | pure a => exact (ex_pure ..).trans (by rw [cval_pure, nsq_emb, mul_one])
  | sample p k ih => rw [Comp.sim_sample, Comp.run_sample, ex_bind, cval_sample]; simp only [ih]
  | query x k ih =>
    rw [Comp.sim_query, Comp.run_bind, ex_bind]
    simp only [ih]
    rcases x with (I | q) | (q | ⟨q, r⟩)
    · rw [step, Comp.run_coin, ex_map, Instr.born, ex_map, cval_act, Ex, tsum_fintype]
      exact Finset.sum_congr rfl fun j _ => by
        rw [PMF.ofFintype_apply, onW_emb]; exact cval_normalize ..
    · rw [step, Comp.run_map, ex_map]
      refine readAll_cval _ _ _ fun H L' _ h => ?_
      rw [cval_cquery, cquery_emb fun x hx => h x (Finset.mem_toList.2 hx)]
      rfl
    · rw [step, Comp.run_map, ex_map, Comp.run_ask, cval_ask, ← ro_cread]
      rfl
    · rw [step, Comp.run_map, ex_map, Comp.run_ask, cval_prog]
      exact ex_pure ..

/-- The compressed oracle is exact (Zhandry 2018/276, Lemma 4), in dense form: one register per
input in `M.D`, all empty at the start, with classical reads moved to the table. It says nothing
about cost; the form on short lists is `den_runS`. -/
theorem law_eq_cval (c : Game R M α) (g : α → ℝ≥0∞) (L : Log Q R) :
    Ex (law c L) g = cval c g L (start R M) := by
  rw [law, den, ex_map, Comp.run_map, ex_map]
  exact run_eq_cval c g L M.init

end Sylvanite.Quantum
