import Sylvanite.Proof.Math.Nizk.RomZkLeak
/-! Zero knowledge in the random-oracle model for a prover that also returns a function `out` of
its tape and messages. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Nizk
open Privacy
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
  [DecidableEq (Q St Msg Leaf D)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {Z β γ : Type}
  {leak : St → Wit → X → Z} {l : ℕ} {δ p p₀ : ℝ≥0∞}

local notation "𝓛" => Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)
local notation "𝓗" => ro (unif (Ans St Msg Leaf D X))

section
variable (out : St → P.Tape D → List Msg → Option (Proof Msg Part D) → γ)

variable (P) in
/-- `assemble`, with the result passed through `out`. -/
noncomputable def Iop.assembleL (out : St → P.Tape D → List Msg → Option (Proof Msg Part D) → γ)
    (st : St) (h₀ : D) (t : P.Tape D) (v : List Msg × List Leaf) : γ × 𝓛 :=
  (out st t v.1 (P.assemble st h₀ t v).1, (P.assemble st h₀ t v).2)

/-- `simulate`, with the result passed through `out`. -/
noncomputable def Hvzk.simulateL (hv : Hvzk P Rel leak l δ p p₀) (st : St) (x₁ : X) (z : Z) (L₀ : 𝓛) :
    PMF (γ × 𝓛) :=
  (𝓗 (.inl (.init st)) L₀).bind fun o =>
    ((U (P.Tape D)).bind fun t =>
      (hv.sim st z (P.tapeXs (P.setX t x₁)) (P.tapePos (P.setX t x₁))).map
        (P.assembleL out st o.1 (P.setX t x₁))).map fun r => (r.1, r.2 ++ o.2)

theorem Hvzk.simulateL_log (hv : Hvzk P Rel leak l δ p p₀)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) (st x₁ z) (L₀ : 𝓛) :
    ∀ o ∈ (hv.simulateL out st x₁ z L₀).support,
      o.2.length ≤ L₀.length + (1 + 2 ^ P.logN + 2 * P.n + P.maxNonce + l) := by
  intro o ho
  simp only [Hvzk.simulateL, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
    Set.mem_image] at ho
  obtain ⟨a, ha, _, ⟨t, ht, v, hv', rfl⟩, rfl⟩ := ho
  refine (hv.simulate_log hpos st x₁ z L₀ ((P.assemble st a.1 (P.setX t x₁) v).1, _) ?_).2
  simp only [Hvzk.simulate, Hvzk.program, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
    Set.mem_image]
  exact ⟨a, ha, _, ⟨t, ht, v, hv', rfl⟩, rfl⟩
end

variable {out : St → P.Tape D → List Msg → Option (Proof Msg Part D) → γ}
  {b : Coins → D → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) γ}

/-- The prover's calls are new, unless the table holds a guess of a leaf or of a digest. -/
theorem Hvzk.close_tapeL (hv : Hvzk P Rel leak l δ p p₀) {st w} (hb : P.Runs st w (out st) b) (h₀ : D)
    (L : 𝓛) (K : γ × 𝓛 → PMF β) :
    Close (L.length * (p₀ + (Fintype.card D : ℝ≥0∞)⁻¹))
      ((U Coins).bind fun c => ((b c h₀).run 𝓗 L).bind K)
      ((U Coins).bind fun c => (U (P.Tape D)).bind fun t =>
        K (((b c h₀).trace (P.ans t)).1, ((b c h₀).trace (P.ans t)).2 ++ L)) := by
  classical
  refine (Close.bind_left_ex _ _ fun c _ => ?_ : Close (Ex _ fun c => Pr (U (P.Tape D)) fun t =>
    ∃ e ∈ ((b c h₀).trace (P.ans t)).2, L.get e.1 ≠ none) _ _).mono ?_
  · have := ((P.tapeLaw.run_close (hb.slots c h₀) le_rfl L).bind_same K)
    rwa [PMF.bind_map] at this
  · let hit (e : Σ q, Ans St Msg Leaf D X q) (c : Coins) : Prop :=
      ∃ x, e.1 = .inl (.leaf (2 ^ P.logN + x) (P.leaf st w c x))
    have h1 : Pr (U Coins) (fun c => ∃ e ∈ L, hit e c) ≤ L.length * p₀ := by
      refine Pr_exists_list_le _ hit L fun e _ => ?_
      by_cases h : ∃ x v, e.1 = .inl (.leaf (2 ^ P.logN + x) v)
      · obtain ⟨x, v, hx⟩ := h
        refine (Pr_mono _ fun c _ ⟨y, hy⟩ => ?_).trans (hv.fresh st w x v)
        rw [hx] at hy
        simp only [Sum.inl.injEq, HQ.leaf.injEq, Nat.add_left_cancel_iff] at hy
        rw [hy.2, hy.1]
      · exact (pr_eq_zero fun c _ ⟨y, hy⟩ => h ⟨y, _, hy⟩).trans_le zero_le
    have h2 : Pr (U (P.Tape D)) (fun t => ∃ e ∈ L, P.Key t e.1)
        ≤ L.length * (Fintype.card D : ℝ≥0∞)⁻¹ :=
      Pr_exists_list_le _ (fun (e : Σ q, Ans St Msg Leaf D X q) t => P.Key t e.1) L
        fun e _ => P.Pr_key e.1
    rw [mul_add]
    rw [pr_eq_ex] at h1
    refine (ex_le_add _ fun c _ => ?_).trans (add_le_add h1 le_rfl)
    split_ifs with h
    · exact (Pr_le_one _ _).trans le_self_add
    · rw [zero_add]
      refine (Pr_mono _ fun t _ ⟨e, he, hL⟩ => ?_).trans h2
      obtain ⟨e₀, h0, h0'⟩ := Log.get_ne_none.1 hL
      rw [hb.trace, P.trace_body] at he
      rcases List.mem_append.1 he with he | he
      · exact ⟨e₀, h0, h0' ▸ (P.mid_key st h₀ t _).1 e he⟩
      · simp only [List.mem_reverse, List.mem_map] at he
        obtain ⟨x, -, rfl⟩ := he
        exact absurd ⟨e₀, h0, x, h0'⟩ h

/-- Dropping the unopened leaves from the table is noticed only by guessing one. -/
theorem Hvzk.close_hiddenL (hv : Hvzk P Rel leak l δ p p₀) {st w} (hb : P.Runs st w (out st) b)
    (hw : Rel st w) (h₀ : D) (L : 𝓛)
    (t : P.Tape D) (hg : hv.good st (P.tapeXs t)) (hS : P.Opens l (P.tapePos t))
    (Dg : γ → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) β) {T : ℕ}
    (hD : ∀ π, (Dg π).QBound T) :
    Close ((T + L.length : ℕ) * p)
      ((U Coins).bind fun c => ((Dg ((b c h₀).trace (P.ans t)).1).run 𝓗
        (((b c h₀).trace (P.ans t)).2 ++ L)).map Prod.fst)
      ((U Coins).bind fun c =>
        let o := P.assembleL out st h₀ t (P.view st w (P.tapeXs t) (P.tapePos t) c)
        ((Dg o.1).run 𝓗 (o.2 ++ L)).map Prod.fst) := by
  let Hid (c : Coins) : Set (Q St Msg Leaf D) := {q | ∃ i < 2 ^ P.logN, i ∉ P.tapePos t ∧
    q = .inl (.leaf (2 ^ P.logN + i) (P.leaf st w c i))}
  let κ (v : List Msg × List Leaf) := (Dg (P.assembleL out st h₀ t v).1).run 𝓗
    ((P.assemble st h₀ t v).2 ++ L)
  have hx : (P.tapeXs t).length = P.n := by simp [Iop.tapeXs]
  refine (Close.bind_left_ex _ _ fun c _ => ?_ : Close (Ex _ fun c =>
    Pr (κ (P.view st w (P.tapeXs t) (P.tapePos t) c)) fun o =>
      ∃ q ∈ Hid c, o.2.get q ≠ none) _ _).mono ?_
  · rw [hb.trace, P.trace_body]
    refine Comp.run_hidden _ (Hid c) _ _ _ fun q hq => ?_
    simp only [Iop.assemble, Log.get_append]
    congr 2
    refine Log.get_of_ans (P.ans t) ?_ ?_ ?_
    · simp only [List.mem_reverse, List.mem_map]
      rintro _ ⟨x, -, rfl⟩; rfl
    · simp only [List.mem_map]
      rintro _ ⟨x, -, rfl⟩; rfl
    · simp only [Iop.view, ← List.map_prod_left_eq_zip, List.map_map, List.mem_reverse,
        List.mem_map, List.mem_range, Function.comp]
      constructor
      · rintro ⟨_, ⟨x, h1, rfl⟩, rfl⟩
        refine ⟨_, ⟨x, ?_, rfl⟩, rfl⟩
        by_contra h
        exact hq ⟨x, h1, h, rfl⟩
      · rintro ⟨_, ⟨x, h1, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hS.2.2 x h1, rfl⟩, rfl⟩
  · refine Ex_cond_le _ _ κ (fun c o => ∃ q ∈ Hid c, o.2.get q ≠ none) fun v o ho => ?_
    obtain ⟨E, hE, hl⟩ := Comp.run_ro_log (hD _) ho
    have := Pr_exists_list_le (U Coins) (fun (e : Σ q, Ans St Msg Leaf D X q) c =>
        P.view st w (P.tapeXs t) (P.tapePos t) c = v ∧ e.1 ∈ Hid c)
      (ε := p * Pr (U Coins) fun c => P.view st w (P.tapeXs t) (P.tapePos t) c = v) (E ++ L)
      fun e _ => by
        by_cases h : ∃ i < 2 ^ P.logN, i ∉ P.tapePos t ∧
            ∃ ℓ, e.1 = .inl (.leaf (2 ^ P.logN + i) ℓ)
        · obtain ⟨i, h1, h2, ℓ, h3⟩ := h
          refine (Pr_mono _ fun c _ ⟨hc, y, _, _, hy⟩ => ⟨hc, ?_⟩).trans
            (hv.hidden st w _ _ i v ℓ hw hx hg hS h1 h2)
          rw [h3] at hy
          simp only [Sum.inl.injEq, HQ.leaf.injEq, Nat.add_left_cancel_iff] at hy
          rw [hy.2, hy.1]
        · exact (pr_eq_zero fun c _ ⟨_, y, h1, h2, hy⟩ => h ⟨y, h1, h2, _, hy⟩).trans_le zero_le
    refine ((Pr_mono _ ?_).trans this).trans ?_
    · rintro c - ⟨hc, q, hq, hL⟩
      obtain ⟨e, he, rfl⟩ := Log.get_ne_none.1 hL
      obtain ⟨i, h1, h2, h3⟩ := id hq
      rw [hE] at he
      simp only [Iop.assemble, List.mem_append, List.mem_map] at he
      rcases he with he | (he | ⟨iv, h4, rfl⟩) | he
      · exact ⟨e, by simp [he], hc, hq⟩
      · have := (P.mid_key st h₀ t v).1 e he
        rw [h3] at this
        exact this.elim
      · simp only [Iop.leafEntry, Sum.inl.injEq, HQ.leaf.injEq, Nat.add_left_cancel_iff] at h3
        exact absurd (h3.1 ▸ (List.of_mem_zip h4).1) h2
      · exact ⟨e, by simp [he], hc, hq⟩
    · rw [mul_assoc, List.length_append]
      gcongr

/-- Zero knowledge in the random-oracle model: from any table of at most `T₀` entries and against
any continuation of at most `T₁` queries, the prover can be replaced by the simulator, which sees
the witness only through `leak st w x₁` for a uniform `x₁`. -/
theorem Hvzk.zk_romL (hv : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {st w} (hb : P.Runs st w (out st) b) (hw : Rel st w)
    {T₀ T₁ : ℕ} (L₀ : 𝓛)
    (hL : L₀.length ≤ T₀)
    (Dg : γ → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) β)
    (hD : ∀ π, (Dg π).QBound T₁) :
    Close (δ + (T₀ + 1 : ℕ) * (p₀ + (Fintype.card D : ℝ≥0∞)⁻¹) + (T₀ + T₁ + 1 : ℕ) * p)
      ((((Comp.coin (U Coins) >>= fun c => romOracle.hash (.init st) >>= b c) >>= Dg).run 𝓗 L₀).map Prod.fst)
      ((U X).bind fun x₁ => (hv.simulateL out st x₁ (leak st w x₁) L₀).bind fun o =>
        ((Dg o.1).run 𝓗 o.2).map Prod.fst) := by
  let K (o : γ × 𝓛) := ((Dg o.1).run 𝓗 o.2).map Prod.fst
  have e1 : (((Comp.coin (U Coins) >>= fun c => romOracle.hash (.init st) >>= b c) >>= Dg).run 𝓗 L₀).map Prod.fst =
      (𝓗 (.inl (.init st)) L₀).bind fun o => (U Coins).bind fun c =>
        ((b c o.1).run 𝓗 o.2).bind K := by
    rw [PMF.bind_comm, Comp.run_bind, PMF.map_bind, Comp.coin_bind, Comp.run_sample, PMF.bind_bind]
    congr 1; funext c
    exact PMF.bind_bind _ _ _
  have e2 : ((U X).bind fun x₁ => (hv.simulateL out st x₁ (leak st w x₁) L₀).bind K) =
      (𝓗 (.inl (.init st)) L₀).bind fun o => (U (P.Tape D)).bind fun t =>
        (hv.sim st (leak st w ((P.tapeXs t).getD 1 default)) (P.tapeXs t) (P.tapePos t)).bind
          fun v => K ((P.assembleL out st o.1 t v).1, (P.assembleL out st o.1 t v).2 ++ o.2) := by
    simp only [Hvzk.simulateL, PMF.bind_bind]
    rw [PMF.bind_comm]
    congr 1; funext o
    conv_rhs => rw [← P.resample_setX hn]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    congr 1; funext x; congr 1; funext t
    have : (P.tapeXs (P.setX t x)).getD 1 default = x := by
      simp [Iop.tapeXs, Iop.setX, List.getD, show 1 < P.n from hn]
    simp only [Function.comp_def, this]
  rw [e1, e2]
  refine Close.bind_left fun o ho => ?_
  have hl : o.2.length ≤ T₀ + 1 := by
    rcases ro_log ho with h | h <;> rw [h]
    · omega
    · exact Nat.succ_le_succ hL
  refine ((hv.close_tapeL hb o.1 o.2 K).trans (δ := (T₀ + T₁ + 1 : ℕ) * p + δ) ?_).mono ?_
  · rw [PMF.bind_comm]
    refine Close.bind_of_bad (fun t => ¬ hv.good st (P.tapeXs t))
      ((P.Pr_tape_xs fun xs => ¬ hv.good st (List.ofFn xs)).trans_le (hv.rare st)) fun t ht => ?_
    have hg := not_not.1 ht
    have hS := P.opens_tapePos hpos t
    rw [← hv.same st w _ _ hw (by simp [Iop.tapeXs]) hg hS, PMF.bind_map]
    refine (hv.close_hiddenL hb hw o.1 o.2 t hg hS Dg hD).mono ?_
    exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
  · calc _ ≤ (T₀ + 1 : ℕ) * (p₀ + (Fintype.card D : ℝ≥0∞)⁻¹) + ((T₀ + T₁ + 1 : ℕ) * p + δ) := by
          gcongr
      _ = _ := by ring

end Sylvanite.Nizk
