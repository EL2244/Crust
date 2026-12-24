import Ml87.Nilas.Statement.CountQuantum
import Ml87.Nilas.Proof.LeakQuantum
import Ml87.Nilas.Proof.CountRows
import Ml87.ShortLived.Proof.AnsweredQuantum
-- A copy of `Nilas.Proof.CountQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Approvals counted at Answer: the reductions as quantum programs, and the bound against quantum adversaries -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Count
open Common Common.Hop Quantum ShortLived ShortLived.Layers Nilas.Plan Nilas.Layers Nilas.Steps Nilas.Leak Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {qI : ℕ}

theorem solves_skipped (hI : Bounded I qI) (n U u j : ℕ) {α' : Type} [Nonempty α'] {fix : (Rho × Mat) × Vec 8 Fq → Prg Fixed}
    {fin : (Rho × Mat) × Vec 8 Fq → Bytes × List Sig → Sim → Prg α'}
    {F : ShortLived.Adversary (signer P) → (Rho × Mat) × Vec 8 Fq → Prg α'} {k : ℕ} (h2 : 2 ≤ k)
    (hF : ∀ 𝒜, F 𝒜 = (simLayer (signer P) Prod.fst fix fin).run 𝒜) (hf : ∀ i, (fix i).Calls (fun _ => true) k)
    (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) k) :
    Leak.Solves P I (laws (V₀ := Nothing) (fun e => e.elim) (laws Priv.law fun e => e.elim)) (fun _ : Bytes => true)
      (fun 𝒜 => F (Answered.skip j (Leak.toCore P I n U u 𝒜))) (fun t : Unit × Tables P => Nilas.Small P U t.2)
      (fun t x => right (fromTables P I t.2 x)) 2 (perMoveL P n U qI k) 3 := by
  have s₀ := (Shaped.comp one_le_two (above_coreC hI n U u)
    (Answered.shapedSkip (signer P) j Prod.fst fix fin (c := id) (fun _ => le_rfl) one_le_two True h2 hf hl)).mono
    (w' := perMove P n qI + 2 * k) (fits' := Nilas.Small P U) (by simp) fun _ h => h
  have s := (Shaped.comp one_le_two (above_spread hI n U) s₀).mono (w' := perMoveL P n U qI k)
    (fits' := fun t : Unit × Tables P => Nilas.Small P U t.2) (by simp [perMoveL, Nat.mul_comm]) fun _ h => h.2
  have pin (x) (t : ((coreLayerC P I n U u).comp (Answered.skipSim (signer P) j Prod.fst fix fin)).σ) :
      ((coreLayerC P I n U u).comp (Answered.skipSim (signer P) j Prod.fst fix fin)).host (.point x) t =
        (·, t) <$> fromTables P I ((t.1.2.shareCells, t.1.2.nonceCells), t.2.2.2.table) x := by
    obtain ⟨⟨a, d⟩, c, b, st⟩ := t
    cases x with
    | h y =>
      dsimp only [Layer.comp, Law.nest, coreLayerC, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ ((Common.serve_map ..).trans
        (congrArg _ (Common.serve_call ..)))))).trans ?_
      dsimp only [Layer.inner, Answered.skipSim]
      rw [Answered.bothStep_hash]
      dsimp only [look]
      cases st.table y <;> rfl
    | share h i op =>
      dsimp only [Layer.comp, Law.nest, coreLayerC, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      cases d.shareCells (h, i, op) <;> rfl
    | nonce h i op =>
      dsimp only [Layer.comp, Law.nest, coreLayerC, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      cases d.nonceCells (h, i, op) <;> rfl
    | _ => rfl
  refine pinnedL ((spreadLayer P I n U).comp ((coreLayerC P I n U u).comp (Answered.skipSim (signer P) j Prod.fst fix fin))) _
    (fun x t => ?_) (s.reduction (fun 𝒜 => ?_) rfl ⟨fun z => ?_, fun z => ?_⟩ small_movesL (small_const _)
      (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩)))
  · have r {β γ : Type} (f : β → γ) (p : Prog (Bytes ⊕ Priv I.PK P.b ⊕ Empty) (Two (fun _ => Out) (Two Priv.Ans Nothing)) β) :
        (right (f <$> p) : Prog (Bytes ⊕ Empty ⊕ Priv I.PK P.b ⊕ Empty) (Two (fun _ => Out) (Two Nothing (Two Priv.Ans Nothing))) γ) =
          f <$> right p := by
      induction p with
      | ret x => rfl
      | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
      | ask y k ih => cases y <;> exact congrArg (Prog.ask _) (funext ih)
    show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right (((coreLayerC P I n U u).comp
      (Answered.skipSim (signer P) j Prod.fst fix fin)).host (.point x) t.2)) (fun r => Prog.ret ((r.1, t.1), r.2)) = _
    rw [pin]
    refine (congrArg (fun p => _ <$> Prog.bind p _) (r _ _)).trans ?_
    exact (congrArg _ (Law.map_bind ..)).trans (Functor.map_map ..)
  · rw [hF, ← Answered.skipSim_run, Leak.toCore, toCore_eqC, spread_eq, composes, composes]
  · rcases z with z | z | z
    exacts [z.elim, uniform_priv z, z.elim]
  · rcases z with z | z | z
    exacts [z.elim, kinds_priv z, z.elim]
theorem solvers_all : Count.Solvers := fun P I _ W n U w qI hI => by
  refine ⟨fun 𝒜 h u i => cut_eq w _ (Answered.leaves_skipped i (leaves_toCoreC n U u fun x =>
    leaves_seq _ fun _ => Leaves.map _ (Split.leaves_served (h _) _ _))), fun u i => ⟨?_, ?_⟩⟩
  · exact solves_skipped hI n U u i (k := P.cap + 7 * w + 2) (by omega) (Answered.toKey_run W w)
      (fun x => (calls_keyFix W x).mono (by simp; omega)) fun x out st => (Answered.calls_unsetEnd w x out st).mono (by omega)
  · exact solves_skipped hI n U u i (k := P.cap + 3 * w + 2) (by omega) (toSis_eq W w)
      (fun x => (calls_sisFix W x).mono (by simp; omega)) fun x out st => (calls_sisEnd w x out st).mono (by omega)
theorem boundQuantum_of (hB : Count.BoundRules) : Count.BoundQuantum := fun P I _ W eS μ n qS U w qI q d k 𝒜 fit hI moves caps =>
  hB P I W eS μ n qS U w qI 𝒜.shadow _ fit hI moves ((rulesMeet _ _ _ _ _).2 𝒜 q d k caps)
open ShortLived.Rows Nilas.Rows Finset Real in
theorem atRowsQuantum_of (hB : Count.BoundRules) : Count.AtRowsQuantum := by
  intro w hw T L n q d h qS₀ U m N 𝒜 caps hA hN hd hU hN'
  have b := boundQuantum_of hB _ _ _ _ _ n qS₀ U m _ q d h 𝒜 (fit hw T) (stock_bounded L) hA caps
  simp only [Count.rulesSide] at b
  generalize Leak.extra (rowParams w T) qS₀ (2 * L + 4) = e at *
  generalize 2 * qS₀ + n = qS at *
  have hm : m ≤ own (rowParams w T) n qS m (2 * L + 4) ∧ 40 ≤ own (rowParams w T) n qS m (2 * L + 4) := by
    unfold own; constructor <;> nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  set o := own (rowParams w T) n qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  set H := handles (rowParams w T) U
  have c1 := cap_row hw T
  have c0 : (0 : ℝ) ≤ (rowParams w T).cap := Nat.cast_nonneg _
  have c2 : (q + h + (o + e) : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN.trans hN'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have hN₁ : q + h + (o + 1 * e) ≤ N := by omega
  have g1 := factor_le (d := d) hN₁
  have g2 := collide_le hN₁ hd
  have g3 : (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 3964 / 2 ^ 384)) :=
    (hideX_sq hN₁ (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum q d h).hideE 1 (o + 1 * e) (H / 2 ^ 384) ≤ N * (U * 3964 / 2 ^ 384) :=
    (hideE_le hN₁ (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 3964) / 2 ^ 512 := by gcongr
  have g6 : (((Rules.quantum q d h).under id e).under (fun k => max k 2) o).set 1 (4 * (rowParams w T).cap + 8 * m + 6) (rowParams w T).cap
      ((rowParams w T).cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (k := max 1 2) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
      push_cast
      rw [show max (1 : ℝ) 2 = 2 from max_eq_right one_le_two]
      linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (3963 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 3964 * (N * 3964) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have c1' : (w.cap : ℝ) ≤ 3963 := c1
  have c7 : ((w.cap + 1 : ℕ) : ℝ) ≤ 3964 := by push_cast; linarith
  have s' : (U * ((w.cap : ℝ) ^ 2 * (16 / 2 ^ 1000) + (w.cap + 1 : ℕ) * (2 * (1 / 2 ^ 361))) : ℝ) ≤
      U * (3963 ^ 2 * (16 / 2 ^ 1000) + 3964 * (2 * (1 / 2 ^ 361))) := by gcongr
  have s := (Count.sum_row hw T L n U 𝒜.shadow (μ := 16 / 2 ^ 1000) g6).trans (add_le_add le_rfl s')
  have p := Count.lattice_nonneg T L n U 𝒜.shadow
  refine b.trans ((add_le_add le_rfl (root_le (y := 1.004 * Count.lattice w T L n U 𝒜.shadow +
    U * (3963 ^ 2 * (16 / 2 ^ 1000) + 3964 * (2 * (1 / 2 ^ 361))) +
    N * (U * 3964 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 3964) / 2 ^ 512) (add_le_add (add_le_add (add_le_add s g4) g1) g5) (by positivity) g3')).trans ?_)
  have k : ((Rules.quantum q d h).under id e).collide 1 o (1 / 2 ^ 512) = (Rules.quantum q d h).collide 1 (o + 1 * e) (1 / 2 ^ 512) := rfl
  linarith
end Nilas.Count
