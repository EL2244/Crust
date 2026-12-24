import Extraction.Numbers
import Extraction.BrokenRuns
import EmulatorStatements
/-! Theorem 13.  Definitions used: Pic, hat, comp, weight, nn and cut (Picture.lean); Run, prog and kappa (Runs.lean); TrueRun;
Sys, tau, Phi, Simd, Dag, call, Accepted, final, Fails, risk, Holds, Ask and ok (Extractor.lean); called and det (TrueOracle.lean); picInd and picTot. -/
open Finset Classical Matrix Module MvPolynomial LowDegreeOracle QueryPcd
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcdResults
/-- The bound is (N √(nη) + √κ_q)², with ū = ιu + 1, η₁ = (n + ū)η and η₂ = (3n + u')η. -/
theorem bound_form (ι u u' n N k0 : ℕ) (t ε η : ℝ) : let ū : ℝ := ι * u + 1; let η₁ := (n + ū) * η; let η₂ := (3 * n + u') * η
    bound ι u u' n N k0 t ε η = (N * √(n * η) + √(4 * (t * √ε + 2.1 * √(n ^ 3 * η) + 2.1 * ū * √(n * η₁) + N * √(n * ū * η)) ^ 2 +
      8 * n ^ 2 * η₂ + (18 * k0 ^ 2 + 2 * n + 2) * η₁)) ^ 2 := by
  simp only [bound, kappa]; push_cast; rfl
section models
variable {K σ A Ty Sym Blk Ix St Wit Cl Co W Dig N Non M : Type} [Field K] [Fintype K] [Fintype σ] [Fintype A] [Fintype (A → K)]
  [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype W] [Fintype Non] [Nonempty Non] [Fintype M] {κ j N' k0 n n0 : ℕ} {t η : ℝ}
/-- Theorem 13, individual degree d ≥ 4. The run has weight j and N' simulations, and ends with a call of weight k0. -/
theorem extraction_individual {d : ℕ} (hd : 4 ≤ d) [Fintype (Dual K (restrictDegree σ K d) →ₗ[K] A → K)]
    (S : Sys K _ (A → K) Ty Sym Blk Ix St Wit Cl Co (σ → K) W Dig N (σ → Bool) (Lab (picInd K σ A hd n0))) (oracle : S.π = picInd K σ A hd n0)
    (nonce : Non → Dig) {log : M → Finset W} {v} (run : Run S.π S.cl S.out ∅ (S.ok (κ := κ) nonce) M log j t N' v) (J T claims)
    (last : ∀ m, S.π.weight S.cl (S.out (log m)) (J m) (T m) ≤ k0) (hn : j + k0 ≤ n) (room : n + max S.Z.O.u k0 ≤ n0)
    (probes : S.Z.O.u' ≤ S.Z.Lc.B') (digests : S.Z.Eta η) (rows : 0 ≤ S.Z.O.δ ∧ S.Z.O.δ ≤ η) (fresh : ∀ d, P (nonce · = d) ≤ η)
    (small : (n + (S.Z.O.u + 1) : ℕ) * η ≤ 1 / 1000) :
    S.risk log J T claims n v ≤ bound 1 S.Z.O.u S.Z.O.u' n N' k0 (t + √k0) S.Z.O.ε η := by
  have i : S.π.iota = 1 := by rw [oracle]; rfl
  have z : S.π.n0 = n0 := by rw [oracle]; rfl
  have := S.extraction nonce run J T claims last hn (by omega) (by omega) probes digests rows.1 rows.2 fresh (by rwa [i, one_mul])
  rwa [i] at this
/-- Theorem 13, total degree D ≥ m + 2δ + δ' and n₀ < 2^(δ-1). -/
theorem extraction_total {D δ δ' : ℕ} (hD : Fintype.card σ + 2 * δ + δ' ≤ D) (h0 : 2 * n0 < 2 ^ δ)
    [Fintype (Dual K (restrictTotalDegree σ K D) →ₗ[K] A → K)]
    (S : Sys K _ (A → K) Ty Sym Blk Ix St Wit Cl Co (σ → K) W Dig N (σ → Bool) (Lab (picTot K σ A hD h0))) (oracle : S.π = picTot K σ A hD h0)
    (nonce : Non → Dig) {log : M → Finset W} {v} (run : Run S.π S.cl S.out ∅ (S.ok (κ := κ) nonce) M log j t N' v) (J T claims)
    (last : ∀ m, S.π.weight S.cl (S.out (log m)) (J m) (T m) ≤ k0) (hn : j + k0 ≤ n) (room : n + max S.Z.O.u k0 ≤ n0)
    (probes : S.Z.O.u' ≤ S.Z.Lc.B') (digests : S.Z.Eta η) (rows : 0 ≤ S.Z.O.δ ∧ S.Z.O.δ ≤ η) (fresh : ∀ d, P (nonce · = d) ≤ η)
    (small : (n + (2 * S.Z.O.u + 1) : ℕ) * η ≤ 1 / 1000) :
    S.risk log J T claims n v ≤ bound 2 S.Z.O.u S.Z.O.u' n N' k0 (t + √k0) S.Z.O.ε η := by
  have i : S.π.iota = 2 := by rw [oracle]; rfl
  have z : S.π.n0 = n0 := by rw [oracle]; rfl
  have := S.extraction nonce run J T claims last hn (by omega) (by omega) probes digests rows.1 rows.2 fresh (by rwa [i])
  rwa [i] at this
end models

section any
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C M : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C] [Fintype W] [Fintype Cu] [Fintype Pt]
  [Fintype (Φ →ₗ[F] Y)] [Fintype M] (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
/-- Extraction does not change the law of the output and of H on App. At N = 0 it is their law under the true oracle. -/
theorem extraction_law (J T) (E : (W → Y) → M × (Pt → Option Y) × (Cu → Option Y) → Prop)
    (app : ∀ H H' m, (∀ w, S.App w → H w = H' w) → E H m → E H' m) :
    (∀ log v, nn (cut (fun x => E (fun w => tab x.2.1 (S.bits w)) x.2.2) (S.final log J T v)) =
      nn (cut (fun x => E (fun w => tab x.2.1 (S.bits w)) x.2.2) (S.π.hat (S.call J T) *ᵥ v))) ∧
    ∀ χ, nn (cut (fun x => E (fun w => tab x.2.1 (S.bits w)) x.2.2) (S.final (fun _ => ∅) J T (S.π.plain χ))) =
      nn (cut (fun x => E (fun w => x.1 (S.Z.Lc.e w)) x.2) (S.called J T χ)) :=
  ⟨fun log v => S.law log J T v E app, fun χ => S.true_law J T χ E app⟩
/-- Soundness under the true oracle f: an accepted claim has a finite tree of witnesses that satisfy Φ under f. -/
theorem soundness {j k0 n : ℕ} {t η : ℝ} {χ} (run : TrueRun S.π S.cl (S.out ∅) M j t χ) (J T)
    (claims : M × (Pt → Option Y) × (Cu → Option Y) → List (Kid St Cl W Blk Co)) (last : ∀ m, S.π.weight S.cl (S.out ∅) (J m) (T m) ≤ k0) (hn : j + k0 ≤ n) (room : n + max S.Z.O.u k0 ≤ S.π.n0)
    (probes : S.Z.O.u' ≤ S.Z.Lc.B') (digests : S.Z.Eta η) (rows : 0 ≤ S.Z.O.δ ∧ S.Z.O.δ ≤ η)
    (small : (n + (S.π.iota * S.Z.O.u + 1) : ℕ) * η ≤ 1 / 1000) :
    nn (cut (fun x => ∃ k ∈ claims x.2, S.Accepted (J x.2.1) (T x.2.1) x.2.2 k ∧ ¬ S.Holds (fun w => x.1 (S.Z.Lc.e w)) k.1)
      (S.called J T χ)) ≤ bound S.π.iota S.Z.O.u S.Z.O.u' n 0 k0 (t + √k0) S.Z.O.ε η := by
  have := rows.1.trans rows.2
  rw [bound, Nat.cast_zero, zero_mul, zero_add, Real.sq_sqrt (by unfold kappa; positivity)]
  exact S.soundness run J T claims last hn (by omega) (by omega) probes digests rows.1 rows.2 small

/-! ### What the definitions say -/
/-- The measured state has norm 1, and the risk is its weight on failures. -/
theorem risk_form {κ j N' n : ℕ} {t} {Non : Type} [Fintype Non] [Nonempty Non] {nonce : Non → Dig} {log : M → Finset W} {v}
    (run : Run S.π S.cl S.out ∅ (S.ok (κ := κ) nonce) M log j t N' v) (J T claims) : nn (S.final log J T v) = 1 ∧
    S.risk log J T claims n v = ∑ x, if (∃ k ∈ claims x.2.2, S.Accepted (J x.2.2.1) (T x.2.2.1) x.2.2.2 k ∧
      ¬ S.Dag x.2.1 (log x.2.2.1) (S.q0 x.2.2.2.2) (fun w => tab x.2.1 (S.bits w)) k) ∨ n < #(S.entries x.2.1)
      then ‖S.final log J T v x‖ ^ 2 else 0 := by
  refine ⟨?_, (nn_cut _ _).trans (sum_congr rfl fun x _ => by congr)⟩
  rw [Sys.final, S.π.nn_comp, S.π.nn_hat (S.call_iso J T)]
  clear J T claims
  induction run with
  | start m0 =>
    have := S.π.plain_law (cl := S.cl) (Sys.det fun _ : Φ →ₗ[F] Y => m0) fun _ _ => True
    rwa [cut_true, Sys.nn_det _ _ fun _ => trivial] at this
  | step _ _ _ _ iso _ _ ih => rwa [S.π.nn_hat iso]
  | sim q _ _ ok ih =>
    rw [show prog _ _ = progω q fun _ => _ from rfl, nn_progω _ fun m => by obtain ⟨a, e, -⟩ := ok m; rw [e]; exact a.mu0 _ _, ← ih, nn_split]
    have : ∀ m, ∑ ω, (q m).μ ω = 1 := fun m => by obtain ⟨a, e, -⟩ := ok m; rw [e]; exact a.total _ _
    simp only [← sum_mul, this, one_mul]
/-- A node that is not simulated has its last cell among the entries. Its statement is read there, its witness is Ext of what is read, the circuit accepts it, its gates in App are true, and its children unfold. -/
theorem dag_form (D lg q0 H k) : S.Dag D lg q0 H k ↔ S.Simd D lg q0 k ∨ (k.2.2.1 ∈ S.entries D ∧ ∃ p, S.tau D k.2.2.1 = some p ∧
    S.H.stmt p = (k.1, k.2.1) ∧ S.Circ (S.ixs (S.Z.which k.1)) k.1 (S.Z.O.Ext p) ∧ (∀ g ∈ S.Z.O.gates (S.Z.O.Ext p), ∀ w, S.App w → g.1 = S.Z.Lc.cube w → g.2 (H w)) ∧
    ∀ k' ∈ S.Z.kids k.1 (S.Z.O.Ext p), S.Dag D lg q0 H k') :=
  ⟨fun d => by
    cases d with
    | sim s => exact .inl s
    | node p a b s c d => exact .inr ⟨mem_filter.2 ⟨mem_univ _, S.Z.round_hd _ (Sys.parse_round b), a⟩, p, b, s, c.1, c.2, d⟩,
  fun h => h.elim .sim fun ⟨a, p, b, s, c, d, e⟩ => .node p (mem_filter.1 a).2.2 b s ⟨c, d⟩ e⟩
/-- The nodes that are not simulated have at most as many statements as the database has entries. -/
theorem dag_count (D lg q0 H) : ∃ L : Finset (St × Cl), #L ≤ #(S.entries D) ∧
    ∀ k, S.Dag D lg q0 H k → S.Simd D lg q0 k ∨ (k.1, k.2.1) ∈ L :=
  ⟨(S.entries D).biUnion fun a => ((S.tau D a).map S.H.stmt).toFinset, (card_biUnion_le_card_mul _ _ 1 fun a _ => by
    cases S.tau D a <;> simp).trans_eq (mul_one _), fun k d => ((dag_form S D lg q0 H k).1 d).imp id fun ⟨a, p, b, s, _⟩ =>
      mem_biUnion.2 ⟨_, a, by simp [b, s]⟩⟩
/-- The DAG is finite: with nothing simulated it gives a tree of witnesses, and a statement whose every witness names it again has none. -/
theorem dag_finite (D q0 H) : (∀ k, S.Dag D ∅ q0 H k → S.Holds H k.1) ∧
    ∀ x, (∀ c, ∃ k ∈ S.Z.kids x c, k.1 = x) → ¬ S.Holds H x :=
  ⟨fun _ d => d.holds, fun x h p => by
    induction p with
    | mk c _ _ ih => obtain ⟨k, m, e⟩ := h c; exact ih k m (e ▸ h)⟩
/-- The extractor does not read App. -/
theorem reads_outside_app (D o w) : S.q (Function.update D none o) w = S.q D w := Sys.q_congr fun _ => by simp
/-- A simulated node reaches a programmed first cell, and is on the statement whose hashes the last call found under it. -/
theorem simulated_form {D lg q0 k} (h : S.Simd D lg q0 k) : ∃ a ∈ lg, S.Z.M.kind a = .first ∧
    (∃ sk, S.Z.M.ChHeads (S.q D) sk ∧ sk.first = a ∧ sk.top = k.2.2.1) ∧ ∀ x, S.Z.M.Under q0 (S.H.encx x) a → k.1 = x := by
  obtain ⟨sk, a, b, c, d⟩ := h
  refine ⟨_, c, ?_, ⟨sk, a.mono fun w y e => ?_, rfl, b⟩, d⟩
  · clear b c d
    induction a with
    | start h => exact h
    | next _ _ _ ih => exact ih
  · rw [← e]; exact (Sys.q_congr fun _ => (Sys.under_sub (Sys.q_some e).2).1).symm
/-- On the answers of f, a claim is accepted only if the verifier accepts it under f and the honest index. -/
theorem accepted_form {f J T k} (h : S.Accepted J T (S.tbl f J T) k) :
    S.Z.Accept (S.Z.tab f fun w => S.bits w ∈ T) k.1 k.2.1 k.2.2.1 k.2.2.2 ∧
    S.Z.Indexed (S.Z.tab f fun w => S.bits w ∈ T) S.ixs (S.Z.key k.1) ∧ S.Z.O.tru f k.2.1 := by
  have s : (S.q0 (S.tbl f J T).2).Sub (S.Z.tab f fun w => S.bits w ∈ T) := fun w y e => by
    by_cases n : S.App w
    · simp [Sys.q0, n] at e
    by_cases m : S.bits w ∈ T
    · rw [S.q0_tbl n m] at e; exact PCDBlocks.tab_some.2 ⟨m, Option.some.inj e⟩
    · simp [Sys.q0, Sys.tbl, m] at e
  exact ⟨h.1.mono s, h.2.1.imp id fun a ν => let ⟨r, b, c⟩ := a ν; ⟨r, b.mono s, c.mono s⟩, h.2.2 f rfl⟩
/-- Conversely, it is accepted if the answers outside App make the verifier accept and all the answers fix the test f(Z) = v. -/
theorem accepted_of {f J T k} (a : S.Z.Accept (S.Z.tab f fun w => ¬ S.App w ∧ S.bits w ∈ T) k.1 k.2.1 k.2.2.1 k.2.2.2)
    (i : S.Z.Indexed (S.Z.tab f fun w => ¬ S.App w ∧ S.bits w ∈ T) S.ixs (S.Z.key k.1))
    (t : ∀ g : Φ →ₗ[F] Y, (∀ z ∈ J, g (S.Z.Lc.ev z) = f (S.Z.Lc.ev z)) → S.Z.O.tru g k.2.1) : S.Accepted J T (S.tbl f J T) k := by
  have s : (S.Z.tab f fun w => ¬ S.App w ∧ S.bits w ∈ T).Sub (S.q0 (S.tbl f J T).2) := fun w y e => by
    obtain ⟨⟨n, m⟩, rfl⟩ := PCDBlocks.tab_some.1 e
    exact S.q0_tbl n m
  exact ⟨a.mono s, i.imp id fun a ν => let ⟨r, b, c⟩ := a ν; ⟨r, b.mono s, c.mono s⟩,
    fun g e => t g fun z hz => by simpa [Sys.tbl, hz] using congrFun (congrArg Prod.fst e) z⟩
/-- Without collisions, the extractor reads the transcript that the entries hold under a chain of round cells. -/
theorem tau_form {D sk} (nc : S.Z.M.NoColl (S.q D)) (k : S.Z.M.ChHeads (S.q D) sk) :
    S.tau D sk.top = some (S.Z.M.tr (S.q D) (S.cv D) sk) := (Sys.tau_eq nc k).2
/-- Any request is allowed at any time, at the weight of its cells. -/
theorem any_request {κ : ℕ} {Non : Type} [Fintype Non] (nonce : Non → Dig) (a : S.Ask κ) (lg) : S.ok nonce lg (a.req nonce lg) a.len :=
  ⟨a, rfl, le_rfl⟩
/-- In the plain picture a call returns what the cells hold, programmed values included. -/
theorem call_form (J T) (v : QueryPcd.Ix C S.cl Y M → ℂ) (x) (h : (S.π.hat (S.call J T) *ᵥ v) x ≠ 0) :
    ∀ p ∈ T x.2.2.1, x.2.2.2.2 p = some (tab x.2.1 p) := fun p hp => by
  obtain ⟨y, a, -⟩ := mulVec_ne h
  unfold Pic.hat at a
  split_ifs at a with e
  · obtain ⟨f, m, n⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.1 a).2
    have := S.call_ne (mul_ne_zero_iff.1 n).2
    rw [this] at hp ⊢
    simp only [Sys.tbl, if_pos hp, e, (mem_filter.1 m).2]
  · exact absurd rfl a
/-- Programming keeps the norm, puts the drawn values in its cells, logs them and changes no other cell. -/
theorem program_form {κ : ℕ} {Non : Type} [Fintype Non] [Nonempty Non] (nonce : Non → Dig) (a : M → S.Ask κ) (lg : M → Finset W)
    (v : QueryPcd.Ix C S.cl Y M → ℂ) : nn (prog (fun m => (a m).req nonce (lg m)) v) = nn v ∧
    ∀ c D m ω z, prog (fun m => (a m).req nonce (lg m)) v (c, D, m, ω, z) ≠ 0 →
      (∀ k : Fin κ, k.1 < (a m).len → (a m).at nonce ω k ∈ ((a m).req nonce (lg m)).nl ω ∧ ∀ i,
        S.q D (S.Z.blk i ((a m).at nonce ω k)) = some (ω.2 k i) ∧ S.Z.O.kap (ω.2 k i) = S.Z.O.kap ((a m).coin k i)) ∧
      ∃ D0, v (c, D0, m) ≠ 0 ∧ ∀ i ∉ ((a m).req nonce (lg m)).X ω, D0 i = D i := by
  refine ⟨?_, fun c D m ω z h => ?_⟩
  · rw [show prog _ v = progω _ fun _ => v from rfl, nn_progω _ fun m => (a m).mu0 nonce _, nn_split]
    simp only [← sum_mul, Sys.Ask.total, one_mul]
  simp only [prog] at h
  split_ifs at h with b
  swap; · exact absurd rfl h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  refine ⟨fun k hk => ⟨mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hk⟩)), fun i => ⟨?_, ?_⟩⟩, _, h2,
    fun i hi => if_neg hi⟩
  · obtain ⟨r, n⟩ := (a m).at_round nonce (ω := ω) k
    rw [Sys.q_of (S.blk_app r n i), S.Z.hd_blk _ i r, b.1 _ (((a m).mem_X nonce _).2 ⟨k, hk, rfl⟩), (a m).y_eq nonce _ hk, Option.map_some, Sys.val,
      dif_pos (S.cl_blk r n i), S.valOf_blk r, add_sub_cancel]
  · by_contra n
    refine h1 ?_
    simp only [Sys.Ask.req]
    rw [prod_eq_zero (mem_univ k) (prod_eq_zero (mem_univ i) (if_neg n))]; simp
/-- With a constant nonce the first cell is known in advance. -/
theorem constant_nonce {κ : ℕ} {Non : Type} [Fintype Non] [Nonempty Non] (d : Dig) (a : S.Ask κ) (lg) (k : Fin κ) (hk : k.1 < a.len)
    (first : a.prev k = none) : (a.req (fun _ : Non => d) lg).pr (fun ω => some (a.cell k d) ∈ (a.req (fun _ : Non => d) lg).X ω) = 1 := by
  rw [← a.total (fun _ : Non => d) lg]
  exact sum_congr rfl fun ω _ => if_pos ((a.mem_X _ _).2 ⟨k, hk, by simp [Sys.Ask.at, first]⟩)
/-- The database starts empty, in a state of norm 1. -/
theorem starts_empty (m0 : M) :
    let v := S.π.comp (cl := S.cl) (fun _ : M => S.out ∅) *ᵥ S.π.plain (Sys.det fun _ => m0)
    nn v = 1 ∧ ∀ x, v x ≠ 0 → S.entries x.2.1 = ∅ := by
  let A : Ana S.π S.cl (Finset W) Unit 0 0 0 0 :=
    { app := none, out := S.out, l0 := ∅, out0 := by simp [Sys.out], tr := fun _ _ => (), tr_self := fun _ _ _ => rfl
      tr_thin := fun _ _ _ _ => ⟨∅, by simp, fun _ _ => rfl⟩, u := 0, J := fun _ _ => ∅, J_card := fun _ _ => le_rfl
      Bad := fun _ _ _ _ => False, Bad_inv := fun _ _ _ _ _ _ => id, Bad_far := fun _ _ _ _ h => h.elim, Bad_den := fun _ _ _ => P_false.le
      Unc := fun _ _ => False, unc0 := fun _ _ => id, unc_thin := fun _ _ _ _ _ _ => ⟨∅, by simp, fun _ _ => rfl⟩ }
  refine ⟨?_, fun x h => card_eq_zero.1 (Nat.le_zero.1 ((S.entries_le _).trans ((A.start m0).sup x h).2.1))⟩
  have := S.π.plain_law (cl := S.cl) (Sys.det fun _ : Φ →ₗ[F] Y => m0) fun _ _ => True
  rw [cut_true, Sys.nn_det _ _ fun _ => trivial] at this
  rw [S.π.nn_comp]; exact this
/-- A cube point has weight 1, or 0 in App, any other point has weight ι, and weights add at most. A step that names no point does not depend on f. -/
theorem weight_form (w z) : S.π.weight S.cl (S.out ∅) ∅ {S.bits w} = (if S.App w then 0 else 1) ∧
    S.π.weight S.cl (S.out ∅) {z} ∅ = S.π.iota ∧ (∀ o J T, S.π.weight S.cl o J T ≤ S.π.iota * #J + #T) ∧
    ∀ O : (Φ →ₗ[F] Y) → Matrix M M ℂ, S.π.Reads O (fun _ => ∅) (fun _ => ∅) (fun _ => ∅) (fun _ => ∅) → ∀ f, O f = O 0 := by
  refine ⟨?_, by simp [Pic.weight], fun _ _ _ => add_le_add le_rfl ((card_le_card sdiff_subset).trans card_image_le), fun O h f => Matrix.ext fun m' m => by
    simpa using h.inv 0 f m' m ((S.van_iff _ _).2 (by simp)) (by simp)⟩
  split_ifs with a
  · simp [Pic.weight, S.cl_app a, Sys.out]
  · simp [Pic.weight, S.cl_bits a, Sys.out, sdiff_singleton_eq_erase]
end any

/-! ### Instances -/
section proto
open CurveInstance
variable {K : Type} [Field K] [Fintype K] (A : Par K)
/-- The one-curve protocol meets the hypotheses at m = 1312, a = 8, D = 2048 and |K| = 2^128. With weight 2^40 and 2^30 simulations,
extraction fails with probability at most 2^-20. -/
theorem curve_extraction (hK : Fintype.card K = 2 ^ 128) {M : Type} [Fintype M] {κ j N k0 : ℕ} {t log v}
    (run : Run (proto K) (curveSys A).cl (curveSys A).out ∅ ((curveSys A).ok (κ := κ) id) M log j t N v) (J T claims)
    (last : ∀ m, (proto K).weight (curveSys A).cl ((curveSys A).out (log m)) (J m) (T m) ≤ k0) (hn : j + k0 ≤ 2 ^ 40)
    (ht : t + √k0 ≤ 2 ^ 40) (hN : N ≤ 2 ^ 30) :
    (curveSys A).risk log J T claims (2 ^ 40) v ≤ 1 / 2 ^ 20 := curve_bound A hK run J T claims last hn ht hN
/-- A run: any unitary U on the point and value registers, which can put the point in superposition over all points, then the usual
query, then a simulated proof. -/
theorem curve_run (U : Matrix (Pt K × Y K × Unit) (Pt K × Y K × Unit) ℂ) (hU : Uᴴ * U = 1) :
    Run (proto K) (curveSys A).cl (curveSys A).out ∅ ((curveSys A).ok (κ := 3) id) _ (fun x => ((curveAsk A 0 0 0).req id ∅).nl x.2.1)
      (0 + 0 + 2 + 3) (0 + √(0 : ℕ) + √(2 : ℕ)) (0 + 1) (prog (fun _ => (curveAsk A 0 0 0).req id ∅)
        ((proto K).hat (query (M := Unit)) *ᵥ ((proto K).hat (fun _ => U) *ᵥ (proto K).plain fun x =>
          if x.2 = (0, 0, ()) then ((√(Fintype.card (Dual K (V K) →ₗ[K] Y K)))⁻¹ : ℝ) else 0))) := by
  have q := query_step (M := Unit) (locator_total K (Fin 1312) (Fin 8 → K) (D := 2048) (δ := 127) (δ' := 23) (n0 := 2 ^ 125)
    (by simp) (by norm_num)).choose_spec.choose_spec ((mem_restrictTotalDegree _ _ _).2 (by simp)) (char_exists K).choose_spec one_le_two
  have r0 := Run.step (π := proto K) (cl := (curveSys A).cl) (out := (curveSys A).out) (l0 := ∅) (ok := (curveSys A).ok (κ := 3) id)
    (log' := fun _ => ∅) (fun _ => U) (J := fun _ => ∅) (S := fun _ => ∅) (J' := fun _ => ∅) (S' := fun _ => ∅) 0 (.start (0, 0, ()))
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩ (fun _ => by convert hU) (fun _ _ _ _ => rfl) fun _ => by simp [Pic.weight]
  have r := Run.step (log' := fun _ => ∅) (query (M := Unit)) 2 r0 q.1 (fun f => by
      ext a b
      have := congrFun (congrFun (q.2.1 f) a) b
      simp only [mul_apply, one_apply] at this ⊢
      convert this) (fun _ _ _ _ => rfl)
    fun m => point_weight A m.1 _
  convert r.sim (fun _ => (curveAsk A 0 0 0).req id ∅) 3 fun _ => ⟨_, rfl, le_rfl⟩
end proto
/-- The page's profile P1: ε = 2^-128, η = 2^-256, u, u' ≤ 2^23, ι = 2. The bound is below 1/2 at 2^62 single queries on the cube,
also beside 2^46 simulations. -/
theorem bound_P1 {u u' N k0 : ℕ} (hu : u ≤ 2 ^ 23) (hu' : u' ≤ 2 ^ 23) (hN : N ≤ 2 ^ 46) (hk : k0 ≤ 2 ^ 62) :
    bound 2 u u' (2 ^ 62) N k0 (2 ^ 62) (1 / 2 ^ 128) (1 / 2 ^ 256) < 1 / 2 := p1 hu hu' hN hk
section toys
variable {F Φ Y Pt Dig Co Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y] [Fintype C]
  [Fintype Dig] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] (π : Pic (Φ →ₗ[F] Y) Cu Y C Pt) (τ : Y → Dig) (kap : Y → Co)
/-- (H2) and the term in u' are needed. With one probe, round error μ and u' η ≥ 1, seven calls make extraction fail for certain. -/
theorem aimed_probes (Lc bits) (L : Link Lc π bits) (μ hμ) : let S := aimSys π τ kap Lc bits L μ hμ
    S.Z.O.u = 1 ∧ S.Z.O.ε = μ ∧ S.Z.O.u' = Fintype.card Dig ∧ ∃ (M : Type) (_ : Fintype M) (χ : _) (T : M → Finset Cu) (claims : _),
      TrueRun π S.cl (S.out ∅) M 3 3 χ ∧ (∀ m, π.weight S.cl (S.out ∅) ∅ (T m) ≤ 4) ∧
      S.risk (fun _ => ∅) (fun _ => ∅) T claims 7 (π.plain χ) = 1 :=
  ⟨rfl, rfl, rfl, aim_run π τ kap Lc bits L μ hμ⟩
/-- A scheme with a gate in App. Five calls make a claim with a child that is accepted for certain, and its tree of witnesses holds
a preimage in App. -/
theorem child_and_gate (Lc bits) (L : Link Lc π bits) (η hη) (s : Dig) : let S := toySys π τ kap Lc bits L η hη
    (∃ (M : Type) (_ : Fintype M) (χ : _) (T : M → Finset Cu) (k : _ → Kid _ _ _ _ _), TrueRun π S.cl (S.out ∅) M 2 2 χ ∧
      (∀ m, π.weight S.cl (S.out ∅) ∅ (T m) ≤ 3 ∧ #(T m) ≤ 3) ∧ (∀ m, (k m).1.1 = 2) ∧
      nn (cut (fun x => S.Accepted ∅ (T x.2.2.1) x.2.2.2 (k x.2.2)) (S.final (fun _ => ∅) (fun _ => ∅) T (π.plain χ))) = 1) ∧
    ∀ H y d, S.Holds H (2, s, y, d) → τ (H (0, s, s, s)) = y :=
  ⟨toy_run π τ kap Lc bits L η hη s, fun _ _ _ => toy_child π τ kap Lc bits L η hη⟩
/-- The bound on digests is needed. A committed guess at the challenge has round error μ and no probes, but with a constant digest
three calls make extraction fail for certain. -/
theorem constant_digest [Fintype Co] (Lc bits) (L : Link Lc π bits) (μ hμ) (const : ∀ y, τ y = τ 0) :
    let S := guessSys π τ kap Lc bits L μ hμ
    S.Z.O.u = 0 ∧ S.Z.O.u' = 0 ∧ S.Z.O.ε = μ ∧ ∃ (M : Type) (_ : Fintype M) (χ : _) (T : M → Finset Cu) (claims : _),
      TrueRun π S.cl (S.out ∅) M 1 1 χ ∧ (∀ m, π.weight S.cl (S.out ∅) ∅ (T m) ≤ 2) ∧
      S.risk (fun _ => ∅) (fun _ => ∅) T claims 3 (π.plain χ) = 1 :=
  ⟨rfl, rfl, rfl, guess_run π τ kap Lc bits L μ hμ const⟩
/-- Fresh nonces are needed. With one probe and round error μ, but a constant nonce, six calls and one simulated cell make extraction
fail for certain: the simulator is asked for the challenge that makes an earlier one bad. -/
theorem constant_nonce_wins [Fintype Co] (Lc bits) (L : Link Lc π bits) (μ hμ) : let S := probeSys π τ kap Lc bits L μ hμ
    S.Z.O.u = 1 ∧ S.Z.O.u' = 1 ∧ S.Z.O.ε = μ ∧ ∃ (M : Type) (_ : Fintype M) (log v : _) (T : M → Finset Cu) (claims : _),
      Run π S.cl S.out ∅ (S.ok (κ := 1) fun _ : Unit => τ 0) M log 3 2 1 v ∧ (∀ m, π.weight S.cl (S.out (log m)) ∅ (T m) ≤ 4) ∧
      S.risk log (fun _ => ∅) T claims 7 v = 1 := by
  intro S
  refine ⟨rfl, rfl, rfl, ?_⟩
  let w0 : Fin 4 × Dig × Co := (0, τ 0, kap 0)
  let w1 : Y → Fin 4 × Dig × Co := fun y => (1, τ y, kap 0)
  let w2 : Y → Fin 4 × Dig × Co := fun y => (2, τ y, kap y)
  let a : Fin 4 × Dig × Co := (3, τ 0, kap 0)
  have r0 : TrueRun S.π S.cl (S.out ∅) Unit 0 0 (Sys.det fun _ => ()) := .start ()
  have r2 := (S.ask_point (S.ask_point r0 fun _ => w0) fun m => w1 m.2).run (S.ok (κ := 1) fun _ : Unit => τ 0)
  have r3 := r2.sim (fun m => (probeAsk π τ kap Lc bits L μ hμ m.2).req (fun _ : Unit => τ 0) ∅) 1 fun _ => ⟨_, rfl, le_rfl⟩
  rw [show (0 + 1 + 1 : ℝ) = 2 by norm_num] at r3
  let T : ((Unit × Y) × Y) × (Unit × (Fin 1 → Unit → Y)) × DB S.cl Y → Finset Cu :=
    fun m => {bits w0, bits (w1 m.1.1.2), bits (w2 m.1.2), bits a}
  let k : (((Unit × Y) × Y) × (Unit × (Fin 1 → Unit → Y)) × DB S.cl Y) × (Pt → Option Y) × (Cu → Option Y) →
      Kid Unit Co (Fin 4 × Dig × Co) Unit Co := fun m => ((), kap m.1.1.2, w2 m.1.1.2, fun w _ => kap ((S.q0 m.2.2 w).getD 0))
  refine ⟨_, inferInstance, _, _, T, fun m => [k m], r3, fun m => (S.weight_le _ _).trans card_le_four, ?_⟩
  rw [← (risk_form (n := 7) S r3 (fun _ => ∅) T fun m => [k m]).1, Sys.risk]
  refine congrArg nn ((cut_congr (E' := fun _ => True) fun x z => iff_true_intro (.inl ⟨_, List.mem_singleton.2 rfl, ?_, fun d => ?_⟩)).trans
    (cut_true _))
  swap
  · cases d with
    | node p _ _ _ c => exact c.1
    | sim s =>
      obtain ⟨sk, c, t, m, -⟩ := s
      refine probe_chain τ kap Lc μ hμ c (by rw [t]; exact (by decide : (2 : Fin 4) ≠ 3)) ?_
      simp only [Sys.Ask.req, Sys.Ask.heads, empty_union, mem_image] at m
      obtain ⟨j, -, e⟩ := m
      rw [← e]; rfl
  obtain ⟨⟨c, D, m⟩, p, z⟩ := mulVec_ne z
  rw [(ctl_ne p).2.1]
  have cf := call_form S _ _ _ _ z
  obtain ⟨⟨c', D', ⟨⟨_, y0⟩, y1⟩, ω, sp⟩, p', z2⟩ := mulVec_ne z
  obtain ⟨e, -, f', g⟩ := S.π.hat_ne (S.call_reads _ T) p'
  obtain rfl : D = D' := e
  obtain ⟨m, rec⟩ := m
  obtain rfl : m = _ := congrArg Prod.fst (S.call_ne g)
  obtain ⟨pg, D0, z3, same⟩ := (program_form S (fun _ : Unit => τ 0) (fun m : (Unit × Y) × Y => probeAsk π τ kap Lc bits L μ hμ m.2)
    (fun _ => ∅) _).2 _ _ _ _ _ z2
  obtain ⟨f, hf, hm⟩ : ∃ f, S.π.r f = tab D0 ∧ (((), y0), y1) = (((), f (Lc.e w0)), f (Lc.e (w1 (f (Lc.e w0))))) := by
    unfold Pic.plain at z3
    split_ifs at z3
    · obtain ⟨f, a, b⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.1 z3).2
      exact ⟨f, (mem_filter.1 a).2, by_contra fun n => (mul_ne_zero_iff.1 b).2 (if_neg n)⟩
    · exact absurd rfl z3
  cases hm
  have q : ∀ w, bits w ∈ T ((((), f (Lc.e w0)), f (Lc.e (w1 (f (Lc.e w0))))), ω, sp) → S.q0 rec.2 w = some (tab D (bits w)) := fun w h => by
    have : rec.2 (bits w) = _ := cf _ h
    simp only [Sys.q0]
    rw [if_neg (show ¬ S.App w from id), show S.bits w = bits w from rfl, this]; exact congrArg some (zero_add _)
  have old : ∀ w : Fin 4 × Dig × Co, w.1 ≠ 3 → tab D (bits w) = f (Lc.e w) := fun w n => by
    rw [← L.r_eq, show π.r f = _ from hf]
    unfold tab
    rw [same _ fun h => ?_]
    obtain ⟨j, -, e⟩ := ((probeAsk π τ kap Lc bits L μ hμ _).mem_X _ _).1 h
    have := (S.cl_bits (w := w) id).symm.trans e
    exact n (by cases this; rfl)
  have q0 := (q w0 (by simp [T])).trans (congrArg some (old _ (by decide : (0 : Fin 4) ≠ 3)))
  have q1 := (q (w1 (f (Lc.e w0))) (by simp [T])).trans (congrArg some (old _ (by decide : (1 : Fin 4) ≠ 3)))
  have q2 := q (w2 (f (Lc.e (w1 (f (Lc.e w0)))))) (by simp [T])
  have co : ∀ w y, S.q0 rec.2 w = some y → S.Z.Coins (S.q0 rec.2) (fun w _ => kap ((S.q0 rec.2 w).getD 0)) w :=
    fun w y e i => ⟨_, e, by beta_reduce; rw [e]; exact if_neg id⟩
  let one : Fin 4 × Dig × Co → Word (Fin 4) (Fin 4 × Dig × Co) := fun w p => if p = [] then some w else none
  have un : ∀ w, S.Z.M.Under (S.q0 rec.2) (one w) w := fun w p s e => by
    simp only [one] at e
    split_ifs at e with c
    cases e; subst c; exact ⟨_, .nil _, rfl⟩
  refine ⟨⟨.next (.next (.start w0) () (w1 (f (Lc.e w0)))) () (w2 (f (Lc.e (w1 (f (Lc.e w0)))))),
    .next (.next (.start (one _)) _ (one _)) _ (one _), .next (.next (.start rfl) ⟨q0, rfl, rfl⟩ rfl) ⟨q1, rfl, rfl⟩ rfl, rfl, ⟨_, q2⟩,
    ⟨⟨trivial, co _ _ q0⟩, co _ _ q1⟩, co _ _ q2, .next (.next (.start (un _)) (un _)) (un _),
    ⟨one w0, fun _ => kap ((S.q0 rec.2 w0).getD 0), one (w1 (f (Lc.e w0))), one (w2 (f (Lc.e (w1 (f (Lc.e w0)))))), _, ?_, rfl⟩,
    .inl trivial⟩, .inl trivial, fun g e => ?_⟩
  · exact congrArg (fun r => Pre.next _ r _) (funext fun _ => congrArg kap (congrArg (·.getD 0) q1))
  · have a1 := q a (by simp [T])
    rw [← show S.tbl g _ _ = rec from e, S.q0_tbl id (by simp [T, S, probeSys])] at a1
    obtain ⟨b1, b2⟩ := (pg 0 Nat.one_pos).2 ()
    have b3 : S.q D a = some (ω.2 0 ()) := b1
    have b4 : tab D (bits a) = ω.2 0 () := by
      simp only [Sys.q, Sys.raw] at b3
      rw [if_neg (show ¬ S.App a from id), Option.map_eq_some_iff] at b3
      obtain ⟨y, h1, h2⟩ := b3
      unfold tab
      rw [show (D (S.cl (bits a))).map (· ⟨_, rfl⟩) = some y from h1]; exact (zero_add _).symm.trans h2
    show kap (g (Lc.e a)) = _
    rw [show g (Lc.e a) = ω.2 0 () from ((zero_add _).symm.trans (Option.some.inj a1)).trans b4]
    exact b2
end toys
/-- Both models are such oracles. -/
theorem links (K σ A : Type) [Field K] [Fintype K] [Fintype σ] [Fintype A] {W : Type} [Fintype W] (bits : W ↪ (σ → Bool)) :
    (∀ d (hd : 4 ≤ d) n0 B B', Link (locIndiv bits bits.injective (by omega : 3 ≤ d) B B') (picInd K σ A hd n0) bits) ∧
    ∀ D δ δ' n0 dl (hD : Fintype.card σ + 2 * δ + δ' ≤ D) (hn : 2 * n0 < 2 ^ δ) (h : Fintype.card σ + dl + δ' ≤ D),
      Link (locTotal bits bits.injective h) (picTot K σ A hD hn) bits :=
  ⟨fun _ hd => link_ind K σ A bits hd, fun _ _ _ _ _ => link_tot K σ A bits⟩
end QueryPcdResults
#print axioms QueryPcdResults.bound_form
#print axioms QueryPcdResults.extraction_individual
#print axioms QueryPcdResults.extraction_total
#print axioms QueryPcdResults.extraction_law
#print axioms QueryPcdResults.soundness
#print axioms QueryPcdResults.risk_form
#print axioms QueryPcdResults.dag_form
#print axioms QueryPcdResults.dag_count
#print axioms QueryPcdResults.dag_finite
#print axioms QueryPcdResults.reads_outside_app
#print axioms QueryPcdResults.simulated_form
#print axioms QueryPcdResults.accepted_form
#print axioms QueryPcdResults.accepted_of
#print axioms QueryPcdResults.tau_form
#print axioms QueryPcdResults.any_request
#print axioms QueryPcdResults.call_form
#print axioms QueryPcdResults.program_form
#print axioms QueryPcdResults.constant_nonce
#print axioms QueryPcdResults.starts_empty
#print axioms QueryPcdResults.weight_form
#print axioms QueryPcdResults.curve_extraction
#print axioms QueryPcdResults.curve_run
#print axioms QueryPcdResults.bound_P1
#print axioms QueryPcdResults.aimed_probes
#print axioms QueryPcdResults.child_and_gate
#print axioms QueryPcdResults.constant_digest
#print axioms QueryPcdResults.constant_nonce_wins
#print axioms QueryPcdResults.links
