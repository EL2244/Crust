import Pingo.Powers.Witness.Game
import Pingo.Powers.Main
import Common.Tools.Calls
import Common.Tools.Prog
/-! # The honest run in the ideal world, and a functionality with wrong powers

The environment runs a pool honestly and then reads all pieces under its name. In the real world the points always share `λ z^u`.
By Theorem P they do so in the ideal world but for the bound. A world that adds one to each point is told apart. -/
noncomputable section
namespace Pingo.Powers.Witness
open Common Finset Function Classical Setting Proof
open scoped ENNReal
variable {G : Setting}

section Calls
variable {o : G.Call → Bool} {k : ℕ} (p : G.Plan)

theorem ask_calls {β : Type} (z : β) {f : Fin G.T → Prog G.Call (Call.Ans G) β} (h : ∀ j, (f j).Calls o k) :
    (p.ask z f).Calls o (G.T * k) := Prog.Calls.each fun j => Prog.Calls.ite (h j) trivial

theorem rounds_calls (h1 : ∀ z, (o (.hash z)).toNat ≤ k) (h2 : ∀ i ν e, (o (.reply i ν e)).toNat ≤ k) (ν) :
    ∀ n v y, (p.rounds ν n v y).Calls o (n * ((G.T + 1) * k))
  | 0, _, _ => trivial
  | n + 1, v, y => by
    refine Prog.Calls.bind_le (a := k) (b := G.T * k + n * ((G.T + 1) * k)) ?_ (fun a => ?_) (by ring_nf; rfl)
    · unfold advance
      split
      · trivial
      · exact ⟨h1 _, fun _ => trivial⟩
    · cases a with
      | none => trivial
      | some v' =>
        exact Prog.Calls.bind (ask_calls p _ fun j => ⟨h2 .., fun _ => trivial⟩) fun y' => rounds_calls h1 h2 ν n v' y'

theorem run_calls : p.run.Calls o (2 + 4 * G.T + 31 * (G.T + 1)) := by
  have one : ∀ c, (o c).toNat ≤ 1 := fun c => Bool.toNat_le _
  have ask : ∀ {β} (z : β) (f : Fin G.T → Prog G.Call (Call.Ans G) β), (∀ j, (f j).Calls o 1) → (p.ask z f).Calls o (G.T * 1) :=
    fun z f h => ask_calls p z h
  refine Prog.Calls.bind_le (a := 1) (b := G.T * 1 + (1 + (G.T * 1 + (31 * ((G.T + 1) * 1) + (G.T * 1 + G.T * 1)))))
    (.call_one _) (fun _ => .bind (ask _ _ fun j => .call_one _) fun d => .bind (.call_one _) fun pid =>
      .bind (ask _ _ fun j => .call_one _) fun a =>
        .bind (rounds_calls p (fun _ => one _) (fun _ _ _ => one _) _ _ _ _) fun y => ?_) (by ring_nf; rfl)
  cases y with
  | none => trivial
  | some y => exact Prog.Calls.map (.bind (ask _ _ fun j => .call_one _) fun _ => ask _ _ fun j => .call_one _)
end Calls

/-- A bound on the calls of an honest run. -/
def calls (G : Setting) : ℕ := 2 + 4 * G.T + 31 * (G.T + 1)

/-- The honest run, and then a table that holds the pieces under its name. -/
def probe (p : G.Plan) : Prog G.Call (Call.Ans G) ((G.Dg × (Fin G.T → Option G.Output)) × G.Table) := do
  let r ← p.run
  let σ ← each _ fun k => call (Call.pieces ((Fintype.equivFin G.Group).symm k) r.1)
  pure (r, fun ℓ A => match ℓ with
    | .secret _ q => (σ (Fintype.equivFin G.Group A)).getD 0 q
    | _ => 0)

variable {p : G.Plan}

theorem probe_calls {o : G.Call → Bool} (h : ∀ A pid, o (.pieces A pid) = false) : (probe p).Calls o (calls G) :=
  Prog.Calls.bind (b := 0) (run_calls p) fun r => by
    refine Prog.Calls.bind (a := 0) (b := 0) ((Prog.Calls.each (a := 0) fun k => ?_).mono (mul_zero _).le) fun _ => trivial
    exact ⟨by simp [h], fun _ => trivial⟩

theorem probe_real (ok : G.Ok) (fits : p.Fits) : mean (G.real.law (probe p)) (fun r => ind (¬ p.Passed r.2 r.1)) = 0 := by
  rw [real_mean]
  refine nonpos_iff_eq_zero.1 (mean_le _ fun hid _ => mean_le _ fun r hr => (ind_neg (not_not.2 ?_)).le)
  change r ∈ (lawWith (rh G) _ _).support at hr
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  obtain ⟨k, runs, T, e, hp⟩ := run_ends ok fits hid a ha
  have := (each_support _ (· = a.2) (fun _ _ => True)
    (fun j y _ => y = some fun q => Table.secrets (mix hid p.known) (a.1.1, q) ((Fintype.equivFin G.Group).symm j))
    (fun j s hs _ r hr => by
      rw [hs, e] at hr
      obtain rfl := real_pure (s' := ⟨hid, some p.known, runs⟩) (a := some fun q =>
        Table.secrets (mix hid p.known) (a.1.1, q) ((Fintype.equivFin G.Group).symm j)) (by
          simp only [engine, if_pos hp]; rfl) hr
      exact ⟨e.symm, rfl, fun _ _ => ⟨id, fun _ => id⟩⟩) rfl (fun _ => trivial) b hb).2
  simpa only [Plan.Passed, values, inputs, this, Option.getD_some, Equiv.symm_apply_apply, Table.secrets] using k

theorem probe_ideal (close : G.Close) (ok : G.Ok) (fits : p.Fits) :
    mean (G.ideal.law (probe p)) (fun r => ind (¬ p.Passed r.2 r.1)) ≤ .ofReal (bound (calls G) (calls G)) := by
  have c := close _ (probe p) _ _ (probe_calls fun _ _ => rfl) (probe_calls fun _ _ => rfl)
  rw [statDist_comm] at c
  simpa only [probe_real ok fits, mul_zero, zero_add] using
    (Coupled.of_statDist c).mean_le' (F := fun r => ind (¬ p.Passed r.2 r.1)) fun _ => ind_le_one _

/-- Each call is handed on, and one is added to each point. -/
def bump : (c : G.Call) → Prog G.Call (Call.Ans G) (Call.Ans G c)
  | .result i ν => (·.map (· + 1)) <$> call (Call.result i ν)
  | c => call c

variable (G) in
/-- The ideal world with a functionality that gives points of `λ z^u + 1`. -/
def shifted : Env G.Call (Call.Ans G) := ⟨G.ideal.σ, G.ideal.start, fun c s => lawWith G.ideal.answer (bump c) s⟩

theorem rounds_bump (ν) : ∀ n v o, (p.rounds ν n v o).via bump = p.rounds ν n v o
  | 0, _, _ => rfl
  | n + 1, v, o => by
    simp only [Plan.rounds, via_bind]
    congr 1
    · unfold advance; split
      · rfl
      · simp only [via_bind, via_call, via_pure, bump]
    · funext a
      cases a with
      | none => rfl
      | some v' => simp only [Plan.ask, via_bind, via_each, via_ite, via_call, via_pure, bump, rounds_bump ν n]

theorem probe_bump : (probe p).via bump = (fun r => ((r.1.1, fun j => (r.1.2 j).map (· + 1)), r.2)) <$> probe p := by
  have close : ∀ ν v o, (p.close ν v o).via bump = (fun y j => (y j).map (· + 1)) <$> p.close ν v o := fun ν v o => by
    simp only [Plan.close, Plan.ask, via_bind, via_each, via_ite, via_call, via_pure, bump, map_bind]
    congr 1; funext _
    rw [← each_map _ fun _ (y : Option G.Output) => y.map (· + 1)]
    congr 1; funext j
    split_ifs <;> rfl
  have run : p.run.via bump = (fun r => (r.1, fun j => (r.2 j).map (· + 1))) <$> p.run := by
    simp only [Plan.run, Plan.ask, via_bind, via_each, via_ite, via_call, via_pure, bump, map_bind,
      rounds_bump]
    congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext y
    cases y with
    | none => rfl
    | some y => simp only [via_map, close, Functor.map_map]
  simp only [probe, via_bind, run, via_each, via_call, via_pure, bump, map_bind, bind_map_left, map_pure]

theorem not_both (ok : G.Ok) (ne : p.L.series.Nonempty) {t : G.Table} {r : G.Dg × (Fin G.T → Option G.Output)}
    (h : p.Passed t r) : ¬ p.Passed t (r.1, fun j => (r.2 j).map (· + 1)) := by
  rintro ⟨y', a', b'⟩
  obtain ⟨y, a, b⟩ := h
  obtain ⟨s, hs⟩ := ne
  obtain ⟨g, g1, g2, g3⟩ := Seeds.Proof.shares_add (b s hs 0) (Seeds.Proof.shares_const univ G.f 1)
  obtain ⟨g', k1, k2, k3⟩ := b' s hs 0
  have many : G.f < #(univ.filter (Honest p.L)) := by
    have h := card_filter_add_card_filter_not (s := univ) (Honest p.L)
    have h1 := card_corrupt ok p.L
    have h2 := ok.majority
    rw [card_univ, Fintype.card_fin] at h
    have h4 : #(univ.filter (Honest p.L)) + #{j | ¬ Honest p.L j} = G.T := by convert h
    omega
  have := Seeds.Proof.determined _ _ G.place _ _ (y' · s 0) _ _ many ⟨g, g1, g2, fun j hj => (g3 j (mem_univ _)).trans (by
    have e := a' j (mem_filter.1 hj).2
    simp only [a j (mem_filter.1 hj).2, Option.map_some, Option.some.injEq] at e
    exact congrFun (congrFun e s) 0)⟩ ⟨g', k1, k2, fun j _ => k3 j (mem_univ _)⟩
  simp at this

theorem probe_shifted (close : G.Close) (ok : G.Ok) (fits : p.Fits) (ne : p.L.series.Nonempty) :
    1 - bound (calls G) (calls G) ≤ statDist (G.real.law (probe p)) ((shifted G).law (probe p)) := by
  have e : (shifted G).law (probe p) = G.ideal.law ((probe p).via bump) := by
    simp only [Env.law, shifted, lawWith_via]
  have one : mean (G.real.law (probe p)) (fun r => ind (p.Passed r.2 r.1)) = 1 := by
    have := mean_ind_add_not (G.real.law (probe p)) fun r => p.Passed r.2 r.1
    rwa [probe_real ok fits, add_zero] at this
  have two : mean ((shifted G).law (probe p)) (fun r => ind (p.Passed r.2 r.1)) ≤ .ofReal (bound (calls G) (calls G)) := by
    rw [e, probe_bump, Env.law_map, mean_map]
    exact le_trans (mean_ind_mono _ fun r _ k h => not_both ok ne h k) (probe_ideal close ok fits)
  have k := (Coupled.of_statDist le_rfl).mean_le' (p := G.real.law (probe p)) (p' := (shifted G).law (probe p))
    (F := fun r => ind (p.Passed r.2 r.1)) fun _ => ind_le_one _
  rw [one, one_mul] at k
  have b : 0 ≤ bound (calls G) (calls G) := by unfold bound; positivity
  have := k.trans (add_le_add_left two _)
  rw [← ENNReal.ofReal_add b (statDist_nonneg _ _), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg b (statDist_nonneg _ _))] at this
  linarith

set_option exponentiation.threshold 600 in
theorem calls_bound (pr : G.Printed) : bound (calls G) (calls G) ≤ 1 / 2 ^ 213 := by
  have : (calls G : ℝ) ≤ 1536 := by
    have := pr.holders
    have : calls G ≤ 1536 := by unfold calls; omega
    exact_mod_cast this
  calc bound (calls G) (calls G) ≤ 1536 / 2 ^ 254 + 1536 / 2 ^ 224 + 1536 * 1536 ^ 2 / 2 ^ 512 + 1536 ^ 2 / 2 ^ 512 := by
        unfold bound; gcongr
    _ ≤ _ := by norm_num

/-- **The honest run passes in the ideal world,** on points of `λ z^u` for the pieces that the environment then reads, but for a chance
of `2⁻²¹³`. -/
theorem ideal_passes (G : Setting) (ok : G.Ok) (pr : G.Printed) (p : G.Plan) (fits : p.Fits) :
    mean (G.ideal.law (probe p)) (fun r => ind (¬ p.Passed r.2 r.1)) ≤ .ofReal (1 / 2 ^ 213) :=
  (probe_ideal (Powers.realizes G ok pr) ok fits).trans (ENNReal.ofReal_le_ofReal (calls_bound pr))

/-- **Wrong powers are told apart.** For a pool with a series, the real world and the world with shifted points lie at least
`1 - 2⁻²¹³` apart. -/
theorem wrongPower (G : Setting) (ok : G.Ok) (pr : G.Printed) (p : G.Plan) (fits : p.Fits) (ne : p.L.series.Nonempty) :
    1 - 1 / 2 ^ 213 ≤ statDist (G.real.law (probe p)) ((shifted G).law (probe p)) :=
  le_trans (by have := calls_bound pr; linarith) (probe_shifted (Powers.realizes G ok pr) ok fits ne)

/-- **At 17 holders with `f = 8`,** eight of them corrupt, `2¹⁶` series and inputs of both forms, the worlds lie within the bound, the
honest run passes in both, and wrong powers are told apart. -/
theorem seventeen : ∃ (G : Setting) (p : G.Plan), G.T = 17 ∧ G.f = 8 ∧ #p.L.series = 2 ^ 16 ∧ #{j | ¬ Honest p.L j} = 8 ∧
    (∃ x, G.parse x = none) ∧ G.Close ∧ mean (G.real.law (probe p)) (fun r => ind (¬ p.Passed r.2 r.1)) = 0 ∧
    mean (G.ideal.law (probe p)) (fun r => ind (¬ p.Passed r.2 r.1)) ≤ .ofReal (1 / 2 ^ 213) ∧
    1 - 1 / 2 ^ 213 ≤ statDist (G.real.law (probe p)) ((shifted G).law (probe p)) := by
  obtain ⟨G, p, ok, pr, full, fits, a, b, -, c, d⟩ := rows 8 8 17 (by omega) (by omega) le_rfl le_rfl
  exact ⟨G, p, a, b, c, d, full.other, Powers.realizes G ok pr, probe_real ok fits, ideal_passes G ok pr p fits,
    wrongPower G ok pr p fits (card_pos.1 (by rw [c]; positivity))⟩

end Pingo.Powers.Witness
