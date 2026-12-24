import LargeTables.Proof.Engine.Move.Nudge
import LargeTables.Proof.Engine.Move.Alike
import LargeTables.Proof.Engine.Move.Stuck
import LargeTables.Proof.Engine.Tests.Bump
import LargeTables.Proof.Engine.Marked

/-! # The two events under which x₀ does not spread S -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests Program SeedEngine
open scoped ENNReal TensorProduct
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {fake : Bool} {d : G.Slotted}

theorem answer_plain {q : Peek G} (h : ∀ j p S, q = .send j p S → ¬ S.Completes C j p) (ω : Omega G) : answer C C' fake true ω q = answer C C' fake false ω q := by
  cases q with
  | send j p S => simp only [answer, message, h j p S rfl, and_false, if_false]
  | _ => rfl
theorem levels_eq (F : Facts C X z τ) {rid j p} (hp : z.past rid j = some p) {S : Snap G} (B : S.Before z rid) {l q} (hq : S.runs l = some q) :
    q.L.levels = p.L.levels ∧ q.L.rid = rid := by
  obtain ⟨q', a, -, e, -⟩ := B l q hq
  obtain ⟨_, _, -, -, -, r⟩ := past_ok F a
  rw [e]; exact ⟨by simp only [Live.levels, upto_prog, F.one rid j l p q' hp a], r⟩
/-- The weight of the log before a message stays under a shift on the name of this message. -/
theorem weight_stay (hF : StepFacts) {j p S m} (reach : Reach C C' X z (τ ++ [⟨.send j p S, m⟩])) (good : z.Good) (hp : z.past p.L.rid j = some p)
    (h : Ready C C' X z (τ ++ [⟨.send j p S, m⟩]) η p.L.rid p.L.prog j d) (le : p.L.taken ≤ p.L.levels + 2)
    (ho : (p.L.taken = p.L.levels + 1 ∧ (z.snap p).Alone j (p.L.levels + 1)) ∨ ∀ σ ρ u, d σ ρ (.y₀ u) = 0) (ω : Omega G) :
    (world C C' fake true).weight (ω.1 + nudge C C' z p.L.rid p.L.prog j fake d ω.1, ω.2) τ = (world C C' fake true).weight ω τ := by
  have F := h.facts
  have P := prior hF h.given reach good
  refine Peeks.World.weight_congr _ _ _ _ fun x hx => congrFun (congrArg _ ?_) _
  have hx' : x ∈ τ ++ [⟨.send j p S, m⟩] := by simp [hx]
  obtain ⟨l, q, own, B, who⟩ := entry_name F hx'
  by_cases e : q.L.rid = p.L.rid
  swap
  · exact answer_apart F (shiftOf_apart F e) fake true rfl own rfl B who
  rw [e] at B
  have early {q'} (a : (snapOf x.1).runs j = some q') : q'.L.taken < p.L.taken :=
    before_last F P rfl (by omega) hx a (levels_eq F hp B a).2 (levels_eq F hp B a).1
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hp
  have plain : ∀ l p' S', x.1 = .send l p' S' → ¬ S'.Completes C l p' := fun l p' S' ex c => by
    have o := (who l p' S' (by rw [ex]; rfl)).1
    rw [ex] at early B
    have lv := (levels_eq F hp B o).1
    by_cases lj : j = l
    · subst lj; have := early o; have := c.1; omega
    · obtain ⟨q', a, b, -⟩ := c.2 j ok.honest lj
      have := early a; omega
  change answer C C' fake true _ _ = answer C C' fake true _ _
  rw [answer_plain plain, answer_plain plain]
  refine h.answer_stay h.hidden shiftOf_meets (due_of_test reach) hx' B (fun j p S a => (who j p S a).1) (fun l p' S' ex tk => ?_) (fun p' S' ex => ?_) _ _
  · refine ho.resolve_left fun a => ?_
    have o := (who l p' S' (by rw [ex]; rfl)).1
    rw [ex] at early B
    have lv := (levels_eq F hp B o).1
    by_cases lj : l = j
    · subst lj; have := early o; omega
    · obtain ⟨q', b, c, -⟩ := B l p' o
      have := a.2 l lj q' b; omega
  · have o := (who j p' S' (by rw [ex]; rfl)).1
    rw [ex] at early B
    have := early o; have := (levels_eq F hp B o).1; omega
theorem load_le {P : G.Program} (h : P.load ≤ η) : ∑ ρ ∈ P.rings, 1 / (residues (G.Λ ρ) : ℝ≥0∞) ≤ .ofReal η := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [load, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact sum_congr rfl fun ρ _ => by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Proof.Check.residues_pos), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
/-- From a bound for each ring. -/
theorem mass_rings (g : Given G C C' X η) {τ' : Log G} (F : Facts C X z τ') {rid j p} (hp : z.past rid j = some p) {E : Omega G → Prop}
    {E' : G.Rg → Omega G → Prop} (sub : ∀ ω, E ω → ∃ ρ ∈ p.L.prog.rings, E' ρ ω) (h : ∀ ρ ∈ p.L.prog.rings, (world C C' fake true).mass (fun ω => ind (E' ρ ω)) τ ≤
      1 / (residues (G.Λ ρ) : ℝ≥0∞) * (world C C' fake true).mass 1 τ) :
    (world C C' fake true).mass (fun ω => ind (E ω)) τ ≤ .ofReal η * (world C C' fake true).mass 1 τ := by
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hp
  obtain ⟨x, y, hx, e, -⟩ := ok.named.2
  refine (Peeks.World.mass_mono _ fun ω _ => (ind_mono (sub ω)).trans (ind_exists_mem_le _ _)).trans ?_
  rw [Peeks.World.mass_sum]
  exact (sum_le_sum h).trans (by rw [← sum_mul]; gcongr; exact load_le (e ▸ (g.profile x y hx).2.2))
theorem mean_shift_le {A B : Type} [AddCommGroup A] [Fintype A] [Fintype B] [Nonempty B] {f : A → ℝ≥0∞} {ε : ℝ≥0∞} (e : B → A)
    (h : ∀ u, mean (unif B) (fun a => f (u + e a)) ≤ ε) : mean (unif A) f ≤ ε :=
  calc mean (unif A) f = mean (unif B) fun _ => mean (unif A) f := (mean_const ..).symm
    _ = mean (unif B) fun a => mean (unif A) fun u => f (u + e a) := congrArg _ (funext fun a => (mean_unif_equiv (Equiv.addRight (e a)) f).symm)
    _ ≤ ε := by rw [mean_comm]; exact mean_le _ fun u _ => h u
theorem open_mean {P : G.Program} {ρ : G.Rg} {v : G.Seen} (h : P.Runs ρ v) (w₀ : G.Slotted) (w : (G.σ → G.Λ ρ) → G.Slotted)
    (hY : ∀ u s i n, (P.folded ρ (w u s) v i).Y n = (P.folded ρ (w₀ s) v i).Y n + P.coef ρ v (P.atY ρ) i n • (u s ⊗ₜ 1 : (G.kind ρ).Wide))
    (hβ : ∀ u s t, w u s ρ (.blind t) = w₀ s ρ (.blind t)) :
    mean (unif (G.σ → G.Λ ρ)) (fun u => ind (P.Stuck (w u) v (P.trueOpen (w u) v) ρ (spanOf ρ (gamma (w u) ρ)))) ≤ 1 / (residues (G.Λ ρ) : ℝ≥0∞) := by
  have γ (u) : gamma (w u) ρ = gamma w₀ ρ := by funext s; simp only [gamma, blindAt, blindValue, hβ]
  generalize e : P.turn ρ v (gamma w₀ ρ) = s₀
  refine mean_shift_le (fun a : G.Λ ρ => (Pi.single s₀ a : G.σ → G.Λ ρ)) fun u => ?_
  have := open_rare h (w u) (fun a => w (u + Pi.single s₀ a)) (fun a s i n => ?_) fun a s t => by rw [hβ, hβ]
  · exact this
  simp only [γ, e, hY, Pi.add_apply, TensorProduct.add_tmul, smul_add, add_assoc, Pi.single_apply, TensorProduct.ite_tmul]
theorem join_value (ρ : G.Rg) (u : G.Λ ρ) : (G.kind ρ).join (fun t => algebraMap _ _ ((G.kind ρ).coords.repr u t)) = u ⊗ₜ 1 := by
  rw [Kind.join_algebraMap, (G.kind ρ).coords.sum_repr]
def changeY (ρ : G.Rg) (u : G.σ → G.Λ ρ) : G.Slotted := fun s => Pi.single ρ fun | .y₀ t => algebraMap _ _ ((G.kind ρ).coords.repr (u s) t) | _ => 0
def changeB (ρ : G.Rg) (u : G.Λ ρ) : G.Slotted := fun _ => Pi.single ρ fun | .blind t => algebraMap _ _ ((G.kind ρ).coords.repr u t) | _ => 0
theorem single_off {ρ ρ' : G.Rg} {f : G.Held ρ → G.P ρ} {x : G.Held ρ'} (h : ∀ e : ρ' = ρ, f (e ▸ x) = 0) : (Pi.single ρ f : G.Pts) ρ' x = 0 := by
  by_cases e : ρ' = ρ
  · subst e; rw [Pi.single_eq_same]; exact h rfl
  · rw [Pi.single_eq_of_ne e]; rfl
theorem all_runs (F : Facts C X z τ) {j p k i} (hp : z.past p.L.rid j = some p) (o : (z.snap p).Others C j p k i) : ∀ l ∉ C, (z.past p.L.rid l).isSome := fun l hl => by
  by_cases e : l = j
  · simp [e, hp]
  · obtain ⟨q, a, -⟩ := o l hl e; exact Option.isSome_iff_exists.2 ⟨q, a⟩

theorem stepOpen (hF : StepFacts) (names : StepNames) : StepOpen := fun fake =>
  rare_of_marked names (fun _ C => FirstOpen C) (by simp) (fun _ C C' => OpenHit C C' fake) (fun G C C' ω q h => by cases q <;> first | exact h.1 | exact h.elim)
  fun G C C' X η g τ q st mark => by
    cases q with
    | send j p S =>
      obtain ⟨z, n, reach, run, rfl⟩ := st .stop
      obtain ⟨good, tk, alone, others⟩ := mark
      have F := hF G C C' X η g _ _ reach good.1
      have K := stepKept hF G C C' X η g _ _ reach good
      have hp := past_of_run F run
      refine mass_rings g F hp (fun ω a => a.2.2) fun ρ hρ => ?_
      have rdy (u : G.σ → G.Λ ρ) : Ready C C' X z _ η p.L.rid p.L.prog j (changeY ρ u) := ⟨g, F, K, ⟨j, p, hp, rfl⟩, (F.runs _ _ _ _ run).honest,
        fun _ _ => ⟨0, fun _ => (single_off fun e => by subst e; rfl).trans (map_zero _).symm⟩, fun _ _ _ => single_off fun e => by subst e; rfl⟩
      have rn : p.L.prog.Runs ρ p.L.seen := by
        have := runs_of g F hp (k := p.L.taken) (by omega) le_rfl hρ
        rwa [← (le_self F hp).2] at this
      let w (u : G.σ → G.Λ ρ) (ω : Omega G) := (z.snap p).values C C' fake ω.1 + slid p.L.prog 0 (drafts C C' z p.L.rid p.L.prog fake (changeY ρ u) ω.1)
      refine mass_le_of_maps _ τ _ (fun u => (rdy u).nudge_inj (fake := fake)) _
        (fun u ω => ind (p.L.prog.Stuck (w u ω) p.L.seen (p.L.prog.trueOpen (w u ω) p.L.seen) ρ (spanOf ρ (gamma (w u ω) ρ)))) (fun u ω => ?_) fun ω => ?_
      · refine mul_le_mul' (weight_stay hF reach good hp (rdy u) (by omega) (.inl ⟨tk, alone⟩) ω).le (ind_mono fun a => ?_)
        have same : ∀ σ, p.L.prog.Same ((z.snap p).values C C' fake (ω.1 + nudge C C' z p.L.rid p.L.prog j fake (changeY ρ u) ω.1) σ) (w u ω σ) :=
          (rdy u).self.values (all_runs F hp others)
        rw [← (alike_gamma hρ same).2.2]
        exact (alike_stuck (rdy u).good hρ same rn (alike_open (rdy u).good hρ same) _).1 a
      · refine open_mean rn ((z.snap p).values C C' fake ω.1) (w · ω) (fun u s i n => ?_) fun u s t => ?_
        · simp only [w, Pi.add_apply, p.L.prog.folded_Y_aside _ (slid_aside _), (rdy _).slid_y, changeY, Pi.single_eq_same, join_value]
        · simp only [w, Pi.add_apply, (rdy u).slid_blind, changeY, Pi.single_eq_same, add_zero]
    | _ => exact mark.elim

theorem stepBlind (hF : StepFacts) (names : StepNames) : StepBlind := fun fake =>
  rare_of_marked names (fun _ C => LastBlind C) (by simp) (fun _ C C' => BlindHit C C' fake) (fun G C C' ω q h => by cases q <;> first | exact h.1 | exact h.elim)
  fun G C C' X η g τ q st mark => by
    cases q with
    | send j p S =>
      obtain ⟨z, n, reach, run, rfl⟩ := st .stop
      obtain ⟨good, tk, others⟩ := mark
      have F := hF G C C' X η g _ _ reach good.1
      have K := stepKept hF G C C' X η g _ _ reach good
      have hp := past_of_run F run
      refine mass_rings g F hp (fun ω a => a.2.2) fun ρ hρ => ?_
      have rdy (u : G.Λ ρ) : Ready C C' X z _ η p.L.rid p.L.prog j (changeB ρ u) := ⟨g, F, K, ⟨j, p, hp, rfl⟩, (F.runs _ _ _ _ run).honest,
        fun ρ' t => by
          by_cases e : ρ' = ρ
          · subst e; exact ⟨_, fun _ => by simp only [changeB, Pi.single_eq_same]; rfl⟩
          · exact ⟨0, fun _ => by simp [changeB, Pi.single_eq_of_ne e]⟩, fun _ _ _ => single_off fun e => by subst e; rfl⟩
      have rn : p.L.prog.Runs ρ p.L.seen := by
        have := runs_of g F hp (k := p.L.taken) (by omega) le_rfl hρ
        rwa [← (le_self F hp).2] at this
      let w (u : G.Λ ρ) (ω : Omega G) := (z.snap p).values C C' fake ω.1 + slid p.L.prog 0 (drafts C C' z p.L.rid p.L.prog fake (changeB ρ u) ω.1)
      refine mass_le_of_maps _ τ _ (fun u => (rdy u).nudge_inj (fake := fake)) _
        (fun u ω => ind (spanOf ρ (gamma (w u ω) ρ) ≤ spanOf ρ (p.L.prog.delta (w u ω) p.L.seen p.L.opened ρ) ∧
          p.L.prog.Stuck (w u ω) p.L.seen p.L.opened ρ (p.L.prog.star (w u ω) p.L.seen p.L.opened ρ))) (fun u ω => ?_) fun ω => ?_
      · refine mul_le_mul' (weight_stay hF reach good hp (rdy u) (by omega) (.inr fun _ _ _ => single_off fun e => by subst e; rfl) ω).le (ind_mono fun a => ?_)
        have same : ∀ σ, p.L.prog.Same ((z.snap p).values C C' fake (ω.1 + nudge C C' z p.L.rid p.L.prog j fake (changeB ρ u) ω.1) σ) (w u ω σ) :=
          (rdy u).self.values (all_runs F hp others)
        rw [← (alike_gamma hρ same).2.2, ← alike_delta (rdy u).good hρ same, ← alike_star (rdy u).good hρ same]
        exact ⟨a.1, (alike_stuck (rdy u).good hρ same rn rfl _).1 a.2⟩
      · refine blind_rare rn ((z.snap p).values C C' fake ω.1) _ (w · ω) (fun u s i => ?_) (fun u s => ?_) fun u => ?_
        · exact p.L.prog.folded_Y_keep _ _ slid_aside (fun s t => by simp only [(rdy u).slid_y, changeB, Pi.single_eq_same]) s i
        · simp only [w, blindAt, Pi.add_apply, Kind.join_add, (rdy u).slid_blind, changeB, Pi.single_eq_same, join_value]
        · simp only [w, blindValue, dif_pos (exists_lane ρ), Pi.add_apply, (rdy u).slid_blind, changeB, Pi.single_eq_same, map_add, Ring.out_algebraMap,
            add_smul, sum_add_distrib, (G.kind ρ).coords.sum_repr]
    | _ => exact mark.elim

end LargeTables.Engine.Move
