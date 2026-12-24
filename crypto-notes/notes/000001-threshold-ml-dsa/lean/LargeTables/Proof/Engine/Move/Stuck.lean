import LargeTables.Proof.Engine.Move.Spread
import LargeTables.Proof.Engine.Tests.KeptProof
import LargeTables.Proof.Engine.Tests.Lists

/-! # Stuck falls under one of two events -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ}

/-- Some message is the first one of Open. -/
theorem lead_open (hF : StepFacts) (g : Given G C C' X η) (reach : Reach C C' X z τ) (good : z.Good) : ∀ rid j p, z.past rid j = some p →
    p.L.levels + 1 ≤ p.L.taken → ∃ l q S m, ⟨.send l q S, m⟩ ∈ τ ∧ q.L.rid = rid ∧ q.L.taken = q.L.levels + 1 ∧ S.Alone l (q.L.levels + 1) := by
  induction reach with
  | start => simp [Pub.past]
  | @step s τ c r τ' w path ih =>
    have st := step_of_path path
    have g₀ := st.grows.good good
    have F := hF G C C' X η g _ _ w g₀.1
    have F' := hF G C C' X η g _ _ (.step c w path) good.1
    have h := move w F F' good st
    intro rid j q hq c
    have old {l} {p : Past G} (hp : s.past rid l = some p) (c : p.L.levels + 1 ≤ p.L.taken) :
        ∃ l q S m, ⟨.send l q S, m⟩ ∈ τ' ∧ q.L.rid = rid ∧ q.L.taken = q.L.levels + 1 ∧ S.Alone l (q.L.levels + 1) :=
      let ⟨l, q, S, m, he, a⟩ := ih g₀ rid l p hp c; ⟨l, q, S, m, h.sub he, a⟩
    rcases h.back hq with z | hp | ⟨p, r, b, hp, due, hb, uf, le, tk, he, same, snd⟩
    · omega
    · exact old hp c
    · have lv := le.levels
      by_cases x : ∃ l p', s.past rid l = some p' ∧ p'.L.levels + 1 ≤ p'.L.taken
      · obtain ⟨l, p', a, b⟩ := x; exact old a b
      have t : q.L.taken = q.L.levels + 1 := by by_contra n; exact x ⟨j, p, hp, by omega⟩
      obtain ⟨m, hm⟩ := snd (by omega)
      obtain ⟨_, _, -, -, -, qr⟩ := past_ok F' hq
      refine ⟨j, q, _, m, hm, qr, t, fun l ne p' hp' => ?_⟩
      have a : s.past rid l = some p' := by rw [← same l ne, ← qr]; exact hp'
      by_contra n
      exact x ⟨l, p', a, by have := F.one rid j l p p' hp a; simp only [Live.levels, ← this] at *; omega⟩
theorem runs_of (g : Given G C C' X η) (F : Facts C X z τ) {rid j p} (hp : z.past rid j = some p) {k : ℕ} (hk : p.L.levels ≤ k) (le : k ≤ p.L.taken)
    {ρ} (hρ : ρ ∈ p.L.prog.rings) : p.L.prog.Runs ρ (p.upto k).L.seen := by
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hp
  obtain ⟨-, a, b, c, -⟩ := (good_of g F hp).checks ρ hρ
  have h1 := length_le_height hρ
  have h2 : p.L.prog.height + 1 ≤ pubs p.L.prog k := (pubs_levels _).ge.trans (Tests.pubs_mono _ hk)
  have h3 := Tests.pubs_mono p.L.prog le
  refine ⟨g.ok.nodes, a, b, c, fun i hi => ?_⟩
  rw [upto_seen, coins_take _ (by omega)]
  exact ok.clear ρ hρ i hi (by rw [ok.shape.2.1]; omega)
theorem stuck_congr {P : G.Program} {ρ : G.Rg} {v v' : G.Seen} (h : ∀ y, ∀ i ≤ (P.blocks ρ).length, P.folded ρ y v i = P.folded ρ y v' i) (w : G.Slotted) :
    P.trueOpen w v ρ = P.trueOpen w v' ρ ∧ ∀ o o' I, o ρ = o' ρ → P.Stuck w v o ρ I → P.Stuck w v' o' ρ I := by
  refine ⟨funext fun s => by simp only [Program.trueOpen, Program.final, h _ _ le_rfl], fun o o' I e st ⟨d, s, a⟩ => st ⟨d, ⟨s.1, fun i hi m hm => ?_⟩, ?_⟩⟩
  · simpa only [Program.trueLevel, h _ _ hi.le] using s.2 i hi m hm
  · simpa only [Program.blindSum, Program.final, h _ _ le_rfl, e] using a
theorem full_of {S : Snap G} {j p k i d} (own : S.runs j = some p) (o : S.Others C j p k i) (h : d ≤ p.L.taken) (h' : d ≤ k) : Tests.Full C S d := fun l hl => by
  by_cases c : l = j
  · exact ⟨p, c ▸ own, h⟩
  · obtain ⟨q, a, b, -⟩ := o l hl c; exact ⟨q, a, h'.trans b⟩

theorem stepStuck (hF : StepFacts) : StepStuck := by
  intro G C C' X η g fake z τ ω reach good _ sound ⟨e, he, st⟩
  have F := hF G C C' X η g z τ reach good.1
  have K := stepKept hF G C C' X η g z τ reach good
  obtain ⟨q, r⟩ := e
  cases q with
  | send j p S =>
    obtain ⟨done, ρ, hρ, st⟩ := st
    obtain ⟨own, B, gd⟩ := F.peeks _ he j p S rfl
    obtain ⟨p', hp', le, eq, -⟩ := B j p own
    have pp : p.L.prog = p'.L.prog := by rw [eq]; rfl
    have lv : p.L.levels = p'.L.prog.depth + 1 + p'.L.prog.height := by simp only [Live.levels, pp]
    have tk := done.1
    have fit := sound _ he done
    have run : p.L.prog.Runs ρ p.L.seen := by
      have := runs_of g F hp' (k := p.L.taken) (by simp only [Live.levels]; omega) le (pp ▸ hρ)
      rwa [← eq, ← pp] at this
    rcases Program.stuck_cases run _ _ st with c | c
    · exact .inr ⟨_, he, ⟨gd good, done⟩, fit, ρ, hρ, c, st⟩
    obtain ⟨l, q, S₀, m, he₀, r₀, tk₀, alone⟩ := lead_open hF g reach good _ j p' hp' (by simp only [Live.levels]; omega)
    obtain ⟨own₀, B₀, gd₀⟩ := F.peeks _ he₀ l q S₀ rfl
    obtain ⟨q', hq', le₀, eq₀, -⟩ := B₀ l q own₀
    rw [r₀] at B₀ hq'
    have one := F.one _ j l p' q' hp' hq'
    have qp : q.L.prog = p'.L.prog := by rw [eq₀]; exact one.symm
    have lq : q.L.levels = p'.L.prog.depth + 1 + p'.L.prog.height := by simp only [Live.levels, qp]
    have others := (K.tight _ he₀ l q own₀).1 (by omega)
    have full := full_of own done.2 (d := p'.L.prog.depth) (by omega) (by omega)
    have full₀ := full_of own₀ others (d := p'.L.prog.depth) (by omega) (by omega)
    have vals : S₀.values C C' fake ω.1 = S.values C C' fake ω.1 := (values_eq g F hp' B₀ full₀ ..).trans (values_eq g F hp' B full ..).symm
    have fit₀ : S₀.Fits C C' fake ω p.L.prog := fun ρ x a b => by
      obtain ⟨f, hf, e⟩ := fit ρ x a b
      exact ⟨f, hf, fun l hl => (e l hl).trans (by
        simp only [points_eq g F hp' B full fake ω.1 (mem_compl.1 hl), points_eq g F hp' B₀ full₀ fake ω.1 (mem_compl.1 hl)])⟩
    have view : p'.L.seen.take (p'.L.prog.height + 1) = q'.L.seen.take (p'.L.prog.height + 1) := by
      by_cases c : j = l
      · subst c; cases (Option.mem_def.1 hp').symm.trans hq'; rfl
      obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hp'
      obtain ⟨p₀, a, b, d⟩ := others j ok.honest c
      obtain ⟨p₁, a₁, le₁, eq₁, -⟩ := B₀ j p₀ a
      cases (Option.mem_def.1 hp').symm.trans a₁
      refine (same_view F hp' hq' (k := q.L.levels) (by omega) (by omega) (by rw [lq]; exact (pubs_levels _).ge) one ?_).1
      rw [qp] at d
      rw [le_digest (p := q) ⟨le₀, eq₀⟩ (by rw [qp, tk₀, lq]; exact (pubs_one _).ge), ← d,
        le_digest (p := p₀) ⟨le₁, eq₁⟩ (by rw [eq₁, upto_prog, upto_taken]; exact (pubs_levels _).ge.trans (Tests.pubs_mono _ (lq ▸ b)))]
    have hl := length_le_height (pp ▸ hρ : ρ ∈ p'.L.prog.rings)
    have fold : ∀ y, ∀ i ≤ (p.L.prog.blocks ρ).length, p.L.prog.folded ρ y p.L.seen i = p.L.prog.folded ρ y q.L.seen i := fun y i hi => by
      have a : p.L.seen = p'.L.seen.take (p'.L.prog.height + 2) := by rw [eq, upto_seen, tk, lv, pubs_two]
      have b : q.L.seen = q'.L.seen.take (p'.L.prog.height + 1) := by rw [eq₀, upto_seen, tk₀, lq, ← one, pubs_one]
      rw [pp] at hi
      rw [a, b, ← view, folded_take _ _ _ _ i (by omega), folded_take _ _ _ _ i (by omega)]
    refine .inl ⟨_, he₀, ⟨gd₀ good, tk₀, alone, others⟩, ?_, ρ, ?_, ?_⟩
    · rwa [qp, ← pp]
    · rwa [qp, ← pp]
    · rw [qp, ← pp, vals]
      exact (stuck_congr fold _).2 _ _ _ (stuck_congr fold _).1 c
  | _ => exact st.elim

end LargeTables.Engine.Move
