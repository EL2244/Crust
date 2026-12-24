import LargeTables.Proof.Engine.Move.Sweep

/-! # The shift keeps Sound and Stuck -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests Program SeedEngine
open scoped ENNReal TensorProduct
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {fake : Bool}

theorem stuck_move {P : G.Program} {ρ : G.Rg} {v : G.Seen} (g : P.Good) (hρ : ρ ∈ P.rings) (r : P.Runs ρ v) {w w' d : G.Slotted} (a : ∀ s, Aside (d s))
    (b : ∀ s ρ u, d s ρ (.blind u) = 0) (c : ∀ s ρ u, d s ρ (.y₀ u) = 0) (same : ∀ s, P.Same (w' s) ((w + d) s)) (o) :
    P.Stuck w' v o ρ (P.star w' v o ρ) ↔ P.Stuck w v o ρ (P.star w v o ρ) := by
  have Y := P.folded_Y_keep v w a (c · ρ)
  have β : blindAt (w + d) ρ = blindAt w ρ := by funext s; simp only [blindAt, Pi.add_apply, b, add_zero]
  have γ : gamma (w + d) ρ = gamma w ρ := by funext s; simp only [gamma, β, blindValue, Pi.add_apply, b, add_zero]
  have δ : P.delta (w + d) v o ρ = P.delta w v o ρ := by funext s; simp only [delta, final, Y]
  have e : P.star (w + d) v o ρ = P.star w v o ρ := by simp only [Program.star, γ, δ]
  rw [alike_star g hρ same, alike_stuck g hρ same r rfl, e, P.stuck_iff v _ r.inj r.top, P.stuck_iff v _ r.inj r.top, β, (P.slope_congr v Y).2]
/-- What a message that completes Blind stands on. -/
theorem Scene.closing (h : Scene C C' X z τ η) {j p S m} (he : ⟨.send j p S, m⟩ ∈ τ) (c : S.Completes C j p) : ∃ p', z.past p.L.rid j = some p' ∧
    p.L.prog = p'.L.prog ∧ S.Before z p.L.rid ∧ Tests.Full C S p'.L.prog.depth ∧ ∀ ρ ∈ p.L.prog.rings, p.L.prog.Runs ρ p.L.seen := by
  obtain ⟨own, B, -⟩ := h.facts.peeks _ he j p S rfl
  obtain ⟨p', hp', le, eq, -⟩ := B j p own
  have pp : p.L.prog = p'.L.prog := by rw [eq]; rfl
  have lv : p.L.levels = p'.L.prog.depth + 1 + p'.L.prog.height := by simp only [Live.levels, pp]
  have tk := c.1
  refine ⟨p', hp', pp, B, full_of own c.2 (by omega) (by omega), fun ρ hρ => ?_⟩
  have := runs_of h.given h.facts hp' (k := p.L.taken) (by simp only [Live.levels]; omega) le (pp ▸ hρ)
  rwa [← eq, ← pp] at this
theorem Scene.sound_iff (h : Scene C C' X z τ η) (x) (ω : Omega G) (r) : Sound C C' fake (ω.1 + sweep C C' z τ fake x ω.1, r) τ ↔ Sound C C' fake ω τ := by
  refine forall_congr' fun e => forall_congr' fun he => ?_
  obtain ⟨q, a⟩ := e
  cases q with
  | send j p S =>
    refine forall_congr' fun c => ?_
    obtain ⟨p', hp', pp, B, full, -⟩ := h.closing he c
    simpa only [Snap.Fits, pp] using (h.moved x ω.1 hp' B full).1
  | first P S y =>
    obtain ⟨j, p, own, rfl, -, B, -⟩ := h.facts.firsts P S y a he
    obtain ⟨p', hp', -, eq, -⟩ := B j p own
    have pp : p.L.prog = p'.L.prog := by rw [eq]; rfl
    simp only [← and_assoc]
    refine and_congr_left fun all => ?_
    obtain ⟨fit, d, a, b, -, same⟩ := h.moved (fake := fake) x ω.1 hp' B fun l hl => by
      obtain ⟨q, hq, k⟩ := all l hl
      have := (levels_eq h.facts hp' B hq).1
      exact ⟨q, hq, by simp only [Live.levels] at *; omega⟩
    rw [pp]
    refine and_congr fit (forall_congr' fun ρ => forall_congr' fun _ => forall_congr' fun row => ?_)
    rw [alike_row (good_of h.given h.facts hp') same, rowValue_aside _ a (b · ρ)]
  | _ => rfl
theorem Scene.stuck_iff (h : Scene C C' X z τ η) (x) (ω : Omega G) (r) : Stuck C C' fake (ω.1 + sweep C C' z τ fake x ω.1, r) τ ↔ Stuck C C' fake ω τ := by
  refine exists_congr fun e => and_congr_right fun he => ?_
  obtain ⟨q, a⟩ := e
  cases q with
  | send j p S =>
    refine and_congr_right fun c => exists_congr fun ρ => and_congr_right fun hρ => ?_
    obtain ⟨p', hp', pp, B, full, run⟩ := h.closing he c
    obtain ⟨-, d, a, b, c, same⟩ := h.moved (fake := fake) x ω.1 hp' B full
    exact stuck_move (pp ▸ good_of h.given h.facts hp') hρ (run ρ hρ) a b c (pp ▸ same) _
  | _ => rfl
/-- Two additive maps with one range give one distribution, also after a shift in this range. -/
theorem mean_range {A A' B : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [Fintype A] [Fintype A'] [Fintype B] (f : A →+ B) (g : A' →+ B)
    (h : f.range = g.range) {c : B} (hc : c ∈ g.range) (φ : B → ℝ≥0∞) : mean (unif A) (fun a => φ (f a)) = mean (unif A') fun a => φ (c + g a) := by
  have a := congrArg (mean · fun y : g.range => φ y) (Proof.Check.unif_map_onto (f.codRestrict g.range fun a => h ▸ ⟨a, rfl⟩)
    fun ⟨y, hy⟩ => let ⟨a, e⟩ := (h ▸ hy : y ∈ f.range); ⟨a, Subtype.ext e⟩)
  have b := congrArg (mean · fun y : g.range => φ (c + y)) (Proof.Check.unif_map_onto g.rangeRestrict g.rangeRestrict_surjective)
  simp only [mean_map] at a b
  exact a.trans ((mean_unif_equiv (Equiv.addLeft (⟨c, hc⟩ : g.range)) fun y => φ y).symm.trans b.symm)

end LargeTables.Engine.Move
