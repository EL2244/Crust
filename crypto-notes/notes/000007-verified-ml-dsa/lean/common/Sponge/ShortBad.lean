import Sponge.ShortBadD
import Sponge.Core
/-! SHAKE128 on one block: the chance to stop. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
theorem cap_step {P : Prop} {a b x : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) (h : P → a ≤ b + x) : a ≤ b + cap P x := by
  unfold cap
  split
  · exact h ‹_ ∧ _›.1
  · grind
theorem num_start {N e g : Rat} (hN : 0 ≤ N) (he : 0 ≤ e) (hg : 4 * g ≤ e * e) :
    (3 * N + 0 + 0) * e + (N * (N + 1 + 2 * 0) + 2 * N * N) * (e * e) + (2 * N - 0) * ((N + 1) * (e * e) + 2 * N * g) ≤
      (N + 1) * (4 * e) + (N + 1) * (N + 1) * (8 * (e * e)) := by
  have h1 := Rat.mul_nonneg he he
  have h4 := Rat.mul_le_mul_of_nonneg_left hg (Rat.mul_nonneg hN hN)
  have h5 := Rat.mul_nonneg hN he
  have h6 := Rat.mul_nonneg hN h1
  have h7 := Rat.mul_nonneg hN h6
  grind

variable {L N n : Nat} {s : Sim} {τ : Tab} {l : List XQ}
theorem Kept.grown (h : Kept L N s τ l n) {x v τ'} (g : Grown τ x v τ') (hx : x ∈ touched l) : Kept L N s τ' l n :=
  ⟨h.inv, g.apart, fun e he => (g.new e he).elim (h.keys e) fun a => .inl (a ▸ hx),
    fun m hm j => (h.tie m hm j).imp fun e a => ⟨g.old e a.1, a.2⟩, h.cover, h.count⟩
theorem Kept.sample (h : Kept L N s τ l n) {x : XQ} (hx : x ∈ touched l) {F : St × Tab → Rat} (h1 : ∀ r, F r ≤ 1)
    (hF : ∀ v τ', Kept L N s τ' l n → F (v, τ') ≤ pot N s τ' n) : (lazy (FinSum.univ St) τ x).E F ≤ pot N s τ n := by
  have c := h.count
  refine Sponge.sample h.apart (by omega) x (fun k => ?_) h1 fun v τ' g => hF v τ' (h.grown g hx)
  have := size_le (τ := (x, zero) :: τ) (List.nodup_cons.2 ⟨k, h.apart.keys⟩) h.cover (List.forall_mem_cons.2 ⟨.inl hx, h.keys⟩)
  rw [List.length_cons] at this
  omega
/-- One query to the functions keeps the potential, in the mean. -/
theorem chunk_pot (h : Kept L N s τ l n) {p : XQ} (hp : Covered (p :: l) N) :
    ((chunk p).run (lazy (FinSum.univ St)) τ).E (fun r => cap (Kept L N s r.2 (p :: l) n) (pot N s r.2 n)) ≤ pot N s τ n := by
  have k : Kept L N s τ (p :: l) n :=
    { h with cover := hp, keys := fun e he => (h.keys e he).imp (List.mem_append_right _) id }
  simp only [chunk, Prog.run, E_bind, E_pure]
  exact k.sample (List.mem_append_left _ List.mem_cons_self) (fun _ => E_le_const _ (by decide) fun _ _ => cap_one ..) fun _ _ k =>
    k.sample (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ => cap_one ..) fun _ _ k => cap_le k _

/-- A run loses at most the potential. -/
theorem run_pot (D : Dis) (h : Kept L N s τ l n) (hb : D.Budget isPerm n) (hr : Reach (Within L) N D l) {g : Bool → Rat} (hg : Skel.Test g) :
    (D.run (wrap (bothB (capped L) fun _ _ _ => True) (lazy (FinSum.univ St))) (s, τ)).E (fun r => g r.1) ≤
      (D.run (wrap (bothB (capped L) (NewS L)) (lazy (FinSum.univ St))) (s, τ)).E (fun r => g r.1) + pot N s τ n := by
  have one : ∀ (P : Dis) st (x : Sim × Tab), 0 ≤ (P.run st x).E (fun r => g r.1) ∧ (P.run st x).E (fun r => g r.1) ≤ 1 := fun P st x =>
    ⟨E_nonneg _ fun _ => (hg _).1, E_test_le_one _ fun _ => hg _⟩
  have z : 0 ≤ pot N s τ n := pot_nonneg s (by have := h.size; omega) n
  induction D generalizing s τ l n with
  | ret b => simp only [Prog.run, E_pure]; grind
  | coin d k ih =>
    simp only [Prog.run, E_bind]
    refine Rat.le_trans (E_mono_supp fun b hd => ih b h (hb b hd) (hr b) z) ?_
    rw [E_add]
    exact Rat.add_le_add_left.2 (E_le_const _ z fun _ _ => Rat.le_refl)
  | ask q k ih =>
    have z' : ∀ {s τ l n}, Kept L N s τ l n → 0 ≤ pot N s τ n := fun h => pot_nonneg _ (by have := h.size; omega) _
    cases q with
    | inl p =>
      simp only [Prog.run, E_bind, wrap, bothB, E_map, E_run_map]
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (chunk_pot h hr.2.1))
      rw [← E_add]
      exact E_mono _ fun r => cap_step (one ..).2 (one ..).1 fun c => ih _ c (hb.2 _) (hr.2.2 _) (z' c)
    | inr p =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hb.1; omega⟩
      simp only [Prog.run, E_bind, wrap, bothB, E_map, E_run_bind]
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (step_pot h p))
      rw [← E_add]
      refine E_mono _ fun r => ?_
      rw [if_pos (show s.Fresh (fun _ _ _ => True) p r.1.1 from .inr trivial), Prog.run, E_pure]
      refine cap_step (one ..).2 (E_nonneg _ fun _ => (one ..).1) fun c => ?_
      rw [if_pos c.1, Prog.run, E_pure]
      exact ih _ c.2 (hb.2 _) (hr _) (z' c.2)

theorem kept_start (N : Nat) : Kept L N .start [] [] N := by
  have l : Sim.start.labels = [] := List.filterMap_eq_nil_iff.2 (List.forall_mem_cons.2 ⟨parse_nil, nofun⟩)
  refine ⟨invS_start, ⟨.nil, .nil⟩, nofun, fun m hm j => ?_, ⟨[], nofun, Nat.zero_le _⟩, by rw [l]; simp, Nat.le_of_eq (Nat.add_comm ..)⟩
  rw [List.mem_singleton.1 hm, is128_nil] at j
  cases j
theorem pot_start (N : Nat) : pot N .start [] N ≤ term N := by
  have a : ((2 : Rat) ^ 254)⁻¹ = 4 * e32 := by unfold e32; decide +kernel
  have b : ((2 : Rat) ^ 509)⁻¹ = 8 * (e32 * e32) := by unfold e32; decide +kernel
  rw [term, Rat.div_def, Rat.div_def, a, b, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  exact num_start Rat.natCast_nonneg e32_nonneg (by unfold e32 e168; decide +kernel)

theorem stops_short : Stops (capped L) (NewS L) (Within L) term := fun D N hb hr g hg => by
  rw [sysI_blocks, sysJ_blocks]
  exact Rat.le_trans (run_pot D (kept_start N) hb hr hg) (Rat.add_le_add_left.2 (pot_start N))
/-- **The sponge is indifferentiable from two random oracles, up to about 2^254 calls.** -/
theorem indifferentiable (L : Nat) : Indifferentiable (capped L) (Within L) term := indiff_of sound_short stops_short
end MlDsa.Sponge
