import Sponge.ShortBad
import Sponge.FiveBadD
/-! SHAKE128 on one block: the chance to stop. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
variable {T : List (St × St)} {L N n : Nat} {s : Sim} {τ : Tab} {l : List XQ}
theorem Kept.grown (h : Kept L T N s τ l n) {x v τ'} (g : Grown τ x v τ') (hx : x ∈ touched l) : Kept L T N s τ' l n :=
  ⟨h.inv, g.apart, fun e he => (g.new e he).elim (h.keys e) fun a => .inl (a ▸ hx),
    fun m hm j => (h.tie m hm j).imp fun e a => ⟨g.old e a.1, a.2⟩, h.cover, h.count⟩
theorem Kept.sample (h : Kept L T N s τ l n) {x : XQ} (hx : x ∈ touched l) {F : St × Tab → Rat} (h1 : ∀ r, F r ≤ 1)
    (hF : ∀ v τ', Kept L T N s τ' l n → F (v, τ') ≤ pot N s τ' n) : (lazy (MM.univ St) τ x).E F ≤ pot N s τ n := by
  have c := h.count
  refine Five.sample h.apart (by omega) x (fun k => ?_) h1 fun v τ' g => hF v τ' (h.grown g hx)
  have := size_le (τ := (x, zero) :: τ) (List.nodup_cons.2 ⟨k, h.apart.keys⟩) h.cover (List.forall_mem_cons.2 ⟨.inl hx, h.keys⟩)
  rw [List.length_cons] at this
  omega
/-- One query to the functions keeps the potential, in the mean. -/
theorem chunk_pot (h : Kept L T N s τ l n) {p : XQ} (hp : Covered (p :: l) N) :
    ((chunk p).run (lazy (MM.univ St)) τ).E (fun r => cap (Kept L T N s r.2 (p :: l) n) (pot N s r.2 n)) ≤ pot N s τ n := by
  have k : Kept L T N s τ (p :: l) n :=
    { h with cover := hp, keys := fun e he => (h.keys e he).imp (List.mem_append_right _) id }
  simp only [chunk, Prog.run, E_bind, E_pure]
  exact k.sample (List.mem_append_left _ List.mem_cons_self) (fun _ => E_le_const _ (by decide) fun _ _ => cap_one ..) fun _ _ k =>
    k.sample (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ => cap_one ..) fun _ _ k => cap_le k _

/-- A run loses at most the potential. -/
theorem run_pot (D : Dis) (h : Kept L T N s τ l n) (hb : D.Budget isPerm n) (hr : Reach (Upto L) N D l) {g : Bool → Rat} (hg : Skel.Test g) :
    (D.run (wrap (bothB (capped L) fun _ _ _ => True) (lazy (MM.univ St))) (s, τ)).E (fun r => g r.1) ≤
      (D.run (wrap (bothB (capped L) (NewS L)) (lazy (MM.univ St))) (s, τ)).E (fun r => g r.1) + pot N s τ n := by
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
    have z' : ∀ {s τ l n}, Kept L T N s τ l n → 0 ≤ pot N s τ n := fun h => pot_nonneg _ (by have := h.size; omega) _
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

theorem kept_start (hT : Start T) (N : Nat) : Kept L T N (.start T) [] [] N := by
  have e : ∀ m ∈ (Sim.start T).nodes, parse m.2 = none := by
    rcases hT with rfl | rfl
    · exact List.forall_mem_cons.2 ⟨parse_nil, nofun⟩
    · exact List.forall_mem_cons.2 ⟨parse_first, List.forall_mem_cons.2 ⟨parse_nil, nofun⟩⟩
  have l : (Sim.start T).labels5 = [] := List.filterMap_eq_nil_iff.2 e
  refine ⟨invS_start hT, ⟨.nil, .nil⟩, nofun, fun m hm j => ?_, ⟨[], nofun, Nat.zero_le _⟩, by rw [l]; simp, ?_⟩
  · obtain ⟨M, i, hM, a⟩ := (invS_start (L := L) hT).tall m hm j
    have z := e m hm
    rw [a, parse_short hM i] at z
    cases z
  · rcases hT with rfl | rfl <;> simp [Sim.start, pinned] <;> omega
theorem pot_start (hT : Start T) (N : Nat) : pot N (.start T) [] N ≤ term N := by
  have t : T.length ≤ 1 := by rcases hT with rfl | rfl <;> simp [pinned]
  have f : (Sim.start T).free5 ≤ 2 := by
    refine Rat.le_trans (lsum_le_length (c := 1) _ fun _ _ => by split <;> decide) ?_
    rw [states_length, Rat.mul_one]
    exact cast_le (show 2 * T.length ≤ 2 by omega)
  have a : ((2 : Rat) ^ 254)⁻¹ = 4 * e32 := by unfold e32; decide +kernel
  have b : ((2 : Rat) ^ 509)⁻¹ = 8 * (e32 * e32) := by unfold e32; decide +kernel
  rw [term, Rat.div_def, Rat.div_def, a, b, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  exact num_start Rat.natCast_nonneg e32_nonneg f (cast_le t) (by unfold e32 e168; decide +kernel)

theorem stops_short : Stops (capped L) (NewS L) (Upto L) fun _ N => term N := fun T D N hT hb hr g hg => by
  rw [sysI_blocks, sysJ_blocks]
  exact Rat.le_trans (run_pot D (kept_start hT N) hb hr hg) (Rat.add_le_add_left.2 (pot_start hT N))
end Threshold.Sponge.Five
