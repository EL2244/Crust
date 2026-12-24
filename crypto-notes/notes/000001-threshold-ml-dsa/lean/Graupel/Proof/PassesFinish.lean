import Graupel.Proof.NoiseRingOrbit
import Graupel.Proof.PassesSizes
import Graupel.Statement.Circuit.Program
noncomputable section
namespace Graupel.Proof.Passes
open Function Graupel.Proof.Noise Graupel.Proof.Noise.Slots
open Graupel.Proof.Noise.Shapes (Stage)
open Graupel.Proof.Rows hiding Name
variable {r : Stage} {Z : ℝ}
attribute [local irreducible] Ends toCoefficients apply add ptdot rescale raise mulSum

theorem under_spelt (equal : ∀ f (σ : Emb), ‖σ (r.E.C.equal f)‖ ≤ small) {z : Ct} (hz : Under r Z z) :
    Ends r (toCoefficients z) (Under r (small + small * (16 * small + Z) + small)) := by
  have s := small_pos
  unfold toCoefficients
  refine .bind (.loop (fun i w => ∀ b, Under r (small + if b = 0 ∨ i < b then Z else 0) (w b))
    (fun b => hz.mono (by rw [if_pos (by omega)]; linarith)) (fun i w hw => ?_) 15) fun baby hb => ?_
  · refine .bind (under_apply (hw _) _) fun c hc => .pure fun b => ?_
    by_cases e : b = i + 1
    · rw [e, update_self, if_neg (by omega), add_zero]; exact hc
    · rw [update_of_ne e, if_congr (show b = 0 ∨ i + 1 < b ↔ b = 0 ∨ i < b by omega) rfl rfl]; exact hw b
  refine .bind (.each (p := fun _ => Under r (small * (16 * small + Z))) fun g => ?_) fun part hp => ?_
  · refine under_ptdot hz.1 hz.2.1 (List.forall_mem_map.2 fun b _ => (hb b).2.2.1) fun σ => ?_
    rw [List.map_map]
    refine (List.sum_le_sum (g := fun b => small * (small + if b = 0 ∨ 15 < b then Z else 0)) fun b _ =>
      mul_le_mul (equal _ σ) ((hb b).2.2.2 σ) (norm_nonneg _) s).trans (le_of_eq ?_)
    simp [List.range_succ]; ring
  have half (o : ℕ) := Ends.loop (r := r) (f := fun i a => do add (← apply a (.rs 4)) (part (.ofNat 16 (o + 6 - i))))
    (fun _ => Under r (small + small * (16 * small + Z))) ((hp (.ofNat 16 (o + 7))).mono (by linarith))
    (fun i a ha => (under_apply ha _).bind fun c hc => under_add hc (hp _)) 7
  exact (half 0).bind fun a ha => (half 8).bind fun b hb => (under_apply hb _).bind fun c hc => under_add ha hc
theorem delta_le (σ : Emb) : ‖σ (∑ i ∈ .range 6, (-1) ^ i * RingSk.ofOk RingOk.zeta7 ^ 3 ^ i)‖ ≤ 6 := by
  rw [map_sum]
  refine (norm_sum_le ..).trans (le_of_eq ?_)
  simp [norm_root σ (by norm_num) up7_prim]
theorem near_lowered (i : Fin 5) : Ends r (do rescale ⟨← emit (.sbar i), 8, 1, 4⟩ 1)
    fun c => c.level = 7 ∧ Near (r.ws c.wire) 760 760 1 := by
  refine (ends_write _).bind fun w k => ?_
  unfold rescale
  refine (ends_flat _).bind fun a ⟨l, e, f⟩ => (ends_down a 1).mono fun c ⟨l', _, v, same, d⟩ => ⟨l'.trans (congrArg (· - 1) l), ?_⟩
  rw [l, e] at d
  have := near_down d (near_fold f (near_sbar k))
  rw [show (dropped 8 1).prod = 378470401 by decide +kernel] at this
  rw [same]
  exact ⟨this.1, this.2.1, this.2.2.mono (by norm_num) (by norm_num) (by norm_num)⟩
theorem ends_finish (equal : ∀ f (σ : Emb), ‖σ (r.E.C.equal f)‖ ≤ small) {x : Fin 4 → Ct} {hot : Ct} (hx : ∀ w, Under r small (x w))
    (low : Low 1 (r.ws hot.wire)) (l : hot.level = 7) : Ends r (finish x hot)
      fun e => ∀ k, Sized (r.ws (e.u k).wire).claim (11 * 10 ^ 13) (11 * 10 ^ 13) (10 ^ 12) := by
  have s := small_pos
  unfold finish
  refine (Ends.each near_lowered).bind fun sbar hs => (under_raise low l).bind fun h hh =>
    (under_add (b := { h with factor := (x 3).factor }) (hx 3) hh).bind fun last hl => ?_
  refine (Ends.each (p := fun _ => Under r (161 * 10 ^ 17)) fun g => ?_).bind fun wide hw => (Ends.any _).bind fun under _ =>
    (Ends.each (p := fun _ c => Sized (r.ws c.wire).claim (11 * 10 ^ 13) (11 * 10 ^ 13) (10 ^ 12)) fun k => ?_).bind fun u hu =>
      (Ends.any _).bind fun _ _ => .pure hu
  · have ha : Under r small (![x 0, x 2] g) := by fin_cases g <;> exact hx _
    have hb : Under r (small + small) (![x 1, last] g) := by
      fin_cases g
      exacts [(hx 1).mono (by linarith), hl]
    generalize ![x 0, x 2] g = a, ![x 1, last] g = b at ha hb
    refine (under_ptdot (B := 6 * (small + small)) hb.1 hb.2.1 (List.forall_mem_singleton.2 hb.2.2.1) fun σ => ?_).bind fun c hc =>
      (under_add ha hc).bind fun z hz => (under_spelt equal hz).mono fun _ h => h.mono (by norm_num [small])
    simpa only [List.map_singleton, List.sum_singleton] using mul_le_mul (delta_le σ) (hb.2.2.2 σ) (norm_nonneg _) (by norm_num)
  · split_ifs
    · exact sized_mulSum (List.forall_mem_singleton.2 ⟨hw _, (hs _).2⟩) (by simp) (by rw [(hw _).1, (hs _).1, min_self]) (hw _).2.1 _
    · exact sized_mulSum (List.forall_mem_cons.2 ⟨⟨hw _, (hs _).2⟩, List.forall_mem_singleton.2 ⟨hw _, (hs _).2⟩⟩) le_rfl rfl rfl _
end Graupel.Proof.Passes
