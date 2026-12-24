-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopAlgMoved`.
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgSeats
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgBlind
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgReads
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {x : Bool → Party G → Vals} {e : Vals}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem spikeP_off {n k : ℕ} (u : Kp) (h : k < top t true + n ∨ top t true + n + 8 ≤ k) : (spikeP t n u k).1 = 0 := by
  simp only [spikeP, narrow]
  split_ifs with a
  · exact dif_neg (by omega)
  · rfl
theorem spikeP_at (n : ℕ) (u : Kp) (c : Fin 8) : (spikeP t n u (top t true + n + c)).1 = coords u c := by
  simp only [spikeP, narrow, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, nth_fin]
theorem spikeQ_off {k : ℕ} (u : Kq) (h : k < 2816 * t.candidates + t.macCount.2 + 16 ∨ 2816 * t.candidates + t.macCount.2 + 32 ≤ k) : (spikeQ t u k).2 = 0 := by
  simp only [spikeQ, narrow]
  split_ifs with a
  · exact dif_neg (by omega)
  · rfl
theorem spikeQ_at (u : Kq) (c : Fin 16) : (spikeQ t u (2816 * t.candidates + t.macCount.2 + 16 + c)).2 = coordsq u c := by
  simp only [spikeQ, narrow, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, nth_fin]
theorem hidden_pair (u : Kp × Kp) : Hidden t 0 (spikeP t 0 u.1 + spikeP t 8 u.2) := by
  refine ⟨fun n hn => by_contra fun h => hn ?_, fun n hn => absurd (add_zero _) hn⟩
  simp only [if_false, OfNat.zero_ne_ofNat, zero_ne_one] at h
  rw [Pi.add_apply, Prod.fst_add, spikeP_off _ (by omega), spikeP_off _ (by omega), add_zero]
theorem hidden_one (u : Kp) : Hidden t 1 (spikeP t 16 u) ∧ Hidden t 2 (spikeP t 24 u) := by
  refine ⟨⟨fun n hn => by_contra fun h => hn ?_, fun n hn => absurd rfl hn⟩, fun n hn => by_contra fun h => hn ?_,
    fun n hn => absurd rfl hn⟩
  · simp only [if_true] at h
    exact spikeP_off _ (by omega)
  · simp only [OfNat.ofNat_ne_one, if_false, if_true] at h
    exact spikeP_off _ (by omega)
theorem hidden_q (u : Kq) : Hidden t 3 (spikeQ t u) :=
  ⟨fun n hn => absurd rfl hn, fun n hn => by_contra fun h => hn (spikeQ_off _ (by omega))⟩

variable (ok : Ok t)
include ok
theorem through_moved (p : ℕ) : MoulinMajority.through G.point (core t true) (moved t x e true) p =
    MoulinMajority.through G.point (core t true) (x true) p + zAt G t.committee p • e := by
  have hs : core t true ⊆ G.members t.committee := fun j hj => ok.task.1 (seats_old (core_seats hj).1)
  have hg : Deg t.f fun p => zAt G t.committee p • e := (zAt_deg ok.setup t.committee).map (LinearMap.toSpanSingleton Twin Vals e)
  have z := through_deg ((point_injOn ok.setup t.committee).mono (coe_subset.2 hs)) (fun a _ => (point_le ok.setup a).2)
    (F := t.f) (core_facts ok true).2.ge hg p
  rw [← z]
  simp only [MoulinMajority.through, moved, if_true, smul_add, sum_add_distrib, Z_eq]
theorem values_moved : values t (moved t x e) = fun b n => values t x b n + if b then (e n).1 else 0 := by
  funext b n
  cases b
  · simp only [values, Bool.false_eq_true, if_false, add_zero]; rfl
  · simp only [values, if_true, through_moved ok, zAt_zero, one_smul, Pi.add_apply, Prod.fst_add]
theorem err_moved (b : Bool) (j : Party G) : err t (moved t x e) b j = err t x b j := by
  cases b
  · rfl
  · rw [err, err, through_moved ok]
    simp only [moved, if_true, Z_eq, add_sub_add_right_eq_sub]
theorem coinless_moved {v : ℕ} (he : Hidden t v e) : Coinless t (values t x) (values t (moved t x e)) := by
  rw [values_moved ok]
  exact ⟨funext fun _ => add_zero _, fun n hn => by simp only [if_true, he.low hn, add_zero]⟩
theorem ch_moved (n : ℕ) {u : Kp} (h : ∀ c : Fin 8, (e (top t true + n + c)).1 = coords u c) :
    ch t (values t (moved t x e)) true n = ch t (values t x) true n + u := by
  have a : (fun c : Fin 8 => values t (moved t x e) true (top t true + n + c)) =
      (fun c : Fin 8 => values t x true (top t true + n + c)) + coords u := by
    funext c
    simp only [values_moved ok, if_true, h, Pi.add_apply]
  rw [ch, ch, a, map_add, coords.symm_apply_apply]
theorem coinQ_moved (u : Kq) : coinQ t (moved t x (spikeQ t u)) = coinQ t x + u := by
  have a : (fun c : Fin 16 => (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (MoulinMajority.through G.point (core t true) (moved t x (spikeQ t u) true) 0) c).2) =
      (fun c : Fin 16 => (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (MoulinMajority.through G.point (core t true) (x true) 0) c).2) + coordsq u := by
    funext c
    simp only [skip, through_moved ok, zAt_zero, one_smul, Pi.add_apply, Prod.snd_add, spikeQ_at]
  simp only [coinQ, wide]
  rw [a, map_add, coordsq.symm_apply_apply]
omit ok

theorem movedBad (F : StopFacts) : MovedBad := by
  intro G t ok
  refine ⟨hidden_pair, hidden_one, hidden_q, fun x γ hγ => ?_⟩
  have hS := F.shapes G t ok γ hγ
  have R (e : Vals) := roots_congr (x := x) (x' := moved t x e) fun b j _ _ => err_moved ok b j
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · have B := ((coinless_moved (x := x) ok (hidden_pair u)).bad (lists_of (y := upTo t γ 0) hS rfl rfl)).1
    have e : bad0 t (moved t x (spikeP t 0 u.1 + spikeP t 8 u.2)) γ = bad0 t x γ := if_congr (R _).1 B (by rw [(R _).2.1])
    have a := ch_moved (x := x) (e := spikeP t 0 u.1 + spikeP t 8 u.2) ok 0 (u := u.1) fun c => by
      rw [Pi.add_apply, Prod.fst_add, spikeP_at, spikeP_off _ (by omega), add_zero]
    have b := ch_moved (x := x) (e := spikeP t 0 u.1 + spikeP t 8 u.2) ok 8 (u := u.2) fun c => by
      rw [Pi.add_apply, Prod.fst_add, spikeP_at, spikeP_off _ (by omega), zero_add]
    simp only [Bad, e, a, b]
    rfl
  · have B := ((coinless_moved (x := x) ok (hidden_one u).1).bad (lists_of (y := upTo t γ 1) hS rfl rfl)).2.1
    simp only [Bad, B, ch_moved ok 16 (spikeP_at 16 u)]
  · have B := ((coinless_moved (x := x) ok (hidden_one u).2).bad (lists_of (y := upTo t γ 2) hS rfl rfl)).2.2
    simp only [Bad, B, ch_moved ok 24 (spikeP_at 24 u)]
  · simp only [Bad, (R _).2.2, coinQ_moved ok]
end MoulinHelped.Adaptive.Packed.Halt
