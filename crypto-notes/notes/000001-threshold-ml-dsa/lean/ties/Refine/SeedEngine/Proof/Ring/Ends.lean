import Refine.SeedEngine.Proof.Ring.Claims
import Refine.SeedEngine.Proof.Ring.Bridge
import Refine.SeedEngine.Statement.Levels
/-! # The first claim and the last level in the ring over 2^n -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blocks Parts Factor blend inSlot)
open Refine.SeedEngine.Batch.Check.Wide
open Refine.Mldsa (Gives read)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable {w n : ℕ} {val : W → ℕ} {P : Plan} {f : Folds} {s : store.Store}

theorem weighs_fit (hf : RingFit n P f) {x : Seen (Lam n)} (h : ∀ i ∈ nats f.small.val,
    (∀ p ∈ (line P i).form.products.val, (x.points p.1.val).length = (node P p.1.val).count.val) ∧
      ∀ a ∈ (line P i).form.star, (x.points a.2.val).length = (node P a.2.val).count.val) : Check.WeighsL P f x := fun ω a => by
  rw [claim_error x ω a fun l hl => ?_, inAll, sum_filter']
  · refine congrArg _ (List.map_congr_left fun l _ => ?_)
    simp only [inSlot_iff]
    refine if_congr Iff.rfl (sum_congr rfl fun i hi => congrArg _ ?_) rfl
    rw [if_pos rfl, Check.rowL, starRow, ← add_assoc, add_comm (plain x l.1 i)]
    cases l.1.form.star with
    | none => rfl
    | some a => rw [Option.elim, Option.elim, starOf_getD _ _ (mem_range.1 hi)]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    have m := nth_mem (List.mem_range.1 hk)
    obtain ⟨-, -, -, -, fw, -, -, st⟩ := hf.lines _ m
    refine ⟨fun p hp => ((h _ m).1 p hp).trans (fw _ (mem_wires hp).1).2.2 |>.le, fun a ha => ?_⟩
    obtain ⟨G, p, -, -, -, cb⟩ := st a ha
    rw [(h _ m).2 a ha, cb.2.2]; exact Nat.dvd_mul_right ..
theorem weighs_in (hf : RingOk n P f) {x : Seen (Lam n)} (h : ∀ i ∈ nats f.small.val,
    (∀ p ∈ (line P i).form.products.val, (x.points p.1.val).length = (node P p.1.val).count.val) ∧
      ∀ a ∈ (line P i).form.star, (x.points a.2.val).length = (node P a.2.val).count.val) : Check.WeighsL P f x := weighs_fit hf.fit h
theorem weighs_wide (hf : Check.WideOk P f n) {x : Mem} (hs : Stands P s x) (ht : Check.RowsThere P f x) :
    Check.WeighsL P f (Check.seenOf P x n) := by
  have t := rows_there hf.on hs ht
  rw [← seen_eq hf.ring.ring.2.1 hs]
  exact weighs_in hf.ring fun i hi => ⟨fun p hp => HasPoints.length ((t.1 i hi).1 _ (mem_wires hp).1),
    fun a ha => HasPoints.length ((t.1 i hi).2.2.2.1 a ha).2⟩

/-- The claim has g groups and w other entries. -/
def Sized (σ : Side (Lam n)) (g w : ℕ) : Prop := ∀ now, (σ.main now).xs.length = 256 * g ∧ (σ.main now).xw.length = w
theorem Sized.fold {σ : Side (Lam n)} {g w : ℕ} (h : Sized σ g w) (x : Seen (Lam n)) (b : ℕ) (kept z) :
    Sized (σ.fold x b kept z) 0 (256 * upto g b + upto w b) := fun _ => by
  simp [Side.fold, next_joined, Parts.near, Parts.far, h x.points, checkL]
theorem first_sized (hf : RingOk n P f) (h0 : f.blocks.val ≠ []) {x : Seen (Lam n)}
    (h : ∀ u ∈ nats f.small.val, ∀ a ∈ (line P u).form.star, (x.points a.2.val).length = (node P a.2.val).count.val) (t i) :
    Sized (Side.batch P f x t i) (Check.Wide.groups P f) (((nats f.small.val).map (Check.starLanes P)).sum + 1) := fun now => by
  have last := hf.last
  cases e : f.last with
  | none => rw [e] at last; exact absurd last h0
  | some m =>
    rw [e] at last
    have here : ∀ ω : List (Lam n), (lines P f ω).filter (inSlot 0) = lines P f ω := fun ω => List.filter_eq_self.2 fun l hl => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      have := (hf.lines _ (nth_mem (List.mem_range.1 hk))).2.2.2.1
      rw [last.2.1] at this
      exact (inSlot_iff _ _).2 (Nat.le_zero.1 this)
    simp only [Side.batch, claimIn, here, e, List.length_append, List.length_map, List.length_flatMap, lefts_len, star_len]
    rw [lines_eq, List.map_map, List.map_map, Check.Wide.groups, sum_nth, sum_nth, ← List.sum_map_mul_left]
    refine ⟨congrArg _ (List.map_congr_left fun k _ => Nat.mul_assoc ..), congrArg (· + 1) (congrArg _ (List.map_congr_left fun k hk => ?_))⟩
    have := h (nth f k) (nth_mem (List.mem_range.1 hk))
    simp only [Function.comp, starRights, pairAt, Check.starLanes]
    cases es : (line P (nth f k)).form.star with
    | none => rfl
    | some a => simpa using this a es
theorem ends_wide (wf : Check.WideOk P f n) : Check.EndsL P f n := fun h0 x t i kept z σ h e0 step => by
  have hf := wf.ring
  have c := wf.counts
  dsimp only at c
  split at c
  swap; · exact absurd c h0
  obtain ⟨rest, e, c⟩ := c
  have len := nats_length f.blocks.val
  have l1 : 0 < f.blocks.val.length := by rw [← len, e]; simp
  have later : ∀ rest l k, (nats f.blocks.val).drop l = rest → l ≤ f.blocks.val.length → Check.Fewer k rest → 0 < k → Sized (σ l) 0 k →
      Sized (σ f.blocks.val.length) 0 1 := fun rest => by
    induction rest with
    | nil =>
      intro l k e hl hk k0 s
      have := List.drop_eq_nil_iff.1 e
      obtain rfl : l = f.blocks.val.length := by omega
      obtain rfl : k = 1 := le_antisymm hk k0
      exact s
    | cons b rest ih =>
      intro l k e hl ⟨_, hb, _, hk⟩ k0 s
      have hl : l < (nats f.blocks.val).length := by
        by_contra c
        rw [List.drop_eq_nil_iff.2 (by omega)] at e; cases e
      rw [List.drop_eq_getElem_cons hl] at e
      have eb : blocks f l = b := by rw [blocks, getElem!_pos (nats f.blocks.val) l hl]; exact (List.cons.inj e).1
      have := s.fold (x (l + 1)) (blocks f l) (kept l) (z l)
      rw [← step l (by omega), eb, upto_zero (by omega), Nat.mul_zero, Nat.zero_add] at this
      exact ih (l + 1) _ (List.cons.inj e).2 (by omega) hk (upto_pos k0 (by omega)) this
  have s1 := (e0 ▸ first_sized hf (List.ne_nil_of_length_pos l1) h t i : Sized (σ 0) _ _).fold (x 1) (blocks f 0) (kept 0) (z 0)
  rw [← step 0 l1, show blocks f 0 = 8 by rw [blocks, e]; rfl] at s1
  have w0 := upto_pos (n := ((nats f.small.val).map (Check.starLanes P)).sum + 1) (b := 8) (by omega) (by omega)
  have s := later rest 1 _ (by rw [e]; rfl) l1 c (by omega) s1
  exact fun now => by simp [Parts.size, Parts.near, Parts.far, s now, upto_one]

end Refine.SeedEngine.Polys.Ring
