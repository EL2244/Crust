import Refine.MoulinBlock.Proof.Engine.Shared
import Block.Engine.Proof.FactsMaps
/-! # The linking claims as passes over the projected lists -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable {E : Scene G} {f : ℕ → ℕ → Stream} {η : ℕ → ℕ → ℤ}

theorem lift_congr {φ φ' : ℕ → ℤ} (h : ∀ n < 16384, φ n = φ' n) (y : O) : Moulin.Engine.lift φ y = Moulin.Engine.lift φ' y := by
  unfold Moulin.Engine.lift
  refine sum_congr rfl fun j hj => congrArg (· * strand 128 j y) (Moulin.Engine.poly_congr 128 fun k hk => ?_)
  rw [mem_range] at hj
  split_ifs
  · exact h _ (by omega)
  · rw [h _ (by omega)]
theorem sum_has0 {M : Type} [CommRing M] (F : Slot G → M) : ∑ s with E.Has 0 s, F s = ∑ k ∈ E.cts, F (.ph k) := by
  rw [← sum_image (s := E.cts) (g := Slot.ph) (f := F) fun _ _ _ _ h => Slot.ph.inj h]
  refine sum_congr ?_ fun _ _ => rfl
  ext s; cases s <;> simp [Scene.Has]
theorem sum_has1 {M : Type} [CommRing M] (F : Slot G → M) : ∑ s with E.Has 1 s, F s = F .sk + F .uk + F (.e0 0) + F (.e1 0) := by
  rw [show univ.filter (E.Has 1) = {.sk, .uk, .e0 0, .e1 0} by ext s; cases s <;> simp [Scene.Has, Subsingleton.elim _ (0 : Fin 1)]]
  rw [sum_insert (by simp), sum_insert (by simp), sum_pair (by simp)]; ring
theorem sum_has2 {M : Type} [CommRing M] (F : Slot G → M) :
    ∑ s with E.Has 2 s, F s = ∑ j ∈ E.t.old, (∑ e, F (.rk j e) + ∑ e, F (.e2 j e)) + ∑ g, F (.e3 g) := by
  rw [show univ.filter (E.Has 2) = ((E.t.old ×ˢ univ).image fun x => Slot.rk x.1 x.2) ∪
      ((E.t.old ×ˢ univ).image fun x => Slot.e2 x.1 x.2) ∪ univ.image Slot.e3 by ext s; cases s <;> simp [Scene.Has],
    sum_union (by simp only [disjoint_left, mem_union, mem_image]; rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) ⟨_, _, h⟩ <;> cases h),
    sum_union (by simp only [disjoint_left, mem_image]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h),
    sum_image fun _ _ _ _ h => Prod.ext (Slot.rk.inj h).1 (Slot.rk.inj h).2,
    sum_image fun _ _ _ _ h => Prod.ext (Slot.e2.inj h).1 (Slot.e2.inj h).2, sum_image fun _ _ _ _ h => Slot.e3.inj h,
    sum_product, sum_product, sum_add_distrib]
theorem signers_length : (signers E).length = E.T := length_sort _
/-- A sum over the signers, by their places. -/
theorem sum_places (F : ℕ → Party G → O) (x : Party G) :
    ∑ j ∈ E.t.old, F ((signers E).idxOf j) j = ∑ p ∈ range E.T, F p ((signers E).getD p x) := by
  have nd : (signers E).Nodup := sort_nodup _ _
  refine (sum_bij (fun p _ => (signers E).getD p x) (fun p hp => ?_) (fun p hp q hq e => ?_) (fun j hj => ?_) fun p hp => ?_).symm
  · rw [mem_range, ← signers_length] at hp
    rw [List.getD_eq_getElem _ _ hp]; exact (mem_sort _).1 (List.getElem_mem hp)
  · rw [mem_range, ← signers_length] at hp hq
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at e
    exact (nd.getElem_inj_iff).1 e
  · have m : j ∈ signers E := (mem_sort _).2 hj
    exact ⟨_, mem_range.2 (signers_length ▸ List.idxOf_lt_length_of_mem m), by
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem m), List.getElem_idxOf]⟩
  · rw [mem_range, ← signers_length] at hp
    rw [List.getD_eq_getElem _ _ hp, nd.idxOf_getElem]
/-- What a pass over list i adds for link c, entry by entry in the code's order. x is any seat. -/
def listSum (E : Scene G) (η : ℕ → ℕ → ℤ) (f : ℕ → Stream) (x : Party G) (v : Slot G → O) (i c : ℕ) : O :=
  if i = 0 then ∑ k ∈ range E.L.cts, passed η f 0 (16384 * k) 1 (fun _ => nth (fun k => v (.ph k)) k) c
  else if i = 1 then passed η f 1 0 1 (fun _ => v .sk) c + passed η f 1 16384 1 (fun _ => v .uk) c +
    passed η f 1 32768 1 (fun _ => v (.e0 0)) c + passed η f 1 49152 1 (fun _ => v (.e1 0)) c
  else ∑ p ∈ range E.T, (passed η f 2 (12288 * p) 6 (nth fun e => v (.rk ((signers E).getD p x) e)) c +
      passed η f 2 (12288 * p + 6144) 6 (nth fun e => v (.e2 ((signers E).getD p x) e)) c) +
    passed η f 2 (12288 * E.T) 32 (nth fun g => v (.e3 g)) c
theorem bridged (h1 : E.c1 = coin1 E f) (hη : ∀ c : Fin 36, c.val < 12 → ∀ r < 256, η c r = E.η c r) (cap : E.L.cts ≤ 656)
    (few : E.T ≤ 128) (x : Party G) (c : Fin 36) (hc : c.val < 12) (ym : Fin 6 → O) (v : Slot G → O) (sk lk) : E.Ξ c ym v sk lk =
      lifted 128 2 (η c) (fun e => nth ym (2 * (c.val / 4) + e)) + listSum E η (f (c.val / 4 + 1)) x v (c.val / 4) (c.val % 4) := by
  have ent (r s) {n} (hn : n < 16384) : E.entry r s n = entryAt (f (column E n s).1 r) (column E n s).2 := by
    have := entry_coin1 E f E.V r s hn; rwa [← h1] at this
  have one (s : Slot G) (pos : ℕ → ℕ) (hs : ∀ n < 16384, column E n s = (c.val / 4 + 1, pos n)) :
      Moulin.Engine.lift (fun n => ∑ r : Fin 256, E.η c r * E.entry r s n) (v s) =
        Moulin.Engine.lift (fun n => ∑ r ∈ range 256, η (4 * (c.val / 4) + c.val % 4) r * entryAt (f (c.val / 4 + 1) r) (pos n)) (v s) :=
    lift_congr (fun n hn => by
      rw [sum_range, Nat.div_add_mod]
      exact sum_congr rfl fun r _ => by rw [ent r s hn, hs n hn, hη c hc r r.2]) _
  have many {m : ℕ} (i pos : ℕ) (w : Fin m → O) : passed η (f (c.val / 4 + 1)) i pos m (nth w) (c.val % 4) = ∑ e : Fin m, Moulin.Engine.lift
      (fun n => ∑ r ∈ range 256, η (4 * i + c.val % 4) r * entryAt (f (c.val / 4 + 1) r) (pos + (16384 / strideOf i * e + n / strideOf i))) (w e) := by
    rw [passed, lifted, sum_range]
    exact sum_congr rfl fun e _ => by rw [nth, dif_pos e.2]
  rw [Scene.Ξ, if_pos hc]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show univ.filter (fun g : Fin 6 => g.val / 2 = c.val / 4) = {⟨2 * (c.val / 4), by omega⟩, ⟨2 * (c.val / 4) + 1, by omega⟩} by
      ext g; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega,
      sum_pair (by simp), lifted, sum_range_succ, sum_range_one, nth, nth, dif_pos (by omega), dif_pos (by omega)]
    refine congrArg₂ (· + ·) (lift_congr (fun n hn => ?_) _) (lift_congr (fun n hn => ?_) _) <;>
      rw [hη c hc _ (by omega)] <;> exact congrArg _ (by dsimp only; omega)
  · rcases (show c.val / 4 = 0 ∨ c.val / 4 = 1 ∨ c.val / 4 = 2 by omega) with e | e | e <;> simp only [e] at one many ⊢
    · rw [sum_has0, listSum, if_pos rfl]
      refine sum_bij (fun k _ => k.val) (fun k hk => mem_range.2 (by simpa [Scene.cts] using hk)) (fun _ _ _ _ => Fin.ext)
        (fun k hk => ⟨⟨k, by have := mem_range.1 hk; omega⟩, by simpa [Scene.cts] using hk, rfl⟩) fun k _ => ?_
      rw [one (.ph k) (16384 * k + ·) fun _ _ => rfl, nth, dif_pos k.2]
      simp [passed, lifted, strideOf]
    · rw [sum_has1, listSum, if_neg (by decide), if_pos rfl, one .sk (0 + ·) (by simp [column]), one .uk (16384 + ·) fun _ _ => rfl,
        one (.e0 0) (32768 + ·) fun _ _ => rfl, one (.e1 0) (49152 + ·) fun _ _ => rfl]
      simp [passed, lifted, strideOf]
    · rw [sum_has2, listSum, if_neg (by decide), if_neg (by decide), ← sum_places (fun p j =>
        passed η (f (2 + 1)) 2 (12288 * p) 6 (nth fun e => v (.rk j e)) (c.val % 4) +
          passed η (f (2 + 1)) 2 (12288 * p + 6144) 6 (nth fun e => v (.e2 j e)) (c.val % 4)) x, many]
      refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun g _ => one _ _ fun n _ => ?_)
      · rw [many, many]
        refine congrArg₂ (· + ·) (sum_congr rfl fun e _ => one _ _ fun n _ => ?_) (sum_congr rfl fun e _ => one _ _ fun n _ => ?_) <;>
          simp only [column, rank_idx few hj, strideOf, Nat.add_assoc]
      · simp only [column, strideOf, Nat.add_assoc]
end Refine.MoulinBlock.Engine
