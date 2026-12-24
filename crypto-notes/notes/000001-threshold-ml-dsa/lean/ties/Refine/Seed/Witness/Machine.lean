import Refine.Seed.Proof.Session
import Refine.Seed.Witness.Honest

/-! # The code's plan serves an honest run -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std varve Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset
open _root_.Seed (through)
open _root_.Seed.Uq
open Honest (all poly_at)
attribute [local irreducible] rising

variable (H : Calls) (st : setup.Setup) (o sd : F → Key)

/-- The process of the party at j, with its own secret and the seed of the process. -/
def proc (j : F) : Process := ⟨j.val, o j, sd j⟩
def envs (j : F) := env H st (proc o sd j)
abbrev party := (model st).committee ()

variable {H st o sd}
theorem env_eq (j : F) : Honest.E (envs H st o sd) j = env H st (proc o sd j) := by
  show ({ env H st (proc o sd j) with me := j } : _root_.Seed.Session.Env _ _) = _
  exact congrArg (fun x => ({ env H st (proc o sd j) with me := x } : _root_.Seed.Session.Env _ _)) (cast_val j).symm

variable (hs : SetupOk st)
include hs
theorem sizes : #(party st) = st.n.val ∧ st.t.val ≤ #(party st) ∧ 2 * st.f.val + 1 ≤ #(party st) ∧ (0 : F) ∉ party st := by
  obtain ⟨a, b, c, d, -⟩ := hs
  rw [card_committee b, mem_committee b]
  exact ⟨rfl, by omega, by omega, by simp⟩

/-- The code's decoder accepts the points of polynomials. -/
theorem decode_finds {len : ℕ} {posts : F → Option (List F)} (y : F → List F) (h1 : ∀ h ∈ party st, posts h = some (y h))
    (h2 : ∀ h ∉ party st, posts h = none) (hy : ∀ c < len, Poly (st.f.val + 1) fun j => (y j).getD c 0) :
    (decode st len posts).isSome := by
  unfold decode
  have el : present (rising univ) posts = (rising (party st)).map fun j => (j, y j) :=
    present_ext (rising_rises _) (by rw [List.map_map]; simpa [Function.comp_def] using rising_rises (party st)) fun z => by
      obtain ⟨j, v⟩ := z
      simp only [List.mem_map, mem_rising, Prod.mk.injEq, mem_univ, true_and]
      refine ⟨fun ⟨_, a, b, c⟩ => by subst b c; exact h1 _ a, fun h => ?_⟩
      by_cases a : j ∈ party st
      · exact ⟨j, a, rfl, Option.some.inj ((h1 j a).symm.trans h)⟩
      · rw [h2 j a] at h; cases h
  have nd := (rising_rises (party st)).nodup
  dsimp only
  rw [el, List.map_map, List.map_map, Option.isSome_map]
  simp only [Function.comp_def, List.map_id']
  choose! c hc using hy
  refine (Refine.Seed.Proof.true_values st.f.val len _ _ ∅
    (fun k => ∑ d ∈ range (st.f.val + 1), Polynomial.monomial d (c k d)) nd (by simp) fun k hk => ⟨?_, fun j hj => ?_⟩).2
    (by rw [sdiff_empty, rising_toFinset]; exact (sizes hs).2.2.1)
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hd))
  · have hj' : j ∈ rising (party st) := List.mem_toFinset.1 (mem_sdiff.1 hj).1
    have hl := List.idxOf_lt_length_of_mem hj'
    rw [sent, cell, List.getD_eq_getElem (List.map _ _) _ (by simpa using hl), List.getElem_map, List.getElem_idxOf,
      show (y j).getD k 0 = _ from hc k hk j, Polynomial.eval_finset_sum]
    exact sum_congr rfl fun d _ => by rw [Polynomial.eval_monomial, smul_eq_mul, mul_comm]

omit hs in
theorem sound_eq {I : Type} {f : ℕ} {dec} (hd : _root_.Seed.Session.Sound (F := F) (I := I) f dec) {y W : F → I → F}
    (hy : Poly (f + 1) y) (hW : dec (all (envs H st o sd) y) = some W) : W = y := by
  funext a i
  obtain ⟨h1, J, h2, h3⟩ := hd _ W hW i
  rw [← through_poly (m := f + 1) (g := (W · i)) h1 (J := J) (by omega) a,
    ← through_poly (poly_at hy i) (J := J) (by omega) a]
  refine through_congr (fun b hb => ?_) a
  obtain ⟨c, e1, e2⟩ := h3 b hb
  unfold all at e1
  split_ifs at e1
  · exact e2.symm.trans (congrFun (Option.some.inj e1).symm i)
  · cases e1

theorem fits : Honest.Fits (plan H st st.n.val) (envs H st o sd) {y | ∀ c : Columns st, width st #(party st) ≤ c.val → y c = 0} where
  many := (sizes hs).2.1
  zero := (sizes hs).2.2.2
  streamed i hi := by
    obtain ⟨a, b⟩ := following_spec (f := st.f.val) (M := party st) hi (by have := (sizes hs).2.2.1; omega)
    exact ⟨fun j hj => (b j (List.mem_toFinset.1 hj)).1, (List.toFinset_card_of_nodup a).trans (following_length ..)⟩
  low := (card_low (sizes hs).2.1).1
  coin (y : F → Fin 246 → F) (hy : Poly (st.f.val + 1) y) := by
    have h : (decCoin st (all (envs H st o sd) y)).isSome := by
      unfold decCoin
      rw [Option.isSome_map]
      refine decode_finds hs (fun h => List.ofFn (y h)) (fun h a => by rw [Honest.all_pos _ a]; rfl)
        (fun h a => by rw [Honest.all_neg _ a]; rfl) fun c hc => ?_
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hc, Option.getD_some] using poly_at hy ⟨c, hc⟩
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
    exact hW.trans (congrArg some (sound_eq Params.coin_sound hy hW))
  col (y : F → Columns st → F) (hy : Poly (st.f.val + 1) y)
      (h0 : ∀ j, ∀ c : Columns st, width st #(party st) ≤ c.val → y j c = 0) := by
    have h : (decCol st (party st) (all (envs H st o sd) y)).isSome := by
      unfold decCol
      rw [Option.isSome_map]
      refine decode_finds hs (fun h => (List.ofFn (y h)).take (width st #(party st))) (fun h a => ?_)
        (fun h a => by rw [Honest.all_neg _ a]; rfl) fun c hc => ?_
      · rw [Honest.all_pos _ a, Option.filter_some, if_pos (decide_eq_true (h0 h))]; rfl
      · have hc' : c < width st 3329 := hc.trans_le (width_le (by rw [(sizes hs).1]; have := hs.2.1; omega))
        simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hc, hc'] using poly_at hy ⟨c, hc'⟩
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
    exact hW.trans (congrArg some (sound_eq (Params.col_sound _) hy hW))
  slice j i c h := by
    rw [Honest.sliceAt, Finset.sum_apply]
    refine sum_eq_zero fun l _ => ?_
    have z : ∀ (x : _root_.Seed.Session.Entries (model st)) (l : Fin (st.f.val + 1)), flat st (party st) x l c = 0 := fun x l => by
      rw [flat, LinearMap.pi_apply, LinearMap.pi_apply, if_neg (not_lt.2 h), LinearMap.zero_apply]
    exact mul_eq_zero_of_right _ (z _ l)

/-- A slice of n dealers has at most 2^28 columns. -/
theorem width_small : width st st.n.val ≤ 2 ^ 28 := by
  obtain ⟨a, b, c, d, hp⟩ := hs
  have h1 := rows_le hp
  have h2 := pairsLen_le hp
  rw [pairsLen_eq] at h2
  have e1 : 21 * st.n.val * rowsOf st.plan ≤ 21 * (3 * (st.f.val + 1)) * 2 ^ 21 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h1
  have e2 : padAt st.plan (rowsOf st.plan + 1) * (st.n.val - st.t.val) ≤ 2 ^ 26 * (st.f.val + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold width columnsOf entriesLen
  exact Nat.div_le_of_le_mul (by omega)

end Refine.Seed.Witness
