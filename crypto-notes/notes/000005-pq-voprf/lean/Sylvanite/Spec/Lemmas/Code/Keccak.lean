import Sylvanite.Gen.Keccak
import Sylvanite.Spec.Code.HashView
import Sylvanite.Spec.Lemmas.Math.Fips202.Lanes
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-! The Rust permutations compute KECCAK-f[1600] of FIPS 202, the four-lane one in each lane. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Keccak
open Fips202

theorem list25 {α} (l : List α) (h : l.length = 25) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    a15 a16 a17 a18 a19 a20 a21 a22 a23 a24, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] := by
  iterate 25 (rcases l with _ | ⟨_, l⟩; · simp at h)
  rcases l with _ | ⟨_, l⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · simp at h

theorem index_ok {α} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i = .ok a.val[i.val]! := by
  obtain ⟨y, h1, h2⟩ := WP.spec_imp_exists (Array.index_usize_spec a i (by simpa using h))
  rw [h1, h2, getElem!_pos]

theorem get_set {α} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (h : i.val < n.val)
    (k : ℕ) : (a.set i x).val[k]! = if k = i.val then x else a.val[k]! := by
  have := a.property
  simp only [Array.set_val_eq]
  split_ifs with e
  · subst e; simp [getElem!_pos, this, h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]

set_option maxRecDepth 20000 in
@[step] theorem round_spec (a : Array U64 25#usize) (rc : U64) :
    keccak.round a rc ⦃ r => wordsV r.val = round (wordsV a.val) rc.bv ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, h⟩ := list25 a.val (by simp)
  unfold keccak.round
  simp (disch := simp) only [index_ok, lift, bind_tc_ok, WP.spec_ok, Array.make_val, h, UScalar.ofNatCore_val_eq]
  rfl

theorem rc_eq : wordsV keccak.RC.val = roundConstants := by
  unfold keccak.RC; rw [Array.make_val]; rfl

theorem rc_get (i : ℕ) (h : i < 24) : (keccak.RC.val[i]!).bv = roundConstants[i]'h := by
  have hl : keccak.RC.val.length = 24 := by simp
  simp only [← rc_eq, wordsV, List.getElem_map]; rw [getElem!_pos]

/-- The first `i` rounds. -/
def rounds (i : ℕ) (a : List Word) : List Word := (roundConstants.take i).foldl round a

theorem rounds_succ (i : ℕ) (h : i < 24) (a : List Word) :
    rounds (i + 1) a = round (rounds i a) (roundConstants[i]'h) := by
  unfold rounds; rw [List.take_succ_eq_append_getElem h, List.foldl_append]; rfl

@[step] theorem f1600_spec (a : Array U64 25#usize) :
    keccak.f1600 a ⦃ r => wordsV r.val = keccakF (wordsV a.val) ⦄ := by
  unfold keccak.f1600 keccak.f1600_loop
  apply loop.spec_decr_nat (fun (p : Array U64 25#usize × Usize) => 24 - p.2.val)
    (fun p => p.2.val ≤ 24 ∧ wordsV p.1.val = rounds p.2.val (wordsV a.val))
  · rintro ⟨b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keccak.f1600_loop.body
    split
    · have hi : i.val < 24 := by scalar_tac
      rw [index_ok _ _ (by simpa using hi), bind_tc_ok]
      step as ⟨r, hr⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hr, hj, rounds_succ _ hi, h2, rc_get _ hi]
    · have : i.val = 24 := by scalar_tac
      simp only [WP.spec_ok]
      rw [h2, this]; rfl
  · exact ⟨by simp, rfl⟩

abbrev St4 := Array (Array U64 4#usize) 25#usize

@[step] theorem lane_spec (a : St4) (l : Usize) (hl : l.val < 4) :
    keccak.lane a l ⦃ r => wordsV r.val = laneV a.val l.val ⦄ := by
  unfold keccak.lane keccak.lane_loop
  apply loop.spec_decr_nat (fun (p : Array U64 25#usize × Usize) => 25 - p.2.val)
    (fun p => p.2.val ≤ 25 ∧ ∀ k < p.2.val, p.1.val[k]! = (a.val[k]!).val[l.val]!)
  · rintro ⟨b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keccak.lane_loop.body
    split
    · have hi : i.val < 25 := by scalar_tac
      rw [index_ok _ _ (by simpa using hi), bind_tc_ok, index_ok _ _ (by simpa using hl), bind_tc_ok]
      step as ⟨r, hr⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      intro k hk
      subst hr
      rw [get_set _ _ _ (by simpa using hi)]
      split_ifs with e
      · rw [e]
      · exact h2 k (by omega)
    · have : i.val = 25 := by scalar_tac
      simp only [WP.spec_ok]
      apply List.ext_getElem (by simp [wordsV, laneV])
      intro k k1 k2
      have hk : k < 25 := by simpa [wordsV] using k1
      have := h2 k (by omega)
      rw [getElem!_pos b.val k (by simpa), getElem!_pos a.val k (by simpa)] at this
      simp only [wordsV, laneV, List.getElem_map, this]
  · exact ⟨by simp, by simp⟩

theorem laneV_ext {a : St4} {l : ℕ} {w : List Word} (hw : w.length = 25)
    (h : ∀ k < 25, ((a.val[k]!).val[l]!).bv = w[k]!) : laneV a.val l = w := by
  apply List.ext_getElem (by simp [laneV, hw])
  intro k k1 k2
  have := h k (by omega)
  rw [getElem!_pos a.val k (by simp; omega), getElem!_pos w k k2] at this
  simp only [laneV, List.getElem_map, this]

theorem laneV_get (a : St4) (l k : ℕ) (hk : k < 25) : (laneV a.val l)[k]! = ((a.val[k]!).val[l]!).bv := by
  rw [getElem!_pos a.val k (by simpa), getElem!_pos _ k (by simpa [laneV])]
  simp only [laneV, List.getElem_map]

@[step] theorem set_lane_spec (e : St4) (l : Usize) (r : Array U64 25#usize) (hl : l.val < 4) :
    keccak.set_lane e l r ⦃ e' => laneV e'.val l.val = wordsV r.val ∧
      ∀ j ≠ l.val, laneV e'.val j = laneV e.val j ⦄ := by
  unfold keccak.set_lane keccak.set_lane_loop
  apply loop.spec_decr_nat (fun (p : St4 × Usize) => 25 - p.2.val)
    (fun p => p.2.val ≤ 25 ∧ (∀ k < p.2.val, (p.1.val[k]!).val[l.val]! = r.val[k]!) ∧
      ∀ k < 25, ∀ j ≠ l.val, (p.1.val[k]!).val[j]! = (e.val[k]!).val[j]!)
  · rintro ⟨b, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold keccak.set_lane_loop.body
    split
    · have hi : i.val < 25 := by scalar_tac
      rw [index_ok _ _ (by simpa using hi), bind_tc_ok]
      step as ⟨x, back, hx, hback⟩
      step as ⟨y, hy⟩
      step as ⟨j, hj⟩
      subst hback hy
      have hx' : x = b.val[i.val]! := by rw [hx, getElem!_pos]
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro k hk
        rw [get_set _ _ _ (by simpa using hi)]
        split_ifs with e
        · rw [get_set _ _ _ (by simpa using hl), if_pos rfl, e]
        · exact h2 k (by omega)
      · intro k hk j hj
        have := h3 k hk j hj
        rw [get_set _ _ _ (by simpa using hi)]
        split_ifs with e
        · rw [get_set _ _ _ (by simpa using hl), if_neg hj, ← this, hx', e]
        · exact this
    · have : i.val = 25 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨laneV_ext (by simp [wordsV]) fun k hk => ?_, fun j hj => laneV_ext (by simp [laneV]) fun k hk => ?_⟩
      · rw [h2 k (by omega), getElem!_pos r.val k (by simpa), getElem!_pos _ k (by simpa [wordsV])]
        simp only [wordsV, List.getElem_map]
      · rw [h3 k hk j hj, laneV_get _ _ _ hk]
  · exact ⟨by simp, by simp, by simp⟩

@[step] theorem round4_spec (a e : St4) (rc : U64) :
    keccak.round4 a e rc ⦃ r => ∀ l < 4, laneV r.val l = round (laneV a.val l) rc.bv ⦄ := by
  unfold keccak.round4 keccak.round4_loop
  apply loop.spec_decr_nat (fun (p : St4 × Usize) => 4 - p.2.val)
    (fun p => p.2.val ≤ 4 ∧ ∀ l < p.2.val, laneV p.1.val l = round (laneV a.val l) rc.bv)
  · rintro ⟨b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keccak.round4_loop.body
    split
    · have hi : i.val < 4 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz, hz'⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, fun l hl => ?_, by omega⟩
      by_cases e : l = i.val
      · rw [e, hz, hy, hx]
      · rw [hz' l e, h2 l (by omega)]
    · have : i.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      exact fun l hl => h2 l (by omega)
  · exact ⟨by simp, by simp⟩

@[step] theorem f1600x4_spec (a : St4) :
    keccak.f1600x4 a ⦃ r => ∀ l < 4, laneV r.val l = keccakF (laneV a.val l) ⦄ := by
  unfold keccak.f1600x4 keccak.f1600x4_loop
  apply loop.spec_decr_nat (fun (p : St4 × St4 × Usize) => 24 - p.2.2.val)
    (fun p => p.2.2.val ≤ 24 ∧ p.2.2.val % 2 = 0 ∧
      ∀ l < 4, laneV p.1.val l = rounds p.2.2.val (laneV a.val l))
  · rintro ⟨b, e, i⟩ ⟨h1, h0, h2⟩
    dsimp only at h0 h1 h2 ⊢
    unfold keccak.f1600x4_loop.body
    split
    · have hi : i.val < 24 := by scalar_tac
      rw [index_ok _ _ (by simpa using hi), bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨i1, hi1⟩
      rw [index_ok _ _ (by simp; omega), bind_tc_ok]
      step as ⟨y, hy⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, by omega, fun l hl => ?_, by omega⟩
      rw [hy l hl, hx l hl, hj, rounds_succ (i.val + 1) (by omega), rounds_succ _ hi, h2 l hl, rc_get _ hi,
        hi1, rc_get _ (by omega)]
    · have : i.val = 24 := by scalar_tac
      simp only [WP.spec_ok]
      intro l hl
      rw [h2 l hl, this]; rfl
  · exact ⟨by simp, by simp, fun _ _ => rfl⟩

end Sylvanite.Impl.Keccak
