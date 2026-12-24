import Refine.Glaze.Proof.Reader.Read
/-! # Short loops on lists -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Rd

theorem Rd.strs_get {N : Usize} (l : List (Std.Array U8 N)) (i : ℕ) (h : i < l.length) : (strs l)[i]! = bytes l[i].val := by
  rw [getElem!_pos _ i (by simpa [strs] using h)]; simp [strs]
theorem Rd.make_val {α : Type} (n : Usize) (l : List α) (h) : (Array.make n l h).val = l := by simp [Array.make]
theorem Rd.nats_get {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ i (by simpa using h)]; simp [nats]

@[step] theorem thirds_spec (hw : Words64) (all : Slice (Std.Array U8 64#usize)) (j n : Usize) (hj : j.val < 3) (h : all.length = 3 * n.val) :
    session.thirds all j n ⦃ v => strs v.val = (List.range n.val).map fun i => (strs all.val)[3 * i + j.val]! ⦄ := by
  have hall : all.val.length ≤ Usize.max := by scalar_tac
  unfold session.thirds session.thirds_loop
  refine index_loop _ (fun k (v : Vec _) => strs v.val = (List.range k).map fun i => (strs all.val)[3 * i + j.val]!) _ _ _ _
    (by simp) (by simp [strs]) ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length = i.val := by simpa [strs] using congrArg List.length hv
    simp only [session.thirds_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨a, ha⟩
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_⟩
    rw [range_push, ← hv, hw, ← e1, ← e2, strs_get _ _ (by scalar_tac), ← ha]
    simp [strs]
  · intro it it' v e hv
    simp only [session.thirds_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

@[step] theorem fours_spec (hw : Words64) (all : Slice Fp) (n : Usize) (h : all.length = 4 * n.val) (hx : Canons all.val) :
    session.fours all n ⦃ v => Rows v.val ∧
      v.val.map fourOf = (List.range n.val).map fun k => four ((all.val.map fp).drop (4 * k)) ⦄ := by
  have hall : all.val.length ≤ Usize.max := by scalar_tac
  unfold session.fours session.fours_loop
  refine index_loop _ (fun k (v : Vec _) => Rows v.val ∧
    v.val.map fourOf = (List.range k).map fun k => four ((all.val.map fp).drop (4 * k))) _ _ _ _
    (by simp) (by simp [Rows]) ?_ ?_
  · rintro i it it' v hi e ⟨hr, hv⟩
    have hl : v.val.length = i.val := by simpa using congrArg List.length hv
    have h4 : 4 * i.val + 3 < all.val.length := by scalar_tac
    simp only [session.fours_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨f0, h0⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨f1, h1⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨f2, h2⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨f3, h3⟩
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_, ?_⟩
    · intro a ha
      rw [hw, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hr a ha
      · intro x m
        rw [make_val] at m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl
        exacts [h0 ▸ hx _ (List.getElem_mem _), h1 ▸ hx _ (List.getElem_mem _), h2 ▸ hx _ (List.getElem_mem _),
          h3 ▸ hx _ (List.getElem_mem _)]
    · rw [range_push, ← hv, hw, List.map_append]
      refine congrArg (_ ++ [·]) (funext fun j => ?_)
      have hj := j.isLt
      simp only [fourOf, four]
      rw [getElem!_pos _ _ (by simp), getElem!_pos _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_drop, make_val]
      congr 1
      fin_cases j <;> simp [h0, h1, h2, h3, e1, e2, e3, e4, e5, e6, e7]
  · intro it it' v e hv
    simp only [session.fours_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

theorem Rd.pairwise_iff (l : List ℕ) : l.Pairwise (· < ·) ↔ ∀ i < l.length, i = 0 ∨ l[i - 1]! < l[i]! := by
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · rcases i with _ | i
    · exact .inl rfl
    · rw [Nat.add_sub_cancel, getElem!_pos l i (by omega), getElem!_pos l (i + 1) hi]; exact .inr (h i (by omega))
  · have := (h (i + 1) (by omega)).resolve_left (by omega)
    rwa [Nat.add_sub_cancel, getElem!_pos l i (by omega), getElem!_pos l (i + 1) (by omega)] at this

@[step] theorem rising_below_spec (set : Slice Usize) (n : Usize) : session.rising_below set n ⦃ r =>
    r = true ↔ (nats set.val).Pairwise (· < ·) ∧ ∀ j ∈ nats set.val, j < n.val ⦄ := by
  unfold session.rising_below session.rising_below_loop
  refine WP.spec_mono (all_loop _ (fun i => (nats set.val)[i]! < n.val ∧ (i = 0 ∨ (nats set.val)[i - 1]! < (nats set.val)[i]!))
    _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < set.val.length := by simpa using hi
    simp only [session.rising_below_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    rw [nats_get _ _ hi, ← hu]
    split
    · rename_i c
      split
      · rename_i z
        simp only [bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simp [z]; scalar_tac⟩
      · rename_i z
        have z' : i.val ≠ 0 := by scalar_tac
        step as ⟨i2, e2⟩
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        refine ⟨_, rfl, ?_⟩
        rw [← e2, nats_get _ _ (by scalar_tac), ← ha, hu, ← hb]
        have : b.val < n.val := by rw [hb, ← hu]; scalar_tac
        simp [z', this]
    · rename_i c
      simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp; scalar_tac⟩
  · intro it it' x e
    simp [session.rising_below_loop.body, e]
  · intro r hr
    rw [hr, pairwise_iff]
    simp only [true_and, nats_length]
    refine ⟨fun h => ⟨fun i hi => (h i (by simp) (by simpa using hi)).2, fun j hj => ?_⟩, fun h j _ hj => ⟨?_, h.1 j (by simpa using hj)⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
      have := (h i (by simp) (by simpa using hi)).1
      rwa [getElem!_pos _ i hi] at this
    · have hj : j < (nats set.val).length := by simpa using hj
      rw [getElem!_pos _ j hj]; exact h.2 _ (List.getElem_mem hj)

@[step] theorem place_of_spec (set : Slice Usize) (j : Usize) : session.place_of set j ⦃ r => r.val = (nats set.val).idxOf j.val ⦄ := by
  have hall : set.val.length ≤ Usize.max := by scalar_tac
  unfold session.place_of session.place_of_loop
  refine loop.spec_decr_nat (fun i => set.val.length - i.val)
    (fun i => i.val ≤ set.val.length ∧ ∀ k < i.val, (nats set.val)[k]! ≠ j.val) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨h1, h2⟩
  have stop (h : ∀ h : i.val < set.val.length, set.val[i.val].val = j.val) : i.val = (nats set.val).idxOf j.val := by
    refine le_antisymm (not_lt.1 fun c => ?_) ?_
    · have hc : (nats set.val).idxOf j.val < (nats set.val).length := by simp; omega
      exact h2 _ c (by rw [getElem!_pos (nats set.val) _ hc]; exact List.getElem_idxOf hc)
    · by_cases c : i.val < set.val.length
      · refine not_lt.1 fun d => ?_
        have := List.not_of_lt_findIdx (show i.val < (nats set.val).findIdx (· == j.val) from d)
        simp [nats, h c] at this
      · exact List.idxOf_le_length.trans (by simp; omega)
  unfold session.place_of_loop.body
  dsimp only
  split
  · step as ⟨u, hu⟩
    split
    · rename_i c d
      step as ⟨k, hk⟩
      refine ⟨by scalar_tac, fun m hm => ?_, by scalar_tac⟩
      by_cases e : m = i.val
      · rw [e, nats_get _ _ (by scalar_tac), ← hu]; scalar_tac
      · exact h2 m (by omega)
    · rename_i c d
      exact (spec_ok _).2 (stop fun _ => by rw [← hu]; scalar_tac)
  · exact (spec_ok _).2 (stop fun h => by scalar_tac)

theorem Rd.find_first {p : ℕ → Prop} [DecidablePred p] {n m : ℕ} (hm : m ≤ n) (h : ∀ k < m, ¬ p k) (h' : m < n → p m) :
    (List.range n).find? (fun i => p i) = if m < n then some m else none := by
  split
  · rename_i c
    rw [List.find?_range_eq_some]
    exact ⟨by simpa using h' c, by simpa using c, fun j hj => by simpa using h j hj⟩
  · rw [List.find?_eq_none]
    intro x hx
    simpa using h x (by have := List.mem_range.1 hx; omega)

/-- first_miss and blame give the verdict of opens. -/
theorem first_miss_spec (p : session.Pool) (made commits : Slice (Std.Array U8 64#usize)) (n : Usize) (hn : n.val = p.set.length)
    (h1 : made.length = n.val) (h2 : commits.length = n.val) : session.first_miss made commits n ⦃ m => m.val ≤ n.val ∧
      (m.val = n.val → (poolOf p).opens (strs made.val) (strs commits.val) = .ok ()) ∧
      (m.val < n.val → session.Pool.blame p m ⦃ e => (poolOf p).opens (strs made.val) (strs commits.val) = .error (abort e) ⦄) ⦄ := by
  have hb := n.hBounds
  unfold session.first_miss session.first_miss_loop
  refine loop.spec_decr_nat (fun i => n.val - i.val)
    (fun i => i.val ≤ n.val ∧ ∀ k < i.val, ¬ (strs made.val)[k]! ≠ (strs commits.val)[k]!) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨h3, h4⟩
  have stop (h : i.val < n.val → (strs made.val)[i.val]! ≠ (strs commits.val)[i.val]!) : i.val ≤ n.val ∧
      (i.val = n.val → (poolOf p).opens (strs made.val) (strs commits.val) = .ok ()) ∧
      (i.val < n.val → session.Pool.blame p i ⦃ e => (poolOf p).opens (strs made.val) (strs commits.val) = .error (abort e) ⦄) := by
    have f := find_first (p := fun k => (strs made.val)[k]! ≠ (strs commits.val)[k]!) h3 h4 h
    have l : (poolOf p).set.length = n.val := by simp [poolOf, hn]
    refine ⟨h3, fun e => ?_, fun c => ?_⟩
    · rw [Pool.opens, l, f, if_neg (by omega)]
    · rw [Pool.opens, l, f, if_pos c]
      unfold session.Pool.blame
      split
      · rename_i d
        rw [spec_ok]
        exact congrArg Except.error (if_pos (by rw [d]; rfl))
      · rename_i d
        step as ⟨u, hu⟩
        rw [if_neg (show ¬ i.val = (poolOf p).place from fun c => d (UScalar.eq_of_val_eq c)), show (poolOf p).set = nats p.set.val from rfl,
          nats_get _ _ (by scalar_tac), ← hu]; rfl
  unfold session.first_miss_loop.body
  split
  · rename_i c
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea := strs_get made.val i.val (by scalar_tac)
    have eb := strs_get commits.val i.val (by scalar_tac)
    rw [← ha] at ea; rw [← hb] at eb
    rw [array_eq, bind_tc_ok]
    split
    · rename_i d
      step as ⟨k, hk⟩
      refine ⟨by scalar_tac, fun m hm => ?_, by scalar_tac⟩
      by_cases e : m = i.val
      · rw [e, ea, eb, of_decide_eq_true d]; simp
      · exact h4 m (by omega)
    · rename_i d
      refine (spec_ok _).2 (stop fun _ e => d (decide_eq_true ?_))
      rw [ea, eb, bytes_inj] at e
      exact Std.Array.ext a b e
  · exact (spec_ok _).2 (stop fun h => by scalar_tac)

end Refine.Glaze
