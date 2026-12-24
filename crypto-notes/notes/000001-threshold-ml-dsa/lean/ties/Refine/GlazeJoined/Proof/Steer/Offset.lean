import Refine.GlazeJoined.Proof.Steer.Scan
import Refine.GlazeJoined.Proof.Steer.Tables
/-! # The offset and the moved image -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

variable {T : steer.Table} {S : Key} {Φ : File} {n : ℕ} {W : ℕ → ℕ → ℤ}
theorem Has.red {v : List Poly} {k f} (h : Has u32 v k f) (hf : ∀ r i, f r i < q) {r i} (hr : r < k) (hi : i < 256) : ((v[r]!).val[i]!).val < q := by
  have := h.2 r hr i hi
  have := hf r i
  dsimp only [u32] at *
  omega
theorem turned_spec (h : Frame T S Φ n) (w : Slice Poly) (hw : Has u32 w.val S.P.k W) (hW : ∀ r i, W r i < q) (b k : Usize) (hb : b.val < 32)
    (hk : k.val = S.P.k) (v : Vec Poly) (hv : v.val.length = S.P.k) : steer.Table.offset_loop0_loop0 ⟨0#usize, k⟩ T.second w v b ⦃ u =>
      Has u32 u.val S.P.k fun r i => (W r i + turn (S.col 1 r) b.val i) % q ⦄ := by
  let P (r i : ℕ) (x : U32) : Prop := u32 x = (W r i + turn (S.col 1 r) b.val i) % q
  unfold steer.Table.offset_loop0_loop0
  refine index_loop _ (fun r (u : Vec Poly) => Stage (fun _ _ _ => True) P S.P.k r 0 u.val) _ _ _ _ (by simp) (.start hv fun _ _ _ _ => trivial) ?_ ?_
  · intro r it it' u hr e a
    rw [hk] at hr
    simp only [steer.Table.offset_loop0_loop0.body, e, bind_tc_ok]
    step with vec_read T.second r (h.second.1 ▸ hr) as ⟨row, er⟩
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have lr : row.val.length = 512 := row.property
    step as ⟨s, es, ls⟩
    have ls : s.val.length = 256 := by simp at ls; omega
    unfold steer.Table.offset_loop0_loop0_loop0
    refine spec_bind (index_loop _ (fun i (u : Vec Poly) => Stage (fun _ _ _ => True) P S.P.k r.val i u.val)
      (fun u => Stage (fun _ _ _ => True) P S.P.k r.val 256 u.val) _ _ _ (by simp) a ?_ ?_) fun u' b => (spec_ok _).2 ⟨_, rfl, b.next⟩
    · intro j it it' u hj e a
      have hj : j.val < 256 := hj
      have lu := a.1
      simp only [steer.Table.offset_loop0_loop0_loop0.body, e, bind_tc_ok]
      step with slice_read w r (hw.1 ▸ hr) as ⟨x, ex⟩
      step with read_spec x j hj as ⟨y, ey⟩
      step with slice_read s j (by omega) as ⟨z, ez⟩
      have gz : u32 z = turn (S.col 1 r.val) b.val j.val % q := by
        rw [← Glaze.Steer.Tab.lay_turn _ _ _ (by omega) hj, ← h.second.2 _ hr _ (by omega), ← er, ez, getElem!_pos s.val _ (by omega),
          getElem!_pos row.val _ (by omega)]
        simp only [es, List.slice, Array.val_to_slice, List.getElem_take, List.getElem_drop, ei]
      have gy : u32 y = W r.val j.val := by rw [ey, ex]; exact hw.2 _ hr _ hj
      step with Mldsa.add_spec y z (by rw [ey, ex]; exact Has.red hw hW hr hj) (of_residue gz).1 as ⟨t, t1, t2⟩
      step as ⟨a1, back, ea, eb⟩
      step as ⟨a2, e2⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, e2, ea, alloc.vec.Vec.set_val_eq]
      exact a.set _ hj (residue t1 (by rw [t2, (of_residue gz).2, ← gy]; push_cast; rfl))
    · intro it it' u e a
      simp only [steer.Table.offset_loop0_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  · intro it it' u e a
    simp only [steer.Table.offset_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (hk ▸ a : Stage _ P S.P.k S.P.k 0 u.val).done⟩

theorem phases_spec (K : ℕ) (k : Usize) (hk : k.val = K) (v m : Vec Poly) (f g : ℕ → ℕ → ℤ) (hv : Has u32 v.val K f) (hf : ∀ r i, f r i < q)
    (hm : Has u32 m.val K g) (hg : ∀ r i, g r i < q) (c : Vec (Std.Array U16 256#usize)) (hc : c.val.length = K) :
    steer.Table.offset_loop0_loop1 ⟨0#usize, k⟩ v c m ⦃ c' m' => Has u32 m'.val K (fun r i => (g r i + f r i) % q) ∧ c'.val.length = K ∧
      ∀ r < K, ∀ i < 256, (((c'.val[r]!).val[i]!).val : ℤ) = 256 * Glaze.Steering.coarse (Glaze.Steering.phase ((g r i + f r i) % q) + 2048) ⦄ := by
  let P (r i : ℕ) (x : U16) : Prop := (x.val : ℤ) = 256 * Glaze.Steering.coarse (Glaze.Steering.phase ((g r i + f r i) % q) + 2048)
  unfold steer.Table.offset_loop0_loop1
  refine index_loop _ (fun r (s : Vec (Std.Array U16 256#usize) × Vec Poly) => Stage (fun _ _ _ => True) P K r 0 s.1.val ∧
    Has u32 s.2.val K fun r' i => if r' < r then (g r' i + f r' i) % q else g r' i) _ _ _ _ (by simp)
    ⟨.start hc fun _ _ _ _ => trivial, by simpa using hm⟩ ?_ ?_
  · rintro r it it' ⟨c, m⟩ hr e ⟨a, b⟩
    rw [hk] at hr
    dsimp only at a b
    have lm := b.1
    simp only [steer.Table.offset_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨x, back, ex, eb⟩
    step with vec_read v r (hv.1 ▸ hr) as ⟨y, ey⟩
    have gx (i) (hi : i < 256) : u32 x.val[i]! = g r.val i := by
      have := b.2 _ hr i hi
      dsimp only at this
      rwa [if_neg (lt_irrefl _), getElem!_pos m.val _ (by omega), ← ex] at this
    have rx : Red x := fun i hi => by have := gx i hi; have := hg r.val i; dsimp only [u32] at *; omega
    step with Mldsa.add_assign_spec x y rx (fun i hi => ey ▸ Has.red hv hf hr hi) as ⟨z, z1, z2⟩
    have gz (i) (hi : i < 256) : u32 z.val[i]! = (g r.val i + f r.val i) % q := residue (z1 i hi) (by
      have := congrArg (fun p : Rq => p[i]) z2
      simp only [rq, Vector.getElem_zipWith, Vector.getElem_ofFn] at this
      rw [this, ← gx i hi, ← hv.2 _ hr i hi, ey]; push_cast; rfl)
    have em (k : ℕ) : (back z).val[k]! = if k = r.val then z else m.val[k]! := by rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    have lz : (back z).val.length = K := by rw [eb, alloc.vec.Vec.set_val_eq, List.length_set, lm]
    generalize back z = m' at em lz
    unfold steer.Table.offset_loop0_loop1_loop0
    refine spec_bind (index_loop _ (fun i (u : Vec _) => Stage (fun _ _ _ => True) P K r.val i u.val)
      (fun u => Stage (fun _ _ _ => True) P K r.val 256 u.val) _ _ _ (by simp) a ?_ ?_) fun u' d => (spec_ok _).2 ⟨_, rfl, d.next, lz, fun k hk i hi => ?_⟩
    · intro j it it' u hj e a
      have hj : j.val < 256 := hj
      have lu := a.1
      simp only [steer.Table.offset_loop0_loop1_loop0.body, e, bind_tc_ok, lift]
      step with vec_read m' r (by omega) as ⟨t, et⟩
      rw [em, if_pos rfl] at et
      step with read_spec t j hj as ⟨p, ep⟩
      step with phase_spec p (by rw [ep, et]; exact z1 _ hj) as ⟨p1, e1⟩
      step with coarse_spec _ as ⟨p2, e2⟩
      step as ⟨a1, back, ea, eb⟩
      step as ⟨a2, e3⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, e3, ea, alloc.vec.Vec.set_val_eq]
      refine a.set _ hj ?_
      simp only [P]
      rw [e2, ← gz _ hj, ← et, ← ep, Glaze.Steer.Tab.coarse_congr (w := Glaze.Steering.phase (u32 p) + 2048)]
      rw [Glaze.Steer.Tab.add16, e1, Int.emod_emod_of_dvd _ dvd_rfl]; rfl
    · intro it it' u e a
      simp only [steer.Table.offset_loop0_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a⟩
    · dsimp only
      rw [em]
      by_cases c : k = r.val
      · rw [if_pos c, if_pos (by omega), c]; exact gz i hi
      · rw [if_neg c, b.2 k hk i hi]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨c, m⟩ e ⟨a, b⟩
    simp only [steer.Table.offset_loop0_loop1.body, e, bind_tc_ok]
    rw [hk] at a b
    exact (spec_ok _).2 ⟨_, rfl, ⟨b.1, fun r hr i hi => (b.2 r hr i hi).trans (if_pos hr)⟩, a.done⟩

variable (S Φ W) in
/-- W + X^b A_1 + A_0 y_b. -/
def centred (b r i : ℕ) : ℤ := (product (S.col 0 r) (centring S W Φ b) i + (W r i + turn (S.col 1 r) b i) % q) % q
theorem best_spec (h : Frame T S Φ n) (w : Slice Poly) (hw : Has u32 w.val S.P.k W) (hW : ∀ r i, W r i < q) (k : Usize) (hk : k.val = S.P.k)
    (y : Std.Array I32 256#usize) (base v : Vec Poly) (hv : v.val.length = S.P.k) (c : Vec (Std.Array U16 256#usize)) (hc : c.val.length = S.P.k) :
    steer.Table.offset_loop0 ⟨0#usize, T.centrings⟩ T.format T.signers T.cell T.centrings T.moves T.file T.first T.second T.moved T.coarse T.t0
      T.reach w k core.num.U32.MAX 0#usize 0#usize y base v c ⦃ b e y' base' =>
      (b.val, e.val) = ((grid 32 512).argmin (centredScore S W Φ)).getD (0, 0) ∧ b.val < 32 ∧ e.val < 512 ∧
      (∀ i < 256, (y'.val[i]!).val = centring S W Φ b.val i) ∧ Has u32 base'.val S.P.k (centred S Φ W b.val) ⦄ := by
  have k6 := h.k.1
  have lt (x : ℤ) : x % q < q := (Glaze.Steer.mod_range x).2
  unfold steer.Table.offset_loop0
  refine index_loop _ (fun j (s : U32 × Usize × Usize × Std.Array I32 256#usize × Vec Poly × Vec Poly × Vec (Std.Array U16 256#usize)) =>
    Best (centredScore S W Φ) (2 ^ 32 - 1) (0, 0) (grid j 512) s.1.val (s.2.1.val, s.2.2.1.val) ∧ s.2.1.val < 32 ∧ s.2.2.1.val < 512 ∧
    (s.1.val < 2 ^ 32 - 1 → (∀ i < 256, (s.2.2.2.1.val[i]!).val = centring S W Φ s.2.1.val i) ∧ Has u32 s.2.2.2.2.1.val S.P.k (centred S Φ W s.2.1.val)) ∧
    (0 < j → s.1.val < 2 ^ 32 - 1) ∧ s.2.2.2.2.2.1.val.length = S.P.k ∧ s.2.2.2.2.2.2.val.length = S.P.k) _ _ _ _ (by simp)
    ⟨⟨rfl, rfl⟩, show 0 < 32 by decide, show 0 < 512 by decide, fun c => absurd (show core.num.U32.MAX.val < 2 ^ 32 - 1 from c) (by decide), nofun, hv, hc⟩ ?_ ?_
  · rintro b it it' ⟨least, b0, e0, y, base, v, c⟩ hb e ⟨a1, a2, a3, a4, a5, a6, a7⟩
    dsimp only at a1 a2 a3 a4 a5 a6 a7
    rw [h.counts.1] at hb
    simp only [steer.Table.offset_loop0.body, e, bind_tc_ok]
    step with turned_spec h w hw hW b k hb hk v a6 as ⟨v', hv'⟩
    step with vec_read v' 0#usize (by rw [hv'.1]; show 0 < _; omega) as ⟨v0, e0'⟩
    step with Glaze.Steer.centre_spec h.file.1 v0 _ (fun i hi => ⟨e0' ▸ hv'.2 0 (by omega) i hi, lt _⟩) as ⟨yb, hy⟩
    step with image_spec T.first.deref _ _ (by rw [deref_val]; exact h.first) yb (centring S W Φ b.val) hy as ⟨m, hm⟩
    step with phases_spec S.P.k k hk v' m _ _ hv' (fun _ _ => lt _) hm (fun _ _ => lt _) c a7 as ⟨c', m', p1, p2, p3⟩
    have sc (e) (_ : e < 512) : centredScore S W Φ (b.val, e) = ∑ k ∈ range S.P.k, rowScore S Φ
        (fun r i => Glaze.Steering.coarse (Glaze.Steering.phase (centred S Φ W b.val r i) + 2048)) e k := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
      simp only [centred, Glaze.Steer.Tab.cost, add_comm (product _ _ _), Int.emod_add_emod]
    step with scan_spec h c'.deref (by rw [deref_val]; exact ⟨p2, p3⟩) _ b.val sc least _ a1 as ⟨s, e', s1, s2, s3⟩
    have small : s.val < 2 ^ 32 - 1 := by
      obtain ⟨x, ex⟩ := Option.ne_none_iff_exists'.1 (mt List.argmin_eq_none.1 (show grid (b.val + 1) 512 ≠ [] by
        rw [Glaze.Steer.Tab.grid_succ]; simp) : (grid (b.val + 1) 512).argmin (centredScore S W Φ) ≠ none)
      have le := List.le_of_mem_argmin (a := (b.val, 0)) (Glaze.Steer.in_grid.2 ⟨by simp, by simp⟩) ex
      have := s3.2
      rw [ex, Option.elim_some] at this
      have bd := Glaze.Steer.Tab.sum_range_le S.P.k fun k => row_le (c := fun r i =>
        Glaze.Steering.coarse (Glaze.Steering.phase (centred S Φ W b.val r i) + 2048)) h 0 k
      rw [← sc 0 (by decide)] at bd
      have := h.k.2
      omega
    split
    · rename_i d
      have d : s.val < least.val := by scalar_tac
      rw [if_pos d] at s3
      exact (spec_ok _).2 ⟨_, rfl, s3, hb, s1, fun _ => ⟨hy, p1⟩, fun _ => small, hv'.1, p2⟩
    · rename_i d
      have d : s.val = least.val := by scalar_tac
      rw [if_neg (by omega), d] at s3
      exact (spec_ok _).2 ⟨_, rfl, s3, a2, a3, a4, fun _ => d ▸ small, hv'.1, p2⟩
  · rintro it it' ⟨least, b0, e0, y, base, v, c⟩ e ⟨a1, a2, a3, a4, a5, -⟩
    simp only [steer.Table.offset_loop0.body, e, bind_tc_ok]
    rw [h.counts.1] at a1 a5
    exact (spec_ok _).2 ⟨_, rfl, a1.1, a2, a3, a4 (a5 (by decide))⟩

end Refine.GlazeJoined.Steers
