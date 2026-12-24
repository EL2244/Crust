import Refine.GlazeJoined.Proof.Steer.Edges
/-! # The first offset of least score -/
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

open Glaze.Steer.Tab (cost sum_range_le)
/-- o is the first place of least value in l, and m is this value, or top if l is empty. -/
def Best {α : Type} (f : α → ℤ) (top : ℤ) (d : α) (l : List α) (m : ℤ) (o : α) : Prop := o = (l.argmin f).getD d ∧ m = (l.argmin f).elim top f
theorem Best.snoc {α : Type} {f : α → ℤ} {top d l m o} (h : Best f top d l m o) (x : α) (hx : f x < top) :
    (f x < m → Best f top d (l ++ [x]) (f x) x) ∧ (¬ f x < m → Best f top d (l ++ [x]) m o) := by
  unfold Best at *
  rw [List.argmin_concat]
  cases e : l.argmin f with
  | none => rw [e] at h; exact ⟨fun _ => ⟨rfl, rfl⟩, fun c => absurd (h.2 ▸ hx) c⟩
  | some c =>
    rw [e] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun c => by dsimp only at c ⊢; rw [if_pos (by simpa using c)]; exact ⟨rfl, rfl⟩,
      fun c => by dsimp only at c ⊢; rw [if_neg (by simpa using c)]; exact ⟨rfl, rfl⟩⟩
variable (S : Key) (Φ : File) (c : ℕ → ℕ → ℤ)
/-- The score of the offset e on row k, where c holds the coarse phases of the centred image. -/
def rowScore (e k : ℕ) : ℤ := ∑ i ∈ range 256, cost (Glaze.Steering.reach S) ((c k i +
  Glaze.Steering.coarse (sign e * turn (fun j => Glaze.Steering.phase (product (S.col 0 k) Φ.v0 j)) (e % 256) i)) % 256)
variable {S Φ c} {T : steer.Table} {n : ℕ}
theorem row_le (h : Frame T S Φ n) (e k : ℕ) : 0 ≤ rowScore S Φ c e k ∧ rowScore S Φ c e k ≤ 2 ^ 20 := by
  have := sum_range_le 256 fun i => cost_le (h.reach.1 ▸ Nat.cast_nonneg _) h.reach.2.1 (c k i +
    Glaze.Steering.coarse (sign e * turn (fun j => Glaze.Steering.phase (product (S.col 0 k) Φ.v0 j)) (e % 256) i))
  exact ⟨this.1, this.2.trans (by norm_num)⟩
theorem rows_spec' (h : Frame T S Φ n) (c1 : List (Std.Array U16 256#usize)) (hc : c1.length = S.P.k ∧ ∀ k < S.P.k, ∀ i < 256, (((c1[k]!).val[i]!).val : ℤ) = 256 * c k i)
    (e o : Usize) (he : e.val < 512) (ho : o.val = (768 - e.val) % 512) (a m : ℕ) (ham : a + m ≤ S.P.k) (x : Slice (Std.Array U16 256#usize))
    (y : Slice (Std.Array U16 768#usize)) (hx : x.val = (c1.drop a).take m) (hy : y.val = (T.coarse.val.drop a).take m) :
    steer.near_edges x y o T.reach.1 ⦃ s => (s.val : ℤ) = ∑ k ∈ range m, rowScore S Φ c e.val (a + k) ⦄ := by
  have k8 := h.k.2
  have lc := h.coarse.1
  have get {α : Type} [Inhabited α] (l : List α) (hl : l.length = S.P.k) (k) (hk : k < m) : ((l.drop a).take m)[k]! = l[a + k]! := by
    rw [getElem!_pos _ k (by simp; omega), getElem!_pos l _ (by omega), List.getElem_take, List.getElem_drop]
  refine spec_mono (near_edges_spec T.reach.1 (by have := h.reach; omega) x y o (by omega) (fun k => c (a + k)) (fun k i => Glaze.Steering.coarse
    (sign e.val * turn (fun j => Glaze.Steering.phase (product (S.col 0 (a + k)) Φ.v0 j)) (e.val % 256) i)) m
    ⟨by rw [hx]; simp; omega, by rw [hy]; simp; omega, by omega⟩ (fun k hk p hp => ?_) fun k hk p hp => ?_) fun s hs => by rw [hs, h.reach.1]; rfl
  · rw [hx, get _ hc.1 k hk]; exact hc.2 _ (by omega) p hp
  · rw [hy, get _ lc k hk, h.coarse.2 _ (by omega) _ (by omega), ho, lay_start _ _ _ he hp]

theorem scan_spec (h : Frame T S Φ n) (c1 : Slice (Std.Array U16 256#usize))
    (hc : c1.val.length = S.P.k ∧ ∀ k < S.P.k, ∀ i < 256, (((c1.val[k]!).val[i]!).val : ℤ) = 256 * c k i) (f : ℕ × ℕ → ℤ) (b : ℕ)
    (hf : ∀ e < 512, f (b, e) = ∑ k ∈ range S.P.k, rowScore S Φ c e k) (m : U32) (o : ℕ × ℕ) (h0 : Best f (2 ^ 32 - 1) (0, 0) (grid b 512) m.val o) :
    T.scan c1 m ⦃ s e => e.val < 512 ∧ s.val ≤ m.val ∧ Best f (2 ^ 32 - 1) (0, 0) (grid (b + 1) 512) s.val (if s.val < m.val then (b, e.val) else o) ⦄ := by
  obtain ⟨k6, k8⟩ := h.k
  have lc := h.coarse.1
  unfold steer.Table.scan steer.Table.scan_loop
  refine index_loop _ (fun j (s : U32 × Usize) => s.2.val < 512 ∧ s.1.val ≤ m.val ∧
    Best f (2 ^ 32 - 1) (0, 0) (grid b 512 ++ (List.range j).map (b, ·)) s.1.val (if s.1.val < m.val then (b, s.2.val) else o)) _ _ _ _ (by simp)
    ⟨show 0 < 512 by decide, le_rfl, by simpa using h0⟩ ?_ ?_
  · rintro e it it' ⟨least, pos⟩ he hn ⟨a1, a2, a3⟩
    have he : e.val < 512 := he
    dsimp only at a1 a2 a3
    simp only [steer.Table.scan_loop.body, hn, bind_tc_ok]
    step as ⟨last, el⟩
    have el : last.val = S.P.k - 1 := by rw [el]; simp [hc.1]
    step with start_spec e he as ⟨o1, eo⟩
    have R := rows_spec' h c1.val hc e o1 he eo
    generalize hr : T.reach = rr at R ⊢
    obtain ⟨r, r'⟩ := rr
    dsimp only at R ⊢
    step as ⟨s, es, _⟩
    step as ⟨s1, es1, _⟩
    step with R 1 (S.P.k - 2) (by omega) s s1 (by rw [es, List.slice, el]; rfl) (by rw [es1, List.slice, el]; rfl) as ⟨mid, em⟩
    have split : f (b, e.val) = mid.val + rowScore S Φ c e.val (S.P.k - 1) + rowScore S Φ c e.val 0 := by
      obtain ⟨j, hj⟩ : ∃ j, S.P.k = j + 1 + 1 := ⟨S.P.k - 2, by omega⟩
      rw [hf _ he, em, hj, sum_range_succ', sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.add_comm 1, show j + 1 + 1 - 2 = j from rfl]
    have b1 := row_le (c := c) h e.val (S.P.k - 1)
    have b0 := row_le (c := c) h e.val 0
    have bm := sum_range_le (S.P.k - 2) fun k => row_le (c := c) h e.val (1 + k)
    rw [← em] at bm
    have bm' : (mid.val : ℤ) ≤ 6 * 2 ^ 20 := by omega
    refine spec_bind (?_ : WP.spec _ fun t : U32 => (t.val < least.val ↔ f (b, e.val) < least.val) ∧ (t.val < least.val → f (b, e.val) = t.val)) fun t ht => ?_
    · split
      · step as ⟨s2, es2, _⟩
        step as ⟨s3, es3, _⟩
        step with R (S.P.k - 1) 1 (by omega) s2 s3 (by rw [es2, el, List.take_of_length_le (by simp; omega)])
          (by rw [es3, el, List.take_of_length_le (by simp; omega)]) as ⟨i1, e1⟩
        rw [sum_range_one, Nat.add_zero] at e1
        step as ⟨t2, e2⟩
        step as ⟨s4, es4, _⟩
        step as ⟨s5, es5, _⟩
        step with R 0 1 (by omega) s4 s5 (by rw [es4]; rfl) (by rw [es5]; rfl) as ⟨i2, e3⟩
        rw [sum_range_one] at e3
        step as ⟨t, e4⟩
        rw [Nat.add_zero] at e3
        omega
      · rename_i c
        have : ¬ mid.val < least.val := by scalar_tac
        exact (spec_ok _).2 (by omega)
    have nx := a3.snoc (b, e.val) (by omega)
    rw [List.append_assoc, ← List.map_singleton (f := fun x => (b, x)), ← List.map_append, ← List.range_succ] at nx
    split
    · rename_i c
      have c : t.val < least.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, he, by dsimp only; omega, ?_⟩
      dsimp only
      rw [if_pos (by omega), ← ht.2 c]
      exact nx.1 (ht.1.1 c)
    · rename_i c
      have c : ¬ t.val < least.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, a1, a2, nx.2 fun d => c (ht.1.2 d)⟩
  · rintro it it' ⟨least, pos⟩ e a
    simp only [steer.Table.scan_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [Glaze.Steer.Tab.grid_succ]; exact a⟩

end Refine.GlazeJoined.Steers
