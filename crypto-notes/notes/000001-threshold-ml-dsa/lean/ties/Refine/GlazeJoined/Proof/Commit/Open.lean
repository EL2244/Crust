import Refine.GlazeJoined.Proof.Commit.Values
import Refine.GlazeJoined.Proof.Wanted
import Refine.GlazeJoined.Proof.Commit.Spread
/-! # The opening of the tree -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Sized)
open glaze_proof.pcs

theorem grown_shift {S : Sizes} (leaf : ℕ → Bytes) (k b i : ℕ) : grown cshake S (fun i => leaf (b * 2 ^ k + i)) k i = grown cshake S leaf k (b + i) := by
  induction k generalizing b i with
  | zero => simp [grown]
  | succ k ih => rw [grown, grown, show b * 2 ^ (k + 1) = 2 * b * 2 ^ k by ring, ih, ih, mul_add, add_assoc]
theorem point_coset (j i : ℕ) (hi : i < 32) : point (j * 32) * (148483674554 ^ 2 ^ (17 - 5)) ^ i = point (j * 32 + i) := by
  rw [point, point, show j * 32 % 32 = 0 by omega, show j * 32 / 32 = j by omega, show (j * 32 + i) % 32 = i by omega,
    show (j * 32 + i) / 32 = j by omega, mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2
  omega
theorem shr_spec {ty} (x : Usize) (k : UScalar ty) (hk : k.val ≤ 5) : x >>> k ⦃ (y : Usize) => y.val = x.val / 2 ^ k.val ⦄ :=
  spec_mono (Usize.ShiftRight_spec x k (by cases System.Platform.numBits_eq <;> omega)) fun _ h => by rw [h.1, Nat.shiftRight_eq_div_pow]
theorem shl_spec (x k : Usize) (hk : k.val ≤ 5) (hx : x.val < 512) : x <<< k ⦃ (y : Usize) => y.val = x.val * 2 ^ k.val ⦄ :=
  spec_mono (Usize.ShiftLeft_spec x k (by cases System.Platform.numBits_eq <;> omega)) fun _ h => by
    have : 2 ^ k.val ≤ 2 ^ 5 := Nat.pow_le_pow_right two_pos hk
    have : x.val * 2 ^ k.val ≤ 512 * 2 ^ 5 := Nat.mul_le_mul hx.le this
    have := size_big
    rw [h.1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
theorem no_salt (v : alloc.vec.Vec U8) (hv : v.val = []) (q salt : Usize) (hq : q.val < 2 ^ 14) (hs : salt.val = 0) {γ : Type} (k : Slice U8 → Result γ)
    (Q : γ → Prop) (hk : ∀ s : Slice U8, s.val = [] → k s ⦃ Q ⦄) : (do
      let i ← q * salt
      let i1 ← q + 1#usize
      let i2 ← i1 * salt
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨i, i2⟩
      k s) ⦃ Q ⦄ := by
  have := usize_big
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [hs, mul_zero] at ei e2
  step as ⟨s, es, _⟩
  exact hk s (by simp [es, hv, List.slice])
/-- The node that an opening sends for a height and an index. -/
def nodeAt (S : Sizes) (leaf top : ℕ → Bytes) (x : ℕ × ℕ) : Bytes :=
  if x.1 < 5 then grown cshake S leaf x.1 x.2 else grown cshake S top (x.1 - 5) x.2

variable {su S pairs} (h : SetupIs su S pairs) {hs' ctx} (hh : HashersIs hs' S ctx) (b : Batch) {Q : List (List F)}
  (hq : Rows b.polys.val Q ∧ Q.length = S.lines + S.tests) (ht : b.table.val = [] ∧ b.salts.val = [])
include h hh hq ht
theorem subtree_spec (j : Usize) (hj : j.val < 512) : b.subtree su.shape j hs' ⦃ t =>
    TreeIs S t.levels.val (5 + 1) 5 fun i => treeLeaf cshake S ctx (j.val * 32 + i) (Q.map (eval · (point (j.val * 32 + i)))) ⦄ := by
  unfold Batch.subtree Batch.subtree_loop0
  have := usize_big
  have l : b.polys.val.length = Q.length := List.Forall₂.length_eq hq.1
  step with shl_one CAP 5 (by simp [CAP]) (by omega) as ⟨size, es⟩
  step as ⟨i, ei⟩
  rw [es] at ei
  step with point_spec h i (by omega) as ⟨c, cc, ec⟩
  step with root_spec size 5 ⟨by omega, es⟩ as ⟨z, cz, ez, oz⟩
  step with alloc.vec.from_elem_spec glaze_proof.field.Fp.Insts.CoreCloneClone Fp.ZERO b.polys.len rfl as ⟨v, ev, _⟩
  step with zero_grid size _ v ev as ⟨m, hm⟩
  rw [es, vec_len_val, l] at hm
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  let G (K I i k : ℕ) : F := if k < K ∨ k = K ∧ i < I then eval (Q.getD k []) (point (j.val * 32 + i)) else 0
  refine index_loop _ (fun K (x : Z Mat) => Grid x.val.val 32 Q.length (G K 0)) _ _ _ _ (by simp) (hm.congr fun _ _ _ _ => by simp [G]) ?_ ?_
  · intro k it it' x hk e hx
    have hk : k.val < Q.length := by simpa [l] using hk
    simp only [Batch.subtree_loop0.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step with on_coset_spec a.deref _ (by rw [deref_val, ea]; exact Rows.at hq.1 _) c z cc ⟨cz, oz⟩ size es as ⟨y, hy⟩
    have := hy.length
    refine spec_bind (Pₘ := fun t : Z Mat => Grid t.val.val 32 Q.length (G (k.val + 1) 0)) ?_ fun t ht => (spec_ok _).2 ⟨t, rfl, ht⟩
    unfold Batch.subtree_loop0_loop1
    refine index_loop _ (fun I (x : Z Mat) => Grid x.val.val 32 Q.length (G k.val I)) _ _ _ _ (by simp) hx ?_ ?_
    · rintro r it it' ⟨x⟩ hr e hx
      have := hx.1
      dsimp only at *
      simp only [Batch.subtree_loop0_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨f, ef⟩
      obtain ⟨c1, d1⟩ := hy.get (i := r.val) (by omega)
      rw [← ef] at c1 d1
      step as ⟨u, back, eu, eb⟩
      have := (hx.2 r.val (by omega)).length
      subst eu
      step as ⟨_, back1, _, eb1⟩
      refine ⟨_, rfl, ?_⟩
      simp only [eb, eb1, alloc.vec.Vec.set_val_eq]
      refine (hx.put (by omega) k c1).congr fun r' _ k' _ => ?_
      simp only [G]
      split
      · rename_i q; rw [q.1, q.2, if_pos (by omega), d1, ec, ez, ei, show 2 ^ 5 = 32 from rfl, point_coset _ _ (by omega)]
      · exact if_congr (by omega) rfl rfl
    · intro it it' x e hx
      simp only [Batch.subtree_loop0_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx.congr fun _ _ _ _ => if_congr (by omega) rfl rfl⟩
  · intro it it' x e hx
    have := hx.1
    simp only [Batch.subtree_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r : Hashers × alloc.vec.Vec Digest => r.1 = hs' ∧ Nodes S r.2.val (2 ^ 5)
      fun i => treeLeaf cshake S ctx (j.val * 32 + i) (Q.map (eval · (point (j.val * 32 + i))))) ?_ ?_
    · unfold Batch.subtree_loop0_loop0
      refine index_loop _ (fun n (r : alloc.vec.Vec Digest) => Nodes S r.val n
        fun i => treeLeaf cshake S ctx (j.val * 32 + i) (Q.map (eval · (point (j.val * 32 + i))))) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
      · intro r it it' y hr e hy
        have := hy.1
        simp only [Batch.subtree_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
        step as ⟨i1, e1⟩
        rw [es] at e1
        step as ⟨q, eq⟩
        step as ⟨u, eu⟩
        have fu : Holds u.deref.val (Q.map (eval · (point (j.val * 32 + r.val)))) := by
          rw [deref_val, eu, ← list_range Q [], List.map_map]
          exact Fn.congr (hx.2 r.val (by omega)) fun k hk => if_pos (.inl (by simpa [l] using hk))
        refine no_salt b.salts ht.2 q hs'.salt (by omega) hh.salt _ _ fun s hs => ?_
        step with tree_leaf_spec h.fine hh q (by omega) u.deref _ fu s hs as ⟨d, hd⟩
        step as ⟨y', ey⟩
        exact ⟨y', rfl, ey ▸ hy.push ⟨by rwa [show q.val = j.val * 32 + r.val by omega] at hd, short_size ..⟩⟩
      · intro it it' y e hy
        simp only [Batch.subtree_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, es ▸ hy⟩
    · rintro ⟨h1, y⟩ ⟨e1, hy⟩
      dsimp only at e1 hy ⊢
      subst h1
      step with build_spec h.fine hh y 5 (by omega) _ hy as ⟨t, ht⟩
      exact ⟨t, rfl, ht⟩
variable (positions : Slice Usize) (hp : positions.length ≤ 64 ∧ (nats positions.val).Pairwise (· < ·) ∧ ∀ p ∈ positions.val, p.val < 2 ^ 14)
include hp
theorem under_cap_spec (cap : Slice Digest) {top} (hc : Nodes S cap.val 512 top) : b.under_cap su.shape cap positions hs' ⦃ r =>
    Nodes S r.val (wanted (nats positions.val)).length fun n =>
      nodeAt S (fun p => treeLeaf cshake S ctx p (Q.map (eval · (point p)))) top ((wanted (nats positions.val)).getD n (0, 0)) ⦄ := by
  unfold Batch.under_cap Batch.under_cap_loop0
  have := usize_big
  have cap5 : CAP.val = 5 := by simp [CAP]
  have lp : positions.val.length ≤ 64 := hp.1
  generalize hL : (fun p => treeLeaf cshake S ctx p (Q.map (eval · (point p)))) = leaf
  step as ⟨height, eh⟩
  have eh : height.val = 5 := by rw [eh, ← cap5]; simp
  refine index_loop _ (fun n (x : alloc.vec.Vec Usize × alloc.vec.Vec glaze_proof.hash.Tree) => x.1.val.length = x.2.val.length ∧ x.1.val.length ≤ n ∧
    (∀ t (h1 : t < x.1.val.length) (h2 : t < x.2.val.length), TreeIs S x.2.val[t].levels.val (5 + 1) 5 fun i => leaf (x.1.val[t].val * 32 + i)) ∧
    ∀ m (hm : m < positions.val.length), m < n → positions.val[m].val / 32 ∈ nats x.1.val) _ _ _ _ (by simp) ⟨rfl, le_rfl, nofun, by simp⟩ ?_ ?_
  · rintro n it it' ⟨heads, subs⟩ hn e ⟨h1, h2, h3, h4⟩
    have hn : n.val < positions.val.length := by simpa using hn
    dsimp only at *
    simp only [Batch.under_cap_loop0.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    have := hp.2.2 p (ep ▸ List.getElem_mem _)
    step with shr_spec p CAP (by omega) as ⟨j, ej⟩
    rw [cap5] at ej
    step with place_of_spec heads.deref j as ⟨i, a1, a2, a3⟩
    simp only [deref_val] at a1 a2 a3
    have more {l : List ℕ} (a : ∀ x ∈ nats heads.val, x ∈ l) (c : j.val ∈ l) (m : ℕ) (hm : m < positions.val.length) (lt : m < n.val + 1) :
        positions.val[m].val / 32 ∈ l := by
      by_cases q : m = n.val
      · subst q; rwa [← ep, ← show j.val = p.val / 32 from ej]
      · exact a _ (h4 m hm (by omega))
    split
    · step as ⟨heads1, e1⟩
      step with subtree_spec h hh b hq ht j (by omega) as ⟨t, ht'⟩
      step as ⟨subs1, e2⟩
      refine ⟨(heads1, subs1), rfl, by simp [e1, e2, h1], by simp [e1]; omega, fun k k1 k2 => ?_,
        more (fun x m => by simp [e1, m]) (by simp [e1, nats])⟩
      simp only [e1, e2] at k1 k2 ⊢
      by_cases q : k < heads.val.length
      · rw [List.getElem_append_left q, List.getElem_append_left (h1 ▸ q)]; exact h3 k q _
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; simpa [← hL] using ht'
    · rename_i q
      have lt : i.val < heads.val.length := lt_of_le_of_ne a1 fun z => q (UScalar.eq_of_val_eq (by simpa using z))
      exact (spec_ok _).2 ⟨_, rfl, h1, by dsimp only; omega, h3, more (fun _ m => m) (Glaze.Argument.mem_nats.1 (a2 lt ▸ List.getElem_mem _))⟩
  · rintro it it' ⟨heads, subs⟩ e ⟨h1, -, h3, h4⟩
    dsimp only at *
    simp only [Batch.under_cap_loop0.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    · exact fun x _ => array_clone x
    have ev : v.val = cap.val := by rw [ev]; rfl
    step with build_spec h.fine hh v 9 (by omega) top (ev ▸ hc) as ⟨upper, hu⟩
    step with wanted_spec positions hp su.shape.log_n h.shape.log_n as ⟨w, hw⟩
    generalize hW : wanted (nats positions.val) = W at *
    have lw : w.val.length = W.length := by rw [← hw]; simp [pairsOf]
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec Digest => Nodes S r.val W.length fun n => nodeAt S leaf top (W.getD n (0, 0))) ?_
      fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
    unfold Batch.under_cap_loop0_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => Nodes S r.val k fun n => nodeAt S leaf top (W.getD n (0, 0))) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
    · intro n it it' r hn e hr
      have hn : n.val < w.val.length := by simpa using hn
      have := hr.1
      have := w.len.hBounds
      simp only [Batch.under_cap_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨level, i, ex⟩
      have ew : W.getD n.val (0, 0) = (level.val, i.val) := by
        rw [List.getD_eq_getElem _ _ (by omega)]; simp only [← hw, pairsOf, List.getElem_map, ← ex]
      obtain ⟨w1, w2, p, mp, w3⟩ := mem_wanted hp.2.1 (fun p m => by obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; exact hp.2.2 y m')
        (show (level.val, i.val) ∈ _ by rw [hW, ← ew, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      dsimp only at w1 w2 w3 ⊢
      split
      · rename_i q
        have q : level.val < 5 := by scalar_tac
        step as ⟨i1, e1⟩
        step with shr_spec i i1 (by omega) as ⟨j, ej⟩
        have vj : j.val = p / 32 := by
          rw [ej, show i1.val = 1 + (4 - level.val) by omega, pow_add, ← Nat.div_div_eq_div_mul, pow_one, w3, Nat.div_div_eq_div_mul, ← pow_add,
            show level.val + 1 + (4 - level.val) = 5 by omega]; rfl
        obtain ⟨y, my, rfl⟩ := List.mem_map.1 mp
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem my
        have := hp.2.2 _ my
        step with place_of_spec heads.deref j as ⟨k, a1, a2, a3⟩
        simp only [deref_val] at a1 a2 a3
        have lt := a3 (Glaze.Argument.mem_nats.2 (vj ▸ h4 m hm (by simpa using hm)))
        step as ⟨t, et⟩
        have tr := h3 k.val lt (by omega)
        rw [← et, a2 lt] at tr
        step with level_spec tr level (by omega) as ⟨s, hs⟩
        step as ⟨i3, e3⟩
        step with shl_spec j i3 (by omega) (by omega) as ⟨i4, e4⟩
        have dm := Nat.div_add_mod' i.val (2 ^ i1.val)
        have lo := Nat.mod_lt i.val (show 0 < 2 ^ i1.val by positivity)
        have ls := hs.1
        rw [show i3.val = i1.val by omega] at e4
        rw [show 5 - level.val = i1.val by omega] at ls
        rw [← ej] at dm
        step as ⟨i5, e5⟩
        step as ⟨a, ea⟩
        step as ⟨r', er⟩
        have nd := hs.2 i5.val (by omega)
        rw [← ea, show j.val * 32 = j.val * 2 ^ i1.val * 2 ^ level.val by
          rw [mul_assoc, ← pow_add, show i1.val + level.val = 5 by omega]; rfl, grown_shift, show j.val * 2 ^ i1.val + i5.val = i.val by omega] at nd
        exact ⟨r', rfl, er ▸ hr.push (by rwa [ew, nodeAt, if_pos q])⟩
      · rename_i q
        have q : ¬ level.val < 5 := by scalar_tac
        step as ⟨i1, e1⟩
        step with level_spec hu i1 (by omega) as ⟨s, hs⟩
        have ls := hs.1
        rw [show 9 - i1.val = 14 - level.val by omega] at ls
        step as ⟨a, ea⟩
        step as ⟨r', er⟩
        have nd := hs.2 i.val (by omega)
        rw [← ea, show i1.val = level.val - 5 by omega] at nd
        exact ⟨r', rfl, er ▸ hr.push (by rwa [ew, nodeAt, if_neg q])⟩
    · intro it it' r e hr
      simp only [Batch.under_cap_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lw] using hr⟩

end Refine.GlazeJoined
