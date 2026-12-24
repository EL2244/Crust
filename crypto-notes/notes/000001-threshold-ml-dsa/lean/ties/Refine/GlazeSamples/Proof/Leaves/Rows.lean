import Refine.GlazeSamples.Proof.Leaves.Small
import Refine.MoulinCore.Proof.Gauss.ScanBase
import Refine.MoulinUnaided.Proof.Engine.Chains
/-! # One group of four leaves -/
noncomputable section
namespace Refine.GlazeSamples.Leaves.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (Flow)
open GlazeLasting (Sponges.Laws)
open MoulinUnaided.Ring (big big_add wrap_eq mul_i64_spec lt64)
open MoulinUnaided.Engine (gauss gauss_le)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Vector.Drawn (set_at)
open moulin_core (secret.Secret.new secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut secret.Secret.Insts.CoreOpsDerefDeref.deref)

abbrev Weights (K : Usize) := zeroize.Zeroizing (Array (Array I32 4#usize) K)
def wt {K} (w : Weights K) (k l : ℕ) : ℤ := w.val.val[k]!.val[l]!.val
def Small {K} (w : Weights K) : Prop := ∀ k < K.val, ∀ l < 4, |wt w k l| ≤ 2 ^ 10
def longOf (s : setup.leaves.Sums) : List I32 := (show alloc.vec.Vec I32 from s.long).val
def masksOf (s : setup.leaves.Sums) : List I192 := (show alloc.vec.Vec I192 from s.masks).val
def Long {K} (out : Array setup.leaves.Sums K) (n : ℕ) (A : ℕ → ℕ → ℤ) : Prop :=
  ∀ k, ∀ s ∈ out.val[k]?, (longOf s).length = n ∧ ∀ i < n, (longOf s)[i]!.val = A k i
theorem Long.congr {K} {out : Array setup.leaves.Sums K} {n A B} (h : Long out n A) (e : ∀ k < K.val, ∀ i < n, A k i = B k i) : Long out n B := fun k s m =>
  ⟨(h k s m).1, fun i hi => ((h k s m).2 i hi).trans (e k (by simpa using (List.getElem?_eq_some_iff.1 m).1) i hi)⟩
theorem mem_set {α} {l : List α} {i k : ℕ} {x s : α} (m : s ∈ (l.set i x)[k]?) : (k = i ∧ s = x) ∨ (k ≠ i ∧ s ∈ l[k]?) := by
  by_cases c : k = i
  · subst c; rw [List.getElem?_set_self'] at m; cases h : l[k]? <;> simp_all
  · rw [List.getElem?_set_ne (Ne.symm c)] at m; exact .inr ⟨c, m⟩
def pair (g : Flow) (i : ℕ) : ℤ := gauss 13.2 155 g (2 * i) + 10 * gauss 13.2 155 g (2 * i + 1)
theorem pair_le (g i) : |pair g i| ≤ 1705 := by
  have a := abs_le.1 (gauss_le 13.2 155 g (2 * i)); have b := abs_le.1 (gauss_le 13.2 155 g (2 * i + 1))
  push_cast at a b; rw [pair, abs_le]; omega
theorem times_le {a b : ℤ} (ha : |a| ≤ 2 ^ 10) (hb : |b| ≤ 1705) : |a * b| ≤ 1705 * 2 ^ 10 := by
  rw [abs_mul, mul_comm]; exact mul_le_mul hb ha (abs_nonneg _) (by norm_num)

theorem row_spec {K : Usize} (out : Array setup.leaves.Sums K) (w : Weights K) (i : Usize) (r : Array I32 4#usize) {n A} (h : Long out n A) (hi : i.val < n)
    (hw : Small w) (hr : ∀ l < 4, |r.val[l]!.val| ≤ 1705) (hA : ∀ k < K.val, |A k i.val| + 4 * (1705 * 2 ^ 10) < 2 ^ 31) :
    setup.leaves.sums_loop1_loop2_loop1 ⟨0#usize, K⟩ out w i r ⦃ o =>
      Long o n fun k j => if j = i.val then A k j + ∑ l ∈ range 4, wt w k l * r.val[l]!.val else A k j ⦄ := by
  unfold setup.leaves.sums_loop1_loop2_loop1
  refine index_loop _ (fun t o => Long o n fun k j => if k < t ∧ j = i.val then A k j + ∑ l ∈ range 4, wt w k l * r.val[l]!.val else A k j) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · intro t it it' o ht e I
    simp only [setup.leaves.sums_loop1_loop2_loop1.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step as ⟨s, hs⟩
    obtain ⟨ls, vs⟩ := I t.val s (by rw [hs]; simp)
    beta_reduce at vs
    have ls' : (show alloc.vec.Vec I32 from s.long).val.length = n := ls
    step as ⟨x, hx⟩
    have ex : x.val = A t.val i.val := by
      have := vs _ hi; rw [if_neg (by omega), getElem!_pos _ _ (by omega)] at this; rw [hx]; exact this
    step with dot_spec w r t ht x (fun l hl => times_le (hw _ ht l hl) (hr l hl)) (ex ▸ hA _ ht) as ⟨y, hy⟩
    step as ⟨s1, back, hs1, hb⟩
    rw [← hs] at hs1; subst hs1
    step as ⟨_, back1, _, hb1⟩
    refine ⟨_, rfl, fun k z m => ?_⟩
    rw [hb, Array.set_val_eq] at m
    rcases mem_set m with ⟨rfl, rfl⟩ | ⟨c, m⟩
    · have el : longOf { s1 with long := back1 y } = (longOf s1).set i.val y := by rw [hb1]; exact alloc.vec.Vec.set_val_eq ..
      rw [el]
      refine ⟨by simpa using ls, fun j hj => ?_⟩
      rw [set_at _ _ _ (by omega)]
      beta_reduce
      split
      · next q => rw [if_pos (by omega), hy, ex, q]; rfl
      · rw [vs j hj, if_neg (by omega), if_neg (by omega)]
    · exact ⟨(I k z m).1, fun j hj => ((I k z m).2 j hj).trans (if_congr (by omega) rfl rfl)⟩
  · intro it it' o e I
    simp only [setup.leaves.sums_loop1_loop2_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.congr fun k hk j _ => if_congr (by omega) rfl rfl⟩
theorem draws_spec {K : Usize} {At : gauss.scan.Scan → (ℕ → Flow) → ℕ → Prop}
    (next : ∀ s g t, At s g t → s.next ⦃ r => At r.2 g (t + 1) ∧ ∀ l < 4, (r.1.val[l]!.val : ℤ) = gauss 13.2 155 (g l) t + 256 ⦄)
    (n : Usize) (out : Array setup.leaves.Sums K) (w : Weights K) {s g A} (a : At s g 0) (h : Long out n.val A) (hw : Small w)
    (hA : ∀ k < K.val, ∀ i, |A k i| + 4 * (1705 * 2 ^ 10) < 2 ^ 31) :
    setup.leaves.sums_loop1_loop2 ⟨0#usize, n⟩ out w s ⦃ o => Long o n.val fun k j => A k j + ∑ l ∈ range 4, wt w k l * pair (g l) j ⦄ := by
  unfold setup.leaves.sums_loop1_loop2
  refine index_loop _ (fun t (y : Array setup.leaves.Sums K × gauss.scan.Scan) => At y.2 g (2 * t) ∧
    Long y.1 n.val fun k j => if j < t then A k j + ∑ l ∈ range 4, wt w k l * pair (g l) j else A k j) _ _ _ _ (by simp) ⟨a, by simpa using h⟩ ?_ ?_
  · intro t it it' ⟨o, s⟩ ht e ⟨a, I⟩
    simp only [setup.leaves.sums_loop1_loop2.body, e, bind_tc_ok]
    refine spec_bind (next _ _ _ a) fun ⟨x, s1⟩ ⟨a1, hx⟩ => spec_bind (next _ _ _ a1) fun ⟨y, s2⟩ ⟨a2, hy⟩ => ?_
    dsimp only at hx hy ⊢
    refine spec_bind (entries_spec x y _ fun l hl => ?_) fun r hr => ?_
    · have a := abs_le.1 (gauss_le 13.2 155 (g l) (2 * t.val)); have b := abs_le.1 (gauss_le 13.2 155 (g l) (2 * t.val + 1))
      have := hx l hl; have := hy l hl; push_cast at a b; omega
    have er l (hl : l < 4) : r.val[l]!.val = pair (g l) t.val := by rw [hr l hl, hx l hl, hy l hl, pair]; ring
    refine spec_bind (row_spec o w t r I ht hw (fun l hl => er l hl ▸ pair_le ..) fun k hk => by rw [if_neg (by omega)]; exact hA k hk _) fun o' ho =>
      (spec_ok _).2 ⟨_, rfl, a2, ho.congr fun k _ j _ => ?_⟩
    split
    · next q => rw [if_neg (by omega), if_pos (by omega), q]; exact congrArg _ (sum_congr rfl fun l hl => by rw [er l (mem_range.1 hl)])
    · exact if_congr (by omega) rfl rfl
  · intro it it' ⟨o, s⟩ e ⟨_, I⟩
    simp only [setup.leaves.sums_loop1_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.congr fun k _ j hj => if_pos hj⟩

def piece (words : Array U64 96#usize) (i l : ℕ) : ℤ := words.val[8 * i + l]!.val + 2 ^ 64 * words.val[8 * i + 4 + l]!.val
theorem piece_le (words i l) {a : ℤ} (ha : |a| ≤ 2 ^ 10) : |piece words i l * a| ≤ 2 ^ 138 := by
  have := lt64 words.val[8 * i + l]!; have := lt64 words.val[8 * i + 4 + l]!
  rw [abs_mul, show (2 : ℤ) ^ 138 = 2 ^ 128 * 2 ^ 10 by norm_num]
  exact mul_le_mul (by rw [piece, abs_le]; omega) ha (abs_nonneg _) (by norm_num)
theorem lane_parts {K : Usize} (P : zeroize.Zeroizing (alloc.vec.Vec I192)) (words : zeroize.Zeroizing (Array U64 96#usize)) (w : Weights K) (x k i : Usize)
    (hx : x.val < P.val.val.length) (hk : k.val < K.val) (hi : i.val < 12) (hw : Small w) (hP : |big P.val.val[x.val]!| ≤ 2 ^ 160) :
    setup.leaves.sums_loop1_loop1_loop0 ⟨0#usize, 4#usize⟩ P words w x k i ⦃ r => r.val.val.length = P.val.val.length ∧ ∀ j, big r.val.val[j]! =
      if j = x.val then big P.val.val[j]! + ∑ l ∈ range 4, piece words.val i.val l * wt w k.val l else big P.val.val[j]! ⦄ := by
  have := usize_big
  unfold setup.leaves.sums_loop1_loop1_loop0
  refine index_loop _ (fun t (r : zeroize.Zeroizing (alloc.vec.Vec I192)) => r.val.val.length = P.val.val.length ∧ |big r.val.val[x.val]!| ≤ 2 ^ 160 + t * 2 ^ 138 ∧
    ∀ j, big r.val.val[j]! = if j = x.val then big P.val.val[j]! + ∑ l ∈ range t, piece words.val i.val l * wt w k.val l else big P.val.val[j]!) _ _ _ _ (by simp)
    ⟨rfl, by simpa using hP, by simp⟩ ?_ ?_
  · intro l it it' r hl e ⟨lr, B, I⟩
    have hl : l.val < 4 := by simpa using hl
    simp only [setup.leaves.sums_loop1_loop1_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨a, ha⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu⟩
    step as ⟨ws, hws⟩
    step as ⟨v, hv⟩
    have ep : big (Array.make 3#usize [a, b, 0#u64]) = piece words.val i.val l.val := by
      rw [two_words, piece, ha, hb, getElem!_pos words.val.val _ (by simp; omega), getElem!_pos words.val.val _ (by simp; omega)]
      simp only [h2, h1, h6, h5, h4]
    have ev : (IScalar.cast .I64 v).val = wt w k.val l.val := by
      rw [wt, getElem!_pos w.val.val _ (by simp; omega), ← hws, getElem!_pos ws.val _ (by simp; omega), ← hv]; scalar_tac
    have le := piece_le words.val i.val l.val (hw _ hk _ hl)
    have eu : r.val.val[x.val]! = u := by rw [getElem!_pos r.val.val _ (by omega), hu]
    rw [eu] at B
    refine spec_bind (mul_i64_spec _ _) fun m hm => spec_bind (big_add _ _) fun z hz => ?_
    rw [ep, ev, wrap_eq (le.trans_lt (by norm_num))] at hm
    have t := abs_add_le (big u) (big m)
    have l4 : (l.val : ℤ) ≤ 3 := by omega
    rw [← hm] at le
    have fit : |big u + big m| ≤ 2 ^ 160 + (l.val + 1) * 2 ^ 138 := by linarith
    rw [wrap_eq (fit.trans_lt (by linarith [show (2 : ℤ) ^ 160 + 4 * 2 ^ 138 < 2 ^ 191 by norm_num, mul_le_mul_of_nonneg_right l4 (show (0 : ℤ) ≤ 2 ^ 138 by norm_num)]))] at hz
    step as ⟨_, back, _, hback⟩
    subst hback
    refine ⟨_, rfl, by simpa using lr, ?_, fun j => ?_⟩ <;> simp only [alloc.vec.Vec.set_val_eq] <;> rw [set_at _ _ _ (by omega)]
    · rw [if_pos rfl, hz]; exact_mod_cast fit
    · split
      · next q => have := I j; rw [if_pos q, q, eu] at this; rw [hz, this, hm, sum_range_succ, q, add_assoc]
      · next q => rw [I j, if_neg q]
  · intro it it' r e ⟨lr, _, I⟩
    simp only [setup.leaves.sums_loop1_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lr, by simpa using I⟩
theorem parts_spec {K : Usize} (P : zeroize.Zeroizing (alloc.vec.Vec I192)) (words : zeroize.Zeroizing (Array U64 96#usize)) (w : Weights K) (n : Usize)
    (hn : n.val = 12 * K.val) (lP : P.val.val.length = n.val) (hw : Small w) (hP : ∀ x < n.val, |big P.val.val[x]!| ≤ 2 ^ 160) :
    setup.leaves.sums_loop1_loop1 ⟨0#usize, n⟩ P words w ⦃ r => r.val.val.length = n.val ∧ ∀ j < n.val,
      big r.val.val[j]! = big P.val.val[j]! + ∑ l ∈ range 4, piece words.val (j % 12) l * wt w (j / 12) l ⦄ := by
  have := usize_big
  have nO : params.OWN_LANES.val = 4 := by simp [params.OWN_LANES]
  unfold setup.leaves.sums_loop1_loop1
  refine index_loop _ (fun t (r : zeroize.Zeroizing (alloc.vec.Vec I192)) => r.val.val.length = n.val ∧ ∀ j,
    big r.val.val[j]! = if j < t then big P.val.val[j]! + ∑ l ∈ range 4, piece words.val (j % 12) l * wt w (j / 12) l else big P.val.val[j]!) _ _ _ _ (by simp)
    ⟨lP, by simp⟩ ?_ ?_
  · intro x it it' r hx e ⟨lr, I⟩
    simp only [setup.leaves.sums_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [nO] at hi
    step as ⟨k, hk⟩
    step as ⟨i1, hi1⟩
    rw [nO] at hi1
    step as ⟨i2, hi2⟩
    rw [hi] at hk; rw [hi1] at hi2
    refine spec_bind (lane_parts r words w x k i2 (by omega) (by omega) (by omega) hw (by rw [I, if_neg (by omega)]; exact hP _ hx)) fun r' ⟨l', I'⟩ =>
      (spec_ok _).2 ⟨_, rfl, l'.trans lr, fun j => ?_⟩
    rw [I', I]
    split
    · next q => rw [if_neg (by omega), if_pos (by omega), hk, hi2, q]
    · exact if_congr (by omega) rfl rfl
  · intro it it' r e ⟨lr, I⟩
    simp only [setup.leaves.sums_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lr, fun j hj => by rw [I, if_pos hj]⟩
/-- Lanes below y hold their nodes, and all others the weight 0. -/
def Gathered {K} (nodes : Slice U8) (names : Slice U64) (ws : Slice (Array I32 K)) (first y : ℕ) (w : Weights K) (heads : zeroize.Zeroizing (Array U64 4#usize))
    (seeds : zeroize.Zeroizing (Array (Array U64 4#usize) 4#usize)) : Prop := ∀ l < 4, if 4 * first + l < y ∧ 4 * first + l < names.length then
  heads.val.val[l]! = names.val[4 * first + l]! ∧ (∀ i < 4, seeds.val.val[i]!.val[l]!.val = number (((bytes nodes.val).drop (8 * (4 * (4 * first + l) + i))).take 8)) ∧
    ∀ k < K.val, wt w k l = ws.val[4 * first + l]!.val[k]!.val else ∀ k < K.val, wt w k l = 0
theorem gather_spec [Sponges.Laws] {K : Usize} (nodes : Slice U8) (names : Slice U64) (ws : Slice (Array I32 K)) (first : ℕ) (a b : Usize) (ha : a.val = 4 * first)
    (hb : b.val = 4 * first + 4) (hn : 32 * names.length ≤ nodes.length) (hw : names.length ≤ ws.length) {w heads seeds} (h : Gathered nodes names ws first a.val w heads seeds) :
    setup.leaves.sums_loop1_loop0 ⟨a, b⟩ nodes names ws w heads seeds ⦃ r => Gathered nodes names ws first b.val r.1 r.2.1 r.2.2 ⦄ := by
  unfold setup.leaves.sums_loop1_loop0
  refine Refine.Moulin.Scan.span_loop _ (fun y (r : Weights K × _ × _) => Gathered nodes names ws first y r.1 r.2.1 r.2.2) _ _ _ _ (by omega) h ?_ ?_
  · intro y it it' ⟨w, heads, seeds⟩ h1 h2 e I
    dsimp only at I
    unfold setup.leaves.sums_loop1_loop0.body
    simp only [e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    show spec (if y < names.len then _ else _) _
    split
    swap
    · next c =>
      have c : ¬ y.val < names.length := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, fun l hl => by have := I l hl; rwa [if_congr (show _ ↔ 4 * first + l < y.val + 1 ∧ 4 * first + l < names.length by omega) rfl rfl] at this⟩
    next c =>
    have c : y.val < names.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨m, hm⟩
    step as ⟨hd, hh⟩
    refine spec_bind (seeds_spec nodes seeds y (by omega)) fun sd hs => spec_bind (weights_spec ws w y (by omega)) fun w' hw' => (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
    have := I l hl
    dsimp only
    by_cases q : l = y.val % 4
    · have ey : 4 * first + l = y.val := by omega
      rw [if_pos (by omega), ey, hh, Array.set_val_eq, set_at _ _ _ (by simp; omega), if_pos (by omega)]
      exact ⟨by rw [hx, getElem!_pos names.val _ c], fun i hi => by rw [hs i hi l hl, if_pos q], fun k hk => by rw [wt, hw' k hk l hl, if_pos q]⟩
    · rw [if_congr (show _ ↔ 4 * first + l < y.val + 1 ∧ 4 * first + l < names.length by omega) rfl rfl] at this
      have same k (hk : k < K.val) : wt w' k l = wt w k l := by rw [wt, hw' k hk l hl, if_neg q, wt]
      split <;> rename_i z
      · rw [if_pos z] at this
        rw [hh, Array.set_val_eq, set_at _ _ _ (by simp; omega), if_neg (by omega)]
        exact ⟨this.1, fun i hi => by rw [hs i hi l hl, if_neg q, this.2.1 i hi], fun k hk => (same k hk).trans (this.2.2 k hk)⟩
      · rw [if_neg z] at this; exact fun k hk => (same k hk).trans (this k hk)
  · intro it it' ⟨w, heads, seeds⟩ e I
    simp only [setup.leaves.sums_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

end Refine.GlazeSamples.Leaves.Own
