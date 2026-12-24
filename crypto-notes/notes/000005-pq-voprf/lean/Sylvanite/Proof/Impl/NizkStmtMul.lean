import Sylvanite.Proof.Impl.NizkStmtDefs
import Sylvanite.Proof.Impl.NizkVecF
/-! The products with the key matrix in value form. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
variable {q N : ℕ} {z : zq.Zq}

/-- `k` blocks of `N` values. -/
def Blk (q N k : ℕ) (l : List U64) (G : ℕ → ℕ → ZMod q) : Prop :=
  IsVec q (k * N) l fun j => G (j / N) (j % N)

theorem divmod_blk {N : ℕ} (k : ℕ) {i : ℕ} (hN : 0 < N) :
    (k * N + i) / N = k + i / N ∧ (k * N + i) % N = i % N :=
  ⟨by rw [add_comm, Nat.add_mul_div_right _ _ hN, add_comm], by rw [add_comm, Nat.add_mul_mod_self_right]⟩

theorem divmod_lt {N : ℕ} (k : ℕ) {i : ℕ} (hi : i < N) : (k * N + i) / N = k ∧ (k * N + i) % N = i := by
  have := divmod_blk k (i := i) (N := N) (by omega)
  rwa [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi] at this

theorem Blk.nil (G) : Blk q N 0 [] G := by unfold Blk; rw [zero_mul]; exact .nil _

theorem Blk.congr {k l G G'} (h : Blk q N k l G) (e : ∀ i < k, ∀ c < N, G i c = G' i c) : Blk q N k l G' :=
  IsVec.congr h fun j hj => by
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj
    exact e _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) _ (Nat.mod_lt _ hN)

theorem Blk.append {k k' a b G G'} (ha : Blk q N k a G) (hb : Blk q N k' b G')
    (e : ∀ i < k', ∀ c < N, G' i c = G (k + i) c) : Blk q N (k + k') (a ++ b) G :=
  (IsVec.extend ha (hb.congr e) fun i hi => by
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
    simp only [(divmod_blk k hN).1, (divmod_blk k hN).2]).cast (by ring)

theorem Blk.one {l f} (h : IsVec q N l f) : Blk q N 1 l fun _ => f :=
  (h.congr fun i hi => by rw [Nat.mod_eq_of_lt hi]).cast (one_mul N).symm

theorem Blk.push {k a b G} (ha : Blk q N k a G) (hb : IsVec q N b (G k)) : Blk q N (k + 1) (a ++ b) G :=
  ha.append (.one hb) fun i hi c _ => by obtain rfl : i = 0 := by omega
                                         rfl

theorem Blk.slice {k l G} (h : Blk q N k l G) (a b : ℕ) {lo hi : ℕ} (hk : a + b ≤ k) (h1 : lo = a * N)
    (h2 : hi = (a + b) * N) : Blk q N b (l.slice lo hi) fun i => G (a + i) := by
  subst h1 h2
  refine ((IsVec.slice h (Nat.mul_le_mul_right N hk)).congr fun i hi => ?_).cast (by rw [add_mul]; omega)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
  simp only [(divmod_blk a hN).1, (divmod_blk a hN).2]

theorem Blk.of {k l f} (h : IsVec q (k * N) l f) : Blk q N k l fun i c => f (i * N + c) :=
  h.congr fun j _ => by simp only [Nat.div_add_mod']

theorem ringF_blk (G : ℕ → ℕ → ZMod q) (i : ℕ) :
    ringF N (fun j => G (j / N) (j % N)) i = Neg.ofCoeff fun c : Fin N => G i c := by
  unfold ringF; congr 1; funext c
  simp only [(divmod_lt i c.2).1, (divmod_lt i c.2).2]

theorem column_acc_spec (hz : Zq.WF z q) (key : Slice (alloc.vec.Vec VecU)) (j : Usize) (gh : Slice VecU)
    (deg : Usize) {r c r' : ℕ} {M : ℕ → ℕ → ℕ → ZMod q} {b} (hd : deg.val = N) (hl : key.val.length = r)
    (hM : ∀ i < r, IsMat q c N key.val[i]!.val (M i)) (hg : IsMat q r' N gh.val b) (hr : r ≤ r')
    (hj : j.val < c) (hb : r ≤ 2 ^ 10) :
    nizk_stmt.column_acc z key j gh deg
      ⦃ a => AccVec.Rep q a N r fun u => ∑ i ∈ range r, M i j.val u * b i u ⦄ := by
  unfold nizk_stmt.column_acc
  step with AccVec.new_spec q as ⟨acc, ha⟩
  rw [hd] at ha
  unfold nizk_stmt.column_acc_loop
  apply loop.spec_decr_nat (fun (p : zq.AccVec × Usize) => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ AccVec.Rep q p.1 N p.2.val fun u => ∑ i ∈ range p.2.val, M i j.val u * b i u)
  · rintro ⟨a, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_stmt.column_acc_loop.body
    dsimp only
    split
    · have hi : i.val < r := by scalar_tac
      have l2 := hg.len
      step with idx_spec as ⟨v, hv⟩
      have hm := hM _ hi
      rw [← hv] at hm
      have l3 := hm.len
      step with vidx_spec as ⟨v1, hv1⟩
      step with idx_spec as ⟨v2, hv2⟩
      step with mac_isVec hz h2 (by omega) v1.deref v2.deref (by rw [val_deref, hv1]; exact hm.row _ hj)
        (by rw [val_deref, hv2]; exact hg.row _ (by omega)) as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi1]
      exact ha1.congr fun u _ => by rw [sum_range_succ]
    · have : i.val = r := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, ha.congr fun _ _ => by simp⟩

theorem row_mul_spec (hz : Zq.WF z q) (row wh : Slice VecU) (deg : Usize) {r r' : ℕ} {M b} (hd : deg.val = N)
    (hM : IsMat q r N row.val M) (hg : IsMat q r' N wh.val b) (hr : r ≤ r') (hb : r ≤ 2 ^ 10) :
    nizk_stmt.row_mul z row wh deg ⦃ o => IsVec q N o.val fun u => ∑ i ∈ range r, M i u * b i u ⦄ := by
  unfold nizk_stmt.row_mul
  step with AccVec.new_spec q as ⟨acc, ha⟩
  rw [hd] at ha
  have : nizk_stmt.row_mul_loop z row wh acc 0#usize
      ⦃ a => AccVec.Rep q a N r fun u => ∑ i ∈ range r, M i u * b i u ⦄ := by
    unfold nizk_stmt.row_mul_loop
    apply loop.spec_decr_nat (fun (p : zq.AccVec × Usize) => r - p.2.val)
      (fun p => p.2.val ≤ r ∧ AccVec.Rep q p.1 N p.2.val fun u => ∑ i ∈ range p.2.val, M i u * b i u)
    · rintro ⟨a, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold nizk_stmt.row_mul_loop.body
      dsimp only
      have l1 := hM.len
      split
      · have hi : i.val < r := by scalar_tac
        have l2 := hg.len
        step with idx_spec as ⟨v1, hv1⟩
        step with idx_spec as ⟨v2, hv2⟩
        step with mac_isVec hz h2 (by omega) v1.deref v2.deref (by rw [val_deref, hv1]; exact hM.row _ hi)
          (by rw [val_deref, hv2]; exact hg.row _ (by omega)) as ⟨a1, ha1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1]
        exact ha1.congr fun u _ => by rw [sum_range_succ]
      · have : i.val = r := by scalar_tac
        simp only [WP.spec_ok]
        exact this ▸ h2
    · exact ⟨by simp, ha.congr fun _ _ => by simp⟩
  step with this as ⟨a, ha'⟩
  exact finish_isVec hz ha' (by omega)

theorem key_mul_spec (hz : Zq.WF z q) (key : Slice (alloc.vec.Vec VecU)) (wh : Slice VecU) (deg : Usize)
    {r c : ℕ} {M : ℕ → ℕ → ℕ → ZMod q} {b} (hd : deg.val = N) (hl : key.val.length = r)
    (hM : ∀ i < r, IsMat q c N key.val[i]!.val (M i)) (hg : IsMat q c N wh.val b) (hb : r ≤ 2 ^ 10)
    (hc : c ≤ 2 ^ 10) (hN : N ≤ 1024) :
    nizk_stmt.key_mul z key wh deg ⦃ o => Blk q N r o.val fun i u => ∑ j ∈ range c, M i j u * b j u ⦄ := by
  unfold nizk_stmt.key_mul
  have hrN : r * N ≤ 2 ^ 10 * 1024 := Nat.mul_le_mul hb hN
  have := usize_max_ge
  step with Usize.mul_spec (x := key.len) (y := deg) (by simp [hl, hd]; omega) as ⟨i1, _⟩
  unfold nizk_stmt.key_mul_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ Blk q N p.2.val p.1.val fun i u => ∑ j ∈ range c, M i j u * b j u)
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_stmt.key_mul_loop.body
    dsimp only
    split
    · have hi : i.val < r := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      step with row_mul_spec hz v.deref wh deg hd (by rw [val_deref, hv]; exact hM _ hi) hg le_rfl hc as ⟨v1, hv1⟩
      have : (i.val + 1) * N ≤ r * N := Nat.mul_le_mul_right _ hi
      step with extend_u64 o v1.deref (by rw [val_deref, h2.len, hv1.len]; rw [add_mul, one_mul] at this; omega) as ⟨o1, ho1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi2, ho1, val_deref]
      exact h2.push hv1
    · have : i.val = r := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, by simpa using Blk.nil _⟩

theorem tag_mul_spec (hz : Zq.WF z q) (s : nizk_stmt.Shape) (hs : Shape.WF s N) (x0 x1 : Slice U64)
    (wh : Slice VecU) (out : VecU) {f0 f1 b G} (h0 : IsVec q N x0.val f0) (h1 : IsVec q N x1.val f1)
    (hg : IsMat q (s.n.val + s.nb.val) N wh.val b) (ho : Blk q N (s.n.val + s.m.val) out.val G)
    (hG : ∀ i < s.nx.val, ∀ u, G (s.n.val + s.m.val + i) u =
      f0 u * b (s.n.val + i) u + f1 u * b (s.n.val + s.m.val + i) u) :
    nizk_stmt.tag_mul z s x0 x1 wh out ⦃ o => Blk q N (s.n.val + s.m.val + s.nx.val) o.val G ⦄ := by
  obtain ⟨hd, ⟨hN, -, hn, hm, -⟩, ht⟩ := hs
  have hnx : s.nx.val ≤ 16 := by omega
  have := usize_max_ge
  unfold nizk_stmt.tag_mul nizk_stmt.tag_mul_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => s.nx.val - p.2.val)
    (fun p => p.2.val ≤ s.nx.val ∧ Blk q N (s.n.val + s.m.val + p.2.val) p.1.val G)
  · rintro ⟨o, i⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold nizk_stmt.tag_mul_loop.body
    split
    · have hi : i.val < s.nx.val := by scalar_tac
      have l := hg.len
      step with AccVec.new_spec q as ⟨acc, ha⟩
      rw [hd] at ha
      step as ⟨i1, hi1⟩
      step with idx_spec wh i1 (by show _ < wh.val.length; omega) as ⟨v, hv⟩
      step with mac_isVec hz ha (by omega) x0 v.deref h0 (by rw [val_deref, hv]; exact hg.row _ (by omega)) as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with idx_spec wh i3 (by show _ < wh.val.length; omega) as ⟨v1, hv1⟩
      step with mac_isVec hz ha1 (by omega) x1 v1.deref h1 (by rw [val_deref, hv1]; exact hg.row _ (by omega)) as ⟨a2, ha2⟩
      step with finish_isVec hz ha2 (by omega) as ⟨v2, hv2⟩
      have : (s.n.val + s.m.val + i.val + 1) * N ≤ 64 * 1024 := Nat.mul_le_mul (by omega) hN
      step with extend_u64 o v2.deref (by rw [val_deref, h3.len, hv2.len]; rw [add_mul, one_mul] at this; omega) as ⟨o1, ho1⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi4, ho1, val_deref, ← add_assoc]
      exact h3.push (hv2.congr fun u _ => by rw [hG _ hi, hi1, hi3, hi2, zero_add])
    · have : i.val = s.nx.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h3
  · exact ⟨by simp, by simpa using ho⟩

theorem transpose_mul_spec (hz : Zq.WF z q) (s : nizk_stmt.Shape) (hs : Shape.WF s N)
    (key : Slice (alloc.vec.Vec VecU)) (x0 x1 : Slice U64) (gh : Slice VecU) {M : ℕ → ℕ → ℕ → ZMod q} {f0 f1 b}
    (hl : key.val.length = s.n.val + s.m.val)
    (hM : ∀ i < s.n.val + s.m.val, IsMat q (s.n.val + s.nb.val) N key.val[i]!.val (M i))
    (h0 : IsVec q N x0.val f0) (h1 : IsVec q N x1.val f1)
    (hg : IsMat q (s.n.val + s.m.val + s.nx.val) N gh.val b) :
    nizk_stmt.transpose_mul z s key x0 x1 gh ⦃ o => Blk q N (s.n.val + s.nb.val) o.val fun j u =>
      ∑ i ∈ range (s.n.val + s.m.val), M i j u * b i u +
        if s.n.val ≤ j ∧ j < s.n.val + s.nx.val then f0 u * b (s.m.val + j) u
        else if s.n.val + s.m.val ≤ j ∧ j < s.n.val + s.m.val + s.nx.val then f1 u * b j u else 0 ⦄ := by
  obtain ⟨hd, ⟨hN, -, hn, hm, hnb⟩, ht⟩ := hs
  have := usize_max_ge
  unfold nizk_stmt.transpose_mul
  step as ⟨i, hi⟩
  have : i.val * s.deg.val ≤ 64 * 1024 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, _⟩
  unfold nizk_stmt.transpose_mul_loop
  generalize hG : (fun j u => ∑ i ∈ range (s.n.val + s.m.val), M i j u * b i u +
        if s.n.val ≤ j ∧ j < s.n.val + s.nx.val then f0 u * b (s.m.val + j) u
        else if s.n.val + s.m.val ≤ j ∧ j < s.n.val + s.m.val + s.nx.val then f1 u * b j u else 0) = G
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => s.n.val + s.nb.val - p.2.val)
    (fun p => p.2.val ≤ s.n.val + s.nb.val ∧ Blk q N p.2.val p.1.val G)
  · rintro ⟨o, j⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold nizk_stmt.transpose_mul_loop.body
    step as ⟨i5, hi5⟩
    split
    · have hj : j.val < s.n.val + s.nb.val := by scalar_tac
      have l := hg.len
      step with column_acc_spec hz key j gh s.deg hd hl hM hg (by omega) hj (by omega) as ⟨acc, ha⟩
      have mac1 : ¬ (s.n.val ≤ j.val ∧ j.val < s.n.val + s.nx.val) → (do
          let i7 ← s.n + s.m
          if i7 ≤ j then
            let i8 ← i7 + s.nx
            if j < i8 then
              let v ← Slice.index_usize gh j
              zq.AccVec.mac acc z x1 v.deref
            else .ok acc
          else .ok acc) ⦃ a => ∃ k ≤ 2 ^ 15, AccVec.Rep q a N k (G j.val) ⦄ := by
        intro hn0
        step as ⟨i7, hi7⟩
        split
        · step as ⟨i8, hi8⟩
          split
          · have c : s.n.val + s.m.val ≤ j.val ∧ j.val < s.n.val + s.m.val + s.nx.val := by scalar_tac
            step with idx_spec as ⟨v, hv⟩
            step with mac_isVec hz ha (by omega) x1 v.deref h1 (by rw [val_deref, hv]; exact hg.row _ (by omega)) as ⟨a1, ha1⟩
            exact ⟨_, by omega, ha1.congr fun u _ => by simp only [← hG, if_neg hn0, if_pos c]⟩
          · have c : ¬ (s.n.val + s.m.val ≤ j.val ∧ j.val < s.n.val + s.m.val + s.nx.val) := by scalar_tac
            simp only [WP.spec_ok]
            exact ⟨_, by omega, ha.congr fun u _ => by simp only [← hG, if_neg hn0, if_neg c, add_zero]⟩
        · have c : ¬ (s.n.val + s.m.val ≤ j.val ∧ j.val < s.n.val + s.m.val + s.nx.val) := by scalar_tac
          simp only [WP.spec_ok]
          exact ⟨_, by omega, ha.congr fun u _ => by simp only [← hG, if_neg hn0, if_neg c, add_zero]⟩
      refine WP.spec_bind (Pₘ := fun a => ∃ k ≤ 2 ^ 15, AccVec.Rep q a N k (G j.val)) ?_ ?_
      swap
      · rintro acc1 ⟨k, hk, ha1⟩
        step with finish_isVec hz ha1 hk as ⟨v2, hv2⟩
        have : (j.val + 1) * N ≤ 64 * 1024 := Nat.mul_le_mul (by omega) hN
        step with extend_u64 o v2.deref (by rw [val_deref, h3.len, hv2.len]; rw [add_mul, one_mul] at this; omega) as ⟨o1, ho1⟩
        step as ⟨i4, hi4⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi4, ho1, val_deref]
        exact h3.push hv2
      split
      · step as ⟨i6, hi6⟩
        split
        · have c : s.n.val ≤ j.val ∧ j.val < s.n.val + s.nx.val := by scalar_tac
          step as ⟨i7, hi7⟩
          step with idx_spec as ⟨v, hv⟩
          step with mac_isVec hz ha (by omega) x0 v.deref h0 (by rw [val_deref, hv]; exact hg.row _ (by omega)) as ⟨a1, ha1⟩
          exact ⟨_, by omega, ha1.congr fun u _ => by simp only [← hG, if_pos c, hi7]⟩
        · exact mac1 (by scalar_tac)
      · exact mac1 (by scalar_tac)
    · have : j.val = s.n.val + s.nb.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h3
  · exact ⟨by simp, by simpa using Blk.nil _⟩

theorem mul_le_spec (a b : Usize) {x y : ℕ} (ha : a.val ≤ x) (hb : b.val ≤ y) (h : x * y < 2 ^ 32) :
    (a * b : Result Usize) ⦃ r => r.val = a.val * b.val ∧ r.val ≤ x * y ⦄ := by
  have := usize_max_ge
  have e := Nat.mul_le_mul ha hb
  exact WP.spec_mono (Usize.mul_spec (by omega)) fun r hr => ⟨hr, hr ▸ e⟩

theorem derived_of_spec (s : nizk_stmt.Shape) (hs : Shape.WF s N) (v : Slice U64) (g : Usize) {f}
    (hv : IsVec q (s.copies.val * (s.n.val + s.m.val + s.nx.val) * N) v.val f) (hg : g.val < s.copies.val) :
    nizk_stmt.derived_of s v g ⦃ o => Blk q N (s.n.val + s.m.val + s.nx.val) o.val
      fun i c => f (Shape.epos s g.val i * N + c) ⦄ := by
  obtain ⟨hd, ⟨hN, hc, hn, hm, hnb⟩, ht⟩ := hs
  have hnx : s.nx.val ≤ 16 := by omega
  have hd' : s.deg.val ≤ 1024 := by omega
  have := usize_max_ge
  have hB := Blk.of hv
  have hl := hv.len
  have g1 := Nat.mul_le_mul_right s.n.val hg
  have g2 := Nat.mul_le_mul_right s.m.val hg
  have g3 := Nat.mul_le_mul_right s.nx.val hg
  simp only [Nat.succ_mul] at g1 g2 g3
  have tot : s.copies.val * (s.n.val + s.m.val + s.nx.val) =
    s.copies.val * s.n.val + s.copies.val * s.m.val + s.copies.val * s.nx.val := by ring
  unfold nizk_stmt.derived_of
  step with mul_le_spec _ _ hn hd' (by norm_num) as ⟨a, ha, ha'⟩
  step with mul_le_spec _ _ hm hd' (by norm_num) as ⟨b, hb, hb'⟩
  step with mul_le_spec _ _ hnx hd' (by norm_num) as ⟨c, hc1, hc'⟩
  step with mul_le_spec _ _ hc ha' (by norm_num) as ⟨ob, hob, hob'⟩
  step with mul_le_spec _ _ hc hb' (by norm_num) as ⟨i, hi, hi'⟩
  step as ⟨oc, hoc⟩
  step with mul_le_spec g a (x := 16) (by omega) ha' (by norm_num) as ⟨i1, h1, h1'⟩
  step as ⟨i2, h2⟩
  step with mul_le_spec i2 a (x := 16) (by omega) ha' (by norm_num) as ⟨i3, h3, h3'⟩
  have e1 : i1.val = (g.val * s.n.val) * N := by rw [h1, ha, hd]; ring
  have e3 : i3.val = (g.val * s.n.val + s.n.val) * N := by rw [h3, h2, ha, hd]; ring
  step with range_spec v i1 i3 (by rw [e1, e3]; exact Nat.mul_le_mul_right _ (by omega)) (by rw [e3, hl]; exact Nat.mul_le_mul_right _ (by omega)) as ⟨s1, hs1⟩
  have b1 := hB.slice _ _ (by omega) e1 e3
  step with to_vec_u64 as ⟨o, ho⟩
  step with mul_le_spec g b (x := 16) (by omega) hb' (by norm_num) as ⟨i4, h4, h4'⟩
  step as ⟨i5, h5⟩
  step with mul_le_spec i2 b (x := 16) (by omega) hb' (by norm_num) as ⟨i6, h6, h6'⟩
  step as ⟨i7, h7⟩
  have e5 : i5.val = (s.copies.val * s.n.val + g.val * s.m.val) * N := by rw [h5, hob, h4, ha, hb, hd]; ring
  have e7 : i7.val = (s.copies.val * s.n.val + g.val * s.m.val + s.m.val) * N := by
    rw [h7, hob, h6, h2, ha, hb, hd]; ring
  step with range_spec v i5 i7 (by rw [e5, e7]; exact Nat.mul_le_mul_right _ (by omega)) (by rw [e7, hl]; exact Nat.mul_le_mul_right _ (by omega)) as ⟨s2, hs2⟩
  have b2 := hB.slice _ _ (by omega) e5 e7
  step with extend_u64 o s2 (by rw [ho, hs1, hs2, b1.len, b2.len, ← hd]; omega) as ⟨o1, ho1⟩
  step with mul_le_spec g c (x := 16) (by omega) hc' (by norm_num) as ⟨i8, h8, h8'⟩
  step as ⟨i9, h9⟩
  step with mul_le_spec i2 c (x := 16) (by omega) hc' (by norm_num) as ⟨i10, h10, h10'⟩
  step as ⟨i11, h11⟩
  have e9 : i9.val = (s.copies.val * s.n.val + s.copies.val * s.m.val + g.val * s.nx.val) * N := by
    rw [h9, hoc, hob, hi, h8, ha, hb, hc1, hd]; ring
  have e11 : i11.val = (s.copies.val * s.n.val + s.copies.val * s.m.val + g.val * s.nx.val + s.nx.val) * N := by
    rw [h11, hoc, hob, hi, h10, h2, ha, hb, hc1, hd]; ring
  step with range_spec v i9 i11 (by rw [e9, e11]; exact Nat.mul_le_mul_right _ (by omega)) (by rw [e11, hl]; exact Nat.mul_le_mul_right _ (by omega)) as ⟨s3, hs3⟩
  have b3 := hB.slice _ _ (by omega) e9 e11
  have b12 : Blk q N (s.n.val + s.m.val) o1.val fun i c => f (Shape.epos s g.val i * N + c) := by
    rw [ho1, ho, hs1, hs2]
    refine (b1.congr fun i hi c _ => ?_).append b2 fun i hi c _ => ?_
    · simp only [Shape.epos, if_pos hi]
    · simp only [Shape.epos]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  step with extend_u64 o1 s3 (by rw [hs3, b12.len, b3.len, add_mul, ← hd]; omega) as ⟨o2, ho2⟩
  rw [ho2, hs3]
  refine b12.append b3 fun i hi c _ => ?_
  simp only [Shape.epos]; rw [if_neg (by omega), if_neg (by omega)]; congr 3; omega

end Sylvanite.Impl
