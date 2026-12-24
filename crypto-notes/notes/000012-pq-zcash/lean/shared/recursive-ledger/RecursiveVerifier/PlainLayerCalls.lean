import RecursiveVerifier.PlainHashLayer
import RecursiveVerifier.TextCalls
import RecursiveGate.KeyedBlake3Xof
/-! The calls of the plain layer are the calls of keyed BLAKE3 on whole messages. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List Leaf
open RecursiveGate (lo bk chn tr top xof)
attribute [local irreducible] Wp
variable (ρ : Env) (B : ℕ → Cu → Prop) (o : ℕ)
/-- all calls of y are in B, and v is the value of the last -/
def Al (y : Cu × List Cu) (v : Dg) : Prop := v = lo ρ.c y.1 ∧ ∀ u ∈ y.1 :: y.2, B o u
variable {ρ B o} {k : Dg} {m : List K} {u : List Tm}
theorem cD_inj {x y : Dg} (h : cD x = cD y) : x = y := by cases x; cases y; cases h; rfl
theorem bb {t l x p q Y} (h : BB ρ B o (⟨cD x, ctD t l, cD p, cD q⟩, Y)) : B o (t, l, x, p, q) ∧ Y = ⟨cD (ρ.c t l x p q).1, cD (ρ.c t l x p q).2⟩ := by
  obtain ⟨⟨_, _, _, _, _⟩, b, e⟩ := h
  simp only [io, Prod.mk.injEq, TowerProofs.Rows.In.mk.injEq, ctD, TowerProofs.Rows.D.mk.injEq, true_and] at e
  obtain ⟨⟨e1, ⟨rfl, rfl⟩, e2, e3⟩, rfl⟩ := e; cases cD_inj e1; cases cD_inj e2; cases cD_inj e3; exact ⟨b, rfl⟩
theorem V4_q4 (h : ∀ i, (gk u i).v ρ = m.getD i 0) (j) : V4 ρ (q4 u j) = dg m j := by simp only [V4, q4, mapD, h]; rfl
theorem wp_cl (t n f hi x p q) : Wp ρ B (call o t n f hi x p q) fun y => let c := ρ.c (t.v ρ) (lfK n f) (V4 ρ x) (V4 ρ p) (V4 ρ q)
    B o (t.v ρ, lfK n f, V4 ρ x, V4 ρ p, V4 ρ q) ∧ vk ρ y = c.1.l ++ (if hi then c.2.l else []) ∧ V4 ρ (q4 y 0) = c.1 :=
  (wp_call ..).mono fun _ ⟨_, a, b⟩ => by obtain ⟨e, rfl⟩ := bb a; exact ⟨e, b, cD_inj (D4_of b)⟩
/-- a node call; the bit b places v as the left or right input, the other input is free -/
theorem wp_nd (t f x v) {b c} (h : b.v ρ = RowChecker.bitK c) : Wp ρ B (node o t f x v b) fun y => ∃ p q, (if c then q else p) = V4 ρ v ∧ Al ρ B o ((t.v ρ, lfK 64 f, V4 ρ x, p, q), []) (V4 ρ y) :=
  (wp_node o t f x v h).mono fun _ ⟨⟨_, _, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩, _, a, rfl, rfl, e, g⟩ => have b := bb (p := ⟨_, _, _, _⟩) (q := ⟨_, _, _, _⟩) a
    ⟨_, _, cD_inj (by rw [apply_ite cD]; exact e), cD_inj (g.trans (congrArg _ b.2)), forall_mem_singleton.2 b.1⟩
section
variable (h : ∀ i, (gk u i).v ρ = m.getD i 0)
include h
theorem wp_b1 (b v) : Wp ρ B (call o (c64 (b / 16)) (lfk b m.length).1 (lfk b m.length).2 false v (q4 u (8 * b)) (q4 u (8 * b + 4))) fun y => B o (bk m b (V4 ρ v)) ∧ V4 ρ (q4 y 0) = lo ρ.c (bk m b (V4 ρ v)) :=
  (wp_cl ..).mono fun _ e => by rw [V4_q4 h, V4_q4 h] at e; exact ⟨e.1, e.2.2⟩
theorem wp_blk {a} : ∀ c j v, Al ρ B o (chn ρ.c k m a j) (V4 ρ v) → Wp ρ B (blkP o m.length u c (a + (j + 1)) v) fun y => Al ρ B o (chn ρ.c k m a (j + c)) (V4 ρ y)
  | 0, _, _, e => .pure e
  | c + 1, j, v, e => (wp_b1 h _ v).bind fun y z => by rw [e.1] at z; rw [Nat.add_comm c, ← Nat.add_assoc j]; exact wp_blk c (j + 1) _ ⟨z.2, forall_mem_cons.2 ⟨z.1, e.2⟩⟩
theorem wp_blk0 (a c v) : Wp ρ B (blkP o m.length u (c + 1) a v) fun y => Al ρ B o (chn ρ.c (V4 ρ v) m a c) (V4 ρ y) :=
  (wp_b1 h _ v).bind fun y z => by have := wp_blk (k := V4 ρ v) h c 0 (q4 y 0) ⟨z.2, forall_mem_singleton.2 z.1⟩; rwa [Nat.zero_add c] at this
end
theorem tr_s (c h a n f) : tr c k m (h + 1) a n f = if n ≤ 2 ^ h then tr c k m h a n f else let p := tr c k m h a (2 ^ h) false; let q := tr c k m h (a + 2 ^ h) (n - 2 ^ h) false
    ((0, lfK 64 (20 + 8 * f.toNat), k, lo c p.1, lo c q.1), p.1 :: q.1 :: (p.2 ++ q.2)) := rfl
theorem wp_parP (ky v) : ∀ h a n f, 0 < n → n ≤ 2 ^ h → Wp ρ B (parP o ky v h a n f) fun y => ∀ m, (∀ i, a ≤ i → i < a + n → Al ρ B o (tr ρ.c (V4 ρ ky) m 0 i 0 false) (V4 ρ (v i))) → Al ρ B o (tr ρ.c (V4 ρ ky) m h a n f) (V4 ρ y)
  | 0, a, _, _, p, _ => .pure fun _ e => e a le_rfl (by omega)
  | h + 1, a, n, f, p, l => by
    rw [parP]; simp only [tr_s]; split; exact wp_parP ky v h a n f p ‹_›
    exact (wp_parP ky v h _ _ _ (Nat.two_pow_pos h) le_rfl).bind fun x s => (wp_parP ky v h _ _ _ (by omega) (by omega)).bind fun y t => (wp_cl ..).bind fun z c => .pure fun m e => by
      have s := s m fun i a b => e i a (by omega); have t := t m fun i a b => e i (by omega) (by omega)
      rw [s.1, t.1] at c; have s := forall_mem_cons.1 s.2; have t := forall_mem_cons.1 t.2
      exact ⟨c.2.2, forall_mem_cons.2 ⟨c.1, forall_mem_cons.2 ⟨s.1, forall_mem_cons.2 ⟨t.1, forall_mem_append.2 ⟨s.2, t.2⟩⟩⟩⟩⟩
theorem wp_khP (ky) (l : 0 < u.length ∧ u.length ≤ 2048) : Wp ρ B (khP o ky u) fun y => Al ρ B o (top ρ.c (V4 ρ ky) (vk ρ u)) (V4 ρ y) := by
  have e : (vk ρ u).length = u.length := length_map _
  refine (wp_mr (Q := fun i y => Al ρ B o (tr ρ.c (V4 ρ ky) (vk ρ u) 0 i 0 false) (V4 ρ y)) _ fun i p => ?_).bind fun y s => (wp_parP _ _ _ _ _ _ (by omega) (by omega)).mono fun z t => ?_
  · rw [show min 16 ((u.length + 7) / 8 - 16 * i) = min 15 ((u.length - 1) / 8 - 16 * i) + 1 by omega, ← e]; exact wp_blk0 (v_gk _) ..
  · rw [top, e, show (u.length + 127) / 128 = ((u.length + 7) / 8 + 15) / 16 by omega]; exact t _ fun i _ p => s.2 _ i (by omega)
theorem top1 (c) (l : m.length ≤ 128) : top c k m = chn c k m 0 ((m.length - 1) / 8) := by
  have : (m.length + 127) / 128 ≤ 1 := by omega
  simp (disch := omega) only [top, tr, if_pos, Nat.min_eq_right, Nat.mul_zero, Nat.sub_zero]
theorem chn_fst (c a) : ∀ j, ∃ v, (chn c k m a j).1 = bk m (a + j) v | 0 | _ + 1 => ⟨_, rfl⟩
theorem tr_ct (c) : ∀ h n f, (tr c k m h 0 n f).1.1 = 0
  | 0, _, _ => by obtain ⟨_, e⟩ := chn_fst (k := k) (m := m) c 0 (min 15 ((m.length - 1) / 8 - 0)); rw [tr, e, bk, show (0 + min 15 ((m.length - 1) / 8 - 0)) / 16 = 0 by omega]; rfl
  | h + 1, _, _ => by rw [tr]; split; exacts [tr_ct c h .., rfl]
/-- the digest is the low half of output block 0 -/
theorem lo_top (c) : lo c (top c k m).1 = (xof c k m 0).1 := by rw [lo, show (top c k m).1.1 = 0 from tr_ct ..]; rfl
theorem top_nd (c) (p q : Dg) : top c k (p.l ++ q.l) = ((0, lfK 64 27, k, p, q), []) := by rw [top1 (m := p.l ++ q.l) _ (show 8 ≤ 128 by decide), show ((p.l ++ q.l).length - 1) / 8 = 0 from (by decide : (8 - 1) / 8 = 0), chn, bk, show RecursiveGate.lfk 0 (p.l ++ q.l).length = (64, 27) from (by decide : RecursiveGate.lfk 0 8 = _)]; rfl
/-- one step; the handle names the root call -/
theorem wp_khS (ky) (l : 4 ≤ u.length ∧ u.length ≤ 128) : Wp ρ B (khS o ky u) fun s => let y := top ρ.c (V4 ρ ky) (vk ρ u)
    Al ρ B o y (V4 ρ s.1) ∧ y.1.2 = (lfK s.2.2.2.2.1 s.2.2.2.2.2, V4 ρ s.2.1, V4 ρ s.2.2.1, V4 ρ s.2.2.2.1) := by
  have e : u.length = (vk ρ u).length := (length_map _).symm
  unfold khS
  wp wp_copy _ with c, hc; wp wp_any _ with z, -; wp wp_zeros _ with -, hz
  have h : ∀ i, (gk (c.l ++ u.drop 4 ++ z) i).v ρ = (vk ρ u).getD i 0 := fun i => by
    rw [v_gk, vk, map_append, show map (·.v ρ) (c.l ++ u.drop 4) = vk ρ u by
      rw [map_append, show map (·.v ρ) c.l = _ from congrArg TowerProofs.Rows.D.l hc]; exact match u, l.1 with | _ :: _ :: _ :: _ :: _, _ => rfl]
    by_cases p : i < (vk ρ u).length; exact getD_append _ _ _ _ p
    rw [getD_append_right _ _ _ _ (not_lt.1 p), getD_eq_default _ _ (not_lt.1 p), getD, getElem?_map]
    cases q : z[i - (vk ρ u).length]?; rfl; exact hz _ (mem_of_getElem? q)
  rw [top1 _ (by omega), e]; generalize vk ρ u = m, c.l ++ u.drop 4 ++ z = w at h; generalize (m.length - 1) / 8 = b
  refine Wp.bind (Ψ := fun v => (chn ρ.c (V4 ρ ky) m 0 b).1 = bk m b (V4 ρ v) ∧ ∀ a ∈ (chn ρ.c (V4 ρ ky) m 0 b).2, B o a) ?_ fun v p => (wp_copy v).bind fun x q => (wp_blk0 h b 0 x).bind fun y s => .pure ?_
  · cases b; exact .pure ⟨rfl, nofun⟩
    exact (wp_blk0 h ..).mono fun y s => ⟨by rw [chn, s.1, Nat.zero_add], s.2⟩
  · rw [← show V4 ρ x = V4 ρ v from cD_inj q] at p
    exact ⟨⟨p.1 ▸ s.1, forall_mem_cons.2 ⟨p.1 ▸ s.2 _ (.head _), p.2⟩⟩, by rw [p.1, V4_q4 h, V4_q4 h]; rfl⟩
/-- block j of a root message of t pairs -/
def rb (t j : ℕ) (v : Dg) (m : List K) : Cu × List Cu := ((.ofNat 64 (j / 16), lfK 64 (lfk j (8 * t)).2, v, dg m (8 * j), dg m (8 * j + 4)), [])
theorem root_chn {t} {y : ℕ → Dg} (n : m.length = 8 * t) (h : ∀ j < t, Al ρ B o (rb t j (if j % 16 = 0 then k else y (j - 1)) m) (y j)) (a) : ∀ i < 16, 16 * a + i < t → Al ρ B o (chn ρ.c k m (16 * a) i) (y (16 * a + i)) := by
  have e : ∀ j < t, ∀ v, rb t j v m = (bk m j v, []) := fun j l v => by rw [bk, n, show (RecursiveGate.lfk j (8 * t)).1 = 64 by unfold RecursiveGate.lfk; dsimp only; split <;> omega]; rfl
  intro i; induction i with
  | zero => intro _ l; have := h _ l; rwa [if_pos (by omega), e _ l] at this
  | succ i ih =>
    intro p l; have s := ih (by omega) (by omega); have := h _ l; rw [if_neg (by omega), e _ l, show 16 * a + (i + 1) - 1 = 16 * a + i from rfl, s.1] at this
    exact ⟨this.1, forall_mem_cons.2 ⟨this.2 _ (.head _), s.2⟩⟩
#print axioms wp_khP
#print axioms wp_khS
end RecursiveVerifier.NodeText.WideChildren
