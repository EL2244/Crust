import Refine.Yedoma.Statement.Sorting
import Refine.Yedoma.Proof.Adders
/-! # The calls of gates.rs in the form that the sorting takes -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} {c : C} {s t : σ}

theorem big16 : 2 ^ 16 ≤ Usize.max := by have := lanes_le; simp only [lanes] at this; omega
theorem empty_val {α : Type} : (Array.to_slice (Std.Array.empty α)).val = [] := by simp [Std.Array.empty]
theorem clone_ok (T : Tracks I G R) (x : Member W) :
    (gates.Bit.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst).clone x = ok x := by
  cases x <;> simp [gates.Bit.Insts.CoreCloneClone.clone, T.copy]
theorem to_vec_f (T : Tracks I G R) (l : Slice (Member W)) :
    alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst) l ⦃ v => v.val = l.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ l fun x _ => clone_ok T x) fun v h => by rw [h]; rfl
theorem extend_f (T : Tracks I G R) (v : alloc.vec.Vec (Member W)) (l : Slice (Member W)) (h : v.val.length + l.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice (gates.Bit.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst) v l ⦃ r => r.val = v.val ++ l.val ⦄ :=
  extend_spec' _ (clone_ok T) v l h

private def nil (α : Type) : Slice α := slice []
private theorem nil_len (α : Type) : (nil α).val.length < 2 ^ 16 := by simp [nil, slice_val]
theorem xor_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {L b} (run : G.sum L s = some (b, t)) (e : l.val = L)
    (hl : L.length < 2 ^ 16) : gates.xor I c l ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst e
  exact (addersFollow _ _ _ _ I G R T c s h l (nil _) .Zero .Zero 0#usize hl (nil_len _)).2.1 _ _ run
theorem wires_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {L b} {n : Usize} {N : ℕ} (run : G.wires L N s = some (b, t))
    (e : l.val = L) (en : n.val = N) (hl : L.length < 2 ^ 16) :
    gates.wires I c l n ⦃ a c' => a.val = b ∧ R c' t ∧ b.length = L.length ⦄ := by
  subst e en
  exact spec_mono ((addersFollow _ _ _ _ I G R T c s h l (nil _) .Zero .Zero n hl (nil_len _)).1 _ _ run)
    fun ⟨_, _⟩ h => ⟨h.1, h.2, mapM_length run⟩
theorem no_f (T : Tracks I G R) (h : R c s) {a b : Member W} (run : G.no a s = some (b, t)) :
    gates.no I c a ⦃ a c' => a = b ∧ R c' t ⦄ :=
  (addersFollow _ _ _ _ I G R T c s h (nil _) (nil _) a .Zero 0#usize (nil_len _) (nil_len _)).2.2.1 _ _ run
theorem place_f (T : Tracks I G R) (h : R c s) {p : Slice (Member W × Member W)} {l : Slice (Member W)} {P L b}
    (run : G.place P L s = some (b, t)) (ep : p.val = P) (e : l.val = L) (hp : P.length < 2 ^ 16) (hl : L.length < 2 ^ 16) :
    gates.place I c p l ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst e ep
  exact (addersFollow _ _ _ _ I G R T c s h l p .Zero .Zero 0#usize hl hp).2.2.2.1 _ _ run
theorem mul_f (T : Tracks I G R) (h : R c s) {x y x' y' b : Member W} (run : G.mul x' y' s = some (b, t)) (ex : x = x') (ey : y = y') :
    gates.mul I c x y ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst ex ey
  exact (addersFollow _ _ _ _ I G R T c s h (nil _) (nil _) x y 0#usize (nil_len _) (nil_len _)).2.2.2.2.1 _ _ run
theorem every_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {L b} (run : G.every L s = some (b, t)) (e : l.val = L)
    (hl : L.length < 2 ^ 16) : gates.every I c l ⦃ a c' => a = b ∧ R c' t ⦄ := by
  subst e
  exact (addersFollow _ _ _ _ I G R T c s h l (nil _) .Zero .Zero 0#usize hl (nil_len _)).2.2.2.2.2.1 _ _ run
theorem onehot_f (T : Tracks I G R) (h : R c s) {l : Slice (Member W)} {L b} {a : Member W} (run : G.onehot L a s = some (b, t))
    (e : l.val = L) (hl : L.length ≤ 16) : gates.onehot I c l a ⦃ a c' => a.val = b ∧ R c' t ⦄ := by
  subst e
  exact (addersFollow _ _ _ _ I G R T c s h l (nil _) a .Zero 0#usize (by omega) (nil_len _)).2.2.2.2.2.2.2.1 hl _ _ run
theorem add_f (T : Tracks I G R) (h : R c s) {l : Slice (alloc.vec.Vec (Member W))} {L b} {n : Usize} {N top}
    (run : G.add L N top s = some (b, t)) (e : columnsOf l.val = L) (en : n.val = N) (hn : N ≤ 64)
    (hl : ∀ x ∈ l.val, x.val.length < 2 ^ 16) : gates.add I c l n top ⦃ a c' => a.1.val = b.1 ∧ a.2.val = b.2 ∧ R c' t ⦄ := by
  subst e en
  exact spec_mono ((addersFollow _ _ _ _ I G R T c s h (nil _) (nil _) .Zero .Zero n (nil_len _) (nil_len _)).2.2.2.2.2.2.2.2 l top hn hl _ _ run)
    fun ⟨_, _⟩ h => ⟨h.1.1, h.1.2, h.2⟩
theorem wire_f (T : Tracks I G R) (h : R c s) {a a' : Member W} {b : W} {n : Usize} {N : ℕ} (run : G.wire N a' s = some (b, t))
    (e : a = a') (en : n.val = N) : gates.wire I c a n ⦃ w c' => w = b ∧ R c' t ⦄ := by
  subst e en
  unfold gates.wire
  cases a with
  | Zero => exact T.zeros c s n h _ _ run
  | One =>
    obtain ⟨z, u, r1, r2⟩ := run_bind.1 run
    refine spec_bind (T.zeros c s n h _ _ r1) ?_
    rintro ⟨z', c1⟩ ⟨rfl, h1⟩
    exact T.not c1 u z' h1 _ _ r2
  | Is w => cases run; simpa using h
theorem concat_f (T : Tracks I G R) (h : R c s) {l : Slice (W × Usize × Usize)} {L b} (run : G.concat L s = some (b, t))
    (e : runs l.val = L) : I.concat c l ⦃ w c' => w = b ∧ R c' t ⦄ := by
  subst e; exact T.concat c s l h _ _ run
theorem dot_f (T : Tracks I G R) (h : R c s) {a b z A B Z w} (run : G.dot A B Z s = some (w, t))
    (ea : Side.of a = A) (eb : Side.of b = B) (ez : Sizes.of z = Z) : I.dot c a b z ⦃ x c' => x = w ∧ R c' t ⦄ := by
  subst ea eb ez; exact T.dot c s a b z h _ _ run
theorem zeros_f (T : Tracks I G R) (h : R c s) {n : Usize} {N w} (run : G.zeros N s = some (w, t)) (e : n.val = N) :
    I.zeros c n ⦃ x c' => x = w ∧ R c' t ⦄ := by
  subst e; exact T.zeros c s n h _ _ run
theorem concat_small (T : Tracks I G R) {L r} (run : G.concat L s = some r) : L.length < 2 ^ 24 ∧ ∀ x ∈ L, x.2.1 < 2 ^ 24 ∧ x.2.2 < 2 ^ 24 :=
  (T.small s).2.1 L (by simp [run])

/-- A loop on a..b that follows a fold over the n numbers from k on. -/
theorem from_follows {σ τ α β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : α → ℕ → Does τ α)
    (J : ℕ → σ → α → τ → Prop) (post : β → Prop) (a b : Usize) (x : σ) {y y' : α} {t t' : τ} {k n : ℕ}
    (run : (List.range' k n).foldlM f y t = some (y', t')) (ha : a.val = k) (hb : b.val - k = n) (h0 : J k x y t)
    (hs : ∀ (i : Usize) it it' x y t z u, k ≤ i.val → i.val < k + n → nextOf it = ok (some i, it') → J i.val x y t →
      f y i.val t = some (z, u) → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J (i.val + 1) x' z u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J (k + n) x y' t' → body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) :
    loop body (⟨a, b⟩, x) ⦃ post ⦄ := by
  subst ha hb
  exact fold_follows body f J post a b x run h0 (fun i it it' x y t z u h1 h2 => hs i it it' x y t z u h1 (by omega))
    fun it it' x e h => hd it it' x e (by rwa [show a.val + (b.val - a.val) = max a.val b.val by omega])
/-- The same for mapM, onto a list that is there. -/
theorem from_map_follows {σ τ α β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (g : ℕ → Does τ α)
    (J : σ → List α → τ → Prop) (post : β → Prop) (a b : Usize) (x : σ) (y : List α) {m : List α} {t t' : τ} {k n : ℕ}
    (run : (List.range' k n).mapM g t = some (m, t')) (ha : a.val = k) (hb : b.val - k = n) (h0 : J x y t)
    (hs : ∀ (i : Usize) it it' x z t w u, k ≤ i.val → i.val < k + n → nextOf it = ok (some i, it') → z.length = y.length + (i.val - k) →
      J x z t → g i.val t = some (w, u) → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J x' (z ++ [w]) u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J x (y ++ m) t' → body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) :
    loop body (⟨a, b⟩, x) ⦃ post ⦄ := by
  have run' : (List.range' k n).foldlM (fun x c => (fun b => x ++ [b]) <$> g c) y t = some (y ++ m, t') := by
    rw [← mapM_eq_foldlM]; exact run_map.2 ⟨_, _, run, rfl⟩
  refine from_follows body _ (fun i x z u => z.length = y.length + (i - k) ∧ J x z u) post a b x run' ha hb ⟨by simp, h0⟩ ?_
    fun it it' x e h => hd it it' x e h.2
  rintro i it it' x z t w u h1 h2 e ⟨hl, hJ⟩ r
  obtain ⟨c, u', r, e'⟩ := run_map.1 r
  cases e'
  refine spec_mono (hs i it it' x z t c u h1 h2 e hl hJ r) ?_
  rintro _ ⟨x', rfl, h⟩
  exact ⟨x', rfl, by simp [hl]; omega, h⟩

/-! ## Lengths -/
theorem add_length {L n top b} (run : G.add L n top s = some (b, t)) : b.1.length = n := by
  obtain ⟨⟨out, up, k⟩, u, r1, r2⟩ := run_bind.1 run
  cases r2
  have := foldlM_keeps (fun i (a : List (Member W) × List (Member W) × ℕ) _ => a.1.length = i) r1 rfl fun i h a s b t hp e => by
    obtain ⟨out, up, k⟩ := a
    obtain ⟨⟨d, up'⟩, u, _, e⟩ := run_bind.1 e
    cases e; simpa using hp
  simpa using this
theorem cross_length {low high : List (Member W)} {root b} (run : G.cross low high root s = some (b, t)) :
    b.length = low.length * high.length := by
  obtain ⟨o, u, r1, r2⟩ := run_bind.1 run
  have h1 : o.length = low.length * high.length :=
    foldlM_keeps (fun _ (a : List (Member W)) _ => a.length = low.length * high.length) r1 (by simp) fun i h a s b t hp e => by
      obtain ⟨x, u, _, e⟩ := run_bind.1 e
      obtain ⟨⟨o, col⟩, u', e1, e⟩ := run_bind.1 e
      obtain ⟨y, u'', _, e⟩ := run_bind.1 e
      cases e
      have := foldlM_keeps (fun _ (a : List (Member W) × List (Member W)) _ => a.1.length = low.length * high.length) e1 hp
        fun i h a s b t hp e => by
          obtain ⟨o, col⟩ := a
          obtain ⟨x, u, _, e⟩ := run_bind.1 e
          cases e; simpa using hp
      simpa using this
  exact foldlM_keeps (fun _ (a : List (Member W)) _ => a.length = low.length * high.length) r2 h1 fun i h a s b t hp e => by
    obtain ⟨x, u, _, e⟩ := run_bind.1 e
    cases e; simpa using hp
theorem onehot_length : ∀ (k : ℕ) {L : List (Member W)} {a b s t}, L.length ≤ k → G.onehot L a s = some (b, t) → b.length = 2 ^ L.length
  | _, [], a, b, s, t, _, run => by rw [Gates.onehot] at run; cases run; rfl
  | _, [x], a, b, s, t, _, run => by
    rw [Gates.onehot] at run
    obtain ⟨x, u, _, e⟩ := run_bind.1 run
    obtain ⟨y, u', _, e⟩ := run_bind.1 e
    cases e; rfl
  | 0, _ :: _ :: _, _, _, _, _, h, _ => by simp at h
  | k + 1, x :: y :: rest, a, b, s, t, h, run => by
    rw [Gates.onehot] at run
    obtain ⟨low, u, e1, e⟩ := run_bind.1 run
    obtain ⟨high, u', e2, e⟩ := run_bind.1 e
    simp only [List.length_cons] at h
    rw [cross_length e, onehot_length k (by simp; omega) e1, onehot_length k (by simp; omega) e2, ← pow_add]
    congr 1; simp; omega
end Refine.Yedoma.Proof.Sorting
