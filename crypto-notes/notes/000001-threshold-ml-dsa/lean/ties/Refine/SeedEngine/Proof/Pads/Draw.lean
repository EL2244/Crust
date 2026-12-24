import Refine.SeedEngine.Proof.Pads.Next
import Refine.SeedEngine.Proof.Hash.Residues
/-! # Pads of values that are drawn by rejection

The code for residues modulo q and modulo p has one shape, which is written out here for any modulus. -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open ControlFlow Rust.Scalar
namespace Pads

/-- The values under m among the first c of X. -/
def good (m : ℕ) (X : ℕ → ℕ) (c : ℕ) : List ℕ := ((List.range c).map X).filter (· < m)
theorem good_succ (m X c) : good m X (c + 1) = good m X c ++ if X c < m then [X c] else [] := by
  simp only [good, List.range_succ, List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
    decide_eq_true_iff]
theorem good_le (m X c) : (good m X c).length ≤ c := (List.length_filter_le ..).trans (by simp)
theorem good_lt {m X c u} (h : u < (good m X c).length) : (good m X c)[u]! < m := by
  rw [getElem!_pos (good m X c) u h]
  exact of_decide_eq_true (List.mem_filter.1 (List.getElem_mem h)).2
theorem good_all {m X c} (h : ∀ k < c, X k < m) : good m X c = (List.range c).map X :=
  List.filter_eq_self.2 fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true (h k (List.mem_range.1 hk))

abbrev Pad := Array U32 64#usize
def pressBody (M : U32) (iter : Span) (pad : Pad) (kept : Usize) : Result (ControlFlow (Span × Pad × Usize) (Pad × Usize)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, kept))
  | some i =>
    let i1 ← Array.index_usize pad i
    let pad1 ← Array.update pad kept i1
    let i2 ← Array.index_usize pad1 i
    let i3 ← lift (core.num.U32.wrapping_sub i2 M)
    let i4 ← i3 >>> 31#i32
    let i5 ← ct.open core.marker.CopyU32 i4
    let i6 ← lift (UScalar.cast .Usize i5)
    let kept1 ← kept + i6
    ok (cont (iter1, pad1, kept1))
def press (M : U32) (iter : Span) (pad : Pad) (kept : Usize) : Result (Pad × Usize) :=
  loop (fun (iter1, pad1, kept1) => pressBody M iter1 pad1 kept1) (iter, pad, kept)
theorem press_spec (M : U32) (hM : M.val < 2 ^ 31) (X : ℕ → ℕ) (pad : Pad) (c : Usize) (hc : c.val ≤ 64)
    (hp : ∀ k < c.val, (pad.val[k]!).val = X k) (hX : ∀ k < c.val, X k < 2 ^ 31) :
    press M ⟨0#usize, c⟩ pad 0#usize ⦃ r kept => kept.val = (good M.val X c.val).length ∧
      ∀ u < kept.val, (r.val[u]!).val = (good M.val X c.val)[u]! ⦄ := by
  unfold press
  refine index_loop _ (fun n (x : Pad × Usize) => x.2.val = (good M.val X n).length ∧ nats (x.1.val.take x.2.val) = good M.val X n ∧
      ∀ k < c.val, n ≤ k → (x.1.val[k]!).val = X k) _ _ _ _ (by simp) ⟨rfl, by simp [good, nats], fun k hk _ => hp k hk⟩ ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨h2, h3, h4⟩
    dsimp only at h2 h3 h4
    simp only [pressBody, e, bind_tc_ok]
    have hk := good_le M.val X i.val
    have lo : o.val.length = 64 := by simp
    step as ⟨x, hx⟩
    step as ⟨s, hs⟩
    step as ⟨x', hx'⟩
    have ex' : x' = x := by
      rw [hx', hx]
      simp only [hs, Array.set_val_eq, List.getElem_set]
      split
      · exact hx
      · rfl
    subst ex'
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have ex : x'.val = X i.val := by rw [← h4 _ hi le_rfl, hx, getElem!_pos]
    have xl : x'.val < 2 ^ 31 := ex ▸ hX _ hi
    have e5 : i5.val = if x'.val < M.val then 1 else 0 := by
      have : i3.val = if x'.val < M.val then 1 else 0 := by
        rw [hi3, hi2]; exact top_of_sub (ty := .U32) (k := 31) rfl xl hM
      rw [hi5, hi4, U32.cast_Usize_val_eq, this]
    have l5 : i5.val ≤ 1 := by rw [e5]; split <;> omega
    step as ⟨a1, ha1⟩
    have wl : w.val < o.val.length := by omega
    refine ⟨_, rfl, ?_, ?_, fun k hk hk' => ?_⟩
    · dsimp only
      rw [ha1, e5, good_succ, ← ex, h2]
      split <;> simp
    · dsimp only
      rw [ha1, e5, good_succ, ← ex, hs, Array.set_val_eq, ← h3]
      split
      · rw [List.take_succ_eq_append_getElem (by simpa using wl), List.take_set_of_le le_rfl]
        simp [nats]
      · rw [Nat.add_zero, List.take_set_of_le le_rfl, List.append_nil]
    · dsimp only
      rw [← h4 k hk (by omega), hs, Array.set_val_eq]
      simp_lists
  · rintro it it' ⟨o, w⟩ e ⟨h1, h2, -⟩
    simp only [pressBody, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun u hu => ?_⟩
    dsimp only at h1 h2 hu ⊢
    have := good_le M.val X c.val
    have lo : o.val.length = 64 := by simp
    rw [← h2, getElem!_pos o.val u (by omega), getElem!_pos _ u (by simp; omega)]
    simp [nats]

def moveBody (op : U32 → U32 → Result U32) (pad : Pad) (iter : Span) (x : Slice U32) :
    Result (ControlFlow (Span × Slice U32) (Slice U32)) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← op i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))
def move (op : U32 → U32 → Result U32) (iter : Span) (x : Slice U32) (pad : Pad) : Result (Slice U32) :=
  loop (fun (iter1, x1) => moveBody op pad iter1 x1) (iter, x)
/-- y is x with its first values moved by those of K. -/
def Moved (f : ℕ → ℕ → ℕ) (x y : List U32) (K : List ℕ) (n : ℕ) : Prop :=
  y.length = x.length ∧ ∀ u < x.length, (y[u]!).val = if u < n then f (x[u]!).val K[u]! else (x[u]!).val
theorem move_spec {op m} {f : ℕ → ℕ → ℕ} (hop : ∀ a b : U32, a.val < m → b.val < m → op a b ⦃ r => r.val = f a.val b.val ⦄)
    (x : Slice U32) (pad : Pad) (n : Usize) (K : List ℕ) (h1 : n.val ≤ x.val.length) (h2 : n.val ≤ 64)
    (hK : ∀ u < n.val, (pad.val[u]!).val = K[u]! ∧ K[u]! < m) (hx : ∀ u < x.val.length, (x.val[u]!).val < m) :
    move op ⟨0#usize, n⟩ x pad ⦃ y => Moved f x.val y.val K n.val ⦄ := by
  unfold move
  refine index_loop _ (fun k (y : Slice U32) => Moved f x.val y.val K k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' y hj e ⟨g1, g2⟩
    simp only [moveBody, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = (x.val[j.val]!).val := by
      have := g2 j.val (by omega)
      rwa [if_neg (lt_irrefl _), getElem!_pos y.val _ (by omega), ← ha] at this
    have eb : b.val = K[j.val]! := by rw [← (hK _ hj).1, hb, getElem!_pos pad.val _ (by simp; omega)]
    step with hop a b (ea ▸ hx _ (by omega)) (eb ▸ (hK _ hj).2) as ⟨z, hz⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, g1], fun u hu => ?_⟩
    rw [hs, Slice.set_val_eq]
    by_cases c : u = j.val
    · subst c
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (by omega), hz, ea, eb]
    · have : (y.val.set j.val z)[u]! = y.val[u]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
      rw [this, g2 u hu]
      exact if_congr (by omega) rfl rfl
  · rintro it it' y e h
    simp only [moveBody, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

def tail (M : U32) (up down : U32 → U32 → Result U32) (x : Slice U32) (add : Bool) (pad1 : Pad) (w : U32) :
    Result (Usize × Slice U32) := do
  let i1 ← w >>> 31#i32
  let i2 ← ct.open core.marker.CopyU32 i1
  if i2 = 1#u32 then
    let (pad2, kept1) ← press M ⟨0#usize, Slice.len x⟩ pad1 0#usize
    if add then
      let x1 ← move up ⟨0#usize, kept1⟩ x pad2
      ok (kept1, x1)
    else
      let x1 ← move down ⟨0#usize, kept1⟩ x pad2
      ok (kept1, x1)
  else
    if add then
      let x1 ← move up ⟨0#usize, Slice.len x⟩ x pad1
      ok (Slice.len x, x1)
    else
      let x1 ← move down ⟨0#usize, Slice.len x⟩ x pad1
      ok (Slice.len x, x1)
/-- A value plus or minus a pad. -/
def shift (m : ℕ) (plus : Bool) (a b : ℕ) : ℕ := (if plus then a + b else a + (m - b)) % m
theorem tail_spec (M : U32) (hM : M.val < 2 ^ 31) {up down}
    (hu : ∀ a b : U32, a.val < M.val → b.val < M.val → up a b ⦃ r => r.val = shift M.val true a.val b.val ⦄)
    (hd : ∀ a b : U32, a.val < M.val → b.val < M.val → down a b ⦃ r => r.val = shift M.val false a.val b.val ⦄)
    (X : ℕ → ℕ) (x : Slice U32) (plus : Bool) (pad : Pad) (w : U32) (hc : x.val.length ≤ 64)
    (hx : ∀ u < x.val.length, (x.val[u]!).val < M.val) (hp : ∀ k < x.val.length, (pad.val[k]!).val = X k)
    (hX : ∀ k < x.val.length, X k < 2 ^ 31) (hw : w.val >>> 31 = 0 ↔ ∀ k < x.val.length, X k < M.val) :
    tail M up down x plus pad w ⦃ n y => n.val = (good M.val X x.val.length).length ∧
      Moved (shift M.val plus) x.val y.val (good M.val X x.val.length) n.val ⦄ := by
  unfold tail
  have lx : (Slice.len x).val = x.val.length := by simp
  have gl := good_le M.val X x.val.length
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  split
  · step with press_spec M hM X pad x.len (by omega) (lx ▸ hp) (lx ▸ hX) as ⟨pad2, n, g1, g2⟩
    rw [lx] at g1 g2
    have hK : ∀ u < n.val, (pad2.val[u]!).val = (good M.val X x.val.length)[u]! ∧ (good M.val X x.val.length)[u]! < M.val :=
      fun u h => ⟨g2 u h, good_lt (by omega)⟩
    cases plus
    · simp only [Bool.false_eq_true, if_false]
      step with move_spec hd x pad2 n _ (by omega) (by omega) hK hx as ⟨y, hy⟩
      exact ⟨g1, hy⟩
    · simp only [if_true]
      step with move_spec hu x pad2 n _ (by omega) (by omega) hK hx as ⟨y, hy⟩
      exact ⟨g1, hy⟩
  · rename_i z
    have all : ∀ k < x.val.length, X k < M.val := hw.1 (by
      have : w.val < 2 ^ 32 := w.hBounds
      have : i2.val ≠ 1 := fun c => z (UScalar.eq_of_val_eq c)
      rw [e2, e1, Nat.shiftRight_eq_div_pow] at this
      rw [Nat.shiftRight_eq_div_pow]; omega)
    have el : (good M.val X x.val.length).length = x.val.length := by simp [good_all all]
    have hK : ∀ u < (Slice.len x).val, (pad.val[u]!).val = (good M.val X x.val.length)[u]! ∧ (good M.val X x.val.length)[u]! < M.val :=
      fun u h => ⟨by rw [hp u (by omega), good_all all, getElem!_pos _ u (by simpa using h)]; simp, good_lt (by omega)⟩
    cases plus
    · simp only [Bool.false_eq_true, if_false]
      step with move_spec hd x pad x.len _ (by omega) (by omega) hK hx as ⟨y, hy⟩
      exact ⟨by omega, hy⟩
    · simp only [if_true]
      step with move_spec hu x pad x.len _ (by omega) (by omega) hK hx as ⟨y, hy⟩
      exact ⟨by omega, hy⟩

def addBody (w : Usize) (f : Slice U8 → Slice U32 → Bool → Result (Usize × Slice U32)) (lane : Usize) (add : Bool) (self : pads.Pads)
    (x : alloc.vec.Vec U32) (a : Usize) :
    Result (ControlFlow (pads.Pads × alloc.vec.Vec U32 × Usize) (pads.Pads × alloc.vec.Vec U32)) := do
  let i := alloc.vec.Vec.len x
  if a < i then
    let i1 := alloc.vec.Vec.len x
    let i2 ← i1 - a
    let count ←
      if i2 < pads.RUN
      then let i3 := alloc.vec.Vec.len x
           i3 - a
      else ok pads.RUN
    let i3 ← w * count
    let (s, self1) ← pads.Pads.next self lane i3
    let i4 ← a + count
    let (s1, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U32) x { start := a, «end» := i4 }
    let (i5, s2) ← f s s1 add
    let at1 ← a + i5
    let x1 := index_mut_back s2
    ok (cont (self1, x1, at1))
  else ok (done (self, x))
theorem add_loop (W : Words64) {p n t next l j m} (i w : Usize) (x : alloc.vec.Vec U32) (plus : Bool) (val : ℕ → ℕ)
    {f : Slice U8 → Slice U32 → Bool → Result (Usize × Slice U32)} (Many : ℕ → ℕ → List ℕ → Prop) (w0 : 0 < w.val) (w1 : w.val ≤ 3)
    (m0 : ∀ {a l}, Many 0 a l → a = j) (len : ∀ {r a l}, Many r a l → l.length = r ∧ a + w.val * r ≤ j)
    (pass : ∀ {r a l}, Many r a l → ∀ c ≤ r, ∃ l', l = good m (fun k => val (a + w.val * k)) c ++ l' ∧
      Many (r - (good m (fun k => val (a + w.val * k)) c).length) (a + w.val * c) l')
    (hf : ∀ (b : Slice U8) (s : Slice U32) a, s.val.length ≤ 64 → bytes b.val = read (t i.val) a (w.val * s.val.length) →
      (∀ u < s.val.length, (s.val[u]!).val < m) → f b s plus ⦃ k y => k.val = (good m (fun k => val (a + w.val * k)) s.val.length).length ∧
        Moved (shift m plus) s.val y.val (good m (fun k => val (a + w.val * k)) s.val.length) k.val ⦄)
    (h : Holds p n t next) (hi : i.val < n) (hj : j ≤ 2 ^ 56) (hx : ∀ a ∈ x.val, a.val < m) (e : Many x.val.length (next i.val) l) :
    loop (fun (self1, x1, at1) => addBody w f i plus self1 x1 at1) (p, x, 0#usize) ⦃ p' y =>
      nats y.val = moved m plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄ := by
  have M := size W
  have run : pads.RUN.val = 64 := by simp [pads.RUN]
  have hx' : ∀ u < x.val.length, (x.val[u]!).val < m := fun u hu => by
    rw [getElem!_pos x.val u hu]; exact hx _ (List.getElem_mem hu)
  refine ghost_loop _ (fun g (z : pads.Pads × alloc.vec.Vec U32 × Usize) => ∃ a l1 l', g = j - a ∧
    Holds z.1 n t (Function.update next i.val a) ∧ z.2.2.val ≤ x.val.length ∧ l = l1 ++ l' ∧ l1.length = z.2.2.val ∧
    Moved (shift m plus) x.val z.2.1.val l z.2.2.val ∧ Many (x.val.length - z.2.2.val) a l') _ ?_ _ _
    ⟨next i.val, [], l, rfl, by simpa using h, by simp, rfl, rfl, ⟨rfl, by simp⟩, by simpa using e⟩
  rintro g ⟨s, y, k⟩ ⟨a, l1, l', rfl, h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩
  dsimp only at h1 h2 h4 h5 h6 h7 ⊢
  unfold addBody
  dsimp only
  split
  · rename_i ha
    have ha : k.val < x.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    apply spec_bind (Pₘ := fun c : Usize => 0 < c.val ∧ c.val ≤ 64 ∧ k.val + c.val ≤ x.val.length)
    · split
      · step as ⟨c, hc⟩
        scalar_tac
      · rw [spec_ok]; scalar_tac
    rintro c ⟨c0, c1, c2⟩
    have far := (len h7).2
    have wc : w.val * c.val ≤ w.val * (x.val.length - k.val) := Nat.mul_le_mul_left _ (by omega)
    have wc0 : 0 < w.val * c.val := Nat.mul_pos w0 c0
    step as ⟨i3, hi3⟩
    step with pads_next_spec W i i3 h1 hi (by rw [Function.update_self]; omega) as ⟨b, s', hb, hs⟩
    rw [Function.update_self, hi3] at hb hs
    rw [Function.update_idem] at hs
    have := y.property
    step as ⟨i4, hi4⟩
    step as ⟨s1, back, g1, g2, g3⟩
    have l1' : s1.val.length = c.val := by simp only [Slice.length] at g2; omega
    have rd : ∀ u < c.val, (s1.val[u]!).val = (x.val[k.val + u]!).val := fun u hu => by
      have := h6 (k.val + u) (by omega)
      rw [if_neg (by omega)] at this
      rw [← this, g1]; simp_lists
    step with hf b s1 a (by omega) (l1' ▸ hb) (fun u hu => by rw [rd u (by omega)]; exact hx' _ (by omega)) as ⟨i5, s2, f1, f2⟩
    obtain ⟨f2, f3⟩ := f2
    rw [l1'] at f1 f2 f3
    obtain ⟨l'', m1, m2⟩ := pass h7 c.val (by omega)
    have kl := good_le m (fun k => val (a + w.val * k)) c.val
    generalize good m (fun k => val (a + w.val * k)) c.val = K at *
    step as ⟨a1, ha1⟩
    refine .inl ⟨_, _, rfl, ?_, a + w.val * c.val, l1 ++ K, l'', rfl, hs, by dsimp only; omega, by rw [h3, m1, List.append_assoc],
      by dsimp only; rw [List.length_append]; omega, ⟨by dsimp only; rw [g3, ← h5]; simp, fun u hu => ?_⟩, ?_⟩
    · omega
    · dsimp only
      rw [show (back s2).val = y.val.setSlice! k.val s2.val by rw [g3]; simp [alloc.vec.Vec.setSlice!]; rfl]
      by_cases c3 : k.val ≤ u ∧ u < k.val + c.val
      · obtain ⟨d, rfl⟩ : ∃ d, u = k.val + d := ⟨u - k.val, by omega⟩
        have e1 : (y.val.setSlice! k.val s2.val)[k.val + d]! = s2.val[d]! := by simp_lists
        rw [e1, f3 d (by omega), rd d (by omega)]
        by_cases c4 : d < i5.val
        · have e2 : l[k.val + d]! = K[d]! := by
            rw [h3, m1, ← h4]
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left (show d < K.length by omega)]
          rw [if_pos c4, if_pos (by omega), e2]
        · rw [if_neg c4, if_neg (by omega)]
      · have e1 : (y.val.setSlice! k.val s2.val)[u]! = y.val[u]! := by
          rcases Nat.lt_or_ge u k.val with c4 | c4
          · simp_lists
          · have : k.val + s2.val.length ≤ u := by omega
            simp_lists
        rw [e1, h6 u hu]
        exact if_congr (by omega) rfl rfl
    · dsimp only
      rwa [ha1, ← Nat.sub_sub, f1]
  · rename_i ha
    have ha : k.val = x.val.length := by scalar_tac
    rw [ha, Nat.sub_self] at h7
    have ll := (len e).1
    refine (spec_ok _).2 (.inr ⟨_, rfl, ?_, m0 h7 ▸ h1⟩)
    refine List.ext_getElem (by simp [moved, h5, ll]) fun u u1 u2 => ?_
    have hu : u < x.val.length := by simpa [h5] using u1
    have := h6 u hu
    rw [if_pos (by omega), getElem!_pos y.val u (by omega), getElem!_pos x.val u hu, getElem!_pos l u (by omega)] at this
    simpa [nats, moved, shift] using this

end Pads
end Refine.SeedEngine.Proof
