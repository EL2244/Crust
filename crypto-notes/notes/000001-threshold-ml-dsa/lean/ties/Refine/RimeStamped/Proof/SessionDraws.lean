import Refine.RimeStamped.Proof.SessionLinks
/-! # once.rs: the draws of a commitment -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess
omit X in
theorem clone_poly (a : Poly) : (core.clone.CloneArray 256#usize core.clone.CloneI32).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 a fun _ _ => rfl)
  exact e
omit X in
theorem coef_set (v : List Poly) (l : ℕ) (hl : l < v.length) (z : Poly) (k : ℕ) :
    coef (v.set l z) k = if k / 256 = l then co1 z (k % 256) else coef v k := by
  unfold coef
  split_ifs with c
  · rw [c, getElem!_pos _ _ (by simpa using hl), List.getElem_set_self]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD]
omit X in
theorem shift_spec (bits : U32) (hb : bits.val < 32) (w : Slice Poly) (hl : w.val.length ≤ 8) : once.shift bits w
    ⦃ r => r.val.length = w.val.length ∧ ∀ i < 256 * w.val.length, coef r.val i = coef w.val i / 2 ^ bits.val ⦄ := by
  have := big
  unfold once.shift once.shift_loop
  step as ⟨n, hn⟩
  have hn' : n.val = 256 * w.val.length := by simpa using hn
  refine index_loop _ (fun m (r : Slice Poly) => r.val.length = w.val.length ∧
    ∀ i < 256 * w.val.length, coef r.val i = if i < m then coef w.val i / 2 ^ bits.val else coef w.val i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' r hm e ⟨h1, h2⟩
    unfold once.shift_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨p, hp⟩
    step as ⟨u, hu⟩
    refine spec_bind (IScalar.ShiftRight_spec _ _ (by simpa using hb)) fun v ⟨hv, _⟩ => ?_
    step as ⟨p', back, hp', hback⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hback, h1], fun k hk => ?_⟩
    have old := h2 m.val (by omega)
    rw [if_neg (lt_irrefl _)] at old
    by_cases c : k = m.val
    · subst c
      rw [if_pos (by omega), ← old]
      rw [hback, Slice.set_val_eq, coef_set _ _ (by omega), if_pos hi.symm, coef, ← hi, ← hj, getElem!_pos r.val _ (by omega), ← hp, co1, co1,
        getElem!_pos p.val _ (by scalar_tac), ← hu, hz, Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hv,
        Int.shiftRight_eq_div_pow]; norm_cast
    · rw [show (if k < m.val + 1 then _ else _) = (if k < m.val then coef w.val k / 2 ^ bits.val else coef w.val k) from if_congr (by omega) rfl rfl, ← h2 k hk,
        hback, Slice.set_val_eq, coef_set _ _ (by omega)]
      split_ifs with d
      · rw [coef, d, getElem!_pos r.val _ (by omega), ← hp', hz, co1, co1, Array.set_val_eq, List.getElem!_eq_getElem?_getD,
          List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
      · rfl
  · rintro it it' r e ⟨h1, h2⟩
    unfold once.shift_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => by rw [h2 i hi, if_pos (by omega)]⟩
theorem draw_spec (hX : Computes φ O) (h : Ready O x g a) (tk : Array U8 64#usize) (index : Usize) (j : Fin ρ.slots)
    (hj : index.val = Joined.label ρ j) (hi : index.val < 2 ^ 16) {s : gauss.Shape}
    (hs' : Refine.Gauss.IsShape s ((ρ.width j).1, 1) ((ρ.width j).2, 1) 7 8) : once.Signer.draw x tk index s
    ⦃ r => r.2 = (drawAt O a (dig tk) j).isSome ∧ IsPair (2 ^ 21) r.1 ((drawAt O a (dig tk) j).getD 0) ⦄ := by
  have := big
  unfold once.Signer.draw
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "nonce" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, _⟩ => ?_
  refine spec_bind (public_frame hX a2 _) fun lab e => ?_
  rw [to_slice_val, ← dig_bytes tk, show (UScalar.cast .U16 index).val = index.val by scalar_tac, hj] at e
  have e' : dig lab = hs O (.nonce (dig tk) j) := dig_of e
  refine spec_mono (gaussian_spec hX h.keyed.row.level hs' _ _ lab) ?_
  rintro ⟨y, good⟩ ⟨g1, g2⟩
  rw [h.root, e', show frame.NONCE.val = 2 by unfold frame.NONCE; rfl] at g1 g2
  exact ⟨g1, g2⟩
omit X in
theorem put_image_spec (h : Ready O x g a) (y : arith.Pair) {B : ℕ} {Y : Pair} (hy : IsPair B y Y) (hB : B < 2 ^ 30) (low : U32) {r : ℕ}
    (hr : low.val = r) (hr' : r ≤ 13) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 20) : once.Signer.put_image x y low out
    ⦃ o => bytes o.val = bytes out.val ++ bitPack (23 - r) fun i => (encode r (image g.A Y) i).val ⦄ := by
  have := big
  subst hr
  unfold once.Signer.put_image
  refine spec_bind (image_spec _ h.keyed.matrix y hy hB) fun w hw => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (shift_spec low (by omega) w.slice (by show w.val.length ≤ 8; rw [hw.1])) fun s ⟨s1, s2⟩ => ?_
  have l8 : s.val.length = 8 := s1.trans hw.1
  step as ⟨i, hi⟩
  have hi' : i.val = 23 - low.val := by scalar_tac
  refine spec_mono (pack_put_spec out _ i (by omega) (by simp [l8]; omega)) fun o e => ?_
  have l8' : (alloc.vec.Vec.deref ⟨s⟩ : Slice Poly).length = 8 := by simpa using l8
  rw [hi'] at e
  generalize (alloc.vec.Vec.deref ⟨s⟩ : Slice Poly).length = n at l8' e
  subst l8'
  rw [e]
  refine congrArg (bytes out.val ++ bitPack _ ·) (funext fun k => ?_)
  have := k.isLt
  rw [deref_val, vec_mk_val, s2 k (by show _ < 256 * w.val.length; rw [hw.1]; omega), show w.slice.val = w.val from rfl, vq_val hw k, encode,
    Fin.val_ofNat]
  norm_cast
attribute [local irreducible] drawAt bitPack image encode AreColumns
/-- The draws with zero in place of a failed one. -/
def bodyOf (v : Fin ρ.slots → Option Pair) : Body ρ := ⟨fun k => (v ((k.castAdd _).castAdd _)).getD 0,
  fun k => (v ((k.natAdd _).castAdd _)).getD 0, fun a => (v (a.natAdd _)).getD 0⟩
/-- The high parts of the first m values. -/
def topsTo {r K : ℕ} (v : Fin K → Mldsa87.Bound r) (m : ℕ) : Bytes :=
  ((List.ofFn v).take m).flatMap fun v => bitPack (23 - r) fun i => (v i).val
omit X in
theorem topsTo_succ {r K : ℕ} (v : Fin K → Mldsa87.Bound r) (k : Fin K) :
    topsTo v (k.val + 1) = topsTo v k ++ bitPack (23 - r) fun i => (v k i).val := by
  rw [topsTo, List.take_add_one, List.getElem?_eq_getElem (by simp), List.flatMap_append, List.getElem_ofFn]; simp [topsTo]
omit X in
theorem topsTo_all {r K : ℕ} (v : Fin K → Mldsa87.Bound r) : topsTo v K = Joined.tops v := by
  rw [topsTo, List.take_of_length_le (by simp)]; rfl
omit X in
theorem small_sum {p q : List Poly} (hp : In (-(2 ^ 21 : ℕ)) ((2 ^ 21 : ℕ) + 1) p) (hq : In (-(2 ^ 21 : ℕ)) ((2 ^ 21 : ℕ) + 1) q) (l : p.length = q.length)
    (i) (hi : i < 256 * q.length) : |1 * coef p i| < 2 ^ 31 ∧ |coef q i + 1 * coef p i| ≤ (2 ^ 22 : ℕ) := by
  have := MaskedForm.Tie.Sess.In.coef hp (i := i) (by omega); have := MaskedForm.Tie.Sess.In.coef hq hi
  simp only [abs_lt, abs_le]; push_cast at *; omega
omit X in
theorem add_part {n : ℕ} (p q : alloc.vec.Vec Poly) (hp : In (-(2 ^ 21 : ℕ)) ((2 ^ 21 : ℕ) + 1) p.val) (hq : In (-(2 ^ 21 : ℕ)) ((2 ^ 21 : ℕ) + 1) q.val)
    (lp : p.val.length = n) (lq : q.val.length = n) : arith.add_times 1#i32 p.deref q.slice
    ⦃ w => w.val.length = n ∧ In (-(2 ^ 22 : ℕ)) ((2 ^ 22 : ℕ) + 1) w.val ∧ vz n w.val = vz n p.val + vz n q.val ⦄ := by
  refine spec_mono (add_times_spec 1#i32 _ q.slice (by show _ = q.val.length; rw [Slice.length, deref_val, lp, lq]) fun i hi => ?_) fun w ⟨l, v⟩ => ?_
  · have := small_sum hp hq (lp.trans lq.symm) i hi
    rw [deref_val, show q.slice.val = q.val from rfl, show (1#i32).val = 1 from rfl]
    exact ⟨this.1, this.2.trans_lt (by norm_num)⟩
  rw [deref_val, show q.slice.val = q.val from rfl, show (1#i32).val = 1 from rfl] at v
  have m : w.val.length = n := l.trans lq
  have u (i) (hi : i < 256 * n) : coef w.val i = coef q.val i + 1 * coef p.val i := v i (by show _ < 256 * q.val.length; rw [lq]; exact hi)
  refine ⟨m, in_of_abs fun i hi => ?_, funext fun i => (u i (by have := i.isLt; omega)).trans (by simp [vz, add_comm])⟩
  rw [m] at hi; rw [u i hi]; exact (small_sum hp hq (lp.trans lq.symm) i (by rw [lq]; exact hi)).2
set_option maxRecDepth 20000 in
theorem put_nonce_spec (hX : Computes φ O) (h : Ready O x g a) (k : Usize) (hk : k.val < ρ.K) (t : once.Token) (out : alloc.vec.Vec U8)
    (ho : out.val.length ≤ 2 ^ 19) : let v := drawAt O a (dig t.tk); let b := bodyOf v
    AreCores k.val t.cores.val b.x → AreSums k.val t.sums.val (fun j => (b.x j).1 + (b.g j).1) → once.Signer.put_nonce x k t out ⦃ r =>
      r.1 = ((v ((Fin.castAdd _ ⟨k.val, hk⟩).castAdd _)).isSome && (v ((Fin.natAdd _ ⟨k.val, hk⟩).castAdd _)).isSome) ∧
      (∃ c s, r.2.1 = { t with cores := c, sums := s } ∧ AreCores (k.val + 1) c.val b.x ∧
        AreSums (k.val + 1) s.val fun j => (b.x j).1 + (b.g j).1) ∧
      bytes r.2.2.val = bytes out.val ++ bitPack (23 - 13) fun i => ((shown g.A b).1 ⟨k.val, hk⟩ i).val ⦄ := by
  intro v b hc hs'
  have := big; have := sizes ρ h.keyed.row.mem
  obtain ⟨s0, e0, n0⟩ := h.keyed.nonce
  obtain ⟨s1, s2, e1, n1, -⟩ := h.keyed.wide
  unfold once.Signer.put_nonce
  step as ⟨u, hu⟩
  obtain rfl : u = s0 := by simpa [e0] using hu
  refine spec_bind (draw_spec hX h t.tk k ((Fin.castAdd _ ⟨k.val, hk⟩).castAdd _) (by simp [Joined.label, hk]) (by omega)
    (by simpa [Row.width, hk] using n0)) ?_
  rintro ⟨core, one⟩ ⟨c1, c2⟩
  dsimp only at c1 c2 ⊢
  step as ⟨i, hi⟩
  step as ⟨u, hu⟩
  obtain rfl : u = s1 := by simpa [e1] using hu
  refine spec_bind (draw_spec hX h t.tk i ((Fin.natAdd _ ⟨k.val, hk⟩).castAdd _) (by simp [Joined.label, hk, hi]) (by omega)
    (by simpa [Row.width, hk] using n1)) ?_
  rintro ⟨free, two⟩ ⟨f1, f2⟩
  dsimp only at f1 f2 ⊢
  replace c2 : IsPair (2 ^ 21) core (b.x ⟨k.val, hk⟩) := c2
  replace f2 : IsPair (2 ^ 21) free (b.g ⟨k.val, hk⟩) := f2
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (add_part _ _ c2.2.2.1 f2.2.2.1 c2.1.1 f2.1.1) fun w1 ⟨m1, b1, v1⟩ => ?_
  refine spec_bind (add_part _ _ c2.2.2.2 f2.2.2.2 c2.1.2 f2.1.2) fun w2 ⟨m2, b2, v2⟩ => ?_
  have sum : IsPair (2 ^ 22) ⟨⟨w1⟩, ⟨w2⟩⟩ (b.x ⟨k.val, hk⟩ + b.g ⟨k.val, hk⟩) :=
    ⟨⟨m1, m2⟩, by rw [← c2.2.1, ← f2.2.1]; exact Prod.ext v1 v2, b1, b2⟩
  refine spec_bind (put_image_spec h _ sum (by norm_num) 13#u32 (r := 13) rfl le_rfl out (by omega)) fun o eo => ?_
  refine spec_bind (extend_spec' _ (fun _ => clone_poly _) _ _ (by simp [hs'.1, m1]; omega)) fun s es => ?_
  have lc := hc.1
  step as ⟨c, ec⟩
  refine ⟨by rw [c1, f1], ⟨c, s, rfl, ⟨by simp [ec, lc], fun j hj => ?_⟩, by simp [es, hs'.1, m1]; ring, ?_, fun j hj i => ?_⟩, eo⟩
  · rw [ec]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with d | d
    · rw [List.getElem?_append_left (by omega)]; exact hc.2 j d
    · obtain rfl : j = ⟨k.val, hk⟩ := Fin.ext d
      exact ⟨core, by simp [lc], c2⟩
  · rw [es]; intro p hp
    rcases List.mem_append.1 hp with d | d
    exacts [hs'.2.1 p d, by exact_mod_cast sum.2.2.1 p (by simpa using d)]
  · have := i.isLt
    rw [es, coef_append, hs'.1]
    split_ifs with d
    · exact hs'.2.2 j (by omega) i
    · obtain rfl : j = ⟨k.val, hk⟩ := Fin.ext (by dsimp only; omega)
      rw [show 1792 * k.val + i.val - 256 * (7 * k.val) = i by omega]
      have := congrFun v1 i
      rw [show vz 7 core.one.val = _ from congrArg Prod.fst c2.2.1, show vz 7 free.one.val = _ from congrArg Prod.fst f2.2.1] at this
      rw [deref_val]; exact this
set_option maxRecDepth 20000 in
theorem put_column_spec (hX : Computes φ O) (h : Ready O x g a) (k : Usize) (hk : k.val < ρ.m) (t : once.Token) (out : alloc.vec.Vec U8)
    (ho : out.val.length ≤ 2 ^ 19) : let v := drawAt O a (dig t.tk); let b := bodyOf v
    AreColumns 7 k.val t.columns.val (fun j => modq (b.r j).1) → once.Signer.put_column x k t out ⦃ r =>
      r.1 = (v (Fin.natAdd _ ⟨k.val, hk⟩)).isSome ∧ (∃ c, r.2.1 = { t with columns := c } ∧ AreColumns 7 (k.val + 1) c.val fun j => modq (b.r j).1) ∧
      bytes r.2.2.val = bytes out.val ++ bitPack (23 - ρ.nu) fun i => ((shown g.A b).2 ⟨k.val, hk⟩ i).val ⦄ := by
  intro v b hc
  have := big; have := sizes ρ h.keyed.row.mem
  obtain ⟨s1, s2, e1, -, n2⟩ := h.keyed.wide
  unfold once.Signer.put_column
  step as ⟨i, hi⟩
  step as ⟨u, hu⟩
  obtain rfl : u = s2 := by simpa [e1] using hu
  refine spec_bind (draw_spec hX h t.tk i (Fin.natAdd _ ⟨k.val, hk⟩) (by simp [Joined.label, hi]; omega) (by omega)
    (by rw [Row.width, if_neg (by simp; omega), if_neg (by simp)]; exact n2)) ?_
  rintro ⟨col, good⟩ ⟨c1, c2⟩
  dsimp only at c1 c2 ⊢
  replace c2 : IsPair (2 ^ 21) col (b.r ⟨k.val, hk⟩) := c2
  refine spec_bind (put_image_spec h _ c2 (by norm_num) 5#u32 (r := ρ.nu) (by simp; omega) (by omega) out (by omega)) fun o eo => ?_
  refine spec_bind (put_transforms_spec (n := 7) (by norm_num) (by omega) _ t.columns (v := fun j => modq (b.r j).1) ⟨k.val, hk⟩ hc (by simpa using c2.1.1)
    (by rw [deref_val, ← c2.2.1]; rfl)) fun c ec => (spec_ok _).2 ⟨c1, ⟨c, rfl, ec⟩, eo⟩
set_option maxRecDepth 20000 in
theorem put_draws_spec (hX : Computes φ O) (h : Ready O x g a) (t : once.Token) (h1 : t.cores.val = []) (h2 : t.sums.val = [])
    (h3 : t.columns.val = []) (out : alloc.vec.Vec U8) (ho : out.val.length = 64) : let v := drawAt O a (dig t.tk); let b := bodyOf v
    once.Signer.put_draws x t out ⦃ r => (r.1 = true ↔ ∀ j, (v j).isSome) ∧ bytes r.2.2.val = bytes out.val ++ totalBytes (shown g.A b) ∧
      ∃ c s w, r.2.1 = { t with cores := c, sums := s, columns := w } ∧ AreCores ρ.K c.val b.x ∧
        AreSums ρ.K s.val (fun j => (b.x j).1 + (b.g j).1) ∧ AreColumns 7 ρ.m w.val fun j => modq (b.r j).1 ⦄ := by
  intro v b
  have := big; have := sizes ρ h.keyed.row.mem; have hK := h.keyed.row.attempts; have hm := bases_length h.keyed.row
  unfold once.Signer.put_draws once.Signer.put_draws_loop0 once.Signer.put_draws_loop1
  let I (m : ℕ) (s : once.Token × alloc.vec.Vec U8 × Bool) : Prop :=
    (s.2.2 = true ↔ ∀ k : Fin ρ.K, k.val < m → (v ((k.castAdd _).castAdd _)).isSome ∧ (v ((k.natAdd _).castAdd _)).isSome) ∧
    s.2.1.val.length = 64 + 2560 * m ∧ bytes s.2.1.val = bytes out.val ++ topsTo (shown g.A b).1 m ∧
    ∃ c s', s.1 = { t with cores := c, sums := s' } ∧ AreCores m c.val b.x ∧ AreSums m s'.val fun j => (b.x j).1 + (b.g j).1
  refine spec_bind (index_loop _ I (I ρ.K) _ _ _ (by simp) ⟨by simp, by simpa using ho, by simp [topsTo], _, _, rfl,
    ⟨by simp [h1], by simp⟩, by simp [h2], by simp [h2, In], by simp⟩ ?_ ?_) ?_
  · rintro m it it' ⟨t', o, good⟩ hm' e ⟨i1, i2, i3, c, s, rfl, i4, i5⟩
    have lt : m.val < ρ.K := by omega
    dsimp only at i1 i2 i3
    unfold once.Signer.put_draws_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (put_nonce_spec hX h m lt { t with cores := c, sums := s } o (by omega) i4 i5) ?_
    rintro ⟨b2, t2, o2⟩ ⟨j1, ⟨c2, s2, rfl, j2, j3⟩, j4⟩
    dsimp only at j1 j4 ⊢
    step as ⟨g1, e1⟩
    refine ⟨_, rfl, ?_, ?_, ?_, _, _, rfl, j2, j3⟩
    · dsimp only
      rw [e1, Bool.and_eq_true, i1, j1, Bool.and_eq_true]
      refine ⟨fun ⟨u, w⟩ k hk => ?_, fun u => ⟨fun k hk => u k (by omega), u ⟨m.val, lt⟩ (by simp)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with d | d
      · exact u k d
      · obtain rfl : k = ⟨m.val, lt⟩ := Fin.ext d
        exact w
    · have := of_bytes j4; rw [List.length_append, bitPack_length] at this; simp at this ⊢; omega
    · dsimp only; rw [j4, i3, topsTo_succ _ ⟨m.val, lt⟩, List.append_assoc]
  · rintro it it' ⟨t', o, good⟩ e hI
    unfold once.Signer.put_draws_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hK ▸ hI⟩
  rintro ⟨t', o, good⟩ ⟨i1, i2, i3, c, s, rfl, i4, i5⟩
  dsimp only at i1 i2 i3 ⊢
  refine index_loop _ (fun m (z : once.Token × alloc.vec.Vec U8 × Bool) =>
    (z.2.2 = true ↔ good = true ∧ ∀ k : Fin ρ.m, k.val < m → (v (k.natAdd _)).isSome) ∧ z.2.1.val.length = 64 + 2560 * ρ.K + 4608 * m ∧
    bytes z.2.1.val = bytes o.val ++ topsTo (shown g.A b).2 m ∧
    ∃ w, z.1 = { t with cores := c, sums := s, columns := w } ∧ AreColumns 7 m w.val fun j => modq (b.r j).1) _ _ _ _ (by simp)
    ⟨by simp, by simpa using i2, by simp [topsTo], _, rfl, by unfold AreColumns; simp [h3]⟩ ?_ ?_
  · rintro m it it' ⟨t', o', good'⟩ hm' e ⟨j1, j2, j3, w, rfl, j4⟩
    have lt : m.val < ρ.m := by simpa [hm] using hm'
    dsimp only at j1 j2 j3
    unfold once.Signer.put_draws_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (put_column_spec hX h m lt { t with cores := c, sums := s, columns := w } o' (by omega) j4) ?_
    rintro ⟨b2, t2, o2⟩ ⟨k1, ⟨w2, rfl, k2⟩, k3⟩
    dsimp only at k1 k3 ⊢
    step as ⟨g1, e1⟩
    refine ⟨_, rfl, ?_, ?_, ?_, _, rfl, k2⟩
    · dsimp only
      rw [e1, Bool.and_eq_true, j1, k1, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨u, w⟩ k hk => ?_, fun u => ⟨fun k hk => u k (by omega), u ⟨m.val, lt⟩ (by simp)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with d | d
      · exact u k d
      · obtain rfl : k = ⟨m.val, lt⟩ := Fin.ext d
        exact w
    · have := of_bytes k3
      have nu : ρ.nu = 5 := by omega
      rw [List.length_append, bitPack_length, nu] at this; simp at this ⊢; omega
    · dsimp only; rw [k3, j3, topsTo_succ _ ⟨m.val, lt⟩, List.append_assoc]
  · rintro it it' ⟨t', o', good'⟩ e ⟨j1, j2, j3, w, rfl, j4⟩
    unfold once.Signer.put_draws_loop1.body
    simp only [e, bind_tc_ok]
    have hl : x.g.row.bases.len.val = ρ.m := by simpa using hm
    rw [hl] at j1 j3 j4
    refine (spec_ok _).2 ⟨_, rfl, j1.trans ?_, by rw [j3, i3, topsTo_all, topsTo_all, totalBytes, List.append_assoc], c, s, w, rfl, i4, i5, j4⟩
    rw [i1]
    refine ⟨fun ⟨u, w⟩ j => ?_, fun u => ⟨fun k _ => ⟨u _, u _⟩, fun k _ => u _⟩⟩
    refine Fin.addCases (fun j => Fin.addCases (fun j => (u j j.isLt).1) (fun j => (u j j.isLt).2) j) (fun j => w j j.isLt) j
end Sess
end Rime.Mldsa87.StampedTie
