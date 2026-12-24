import Refine.Frazil.Proof.Joined.Depth.Scripts
import Refine.Frazil.Statement.Levers
/-! # The cost and the rounds of shared coins -/
noncomputable section
namespace Refine.Frazil.Joined.Depth
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.Frazil.Tables
open frazil.tables (Value Table)
open frazil.tables.levers (Deeper)

/-- Wires and public vectors are read as the rounds after which they stand. -/
def wdepth : Wide Id ℕ ℕ := { depth with join := fun l => most (l.map (·.1)), «open» := fun x => x + 1, times := fun (x e : ℕ) => (max x e : ℕ) }
/-- The laws for wires of up to M lanes. R k and Q k read wires and public vectors of k lanes. -/
structure Lanes {C B P : Type} (o : Wide (StateT C Result) B P) (S : C → ℕ → Prop) (Ext : C → C → Prop) (R : ℕ → C → B → ℕ → Prop)
    (Q : ℕ → C → P → ℕ → Prop) (M N D : ℕ) : Prop where
  law : ∀ k, 0 < k → k ≤ M → Law o.toOps S Ext (R k) (fun _ _ => True) N D
  shown : ∀ {k c c' e r}, Ext c c' → Q k c e r → Q k c' e r
  join : ∀ {k c n l} {s : List (ℕ × ℕ × ℕ)}, S c n → n + 2 ≤ N → 0 < k → k ≤ M → l.length ≤ 64 → (l.map (·.2.2)).sum = k →
    List.Forall₂ (fun x y => ∃ j ≤ M, R j c x.1 y.1 ∧ x.2.1 + x.2.2 ≤ j) l s → Tr S Ext (o.join l) c (n + 2) fun c' b => R k c' b (wdepth.join s)
  opens : ∀ {k c n x r}, S c n → n + 5 ≤ N → 0 < k → k ≤ M → R k c x r → r + 1 ≤ D → Tr S Ext (o.open x) c (n + 5) fun c' e => Q k c' e (r + 1)
  times : ∀ {k c n x r e u}, S c n → n + 1 ≤ N → 0 < k → k ≤ M → R k c x r → Q k c e u → Tr S Ext (o.times x e) c (n + 1) fun c' b => R k c' b (max r u)

variable {C B P : Type} [Inhabited B] {o : Wide (StateT C Result) B P} {S : C → ℕ → Prop} {Ext : C → C → Prop} {R : ℕ → C → B → ℕ → Prop}
  {Q : ℕ → C → P → ℕ → Prop} {N D ρ g : ℕ} (H : Lanes o S Ext R Q (64 * g) N D) (g0 : 0 < g) {c : C} {m : ℕ} (h : S c m)
/-- The lanes of d_i and n_i. -/
abbrev runs (g i : ℕ) : ℕ := g * min (i + 1) 5
theorem runs_le (g i : ℕ) (g0 : 0 < g) : 0 < runs g i ∧ g ≤ runs g i ∧ runs g i ≤ 64 * g := by
  have : 1 ≤ min (i + 1) 5 ∧ min (i + 1) 5 ≤ 5 := by omega
  unfold runs; generalize min (i + 1) 5 = a at *
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem join_le {s : List (ℕ × ℕ × ℕ)} (h : ∀ y ∈ s, y.1 ≤ ρ) : Id.run (wdepth.join s) ≤ ρ := most_upto fun _ hx =>
  let ⟨y, a, e⟩ := List.mem_map.1 hx; e ▸ h y a
theorem join_rep {n a : ℕ} {x} (h : a ≤ ρ) : Id.run (wdepth.join (List.replicate n (a, x))) ≤ ρ := join_le fun _ hy => List.eq_of_mem_replicate hy ▸ h
theorem rep_rel {α β : Type} {Z : α → β → Prop} {a b} (h : Z a b) : ∀ n, List.Forall₂ Z (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (rep_rel h n)
theorem rep_sum {B : Type} (n : ℕ) (x : B × ℕ × ℕ) : ((List.replicate n x).map (·.2.2)).sum = n * x.2.2 := by rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
theorem snoc_at {Z : ℕ → B → ℕ → Prop} {l : List B} {s : List ℕ} {i x y} (l1 : l.length = i) (l2 : s.length = i) (a : ∀ j < i, Z j l[j]! s[j]!) (b : Z i x y) :
    ∀ j < i + 1, Z j (l ++ [x])[j]! (s ++ [y])[j]! := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · simpa [List.getElem?_append_left, l1, l2, hj, getElem!_def] using a j hj
  · subst l1; simpa [← l2, getElem!_def] using b
include H g0 h

omit [Inhabited B] in
theorem counted_tr {zero n d z a b} (i : ℕ) (hm : m + 6 ≤ N) (hz : R g c zero z) (hn : R (runs g i) c n a) (hd : R (runs g i) c d b)
    (u : z ≤ ρ ∧ a ≤ ρ ∧ b ≤ ρ) : Tr S Ext (counted o g zero n d i) c (m + 6) fun c' y =>
      R (runs g (i + 1)) c' y (counted wdepth 0 z a b i) ∧ Id.run (counted wdepth 0 z a b i) ≤ ρ := by
  obtain ⟨r0, r1, r2⟩ := runs_le g i g0
  obtain ⟨s0, -, s2⟩ := runs_le g (i + 1) g0
  have L := H.law _ r0 r2
  have L' := H.law _ s0 s2
  have Lg := H.law g g0 (by omega)
  have tail {c1 low v m1} (u1 : S c1 m1) (hm1 : m1 + 3 ≤ m + 6) (e : Ext c c1) (p : R (runs g (i + 1)) c1 low v) (hv : v ≤ ρ) :
      Tr S Ext (o.join [(zero, 0, g), (d, 0, g * min (i + 1) 4)] >>= fun y => o.sum [low, y] false) c1 (m + 6) fun c' y =>
        R (runs g (i + 1)) c' y (most [v, most [z, b]]) ∧ most [v, most [z, b]] ≤ ρ :=
    L.bind (H.join (s := [(z, 0, 0), (b, 0, 0)]) u1 (by omega) s0 s2 (by simp) (by simp only [runs, List.map, List.sum_cons, List.sum_nil]; rw [show min (i + 1 + 1) 5 = min (i + 1) 4 + 1 by omega]; ring)
      (.cons ⟨g, by omega, Lg.lasts e hz, by simp⟩ (.cons ⟨_, r2, L.lasts e hd, by simpa using Nat.mul_le_mul_left g (by omega)⟩ .nil))) fun c2 y u2 e2 q =>
      L.weak (L'.sum_tr false u2 (by omega) (by simp) (by simp) (.cons (L'.lasts e2 p) (.cons q .nil))) (by omega) fun _ _ _ t =>
        ⟨t, most_upto (upto_two hv (most_upto (upto_two u.1 u.2.2)))⟩
  unfold counted
  refine L.bind (L.sum_tr false h (by omega) (by simp) (by simp) (.cons hn (.cons hd .nil))) fun c1 stay u1 e1 p1 => ?_
  have st : most [a, b] ≤ ρ := most_upto (upto_two u.2.1 u.2.2)
  by_cases c4 : i < 4
  · simp only [if_pos c4]
    exact L.bind (H.join (s := [(most [a, b], 0, 0), (z, 0, 0)]) u1 (by omega) s0 s2 (by simp) (by simp only [runs, List.map, List.sum_cons, List.sum_nil]; rw [show min (i + 1 + 1) 5 = i + 1 + 1 by omega]; ring)
      (.cons ⟨_, r2, p1, by simp only [runs]; rw [show min (i + 1) 5 = i + 1 by omega]; simp⟩ (.cons ⟨g, by omega, Lg.lasts e1 hz, by simp⟩ .nil)))
      fun c2 low u2 e2 p2 => tail u2 (by omega) (L.trans e1 e2) p2 (most_upto (upto_two st u.1))
  · simp only [if_neg c4, pure_bind]
    exact tail u1 (by omega) e1 (by rwa [runs, show min (i + 1 + 1) 5 = min (i + 1) 5 by omega]) st

theorem counter_tr {deep r} (hm : m + 830 ≤ N) (hd : R (64 * g) c deep r) (u : r ≤ ρ) (hD : ρ + 63 ≤ D) :
    Tr S Ext (counter o g deep) c (m + 830) fun c' y => (∀ i < 64, R (runs g i) c' y.1[i]! (counter wdepth 0 r).1[i]!) ∧
      R g c' y.2 (counter wdepth 0 r).2 ∧ Upto (ρ + 63) (counter wdepth 0 r).1 ∧ (counter wdepth 0 r).2 ≤ ρ := by
  have L := H.law g g0 (by omega)
  have LM := H.law (64 * g) (by omega) le_rfl
  have one : runs g 0 = g := Nat.mul_one g
  have f1 : most [r] ≤ ρ := most_upto (by simpa [Upto] using u)
  have f2 : most [most [r], most [r]] ≤ ρ := most_upto (upto_two f1 f1)
  obtain ⟨z, hz⟩ : ∃ z, z = 63 := ⟨_, rfl⟩
  unfold counter
  rw [show List.range' 1 63 = List.range' 1 z from hz ▸ rfl]
  refine L.bind (H.join (s := [(r, 0, 0)]) h (by omega) g0 (by omega) (by simp) (by simp) (.cons ⟨_, le_rfl, hd, by simp; omega⟩ .nil)) fun c1 first u1 e1 p1 => ?_
  refine L.bind (L.sum_tr false u1 (by omega) (by simp) (by simp) (.cons p1 (.cons p1 .nil))) fun c2 zero u2 e2 p2 => ?_
  refine L.bind (L.sum_tr true u2 (by omega) (by simp) (by simp) (.cons (L.lasts e2 p1) (.cons (L.lasts e2 p1) .nil))) fun c3 un u3 e3 p3 => ?_
  refine L.bind (counted_tr H g0 u3 0 (by omega) (L.lasts e3 p2) (one.symm ▸ p3) (one.symm ▸ L.lasts (L.trans e2 e3) p1) ⟨f2, f2, f1⟩) fun c4 n u4 e4 p4 => ?_
  refine L.bind (L.fold _ _ (fun i c' (s : List B × B) (t : List ℕ × ℕ) => (s.1.length = i ∧ t.1.length = i) ∧ (∀ j < i, R (runs g j) c' s.1[j]! t.1[j]!) ∧
      R (runs g i) c' s.2 t.2 ∧ Upto (ρ + (i - 1)) t.1 ∧ t.2 ≤ ρ + (i - 1)) 13 z 1 c4 _ _ _ u4 (by omega)
    ⟨⟨rfl, rfl⟩, fun j hj => ?_, p4.1, fun x hx => List.mem_singleton.1 hx ▸ f1, p4.2⟩ ?_) fun c5 y u5 e5 p5 =>
      L.ret u5 (by omega) ⟨fun i hi => p5.2.1 i (by omega), L.lasts (L.trans e3 (L.trans e4 e5)) p2, upto_mono p5.2.2.2.1 (by omega), f2⟩
  · obtain rfl : j = 0 := by omega
    exact one.symm ▸ L.lasts (L.trans e2 (L.trans e3 e4)) p1
  intro i c' m' s t i1 i2 e hs hm' ⟨⟨l1, l2⟩, a, b, v, w⟩
  obtain ⟨r0, -, r2⟩ := runs_le g i g0
  have Li := H.law _ r0 r2
  have e0 := L.trans (L.trans e1 (L.trans e2 (L.trans e3 e4))) e
  refine L.bind (H.join (s := List.replicate (min (i + 1) 5) (r, 0 * i, 0)) hs (by omega) r0 r2 (by rw [List.length_replicate]; omega)
    ((rep_sum ..).trans (Nat.mul_comm ..)) (rep_rel ⟨_, le_rfl, LM.lasts e0 hd, by show g * i + g ≤ 64 * g; nlinarith⟩ _)) fun c6 x u6 e6 p6 => ?_
  have zz := pair_upto (r := ρ + (i - 1)) (join_rep (n := min (i + 1) 5) (x := (0 * i, 0)) (u.trans (Nat.le_add_right ..))) w
  refine L.bind (Li.keep_tr (p := [_]) u6 (by simp; omega) (.inl (by simp)) (.cons ⟨p6, Li.lasts e6 b⟩ .nil) .none (zz.trans (by omega))) fun c7 d u7 e7 p7 => .map ?_
  refine L.weak (counted_tr (ρ := ρ + i) H g0 u7 i (by simp at *; omega) (L.lasts (L.trans e3 (L.trans e4 (L.trans e (L.trans e6 e7)))) p2)
    (Li.lasts (L.trans e6 e7) b) p7.1 ⟨f2.trans (by omega), by omega, zz.trans (by omega)⟩) (by simp) fun c8 n e8 p8 => ?_
  refine ⟨⟨by simp [l1], List.length_append.trans (congrArg (· + 1) l2)⟩, snoc_at (Z := fun j => R (runs g j) c8) l1 l2 (fun j hj => ?_) (Li.lasts e8 p7.1), p8.1,
    upto_snoc (r := ρ + i) (upto_mono v (by omega)) (zz.trans (by omega)), p8.2⟩
  exact (H.law _ (runs_le g j g0).1 (runs_le g j g0).2.2).lasts (L.trans e6 (L.trans e7 e8)) (a j hj)

theorem takes_tr {d zero s z} {j : ℕ} (hj : j < 5) (hm : m + 2 ≤ N) (hd : ∀ i < 64, R (runs g i) c d[i]! s[i]!) (hz : R g c zero z)
    (u : Upto ρ s) (uz : z ≤ ρ) : Tr S Ext (takes o g d zero j) c (m + 2) fun c' y =>
      R (64 * g) c' y (takes wdepth 0 s z j) ∧ Id.run (takes wdepth 0 s z j) ≤ ρ := by
  have L := H.law g g0 (by omega)
  unfold takes
  have len : (List.range 64).length = 64 := List.length_range
  have mem : ∀ i ∈ List.range 64, i < 64 := fun _ => List.mem_range.1
  generalize List.range 64 = l at *
  refine L.weak (H.join (s := l.map fun i => if i < j then (z, 0, 0) else (s[i]!, 0 * j, 0)) h hm (by omega) le_rfl (by rw [List.length_map, len]) ?_
    (map_rel _ _ _ fun i hi => ?_)) le_rfl fun c' y _ p => ?_
  · rw [List.map_map, show ((·.2.2) ∘ fun i => if i < j then (zero, 0, g) else (d[i]!, g * j, g)) = fun _ : ℕ => g from funext fun i => by
      simp only [Function.comp]; split <;> rfl, List.map_const', List.sum_replicate, len, smul_eq_mul]
  · split
    · exact ⟨g, by omega, hz, by simp⟩
    · exact ⟨_, (runs_le g i g0).2.2, hd i (mem i hi), Nat.mul_le_mul_left g (show j + 1 ≤ _ by omega)⟩
  · refine ⟨p, join_le fun y hy => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    split
    exacts [uz, upto_get u i]

omit [Inhabited B] in
theorem lent_tr {v w} {j : ℕ} (hj : j < 5) (hm : m + 2 ≤ N) (hv : ValueRel (R (5 * g) c) v w) (u : ValueUpto ρ w) :
    Tr S Ext (lent o g j v) c (m + 2) fun c' y => ValueRel (R (64 * g) c') y (lent wdepth 0 j w) ∧ ValueUpto ρ (lent wdepth 0 j w) := by
  have L := H.law g g0 (by omega)
  cases hv with
  | fixed a => exact L.ret h (by omega) ⟨.fixed a, trivial⟩
  | @bits b r p =>
    refine .map (L.weak (H.join (s := List.replicate 64 (r, 0 * j, 0)) h hm (by omega) le_rfl List.length_replicate.le (rep_sum ..)
      (rep_rel ⟨_, by omega, p, by show g * j + g ≤ 5 * g; nlinarith⟩ _)) le_rfl fun c' y _ q => ?_)
    exact ⟨.bits q, join_rep u⟩

theorem picked_tr {all s pick t} (hm : m + 7 ≤ N) (hn : all.length ≤ 128) (ha : List.Forall₂ (R (64 * g) c) all s) (hp : List.Forall₂ (R (64 * g) c) pick t)
    (one : pick.length ≤ 1) (u : Upto ρ s) (u' : Upto ρ t) (hD : ρ + 1 ≤ D) : Tr S Ext (picked o all pick) c (m + 7) fun c' y =>
      ValueRel (R (64 * g) c') y (picked wdepth s t) ∧ ValueUpto (ρ + 1) (picked wdepth s t) := by
  have L := H.law (64 * g) (by omega) le_rfl
  unfold picked
  cases hp with
  | nil =>
    simp only [List.foldlM_nil, pure_bind]
    exact L.weak (settle_tr L h (k := 0) (by omega) zero_rel le_rfl (by simp [Form.zero]) zero_upto hD) (by omega) fun _ _ _ p => p.1
  | @cons x r l l' p q =>
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by simpa using one)
    cases q
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, bind_map_left]
    refine L.bind (function_tr L h _ (by omega) hn ha u) fun c1 y u1 e1 p1 => ?_
    have few := (few_zero (B := B)).add (.Bits x, y)
    exact L.weak (settle_tr L u1 (k := 1) (by omega) (add_rel zero_rel (.bits (L.lasts e1 p)) p1.1.1) few.1 (few.2.trans (by omega))
      (add_upto (a := .Bits r) zero_upto (u' r (by simp)) p1.1.2) hD) (by omega) fun _ _ _ p => p.1

theorem shared_tr (T : Deeper) {w : ℕ} {own coins i f} (hw : w = 4 ∨ w = 5) (hm : m + 1900 ≤ N) (ho : List.Forall₂ (R (64 * g) c) own i)
    (hc : List.Forall₂ (R (5 * g) c) coins f) (lo : w + 15 ≤ own.length ∧ own.length ≤ w + 16) (lc : w ≤ coins.length ∧ coins.length ≤ w + 63)
    (u : Upto ρ i) (u' : Upto ρ f) (hD : ρ + 79 ≤ D) : Tr S Ext (shared o g T w own coins) c (m + 1900) fun c' y =>
      List.Forall₂ (FormRel (R (64 * g) c')) y (shared wdepth 0 T w i f) ∧ y.length = w ∧ (∀ t ∈ y, Form.Small 16 t) ∧
      ∀ s ∈ Id.run (shared wdepth 0 T w i f), FormUpto (ρ + 79) s := by
  have L := H.law (64 * g) (by omega) le_rfl
  have L5 := H.law (5 * g) (by omega) (by omega)
  have Lg := H.law g g0 (by omega)
  have tk {l : List ℕ} (x : Upto ρ l) (n : ℕ) : Upto ρ (l.take n) := fun a ha => x a (List.mem_of_mem_take ha)
  have dr {l : List ℕ} (x : Upto ρ l) (n : ℕ) : Upto ρ (l.drop n) := fun a ha => x a (List.mem_of_mem_drop ha)
  have l1 : (own.take (w - 2)).length = w - 2 := by rw [List.length_take]; omega
  have l2 : ((own.drop (w - 2)).take 17).length = 17 := by rw [List.length_take, List.length_drop]; omega
  have big : 2 ^ (w - 2) ≤ 8 := by rcases hw with rfl | rfl <;> norm_num
  unfold shared
  refine L.bind (rows_tr L5 h _ (by omega) (List.forall₂_take _ hc) (List.forall₂_drop _ hc) (by rw [List.length_take]; omega)
    (by rw [List.length_drop]; omega) (tk u' _) (dr u' _) (by omega)) fun c1 fs u1 e1 ⟨a1, a2, a3, a4⟩ => ?_
  rw [List.length_take] at a2
  refine L.bind (L.mapM _ _ (fun c' t s => (FormRel (R (5 * g) c') t s ∧ FormUpto (ρ + 63) s) ∧ Form.Small 16 t)
    (fun c' v x => ValueRel (R (5 * g) c') v x ∧ ValueUpto (ρ + 64) x) 21 (fun e p => ⟨⟨L5.form e p.1.1, p.1.2⟩, p.2⟩) (fun e p => ⟨L5.value e p.1, p.2⟩)
    (fun c' m' t s hs hm' p => L.weak (settle_tr L5 hs (k := 16) hm' p.1.1 p.2.1 p.2.2 p.1.2 (by omega)) le_rfl fun _ _ _ q => q.1) fs _ c1 _ u1 (by omega)
    (List.forall₂_iff_get.2 ⟨a1.length_eq, fun j j1 j2 => ⟨⟨(List.forall₂_iff_get.1 a1).2 j j1 j2, a4 _ (List.get_mem ..)⟩, a3 _ (List.get_mem ..)⟩⟩))
    fun c2 deep u2 e2 p2 => ?_
  have e02 := L.trans e1 e2
  refine L.bind (products_tr L u2 (by rw [l1]; omega) (by omega) (by omega) (L.all e02 (List.forall₂_take _ ho)) (tk u _) (by omega))
    fun c3 all u3 e3 ⟨b1, b2, b3⟩ => ?_
  rw [l1] at u3 b2
  refine L.bind (prefixes_tr L u3 (by omega) (by omega) (L.all (L.trans e02 e3) (List.forall₂_take _ (List.forall₂_drop _ ho))) (tk (dr u _) _) (by omega))
    fun c4 zeros u4 e4 ⟨d1, d2, d3⟩ => ?_
  rw [l2] at u4 d2 d3
  refine L.bind (picked_tr (ρ := ρ + 3) H g0 u4 (by omega) (by omega) (L.all e4 b1) (L.all (L.trans e02 (L.trans e3 e4)) (List.forall₂_drop _ ho))
    (by rw [List.length_drop]; omega) b3 (upto_mono (dr u _) (by omega)) (by omega)) fun c5 other u5 e5 p5 => ?_
  refine L.bind (counter_tr (ρ := ρ + 16) H g0 u5 (by omega) (L.lasts e5 (get_rel d1 (by omega))) (upto_get d3 16) (by omega)) fun c6 cn u6 e6 p6 => ?_
  refine L.bind (L.each _ _ (fun c' _ y s => R (64 * g) c' y s ∧ s ≤ ρ + 79) 2 _ u6 (by simp; omega) (fun e p => ⟨L.lasts e p.1, p.2⟩)
    fun j hj c7 m7 e7 u7 hm7 => takes_tr H g0 u7 (List.mem_range.1 hj) hm7
      (fun a ha => (H.law _ (runs_le g a g0).1 (runs_le g a g0).2.2).lasts e7 (p6.1 a ha)) (Lg.lasts e7 p6.2.1) p6.2.2.1 (by omega)) fun c7 taken u7 e7 p7 => ?_
  have t1 := p7.1.imp fun _ _ ⟨_, _, x⟩ => x.1
  have t2 := right_of p7.1 fun _ _ ⟨_, _, x⟩ => x.2
  have t3 : taken.length = 5 := by simpa using p7.2.length_eq
  have e47 := L.trans e5 (L.trans e6 e7)
  refine L.weak (L.each _ _ (fun c' _ t s => (FormRel (R (64 * g) c') t s ∧ FormUpto (ρ + 79) s) ∧ Few t 14) 19 _ u7 (by simp; omega)
    (fun e p => ⟨⟨L.form e p.1.1, p.1.2⟩, p.2⟩) fun a _ c8 m8 e8 u8 hm8 => ?_) (by simp; omega) fun c' y _ q =>
    ⟨q.1.imp fun _ _ ⟨_, _, x⟩ => x.1.1, by simpa using q.2.length_eq, left_of q.2 fun _ _ ⟨_, x⟩ => ⟨x.2.1.trans (by omega), x.2.2.trans (by omega)⟩,
      right_of q.1 fun _ _ ⟨_, _, x⟩ => x.1.2⟩
  have e48 := L.trans e47 e8
  unfold ownBit
  simp only [bind_assoc, bind_map_left, List.range_eq_range' (n := 5)]
  refine L.bind (bitForm_tr L u8 _ (by omega) (by omega) (L.all (L.trans e4 e48) b1) (L.all e48 d1) (upto_mono b3 (r' := ρ + 79) (by omega))
    (upto_mono d3 (by omega))) fun c9 t u9 e9 p9 => ?_
  refine L.bind (total_tr L u9 _ (by omega) ?_ (map_rel _ _ _ fun G hG => get_rel (L.all (L.trans e48 e9) d1) (d2 ▸ List.mem_range.1 (List.mem_filter.1 hG).1))
    (upto_map _ _ fun G => (upto_get d3 G).trans (by omega : _ ≤ ρ + 79))) fun c10 y u10 e10 p10 => ?_
  · have := List.length_filter_le (fun G => gapAt T w a G != gapAt T w a (G + 1)) (List.range 17)
    simp only [List.length_map, List.length_range] at this ⊢; omega
  have e0 := L.trans e8 (L.trans e9 e10)
  refine L.weak (L.fold _ _ (fun j c' t s => (FormRel (R (64 * g) c') t s ∧ FormUpto (ρ + 79) s) ∧ Few t (9 + j)) 2 5 0 c10 _ _ _ u10 (by omega)
    ⟨⟨add_rel (L.form e10 p9.1.1) (L.value (L.trans (L.trans e6 e7) e0) p5.1) p10.1.1, add_upto p9.1.2 (value_mono p5.2 (by omega)) p10.1.2⟩,
      ((p9.2.add _).1.trans (by omega)), (p9.2.add _).2.trans (by omega)⟩ ?_) (by omega) fun _ _ _ p => p
  intro j c' m' t s _ j5 e hs hm' p
  have all := L.trans (L.trans e3 (L.trans e4 e47)) (L.trans e0 e)
  exact .map (L.weak (lent_tr (ρ := ρ + 79) H g0 hs (by omega) hm' (L5.value all (getD_rel (p2.imp fun _ _ x => x.1) a))
    (value_mono (getD_upto (right_of p2 fun _ _ x => x.2) a) (by omega))) le_rfl fun c'' y e' q =>
      ⟨⟨add_rel (L.form e' p.1.1) (.bits (get_rel (L.all (L.trans (L.trans e0 e) e') t1) (by omega))) q.1, add_upto (a := .Bits _) p.1.2 (upto_get t2 j) q.2⟩,
        p.2.add _⟩)

end Refine.Frazil.Joined.Depth
