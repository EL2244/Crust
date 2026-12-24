import NistP.Small.X86.InvertGroup
/-! # INVERT with updates in limbs of 30 bits that lag by one group of 27 steps, from its parts -/
namespace NistP.Small.X86.Invert
open Isa NistP.Inversion NistP.Small.Inv NistP.Cert.Inv NistP.Arith
set_option exponentiation.threshold 700
variable {F : Calls} {σ : ℕ → W} {m n : ℕ} {md la rd : ℕ}

/-- n is the top limb. -/
structure Long (n : ℕ) (most : ℤ) (l : List W) (v : ℤ) : Prop where
  len : l.length = 18
  low : ∀ i < n, 0 ≤ sAt l i ∧ sAt l i ≤ most
  val : num 30 (sAt l) 0 18 = v
  above : ∀ i < 17 - n, sAt l (n + 1 + i) = 0
  which : n = 13 ∨ n = 17
def Top (n : ℕ) (l : List W) : Prop := |sAt l n| ≤ 2 ^ 20

theorem Long.loose {l v} (h : Long n tight l v) : Long n loose l v := ⟨h.len, fun i hi => ⟨(h.low i hi).1, (h.low i hi).2.trans (by decide)⟩, h.val, h.above, h.which⟩

theorem num_top {v : ℕ → ℤ} (w : n = 13 ∨ n = 17) (z : ∀ i < 17 - n, v (n + 1 + i) = 0) : num 30 v 0 18 = num 30 v 0 (n + 1) := by
  rcases w with rfl | rfl
  · have := z 0 (by omega); have := z 1 (by omega); have := z 2 (by omega); have := z 3 (by omega)
    rw [num.eq_2 30 _ 0 17, num.eq_2 30 _ 0 16, num.eq_2 30 _ 0 15, num.eq_2 30 _ 0 14]; simp [*]
  · rfl

theorem Long.split {l v} (h : Long n tight l v) : ∃ a, 0 ≤ a ∧ a < 2 ^ (30 * n) ∧ v = a + 2 ^ (30 * n) * sAt l n := by
  obtain ⟨a, c⟩ := num_bounds (b := 30) (s := 0) (n := n) (v := sAt l) fun i hi => by have := h.low i hi; simp only [tight, Nat.zero_add] at *; omega
  refine ⟨_, a, c, ?_⟩
  rw [← h.val, num_top h.which h.above, num.eq_2 30 _ 0 n, Nat.zero_add, mul_comm]

theorem Long.top {l v} (h : Long n tight l v) (b : |v| ≤ 64 * 2 ^ (30 * n + 11)) : Top n l := by
  obtain ⟨a, a0, a1, rfl⟩ := h.split
  rw [abs_le] at b
  rw [Top, abs_le]
  rcases h.which with rfl | rfl <;> norm_num at * <;> omega

theorem within_ranges {x : List W} {s most top} : Within (ranges n s most top) x ↔
    ((∀ i < n, 0 ≤ sAt x (s + i) ∧ sAt x (s + i) ≤ most) ∧ |sAt x (s + n)| ≤ top) ∧ ∀ i < 17 - n, sAt x (s + (n + 1 + i)) = 0 := by
  simp only [ranges, within_append, abs_le]
  exact and_congr (and_congr (by simp only [Cert.Inv.Within, List.forall_mem_map, List.mem_range]) (by simp [Cert.Inv.Within]))
    (by simp only [Cert.Inv.Within, List.forall_mem_map, List.mem_range]; exact forall₂_congr fun _ _ => by omega)

theorem row_in {A B X Y a b : ℤ} {x y : List W} (hA : |A| ≤ 2 ^ 30) (hB : |B| ≤ 2 ^ 30) (hx : Long n a x X) (hy : Long n b y Y) (tx : Top n x) (ty : Top n y) :
    let z := [word A, word B] ++ x ++ y
    Within (rowIn n a b).words z ∧ sAt z 0 = A ∧ sAt z 1 = B ∧ num 30 (sAt z) 2 (n + 1) = X ∧ num 30 (sAt z) 20 (n + 1) = Y := by
  intro z
  rw [abs_le] at hA hB
  have u : sAt z 0 = A := word_toInt (by omega) (by omega)
  have v : sAt z 1 = B := word_toInt (by omega) (by omega)
  have l (i) (hi : i < 18) : sAt z (2 + i) = sAt x (0 + i) := by simp [z, sAt, add_comm 2, List.getElem?_append_left (hx.len ▸ hi)]
  have l' (i) (hi : i < 18) : sAt z (20 + i) = sAt y (0 + i) := by
    simp only [z, sAt, Nat.zero_add]; rw [List.getD_append_right _ _ _ _ (by simp [hx.len]), List.length_append, hx.len]; simp
  have w := hx.which
  refine ⟨?_, u, v, (num_congr fun i hi => l i (by omega)).trans ((num_top w hx.above).symm.trans hx.val), (num_congr fun i hi => l' i (by omega)).trans ((num_top w hy.above).symm.trans hy.val)⟩
  simp only [rowIn, side, within_append, within_ranges]
  refine ⟨⟨by simp only [Cert.Inv.Within, List.forall_mem_cons, u, v]; simp; omega, ⟨fun i hi => ?_, by rw [l n (by omega), Nat.zero_add]; exact tx⟩, fun i hi => ?_⟩,
    ⟨fun i hi => ?_, by rw [l' n (by omega), Nat.zero_add]; exact ty⟩, fun i hi => ?_⟩
  · rw [l i (by omega), Nat.zero_add]; exact hx.low i hi
  · rw [l _ (by omega), Nat.zero_add]; exact hx.above i hi
  · rw [l' i (by omega), Nat.zero_add]; exact hy.low i hi
  · rw [l' _ (by omega), Nat.zero_add]; exact hy.above i hi

theorem long_take {y : List W} (w : n = 13 ∨ n = 17) (l : 18 ≤ y.length) (h : ∀ i < n, 0 ≤ sAt y (0 + i) ∧ sAt y (0 + i) ≤ tight) (z : ∀ i < 17 - n, sAt y (0 + (n + 1 + i)) = 0) :
    Long n tight (y.take 18) (num 30 (sAt y) 0 (n + 1)) := by
  have a : ∀ i < 18, sAt (y.take 18) (0 + i) = sAt y (0 + i) := fun i hi => by simp [sAt, hi]
  exact ⟨by simp [l], fun i hi => by have := a i (by omega); rw [Nat.zero_add] at this; exact this ▸ (Nat.zero_add i ▸ h i hi), (num_congr a).trans (num_top w fun i hi => by simpa using z i hi), fun i hi => by rw [← z i hi, ← a _ (by omega), Nat.zero_add], w⟩

/-- Only the low halves of the first two arguments count. -/
def Halves (f : List W → List W) : Prop := ∀ a b a' b' x, lo a = lo a' → lo b = lo b' → f (a :: b :: x) = f (a' :: b' :: x)

macro "row_at " h:ident : tactic => `(tactic| simp [side, exactSpec, modSpec, zeroSpec, rowIn, valWith, valWith_limbs, Slp.eval, Slp.runLines, comb, NistP.Expr.eval,
  -add_left_inj, -add_right_inj] at $h:ident)

theorem exact_row {f P} (h : (exactSpec n).Holds f P) (hh : Halves f) (len : ∀ x, (f x).length = 19) {a b : W} {A B X Y Z : ℤ} {x y} (ea : lo a = lo (word A)) (eb : lo b = lo (word B))
    (hA : |A| ≤ 2 ^ 30) (hB : |B| ≤ 2 ^ 30) (hx : Long n tight x X) (hy : Long n tight y Y) (tx : Top n x) (ty : Top n y) (e : 2 ^ 30 * Z = A * X + B * Y) :
    Long n tight ((f ([a, b] ++ x ++ y)).take 18) Z := by
  obtain ⟨w, u, v, eX, eY⟩ := row_in hA hB hx hy tx ty
  rw [show f ([a, b] ++ x ++ y) = f ([word A, word B] ++ x ++ y) from hh _ _ _ _ _ ea eb]
  obtain ⟨z, c⟩ := Spec.useSigned h (by rcases hx.which with rfl | rfl <;> decide) (by rcases hx.which with rfl | rfl <;> decide) rfl rfl w
  simp only [exactSpec, side, within_append, within_ranges] at z
  have k := z.2 _ (.head _)
  have c := Congr.eq0 c 0
  generalize [word A, word B] ++ x ++ y = t at *
  row_at c
  rw [u, v, eX, eY] at c
  exact (eq_of_quotient (f' := num 30 (sAt (f t)) 0 (n + 1)) (l := sAt (f t) 18) e (by linarith) k.1 (by have := k.2; simp only at this; omega)).1 ▸ long_take hx.which (by rw [len]; omega) z.1.1.1 z.1.2

theorem mod_row {f P Q j₀ α β} (h : (modSpec n m j₀ α β).Holds f P) (hz : (zeroSpec n).Holds f Q) (hh : Halves f) (len : ∀ x, (f x).length = 20)
    (ok : sideOk (rowIn n α β) ∧ sideOk (modSpec n m j₀ α β).out ∧ α ≤ loose ∧ β ≤ loose) {a b : W} {A B X Y : ℤ} {x y}
    (ea : lo a = lo (word A)) (eb : lo b = lo (word B)) (hA : |A| ≤ 2 ^ 30) (hB : |B| ≤ 2 ^ 30) (hx : Long n α x X) (hy : Long n β y Y) (tx : Top n x) (ty : Top n y) :
    ∃ Z j, Long n tight ((f ([a, b] ++ x ++ y)).take 18) Z ∧ (j₀ ≤ j ∧ j < j₀ + 2 ^ 30) ∧ 2 ^ 30 * Z = A * X + B * Y + j * m := by
  obtain ⟨w, u, v, eX, eY⟩ := row_in hA hB hx hy tx ty
  have w' := (row_in (a := loose) (b := loose) hA hB ⟨hx.len, fun i hi => ⟨(hx.low i hi).1, (hx.low i hi).2.trans ok.2.2.1⟩, hx.val, hx.above, hx.which⟩
    ⟨hy.len, fun i hi => ⟨(hy.low i hi).1, (hy.low i hi).2.trans ok.2.2.2⟩, hy.val, hy.above, hy.which⟩ tx ty).1
  rw [show f ([a, b] ++ x ++ y) = f ([word A, word B] ++ x ++ y) from hh _ _ _ _ _ ea eb]
  obtain ⟨z, c⟩ := Spec.useSigned h ok.1 ok.2.1 rfl rfl w
  obtain ⟨-, d⟩ := Spec.useSigned hz (by rcases hx.which with rfl | rfl <;> decide) rfl rfl rfl w'
  simp only [modSpec, side, within_append, within_ranges] at z
  have k := z.2 _ (.head _); have k' := z.2 _ (.tail _ (.head _))
  have c := Congr.eq0 c 0; have d := Congr.at d 0
  generalize [word A, word B] ++ x ++ y = t at *
  row_at c; row_at d
  simp only at k k'
  rw [u, v, eX, eY, show sAt (f t) 18 = 0 by omega] at c
  exact ⟨_, sAt (f t) 19, long_take hx.which (by rw [len]; omega) z.1.1.1 z.1.2, by omega, by linarith⟩

/-- The two lowest limbs. -/
theorem Long.high {l v} (h : Long n tight l v) : lo (cut (l.getD 0 0 ||| up (l.getD 1 0) 0 34 30) 27 32) = .ofInt 32 (v / 2 ^ 27) := by
  obtain ⟨r, e⟩ := num_two (b := 30) (s := 0) (n := 16) (v := sAt l)
  have w := h.which
  have a := h.low 0 (by omega); have b := h.low 1 (by omega)
  have a' := u_of_s a.1; have b' := u_of_s b.1
  rw [← h.val, e, Nat.zero_add]
  rw [← a'] at a ⊢; rw [← b'] at b ⊢
  simp only [uAt, tight] at a b ⊢
  generalize l.getD 0 0 = x at *; generalize l.getD 1 0 = y at *
  have : (x ||| up y 0 34 30).toNat = 2 ^ 30 * y.toNat + x.toNat := by
    rw [BitVec.toNat_or, up_toNat, show 2 ^ 30 * (y.toNat / 2 ^ 0 % 2 ^ 34) % 2 ^ 64 = 2 ^ 30 * y.toNat by omega, Nat.or_comm, Nat.two_pow_add_eq_or_of_lt (by omega)]
  rw [lo_iff, cut_toNat _ _ _ (by decide), this]
  omega

theorem Long.first {most l v} (h : Long n most l v) : (2 : ℤ) ^ 30 ∣ (l.getD 0 0).toNat - v := by
  obtain ⟨r, e⟩ := num_two (b := 30) (s := 0) (n := 16) (v := sAt l)
  have a' := u_of_s (h.low 0 (by have := h.which; omega)).1
  rw [← h.val, e, ← a']
  exact ⟨-(sAt l (0 + 1) + 2 ^ 30 * r), by simp only [uAt]; ring⟩

structure Parts (n m : ℕ) (F : Calls) (md la rd : ℕ) : Prop where
  first : ∀ x, F.fn 0 x = inv521.first.eval F x
  steps : ∀ r : Regs Word, F.fn 16 [r.a, r.g, r.c] = let z := Nat.repeat tenStep 27 r; [z.a, z.g, z.c]
  last : ∀ x, F.fn 2 x = inv521.last.eval F x
  group : ∀ x, F.fn 17 x = groupFn.eval F x
  sign : ∀ f, F.fn 3 [f] = [(1 - (f &&& 2)) <<< 20]
  exact : (∃ P, (exactSpec n).Holds (F.fn 4) P) ∧ Halves (F.fn 4) ∧ ∀ x, (F.fn 4 x).length = 19
  mod : (∃ P, (modSpec n m 0 tight loose).Holds (F.fn md) P) ∧ (∃ P, (modSpec n m 0 loose tight).Holds (F.fn md) P) ∧ (∃ P, (zeroSpec n).Holds (F.fn md) P) ∧
    Halves (F.fn md) ∧ ∀ x, (F.fn md x).length = 20
  fin : (∃ P, (modSpec n m (2 ^ 29) tight loose).Holds (F.fn la) P) ∧ (∃ P, (zeroSpec n).Holds (F.fn la) P) ∧ Halves (F.fn la) ∧ ∀ x, (F.fn la x).length = 20
  or : ∀ x, F.fn 15 x = (orFn n).eval F x
  enter : (∃ P, (enterSpec n m).Holds (F.fn 5) P) ∧ ∀ x, (F.fn 5 x).length = 18
  leave : (∃ P, leaveSpec.Holds (F.fn 6) P) ∧ ∀ x, (F.fn 6 x).length = 9
  reduce : ∀ y, (F.fn rd y).length = 9 ∧ (y.length = 9 → number y < 2 * m → number (F.fn rd y) = number y % m)

theorem Parts.groups (H : Parts n m F md la rd) (s : Inversion.State) (ho : s.f % 2 = 1) (hy : |s.y| ≤ 2 ^ 40) {f g : W} (hf : (2 : ℤ) ^ 27 ∣ f.toNat - s.f) (hg : (2 : ℤ) ^ 27 ∣ g.toNat - s.g)
    {x y : List W} (hx : Long n tight x s.f) (hz : Long n tight y s.g) : ∃ u q f' g', F.fn 17 [f, g, word s.y, x.getD 0 0, x.getD 1 0, y.getD 0 0, y.getD 1 0] =
      [u, word (mat halfDelta s 27).v, q, word (mat halfDelta s 27).r, word (run halfDelta s 27).y, f', g'] ∧ lo u = lo (word (mat halfDelta s 27).u) ∧ lo q = lo (word (mat halfDelta s 27).q) ∧
      (2 : ℤ) ^ 27 ∣ f'.toNat - (run halfDelta s 27).f ∧ (2 : ℤ) ^ 27 ∣ g'.toNat - (run halfDelta s 27).g := by
  obtain ⟨i, hi, e0⟩ := first_eval (F := F) f g hf hg
  have o0 := s.low_odd ho (N := 27) (by omega)
  obtain ⟨I, e1, hI⟩ := inv40_word (a := s.f % 2 ^ 27) o0
  rw [e1, lo_word] at hi
  have rep := ten_run (w := ⟨word (64 * (s.f % 2 ^ 27)), word (128 * (s.g % 2 ^ 27 + 2 ^ 28 * 2 ^ 27)), word s.y⟩) (s := s.packed 27 28) ⟨⟨rfl, .inl rfl⟩, rfl⟩
    (State.packed_fits (by omega) (by omega) (by omega) s ho) 27 (by simp only [State.packed]; omega)
  obtain ⟨v, r, -, -, ey⟩ := scaled_fields halfDelta (N := 27) (a := 28) (by omega) (by omega) (by omega) s ho rep.1
  have st := H.steps ⟨word (64 * (s.f % 2 ^ 27)), word (128 * (s.g % 2 ^ 27 + 2 ^ 28 * 2 ^ 27)), word s.y⟩
  obtain ⟨⟨ra, rg⟩, rc⟩ := rep
  rw [ey] at rc
  have ep : run halfDelta (s.packed 27 28) 27 = _ := run_packed halfDelta (s.low 27) o0 27 (2 ^ 28)
  obtain ⟨em, -⟩ := mat_low halfDelta s ho 27
  obtain ⟨m1, m2⟩ := mat_spec halfDelta (s.low 27) o0 27
  have jt := joint halfDelta (s.low 27) o0 (N := 27) (j := 27) le_rfl (s.f / 2 ^ 27) (s.g / 2 ^ 27) (w := -I)
    (γ := s.g / 2 ^ 27 - s.f / 2 ^ 27 * (s.g % 2 ^ 27) * I) (by convert ((by norm_num : (2 : ℤ) ^ 27 ∣ 2 ^ 40).trans hI).neg_right using 1; simp only [State.low]; ring) (by simp only [State.low]; exact ⟨0, by ring⟩)
  rw [show (⟨(s.low 27).y, (s.low 27).f + s.f / 2 ^ 27 * 2 ^ 27, (s.low 27).g + s.g / 2 ^ 27 * 2 ^ 27⟩ : Inversion.State) = s by
    cases s; simp only [State.low, State.mk.injEq, true_and]; omega] at jt
  rw [ep] at ra rg
  rw [em] at ra rg m1 m2 jt
  obtain ⟨u, q, f', g', e2, hu, hq, hf', hg'⟩ := last_eval (F := F) (G := s.g % 2 ^ 27) ra rg hi v r hx.high hz.high
  refine ⟨u, q, f', g', ?_, ?_, ?_, ?_, ?_⟩
  · rw [H.group]
    obtain ⟨σ, c, e, z⟩ := opened (F := F) groupFn [f, g, word s.y, x.getD 0 0, x.getD 1 0, y.getD 0 0, y.getD 1 0] (by decide) rfl
    rw [z]; clear z
    simp only [groupFn, Sat, Stmt.Sat, Stmt.width, evN, Nat.reduceAdd, seg, nodes, List.range, List.range.loop, List.map, List.cons.injEq, and_true, List.cons_append, List.nil_append] at c e ⊢
    obtain ⟨a, b, d⟩ := c
    obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := e
    rw [← x0, ← x1, H.first, e0] at a
    have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega); have a3 := a 3 (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd] at a0 a1 a2 a3
    rw [a0, a1, ← x2, st] at b
    have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd] at b0 b1 b2
    rw [b0, b1, a2, a3, ← x3, ← x4, ← x5, ← x6, H.last, e2] at d
    exact ⟨d 0 (by omega), d 1 (by omega), d 2 (by omega), d 3 (by omega), b2.trans rc, d 4 (by omega), d 5 (by omega)⟩
  all_goals
    simp only [State.low, State.Cong] at m1 m2 jt
    have hI : (2 : ℤ) ^ 32 ∣ I * (s.f % 2 ^ 27) - 1 := (by norm_num : (2 : ℤ) ^ 32 ∣ 2 ^ 40).trans hI
    rw [lo_iff] at hu hq hf' hg'
  · rw [lo_word, lo_iff]
    convert (hu.add (hI.mul_left (mat halfDelta s 27).u)).add (Dvd.intro (I * 2 ^ 23 * (mat halfDelta s 27).v) rfl) using 1
    simp only [State.low]; linear_combination I * m1
  · rw [lo_word, lo_iff]
    convert (hq.add (hI.mul_left (mat halfDelta s 27).q)).add (Dvd.intro (I * 2 ^ 23 * (mat halfDelta s 27).r) rfl) using 1
    simp only [State.low]; linear_combination I * m2
  · convert (((by norm_num : (2 : ℤ) ^ 27 ∣ 2 ^ 32).trans hf').sub jt.2.1).add (Dvd.intro (2 * (mat halfDelta s 27).v) rfl) using 1
    simp only [State.low]; ring
  · convert (((by norm_num : (2 : ℤ) ^ 27 ∣ 2 ^ 32).trans hg').sub jt.2.2).add (Dvd.intro (2 * (mat halfDelta s 27).r) rfl) using 1
    simp only [State.low]; ring

end NistP.Small.X86.Invert
