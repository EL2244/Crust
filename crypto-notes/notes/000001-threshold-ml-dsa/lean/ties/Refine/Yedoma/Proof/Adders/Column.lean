import Refine.Yedoma.Proof.Adders.Sums
/-! # One column of an addition in the clear -/
namespace Refine.Yedoma.Proof.Columns
open yedoma Reading
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u : V.World} {n : ℕ}

theorem weight_nil (l) : V.weight [] l = 0 := rfl
theorem weight_cons (a x l) : V.weight (a :: x) l = (V.value a l).val + V.weight x l := by simp [weight]
theorem weight_append (x y l) : V.weight (x ++ y) l = V.weight x l + V.weight y l := by simp [weight]
theorem weight_perm {x y : List (Member W)} (h : x.Perm y) (l) : V.weight x l = V.weight y l := (h.map _).sum_eq
theorem val_constant (b : Bool) (l) : (V.value (constant b) l).val = b.toNat := by cases b <;> rfl
theorem sum_val (x : List (Member W)) (l) : ((x.map (V.value · l)).sum).val = V.weight x l % 2 := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [List.map_cons, List.sum_cons, ZMod.val_add, ih, weight_cons]; omega
theorem full (x y z : ZMod 2) : (x + z + y).val + 2 * ((x + z) * (y + z) + z).val = x.val + y.val + z.val := by
  revert x y z; decide
theorem half (x : ZMod 2) : (1 + x).val + 2 * x.val = x.val + 1 := by revert x; decide
theorem counted (r s b : ZMod 2) (N : ℕ) (hr : r.val = N % 2) (hs : s.val = N / 2 % 2) :
    (r + b).val = (N + b.val) % 2 ∧ (s + b * r).val = (N + b.val) / 2 % 2 := by
  have : ∀ r s b : ZMod 2, (r + b).val = (r.val + b.val) % 2 ∧ (s + b * r).val = (s.val + b.val * r.val) % 2 ∧ b.val ≤ 1 := by decide
  obtain ⟨h1, h2, h3⟩ := this r s b
  rw [h1, h2, hr, hs]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with e | e <;> rw [e] <;> omega

variable (C : Units G V n)
include C
theorem first' {x : List (Member W)} (hx : V.Fits u n x) (h : x ≠ []) :
    V.Gives 0 u (G.first x) fun y u' => u = u' ∧ x.Perm (y.1 :: y.2) :=
  (first_holds C.toChain hx h).imp fun _ _ _ h => ⟨h.1.symm, h.2.symm⟩
theorem next' {x : List (Member W)} (hx : V.Fits u n x) (c : Member W) :
    V.Gives 0 u (G.next x c) fun y u' => u = u' ∧ (x = [] ∧ y = (c, []) ∨ x.Perm (y.1 :: y.2)) := by
  unfold Gates.next
  split
  · next h => exact C.pure ⟨rfl, .inl ⟨h, by rw [h]⟩⟩
  · next h => exact (first' C hx h).imp fun _ _ _ h => ⟨h.1, .inr h.2⟩

/-- The sum of two members. -/
theorem two {a b : Member W} (ha : V.Fits u n [a]) (hb : V.Fits u n [b]) :
    Yields V 1 u n (G.sum [a, b]) (fun l => V.value a l + V.value b l) (IsVector a ∨ IsVector b) :=
  (sum_holds C (fits_cons.2 ⟨ha, hb⟩)).imp fun _ _ _ h => ⟨h.1, h.2.1.mono fun l _ e => by simpa using e, fun p => h.2.2 (by simpa using p)⟩

omit C in
theorem adders_succ (k : ℕ) (a b : Member W) (r : List (Member W)) (one : Bool) (up : List (Member W)) :
    G.adders (k + 1) (a :: b :: r) one up = (do
      let (x, here) ← G.first (a :: b :: r)
      let (y, here) ← G.first here
      let (z, rest) ← G.next here (constant one)
      let left ← G.sum [x, z]
      let right ← G.sum [y, z]
      let carry ← G.place [(left, right)] [z]
      G.adders k (rest ++ [← G.sum [left, y]]) (one && here ≠ []) (up ++ [carry])) := rfl

/-- What a column gives: a digit and carries, all of them vectors. -/
def Out (V : Reading σ W S) (n : ℕ) (here : List (Member W)) (count : ℕ) (p : ℕ → ℕ → Prop) (y : Member W × List (Member W))
    (u : V.World) : Prop :=
  V.Fits u n [y.1] ∧ V.Fits u n y.2 ∧ (∀ a ∈ y.2, IsVector a) ∧ y.2.length = count ∧ (here ≠ [] → IsVector y.1) ∧
    V.Each u n fun l => p l ((V.value y.1 l).val + 2 * V.weight y.2 l)

theorem adders_holds (k : ℕ) (here : List (Member W)) (one : Bool) (up : List (Member W)) (hk : here.length ≤ k + 1)
    (f1 : V.Fits u n here) (f2 : V.Fits u n up) (l1 : ∀ a ∈ here, IsVector a) (l2 : ∀ a ∈ up, IsVector a) :
    V.Gives (38 * (here.length / 2) + 1) u (G.adders k here one up) (Out V n here (up.length + (here.length + one.toNat) / 2)
      fun l x => x = V.weight here l + one.toNat + 2 * V.weight up l) := by
  induction k generalizing u here one up with
  | zero => exact small C 0 here one up hk f1 f2 l1 l2
  | succ k ih =>
    match here, hk, f1, l1 with
    | [], _, f1, l1 => exact small C _ [] one up (by simp) f1 f2 l1 l2
    | [a], _, f1, l1 => exact small C _ [a] one up (by simp) f1 f2 l1 l2
    | a :: b :: r, hk, f1, l1 =>
      rw [adders_succ]
      refine C.bind (first' C f1 (by simp)) (by omega) ?_
      rintro ⟨x, h1⟩ _ - ⟨rfl, p1⟩
      have n1 := p1.length_eq
      have g1 : V.Fits u n (x :: h1) := f1.sub fun _ m => p1.mem_iff.2 m
      refine C.bind (first' C (fits_cons.1 g1).2 (by rintro rfl; simp at n1)) (by omega) ?_
      rintro ⟨y, h2⟩ _ - ⟨rfl, p2⟩
      have n2 := p2.length_eq
      have g2 : V.Fits u n (y :: h2) := (fits_cons.1 g1).2.sub fun _ m => p2.mem_iff.2 m
      refine C.bind (next' C (fits_cons.1 g2).2 (constant one)) (by omega) ?_
      rintro ⟨z, rest⟩ _ - ⟨rfl, p3⟩
      dsimp only at p1 p2 p3 n1 n2 ⊢
      have lx : IsVector x := l1 x (p1.mem_iff.2 (by simp))
      have in2 : ∀ c ∈ h2, IsVector c := fun c m => l1 c (p1.mem_iff.2 (List.mem_cons_of_mem _ (p2.mem_iff.2 (List.mem_cons_of_mem _ m))))
      have key : V.Fits u n [z] ∧ V.Fits u n rest ∧ (∀ c ∈ rest, IsVector c) ∧ rest.length ≤ h2.length - 1 ∧
          (h2.length + one.toNat + 2) / 2 = 1 + (rest.length + 1 + (one && decide (h2 ≠ [])).toNat) / 2 ∧
          ∀ l, V.weight h2 l + one.toNat = (V.value z l).val + V.weight rest l + (one && decide (h2 ≠ [])).toNat := by
        rcases p3 with ⟨rfl, e⟩ | p3
        · cases e
          cases one <;> simp [fits_constant, val_constant, weight_nil]
        · have n3 := p3.length_eq
          have g3 : V.Fits u n (z :: rest) := (fits_cons.1 g2).2.sub fun _ m => p3.mem_iff.2 m
          have ne : h2 ≠ [] := by rintro rfl; simp at n3
          simp only [List.length_cons] at n3
          refine ⟨(fits_cons.1 g3).1, (fits_cons.1 g3).2, fun c m => in2 c (p3.mem_iff.2 (List.mem_cons_of_mem _ m)), by omega,
            by simp [ne]; omega, fun l => ?_⟩
          rw [weight_perm p3, weight_cons]; simp [ne]
      obtain ⟨gz, gr, lr, nr, nc, hw⟩ := key
      simp only [List.length_cons] at n1 n2 hk ⊢
      refine C.bind (two C (fits_cons.1 g1).1 gz) (by omega) ?_
      rintro left u1 a1 ⟨fl, el, ll⟩
      refine C.bind (two C (a1.fits (fits_cons.1 g2).1) (a1.fits gz)) (by omega) ?_
      rintro right u2 a2 ⟨fr, er, lr'⟩
      have ly : IsVector y := l1 y (p1.mem_iff.2 (List.mem_cons_of_mem _ (p2.mem_iff.2 (by simp))))
      refine C.bind (place_holds C (x := [z]) (p := [(left, right)]) (by simp) (a2.fits fl) fr (a2.fits (a1.fits gz)))
        (by simp; omega) ?_
      rintro carry u3 a3 ⟨fc, ec, lc⟩
      refine C.bind (two C (a3.fits (a2.fits fl)) (a3.fits (a2.fits (a1.fits (fits_cons.1 g2).1)))) (by simp; omega) ?_
      rintro s u4 a4 ⟨fs, es, ls⟩
      refine (ih (rest ++ [s]) _ (up ++ [carry]) (by simp; omega)
        (fits_append.2 ⟨a4.fits (a3.fits (a2.fits (a1.fits gr))), fs⟩)
        (fits_append.2 ⟨a4.fits (a3.fits (a2.fits (a1.fits f2))), a4.fits fc⟩)
        (by simpa [or_imp, forall_and] using ⟨lr, ls (.inr ly)⟩)
        (by simpa [or_imp, forall_and] using ⟨l2, lc (.inl ⟨(left, right), by simp, ll (.inl lx), lr' (.inl ly)⟩)⟩)).mono
        (by simp; omega) ?_
      rintro ⟨d, c⟩ u5 a5 ⟨o1, o2, o3, o4, o5, o6⟩
      refine ⟨⟨o1, o2, o3, by simp only [List.length_append, List.length_cons, List.length_nil] at o4 ⊢; omega,
        fun _ => o5 (by simp), fun ag l hl => ?_⟩, rfl⟩
      have e1 := el (a2.agrees (a3.agrees (a4.agrees (a5.agrees ag)))) l hl
      have e2 := er (a3.agrees (a4.agrees (a5.agrees ag))) l hl
      have e3 := ec (a4.agrees (a5.agrees ag)) l hl
      have e4 := es (a5.agrees ag) l hl
      have e5 := o6 ag l hl
      have e6 := hw l
      have e7 := full (V.value x l) (V.value y l) (V.value z l)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e1 e2 e3 e4
      simp only [weight_append, weight_cons, weight_nil, e4, e3, e1, e2] at e5
      simp only [weight_perm p1, weight_cons, weight_perm p2]
      omega
where
  small (C : Units G V n) {u : V.World} (k : ℕ) (here : List (Member W)) (one : Bool) (up : List (Member W)) (hk : here.length ≤ 0 + 1)
      (f1 : V.Fits u n here) (f2 : V.Fits u n up) (l1 : ∀ a ∈ here, IsVector a) (l2 : ∀ a ∈ up, IsVector a) :
      V.Gives (38 * (here.length / 2) + 1) u (G.adders k here one up) (Out V n here (up.length + (here.length + one.toNat) / 2)
        fun l x => x = V.weight here l + one.toNat + 2 * V.weight up l) := by
    match here, hk, f1, l1 with
    | [], _, _, _ =>
      rw [Gates.adders]
      exact C.pure ⟨fits_constant one, f2, l2, by cases one <;> simp, nofun, fun _ l _ => by simp [val_constant, weight_nil]⟩
    | [a], _, f1, l1 =>
      rw [Gates.adders]
      cases one
      · exact C.pure ⟨f1, f2, l2, by simp, fun _ => l1 a (by simp), fun _ l _ => by simp [weight_cons, weight_nil]⟩
      · refine C.bind (no_holds C f1) (by simp) ?_
        rintro d u' a1 ⟨fd, ed, ld⟩
        refine C.pure ⟨fd, a1.fits (fits_append.2 ⟨f2, f1⟩), by simpa [or_imp, forall_and] using ⟨l2, l1 a (by simp)⟩, by simp,
          fun _ => ld (l1 a (by simp)), fun ag l hl => ?_⟩
        have := half (V.value a l)
        simp only [ed ag l hl, weight_append, weight_cons, weight_nil, Bool.toNat_true]
        omega

theorem joined_holds (here : List (Member W)) (one : Bool) (h3 : 3 < here.length + one.toNat) (hs : here.length + one.toNat < 256)
    (f1 : V.Fits u n here) (l1 : ∀ a ∈ here, IsVector a) :
    V.Gives (19 * here.length + 29) u (G.joinedColumn here (here.length + one.toNat))
      (Out V n here 1 fun l x => x ≡ V.weight here l + one.toNat [MOD 4]) := by
  have o1 : one.toNat ≤ 1 := Bool.toNat_le one
  unfold Gates.joinedColumn
  refine C.bind (C.foldlM (k := 1) (fun i (y : List (Member W) × Member W × List (Member W × Member W)) u' =>
    V.Fits u' n y.1 ∧ V.Fits u' n [y.2.1] ∧ V.Fits u' n (y.2.2.map (·.1)) ∧ V.Fits u' n (y.2.2.map (·.2)) ∧ y.2.2.length = i ∧
    y.1.length = here.length - i ∧ (∀ a ∈ y.1, IsVector a) ∧ (0 < i → IsVector y.2.1) ∧ (2 ≤ i → ∃ p ∈ y.2.2, IsVector p.1 ∧ IsVector p.2) ∧
    V.Each u' n fun l => ∃ N, N + V.weight y.1 l = V.weight here l + (i - here.length) ∧ (V.value y.2.1 l).val = N % 2 ∧
      ((y.2.2.map fun p => V.value p.1 l * V.value p.2 l).sum).val = N / 2 % 2)
    ⟨f1, by simp, by simp, by simp, rfl, rfl, l1, by simp, by simp, fun _ l _ => ⟨0, by simp, rfl, rfl⟩⟩ ?_) (by simp; omega) ?_
  · rintro i - ⟨rest, run, pairs⟩ u1 - ⟨g1, g2, g3, g4, n1, n2, m1, m2, m3, e⟩
    dsimp only at g1 g2 g3 g4 n1 n2 m1 m2 m3 e ⊢
    refine C.bind (next' C g1 .One) (by omega) ?_
    rintro ⟨x, rest'⟩ _ - ⟨rfl, p⟩
    dsimp only at p ⊢
    have key : V.Fits u1 n [x] ∧ V.Fits u1 n rest' ∧ rest'.length = here.length - (i + 1) ∧ (∀ a ∈ rest', IsVector a) ∧
        (i < here.length → IsVector x) ∧
        ∀ l, (V.value x l).val + V.weight rest' l + (i - here.length) = V.weight rest l + (i + 1 - here.length) := by
      rcases p with ⟨rfl, e'⟩ | p
      · cases e'
        simp only [List.length_nil] at n2
        refine ⟨by simp, by simp, by simp; omega, by simp, by omega, fun l => ?_⟩
        have : (V.value .One l).val = 1 := rfl
        simp only [this, weight_nil]; omega
      · have g : V.Fits u1 n (x :: rest') := g1.sub fun _ m => p.mem_iff.2 m
        have n3 := p.length_eq
        simp only [List.length_cons] at n3
        refine ⟨(fits_cons.1 g).1, (fits_cons.1 g).2, by omega, fun a m => m1 a (p.mem_iff.2 (List.mem_cons_of_mem _ m)),
          fun _ => m1 x (p.mem_iff.2 (by simp)), fun l => ?_⟩
        rw [weight_perm p, weight_cons]; omega
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
    refine C.bind (two C g2 k1) (by omega) ?_
    rintro run' u2 a2 ⟨r1, r2, r3⟩
    refine C.pure ⟨a2.fits k2, r1, ?_, ?_, by simp [n1], k3, k4, fun _ => r3 ?_, fun h => ?_, fun ag l hl => ?_⟩
    · simpa [fits_append] using ⟨a2.fits g3, a2.fits k1⟩
    · simpa [fits_append] using ⟨a2.fits g4, a2.fits g2⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h
      exacts [.inr (k5 (by omega)), .inl (m2 h)]
    · by_cases c : 2 ≤ i
      · obtain ⟨p, hp, h⟩ := m3 c
        exact ⟨p, by simp [hp], h⟩
      · exact ⟨(x, run), by simp, k5 (by omega), m2 (by omega)⟩
    · obtain ⟨N, e1, e2, e3⟩ := e (a2.agrees ag) l hl
      obtain ⟨c1, c2⟩ := counted _ _ (V.value x l) N e2 e3
      have := k6 l
      exact ⟨N + (V.value x l).val, by dsimp only; omega, by rw [← c1]; exact congrArg _ (r2 ag l hl), by simpa using c2⟩
  · rintro ⟨rest, run, pairs⟩ u1 - ⟨g1, g2, g3, g4, n1, n2, m1, m2, m3, e⟩
    simp only [List.length_range] at g1 g2 g3 g4 n1 n2 m1 m2 m3 e ⊢
    refine C.bind (place_holds C (x := []) (by omega) g3 g4 (by simp)) (by simp; omega) ?_
    rintro carry u2 a2 ⟨c1, c2, c3⟩
    refine C.pure ⟨a2.fits g2, c1, by simpa using c3 (.inl (m3 (by omega))), rfl, fun _ => m2 (by omega), fun ag l hl => ?_⟩
    obtain ⟨N, e1, e2, e3⟩ := e (a2.agrees ag) l hl
    have : rest = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    have c := c2 ag l hl
    simp only [List.map_nil, List.sum_nil, add_zero] at c
    simp only [weight_cons, weight_nil, c, e2, e3, Nat.ModEq] at e1 ⊢
    omega

/-- The carries of a column with size members, where left counts it and those above it. -/
def carries (top : gates.Top) (left size : ℕ) : ℕ := match top with
  | .Spilled => size / 2
  | .Whole => if left = 1 then 0 else size / 2
  | .Joined => if left = 1 then 0 else if left = 2 ∧ 3 < size then 1 else size / 2

theorem column_holds (here : List (Member W)) (one : Bool) (left : ℕ) (top : gates.Top) (hs : here.length + one.toNat < 256)
    (hw : top = .Whole → left = 1 → here.length + one.toNat ≤ 2) (f1 : V.Fits u n here) (l1 : ∀ a ∈ here, IsVector a) :
    V.Gives (19 * here.length + 29) u (G.column here one left top) (Out V n here (carries top left (here.length + one.toNat))
      fun l x => x ≡ V.weight here l + one.toNat [MOD 2 ^ left] ∧ (top = .Spilled → x = V.weight here l + one.toNat)) := by
  unfold Gates.column
  dsimp only
  split
  · next h =>
    obtain ⟨rfl, h⟩ := h
    refine C.bind (C.need (k := 0) (by cases top <;> simp_all)) (by omega) ?_
    rintro _ u - rfl
    refine C.bind (sum_holds C (fits_append.2 ⟨f1, fits_constant one⟩)) (by simp; omega) ?_
    rintro d u1 a1 ⟨g, e, ld⟩
    refine C.pure ⟨g, by simp, by simp, by cases top <;> simp_all [carries], fun ne => ld ?_, fun ag l hl => ⟨?_, fun t => (h t).elim⟩⟩
    · obtain ⟨a, m⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨a, by simp [m], l1 a m⟩
    · simp only [e ag l hl, sum_val, weight_append, weight_cons, weight_nil, val_constant, Nat.ModEq]
      omega
  · next h =>
    split
    · next h' =>
      obtain ⟨rfl, rfl, h'⟩ := h'
      refine (joined_holds C here one h' hs f1 l1).imp ?_
      rintro y u1 - ⟨o1, o2, o3, o4, o5, o6⟩
      exact ⟨o1, o2, o3, by simp [carries, h', o4], o5, o6.mono fun l _ e => ⟨e, nofun⟩⟩
    · next h' =>
      refine ((adders_holds C here.length here one [] (by omega) f1 (by simp) l1 (by simp)).more (by omega)).imp ?_
      rintro y u1 - ⟨o1, o2, o3, o4, o5, o6⟩
      refine ⟨o1, o2, o3, ?_, o5, o6.mono fun l _ e => ?_⟩
      · cases top <;> simp_all [carries]
      · simp only [weight_nil] at e
        exact ⟨by rw [e]; rfl, fun _ => e⟩

end Refine.Yedoma.Proof.Columns
