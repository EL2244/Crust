import NistP.Inversion.DivstepLemmas
import NistP.Inversion.TreeWordSound

/-!
# The step-by-step bounds of `Tree.lean` hold
-/
namespace NistP.Inversion.Tree

/-- All normals of the list bound `(f, g)` by `rho`. -/
def Bounds (ab : Array Nat) (rho : Nat) (f g : Int) : Prop :=
  ∀ i, |entry ab (2 * i) * f + entry ab (2 * i + 1) * g| ≤ rho

/-- The state lies in the box of its counter and meets the normals. -/
def Known.Holds (K : Known) (R D : Nat) (s : State) : Prop :=
  |s.f| ≤ (atY K.box R s.y (0, 0)).1 ∧ |s.g| ≤ (atY K.box R s.y (0, 0)).2 ∧
    Bounds (atY K.slabs D s.y #[]) K.rho s.f s.g

theorem Bounds.empty (rho : Nat) (f g : Int) : Bounds #[] rho f g := fun i => by simp [entry]

private theorem entry_push (ab : Array Nat) (a i : Nat) :
    entry (ab.push a) i = if i = ab.size then (a : Int) - 1073741824 else entry ab i := by
  unfold entry
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

private theorem Bounds.push {ab : Array Nat} {rho : Nat} {f g : Int} (h : ab.size % 2 = 0 ∧ Bounds ab rho f g)
    {a b : Nat} (hn : |((a : Int) - 1073741824) * f + ((b : Int) - 1073741824) * g| ≤ rho) :
    ((ab.push a).push b).size % 2 = 0 ∧ Bounds ((ab.push a).push b) rho f g := by
  refine ⟨by simp only [Array.size_push]; omega, fun i => ?_⟩
  simp only [entry_push, Array.size_push]
  by_cases e : 2 * i = ab.size
  · rw [ite_eq_right (by omega), ite_eq_left e, ite_eq_left (by omega)]; exact hn
  · rw [ite_eq_right (by omega), ite_eq_right e, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.2 i

private theorem accept_bounds {ok : Int → Int → Cand → Bool} {rho : Nat} {f g : Int}
    (h : ∀ a b c, ok a b c = true → |a * f + b * g| ≤ rho) (cs : Array Cand) : Bounds (accept ok cs) rho f g := by
  refine (Array.foldl_induction (motive := fun _ (o : Array Nat) => o.size % 2 = 0 ∧ Bounds o rho f g)
    ⟨rfl, .empty _ _ _⟩ fun i o ho => ?_).2
  split
  · exact Bounds.push ho (h _ _ _ ‹_›)
  · split
    · exact Bounds.push ho (h _ _ _ ‹_›)
    · exact ho

private theorem select_bounds {ab : Array Nat} {rho : Nat} {f g : Int} (h : Bounds ab rho f g) (is : Array Nat) :
    Bounds (select ab is) rho f g := by
  unfold select
  refine (Array.foldl_induction (motive := fun _ (o : Array Nat) => o.size % 2 = 0 ∧ Bounds o rho f g)
    ⟨rfl, .empty _ _ _⟩ fun i o ho => ?_).2
  have := h is[i]
  unfold entry at this
  exact Bounds.push ho this

/-- A normal written in two others. -/
private theorem cross_le {p q r s a b f g : Int} {rho : Nat} (h1 : |p * f + q * g| ≤ rho) (h2 : |r * f + s * g| ≤ rho) :
    (cross p q r s : Int) * |a * f + b * g| ≤ ((cross a b r s + cross p q a b : Nat) : Int) * rho := by
  simp only [cross_eq]
  push_cast
  rw [← abs_mul, show (p * s - q * r) * (a * f + b * g) =
    (a * s - b * r) * (p * f + q * g) + (p * b - q * a) * (r * f + s * g) by ring, add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

private theorem pair_sound {ab : Array Nat} {rho rho' t i j : Nat} {a b f g : Int} (h : Bounds ab rho f g)
    (ht : rho ≤ t * rho') (hp : pair ab i j a b t = true) : |a * f + b * g| ≤ 2 * rho' := by
  simp only [pair, Bool.and_eq_true, decide_eq_true_eq] at hp
  have e := cross_le (a := a) (b := b) (h i) (h j)
  generalize cross (entry ab (2 * i)) (entry ab (2 * i + 1)) (entry ab (2 * j)) (entry ab (2 * j + 1)) = c at *
  generalize cross a b _ _ + cross _ _ a b = d at *
  have h1 : d * rho ≤ c * (2 * rho') :=
    calc d * rho ≤ d * (t * rho') := Nat.mul_le_mul_left _ ht
      _ = d * t * rho' := by ring
      _ ≤ 2 * c * rho' := Nat.mul_le_mul_right _ hp.2
      _ = _ := by ring
  have h2 : (d : Int) * rho ≤ c * (2 * rho') := by exact_mod_cast h1
  exact le_of_mul_le_mul_left (e.trans h2) (by exact_mod_cast hp.1)

private theorem implied_sound {B : Nat × Nat} {ab : Array Nat} {rho rho' t h : Nat} {a b f g : Int}
    (hf : f % 2 = 1) (h1 : |f| ≤ B.1) (h2 : |g| ≤ B.2) (h3 : Bounds ab rho f g) (ht : rho ≤ t * rho')
    (hp : implied B ab a b h t rho' = true) : |a * f + b * g| ≤ 2 * rho' := by
  simp only [implied, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · rw [hp, abs_le] at h1; omega
  · exact pair_sound h3 ht hp
  · exact pair_sound h3 ht hp
  · exact pair_sound h3 ht hp
  · have : |a| * B.1 + |b| * B.2 ≤ 2 * rho' := by
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast hp
    refine (abs_add_le _ _).trans (le_trans ?_ this)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

private theorem valid_sound {R D : Nat} {k : Kind} {K : Known} {s : State} (hf : s.f % 2 = 1) (h : K.Holds R D s)
    {t rho' : Nat} (ht : K.rho ≤ t * rho') (a b : Int) (c : Cand)
    (hv : valid R D k K (step k s).y a b c t rho' = true) : |a * (step k s).f + b * (step k s).g| ≤ rho' := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  suffices |2 * (a * (step k s).f + b * (step k s).g)| ≤ 2 * rho' by
    rw [abs_mul, abs_two] at this; omega
  rw [mul_add, mul_left_comm 2 b]
  rcases step_cases k s hf with ⟨_, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩
  · rw [show (step k s).y - bit k.inc = s.y by omega] at hv
    rw [e2, e3, ← mul_assoc]
    exact implied_sound hf h.1 h.2.1 h.2.2 ht hv.1.1
  · rw [show -(step k s).y - bit k.off = s.y by omega] at hv
    rw [e2, e3, show 2 * (a * s.g) + b * (s.g + sign k.swapAdd * s.f) =
      sign k.swapAdd * b * s.f + (2 * a + b) * s.g by ring]
    exact implied_sound hf h.1 h.2.1 h.2.2 ht (hv.2.resolve_left (by omega))
  · rw [show (step k s).y - bit k.inc = s.y by omega] at hv
    rw [e2, e3, show 2 * (a * s.f) + b * (s.g + sign k.keepAdd * s.f) =
      (2 * a + sign k.keepAdd * b) * s.f + b * s.g by ring]
    exact implied_sound hf h.1 h.2.1 h.2.2 ht (hv.1.2.resolve_left (by omega))

private theorem live_le {F G : Nat} {f g : Int} (hf : f % 2 = 1) (hg : g ≠ 0) (h1 : |f| ≤ F) (h2 : |g| ≤ G) :
    |f| ≤ (live F G).1 ∧ |g| ≤ (live F G).2 := by
  unfold live
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rw [abs_le] at h1 h2; omega
  · exact ⟨h1, h2⟩

private theorem nextBox_le {R D : Nat} {k : Kind} {K : Known} {s : State} (hf : s.f % 2 = 1) (h : K.Holds R D s)
    (hg : (step k s).g ≠ 0) :
    |(step k s).f| ≤ (nextBox R k K (step k s).y).1 ∧ |(step k s).g| ≤ (nextBox R k K (step k s).y).2 := by
  have ho := step_odd k s hf
  obtain ⟨h1, h2, -⟩ := h
  rw [abs_le] at h1 h2
  have left : ∀ A B : Nat × Nat, |(step k s).f| ≤ A.1 ∧ |(step k s).g| ≤ A.2 →
      |(step k s).f| ≤ (max A.1 B.1 : Nat) ∧ |(step k s).g| ≤ (max A.2 B.2 : Nat) := fun A B h => by omega
  have right : ∀ A B : Nat × Nat, |(step k s).f| ≤ B.1 ∧ |(step k s).g| ≤ B.2 →
      |(step k s).f| ≤ (max A.1 B.1 : Nat) ∧ |(step k s).g| ≤ (max A.2 B.2 : Nat) := fun A B h => by omega
  unfold nextBox
  rcases step_cases k s hf with ⟨_, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩
  · refine left _ _ ?_
    rw [show (step k s).y - bit k.inc = s.y by omega]
    split <;> exact live_le ho hg (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  · refine right _ _ ?_
    rw [show -(step k s).y - bit k.off = s.y by omega, ite_eq_right (by omega)]
    rcases sign_cases k.swapAdd with e | e <;> rw [e] at e3 <;>
      exact live_le ho hg (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  · refine left _ _ ?_
    rw [show (step k s).y - bit k.inc = s.y by omega, ite_eq_left hy]
    rcases sign_cases k.keepAdd with e | e <;> rw [e] at e3 <;>
      exact live_le ho hg (by rw [abs_le]; omega) (by rw [abs_le]; omega)

private theorem tighter_le {ab : Array Nat} {rho h F : Nat} {a b f g : Int} (hb : Bounds ab rho f g)
    (hF : |a * f + b * g| ≤ F) : |a * f + b * g| ≤ tighter ab rho h a b F := by
  unfold tighter
  dsimp only
  split
  · rename_i hc
    have e := cross_le (a := a) (b := b) (hb h) (hb ((h + 1) % (ab.size / 2)))
    rw [← Int.natCast_natAbs] at e hF ⊢
    exact_mod_cast le_min (by exact_mod_cast hF)
      ((Nat.le_div_iff_mul_le hc).2 (by rw [Nat.mul_comm]; exact_mod_cast e))
  · exact hF

private theorem cutBox_le {ab : Array Nat} {rho : Nat} {B : Nat × Nat} {f g : Int} (hf : f % 2 = 1) (hg : g ≠ 0)
    (hb : Bounds ab rho f g) (h : |f| ≤ B.1 ∧ |g| ≤ B.2) : |f| ≤ (cutBox ab rho B).1 ∧ |g| ≤ (cutBox ab rho B).2 := by
  unfold cutBox
  split
  · exact h
  · exact live_le hf hg (by simpa using tighter_le (a := 1) (b := 0) hb (by simpa using h.1))
      (by simpa using tighter_le (a := 0) (b := 1) hb (by simpa using h.2))

theorem atY_ofFn {α : Type} {n D : Nat} (F : Nat → α) (y : Int) (d : α) :
    atY (Array.ofFn (n := n) fun i => F i.val) D y d = if 0 ≤ y + D ∧ y + D < n then F (y + D).toNat else d := by
  unfold atY
  by_cases h : 0 ≤ y + D
  · rw [ite_eq_left h, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    by_cases h' : (y + D).toNat < n
    · rw [dite_eq_left h', ite_eq_left ⟨h, by omega⟩]; rfl
    · rw [dite_eq_right h', ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem atY_ofFn_of {α : Type} {n D : Nat} {F : Fin n → α} {y : Int} {d : α} {P : α → Prop} (hd : P d)
    (h : ∀ i : Fin n, (i.val : Int) - D = y → P (F i)) : P (atY (Array.ofFn F) D y d) := by
  unfold atY
  split
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    split
    · exact h _ (by dsimp only; omega)
    · exact hd
  · exact hd

theorem Known.Holds.next {T : Tune} {R : Nat} {k : Kind} {K : Known} {s : State} (hf : s.f % 2 = 1)
    (h : K.Holds R T.D s) (hg : (step k s).g ≠ 0) (hy : |(step k s).y| ≤ R) :
    (K.next T R k).Holds R T.D (step k s) := by
  have hs : Bounds (atY (K.next T R k).slabs T.D (step k s).y #[]) (K.next T R k).rho (step k s).f (step k s).g := by
    unfold Known.next
    extract_lets ps pt t rho' tol slabs
    have ht : K.rho ≤ t * rho' := by
      have : t = 2 ∨ t = 1 := by unfold t; split <;> simp
      unfold rho'
      rcases this with e | e <;> rw [e] <;> omega
    unfold slabs
    dsimp only
    refine atY_ofFn_of (P := fun ab => Bounds ab rho' _ _) (.empty _ _ _) fun i hi => ?_
    rw [hi]
    exact select_bounds (accept_bounds (valid_sound hf h ht) _) _
  rw [abs_le] at hy
  have e : atY (K.next T R k).box R (step k s).y (0, 0) =
      cutBox (atY (K.next T R k).slabs T.D (step k s).y #[]) (K.next T R k).rho (nextBox R k K (step k s).y) := by
    show atY (Array.ofFn (n := 2 * R + 1) fun i => cutBox (atY (K.next T R k).slabs T.D ((i.val : Int) - R) #[])
      (K.next T R k).rho (nextBox R k K ((i.val : Int) - R))) R _ _ = _
    rw [atY_ofFn (fun i : Nat => cutBox (atY (K.next T R k).slabs T.D ((i : Int) - R) #[])
      (K.next T R k).rho (nextBox R k K ((i : Int) - R))), ite_eq_left (by omega),
      show (((step k s).y + R).toNat : Int) - R = (step k s).y by omega]
  have := cutBox_le (step_odd k s hf) hg hs (nextBox_le hf h hg)
  rw [← e] at this
  exact ⟨this.1, this.2, hs⟩

private theorem first_holds {T : Tune} {R : Nat} {S : Start} (hd : 0 < S.d) (hR : S.y.natAbs ≤ R) {f g : Int}
    (h : S.has f g = true) : (Known.first T R S).Holds R T.D ⟨S.y, f, g⟩ := by
  simp only [Start.has, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, hM⟩, h1⟩, h2⟩ := h
  have hd' : (0 : Int) < S.d := by exact_mod_cast hd
  have scale : ∀ (u : Int) (c : Nat), u.natAbs * S.M ≤ c → |u * f| ≤ c := fun u c hu => by
    have : |u| * S.M ≤ c := by rw [← Int.natCast_natAbs]; exact_mod_cast hu
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left hM (abs_nonneg _)).trans this
  have e : atY (Known.first T R S).box R S.y (0, 0) = (S.M, max S.lo.natAbs S.hi.natAbs * S.M / S.d) := by
    show atY (Array.ofFn (n := 2 * R + 1) fun i => if (i.val : Int) - R = S.y then _ else _) R _ _ = _
    rw [atY_ofFn (fun i : Nat => if (i : Int) - R = S.y then
      (S.M, max S.lo.natAbs S.hi.natAbs * S.M / S.d) else (0, 0)), ite_eq_left (by omega), ite_eq_left (by omega)]
  refine ⟨by rw [e]; exact abs_le.2 ⟨by dsimp only; omega, hM⟩, ?_, ?_⟩
  · rw [e, ← Int.natCast_natAbs]
    have a := abs_le.1 (scale S.lo _ (Nat.mul_le_mul_right _ (le_max_left _ S.hi.natAbs)))
    have b := abs_le.1 (scale S.hi _ (Nat.mul_le_mul_right _ (le_max_right S.lo.natAbs _)))
    have c : ((g.natAbs * S.d : Nat) : Int) ≤ (max S.lo.natAbs S.hi.natAbs * S.M : Nat) := by
      rw [Nat.cast_mul, Int.natCast_natAbs, ← abs_of_pos hd', ← abs_mul, mul_comm g, abs_le]
      constructor <;> linarith
    exact_mod_cast (Nat.le_div_iff_mul_le hd).2 (by exact_mod_cast c)
  · unfold Known.first
    extract_lets rho x z ab
    dsimp only
    rw [atY_ofFn (fun i : Nat => if (i : Int) - T.D = S.y then ab else #[])]
    split
    · rw [ite_eq_left (by omega)]
      refine accept_bounds (fun a b _ hc => ?_) _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have u := abs_le.1 (scale _ _ hc.1)
      have v := abs_le.1 (scale _ _ hc.2)
      push_cast at u v
      refine le_of_mul_le_mul_right ?_ hd'
      rw [← abs_of_pos hd', ← abs_mul, abs_of_pos hd', abs_le]
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left h1 hb
        have := mul_le_mul_of_nonneg_left h2 hb
        constructor <;> linarith
      · have := mul_le_mul_of_nonpos_left h1 hb
        have := mul_le_mul_of_nonpos_left h2 hb
        constructor <;> linarith
    · exact .empty _ _ _

theorem Known.Holds.neg {K : Known} {R D : Nat} {y f g : Int} (h : K.Holds R D ⟨y, f, g⟩) :
    K.Holds R D ⟨y, -f, -g⟩ :=
  ⟨by simpa using h.1, by simpa using h.2.1, fun i => by
    have := h.2.2 i
    rw [← abs_neg] at this
    simpa [add_comm] using this⟩

/-- The first bounds hold for an input and for its negative. -/
theorem Known.Holds.first {T : Tune} {R : Nat} {S : Start} (hd : 0 < S.d) (hR : S.y.natAbs ≤ R) {s : State}
    (h : S.misses s = false) : (Known.first T R S).Holds R T.D s := by
  obtain ⟨y, f, g⟩ := s
  simp only [Start.misses, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨rfl, h | h⟩ := h
  · exact first_holds hd hR h
  · simpa using (first_holds (T := T) hd hR h).neg

/-- The entries describe the steps `j - 1, .., 0` of the run. -/
inductive Chain (r : Rule) (s : State) (D : Nat) : Nat → List Entry → Prop
  | nil : Chain r s D 0 []
  | cons {j : Nat} {e : Entry} {l : List Entry} : e.kind = r j →
    Bounds (atY e.slabs D (run r s j).y #[]) e.rho (run r s j).f (run r s j).g → Chain r s D j l →
    Chain r s D (j + 1) (e :: l)

theorem build_sound {T : Tune} {R : Nat} {r : Rule} {S : Start} (hd : 0 < S.d) {s : State} (hf : s.f % 2 = 1)
    (hs : S.misses s = false) : ∀ n, S.y.natAbs + n ≤ R → (run r s n).g ≠ 0 →
    (build T R r S n).1.Holds R T.D (run r s n) ∧ Chain r s T.D n (build T R r S n).2
  | 0, hR, _ => ⟨.first hd (by omega) hs, .nil⟩
  | n + 1, hR, hg => by
    have hg' : (run r s n).g ≠ 0 := fun h => hg (run_of_g_zero r s (Nat.le_succ n) h).1
    have ih := build_sound (T := T) (R := R) (r := r) hd hf hs n (by omega) hg'
    have hy : s.y = S.y := by
      simp only [Start.misses, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1
    have hb := run_y_abs_le r s (n + 1)
    rw [hy, ← Int.natCast_natAbs S.y] at hb
    exact ⟨ih.1.next (run_odd r s hf n) hg (hb.trans (by exact_mod_cast hR)), .cons rfl ih.1.2.2 ih.2⟩

end NistP.Inversion.Tree
