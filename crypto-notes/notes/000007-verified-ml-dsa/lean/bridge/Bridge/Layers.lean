import Bridge.Facts
/-! The loops of Algorithms 41 and 42 in note 000003, layer by layer. -/
namespace Bridge
open PQ.Spec.Dsa

/-- The counter of roots is `a len` before the layer of `len` and `b len` after it. -/
def chain (a b : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | m, l :: ls => m == a l && chain a b (b l) ls
theorem fold_layers {P : Type} (F : P × Nat → Nat → P × Nat) (L : P → Nat → P) (I : P → Prop) (a b : Nat → Nat) (ls : List Nat)
    (h : ∀ w l, l ∈ ls → I w → F (w, a l) l = (L w l, b l) ∧ I (L w l)) (w : P) (m : Nat) (hc : chain a b m ls = true) (hw : I w) :
    (ls.foldl F (w, m)).1 = ls.foldl L w := by
  induction ls generalizing w m with
  | nil => rfl
  | cons l ls ih =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨e, i⟩ := h w l (.head _) hw
    rw [List.foldl_cons, List.foldl_cons, hc.1, e]
    exact ih (fun w l hl => h w l (.tail _ hl)) _ _ hc.2 i
theorem at_map (f : Int → Int) (w : Poly) {j : Nat} (h : j < 256) : Poly.at (w.map f) j = f (w.at j) := by
  simp [Poly.at, h]
theorem at_map2 (f : Int → Int → Int) (a b : Poly) {j : Nat} (h : j < 256) :
    (Poly.map2 f a b).at j = f (a.at j) (b.at j) := at_poly _ h
/-- A loop of butterflies on the positions j and j + len. -/
theorem butterflies (step : Poly → Nat → Poly) (lo hi : Int → Int → Int) (start len : Nat)
    (h : ∀ w j i, j < start + len → (step w j).at i =
      if i = j then lo (w.at j) (w.at (j + len)) else if i = j + len then hi (w.at j) (w.at (j + len)) else w.at i)
    (w : Poly) (n : Nat) (hn : n ≤ len) (i : Nat) :
    ((List.range' start n).foldl step w).at i =
      if start ≤ i ∧ i < start + n then lo (w.at i) (w.at (i + len))
      else if start + len ≤ i ∧ i < start + len + n then hi (w.at (i - len)) (w.at i) else w.at i := by
  induction n generalizing i with
  | zero => rw [if_neg (by omega), if_neg (by omega)]; rfl
  | succ n ih =>
    have ih := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, h _ _ _ (by omega), ih, ih, ih,
      if_neg (c := start ≤ start + 1 * n ∧ _) (by omega), if_neg (c := start + len ≤ start + 1 * n ∧ _) (by omega),
      if_neg (c := start ≤ start + 1 * n + len ∧ _) (by omega),
      if_neg (c := start + len ≤ start + 1 * n + len ∧ _) (by omega)]
    by_cases a : i = start + 1 * n
    · subst a; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg a]
      by_cases b : i = start + 1 * n + len
      · subst b; rw [if_pos rfl, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
      · rw [if_neg b]; congr 1; · apply propext; omega
        congr 1; apply propext; omega
/-- One value of len: block b uses the root number m b. -/
theorem layer (step : Nat → Poly → Nat → Poly) (next : Nat → Nat) (lo hi : Nat → Int → Int → Int) (len : Nat) (h0 : 0 < len)
    (h : ∀ m w j i, j + len < 256 → (step m w j).at i =
      if i = j then lo m (w.at j) (w.at (j + len)) else if i = j + len then hi m (w.at j) (w.at (j + len)) else w.at i)
    (w : Poly) (m0 : Nat) (n : Nat) (hn : 2 * len * n ≤ 256) :
    let r := ((List.range n).map (2 * len * ·)).foldl (init := (w, m0)) fun (s : Poly × Nat) start =>
      ((List.range' start len).foldl (step (next s.2)) s.1, next s.2)
    r.2 = Nat.repeat next n m0 ∧ ∀ i, r.1.at i =
      if i < 2 * len * n then
        if i % (2 * len) < len then lo (Nat.repeat next (i / (2 * len) + 1) m0) (w.at i) (w.at (i + len))
        else hi (Nat.repeat next (i / (2 * len) + 1) m0) (w.at (i - len)) (w.at i)
      else w.at i := by
  induction n with
  | zero => exact ⟨rfl, fun i => by simp⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hn
    obtain ⟨e, ih⟩ := ih (by omega)
    simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [e]; rfl, fun i => ?_⟩
    rw [butterflies _ (lo _) (hi _) _ len (fun w j i hj => h _ w j i (by omega)) _ len (Nat.le_refl _), ih, ih, ih, e, Nat.mul_succ]
    generalize hS : 2 * len * n = S at *
    by_cases a : i < S
    · rw [if_neg (by omega), if_neg (by omega), if_pos a, if_pos (c := i < S + _) (by omega)]
    by_cases b : i < S + 2 * len
    · have dv : i / (2 * len) = n := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm n]; omega)
      have md : i % (2 * len) = i - S := by have := Nat.div_add_mod i (2 * len); rw [dv] at this; omega
      rw [if_pos b, dv, md, if_neg a]
      by_cases c : i - S < len
      · rw [if_pos (by omega), if_pos c, if_neg (by omega)]; rfl
      · rw [if_neg (by omega), if_pos (by omega), if_neg c, if_neg (by omega)]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg a, if_neg b]
def zeta (m : Nat) : Int := zetas.getD m 0
/-- A layer of Algorithm 41; its first root has the number 128 / len. -/
def forward (w : Poly) (len : Nat) : Poly := poly fun i =>
  let z := zeta (128 / len + i / (2 * len))
  if i % (2 * len) < len then (w.at i + z * w.at (i + len) % q) % q else (w.at (i - len) - z * w.at i % q) % q
/-- A layer of Algorithm 42. -/
def backward (w : Poly) (len : Nat) : Poly := poly fun i =>
  let z := -zeta (256 / len - 1 - i / (2 * len))
  if i % (2 * len) < len then (w.at i + w.at (i + len)) % q else z * ((w.at (i - len) - w.at i) % q) % q
theorem repeat_succ (n m : Nat) : Nat.repeat (· + 1) n m = m + n := by
  induction n with | zero => rfl | succ n ih => simp only [Nat.repeat, ih]; omega
theorem repeat_pred (n m : Nat) : Nat.repeat (· - 1) n m = m - n := by
  induction n with | zero => rfl | succ n ih => simp only [Nat.repeat, ih]; omega
def lens : List Nat := [128, 64, 32, 16, 8, 4, 2, 1]
def fwd (s : Poly × Nat) (len : Nat) : Poly × Nat :=
    (starts len).foldl (init := s) (fun (s : Poly × Nat) start =>
      ((List.range' start len).foldl (init := s.1) fun w j =>
        (w.put (j + len) ((w.at j - zetas.getD (s.2 + 1) 0 * w.at (j + len) % q) % q)).put j
          (((w.put (j + len) ((w.at j - zetas.getD (s.2 + 1) 0 * w.at (j + len) % q) % q)).at j +
            zetas.getD (s.2 + 1) 0 * w.at (j + len) % q) % q), s.2 + 1))
theorem forward_step (w : Poly) (len m : Nat) (hl : len ∈ lens) (hm : m = 128 / len - 1) :
    fwd (w, m) len = (forward w len, 256 / len - 1) := by
  subst hm
  have f : 0 < len ∧ 2 * len * (256 / (2 * len)) = 256 ∧ 128 / len - 1 + 256 / (2 * len) = 256 / len - 1 ∧ 0 < 128 / len := by
    revert len; decide
  obtain ⟨e, a⟩ := layer (fun m w j => (w.put (j + len) ((w.at j - zeta m * w.at (j + len) % q) % q)).put j
      (((w.put (j + len) ((w.at j - zeta m * w.at (j + len) % q) % q)).at j + zeta m * w.at (j + len) % q) % q))
    (· + 1) (fun m a b => (a + zeta m * b % q) % q) (fun m a b => (a - zeta m * b % q) % q) len f.1
    (fun m w j i h => by rw [at_put _ (by omega), at_put _ h, at_put _ h, if_neg (c := j = j + len) (by omega)])
    w (128 / len - 1) (256 / (2 * len)) (by omega)
  refine Prod.ext (poly_ext fun i hi => (a i).trans ?_) (e.trans (by rw [repeat_succ]; exact f.2.2.1))
  rw [if_pos (by omega), forward, at_poly _ hi, repeat_succ,
    show 128 / len - 1 + (i / (2 * len) + 1) = 128 / len + i / (2 * len) by omega]
theorem ntt_layers (w : Poly) : ntt w = lens.foldl forward w := by
  refine .trans ?_ (fold_layers fwd forward (fun _ => True) (128 / · - 1) (256 / · - 1) lens
    (fun w l hl _ => ⟨forward_step w l _ hl rfl, trivial⟩) w 0 (by decide) trivial)
  unfold ntt lens
  exact congrArg (fun F => (List.foldl F (w, 0) _).1) (funext fun _ => funext fun _ => rfl)
def bwd (s : Poly × Nat) (len : Nat) : Poly × Nat :=
    (starts len).foldl (init := s) (fun (s : Poly × Nat) start =>
      ((List.range' start len).foldl (init := s.1) fun w j =>
        let t := w.at j
        let w := w.put j ((t + w.at (j + len)) % q)
        let w := w.put (j + len) ((t - w.at (j + len)) % q)
        w.put (j + len) (-zetas.getD (s.2 - 1) 0 * w.at (j + len) % q), s.2 - 1))
theorem backward_step (w : Poly) (len m : Nat) (hl : len ∈ lens) (hm : m = 256 / len) :
    bwd (w, m) len = (backward w len, 128 / len) := by
  subst hm
  have f : 0 < len ∧ 2 * len * (256 / (2 * len)) = 256 ∧ 256 / len - 256 / (2 * len) = 128 / len := by
    revert len; decide
  obtain ⟨e, a⟩ := layer (fun m w j =>
        let t := w.at j
        let w := w.put j ((t + w.at (j + len)) % q)
        let w := w.put (j + len) ((t - w.at (j + len)) % q)
        w.put (j + len) (-zeta m * w.at (j + len) % q))
    (· - 1) (fun _ a b => (a + b) % q) (fun m a b => -zeta m * ((a - b) % q) % q) len f.1
    (fun m w j i h => by
      have h' : j < 256 := by omega
      simp only [at_put _ h, at_put _ h', if_neg (show ¬ j + len = j by omega), ite_true]
      by_cases a : i = j
      · rw [if_neg (by omega), if_neg (by omega), if_pos a, if_pos a]
      · simp only [if_neg a]; split <;> rfl)
    w (256 / len) (256 / (2 * len)) (by omega)
  refine Prod.ext (poly_ext fun i hi => (a i).trans ?_) (e.trans (by rw [repeat_pred]; exact f.2.2))
  rw [if_pos (by omega), backward, at_poly _ hi, repeat_pred,
    show 256 / len - (i / (2 * len) + 1) = 256 / len - 1 - i / (2 * len) by omega]
theorem nttInv_layers (w : Poly) :
    nttInv w = ([1, 2, 4, 8, 16, 32, 64, 128].foldl backward w).map fun x : Int => 8347681 * x % q := by
  rw [← fold_layers bwd backward (fun _ => True) (256 / ·) (128 / ·) lens.reverse
    (fun w l hl _ => ⟨backward_step w l _ (List.mem_reverse.1 hl) rfl, trivial⟩) w 256 (by decide) trivial |>.trans
      (show _ = [1, 2, 4, 8, 16, 32, 64, 128].foldl backward w by rw [show lens.reverse = [1, 2, 4, 8, 16, 32, 64, 128] from rfl]),
    show lens.reverse = [1, 2, 4, 8, 16, 32, 64, 128] from rfl]
  unfold nttInv
  exact congrArg (fun F => (List.foldl F (w, 256) _).1.map fun x : Int => 8347681 * x % q) (funext fun _ => funext fun _ => rfl)

end Bridge
