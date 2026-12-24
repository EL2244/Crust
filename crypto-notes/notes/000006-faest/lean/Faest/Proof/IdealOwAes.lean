import Faest.Proof.IdealOwKey
import Faest.Proof.OwPrp
/-! Values of an ideal cipher under a key that has not been used. -/
namespace Faest.Ideal.Ow
open Prog hiding pure bind
variable {κ n : Nat}

theorem aes_lazy_append {c : CipherQ κ n} {u : Tab κ n} (hu : ∀ e ∈ u, e.k ≠ c.key) (t : Tab κ n) :
    lazyE c (t ++ u) = (lazyE c t).bind fun r => .pure (r.1, r.2 ++ u) := by
  have h1 : find c (t ++ u) = find c t := by
    unfold find
    rw [List.find?_append, (List.find?_eq_none (l := u)).2 fun e he => by simp [hu e he], Option.or_none]
  have h2 : used c (t ++ u) = used c t := by
    unfold used
    rw [List.filter_append, (List.filter_eq_nil_iff (l := u)).2 fun e he => by simp [hu e he], List.append_nil]
  unfold lazyE
  rw [h1, h2]
  split
  · rfl
  · rw [bind_assoc']; rfl

def aes_tab (k : BitVec κ) (l : List (BitVec n × BitVec n)) : Tab κ n := l.map fun p => ⟨true, k, p.1, p.2⟩

def aes_lz (x : BitVec n) (l : List (BitVec n × BitVec n)) : Prog Sig.empty (BitVec n × List (BitVec n × BitVec n)) :=
  match (l.find? (·.1 = x)).map (·.2) with
  | some a => .pure (a, l)
  | none => (permStep n (l.map (·.2))).bind fun a => .pure (a, (x, a) :: l)

theorem aes_lazy_tab (k : BitVec κ) (x : BitVec n) (l) :
    lazyE ⟨true, k, x⟩ (aes_tab k l) = (aes_lz x l).bind fun r => .pure (r.1, aes_tab k r.2) := by
  have h1 : find ⟨true, k, x⟩ (aes_tab k l) = (l.find? (·.1 = x)).map (·.2) := by
    simp [find, aes_tab, List.find?_map, Function.comp_def]
  have h2 : used ⟨true, k, x⟩ (aes_tab k l) = l.map (·.2) := by
    simp [used, aes_tab, List.filter_map, Function.comp_def, List.filter_eq_self.2]
  unfold lazyE aes_lz
  rw [h1, h2]
  cases (l.find? (·.1 = x)).map (·.2)
  rotate_left
  · rfl
  · dsimp only; rw [bind_assoc']; rfl

theorem aes_reveal_key (k k' : BitVec κ) (xs : List (BitVec n)) : ∀ l (g : List (BitVec n) → Rat),
    (reveal k xs (aes_tab k l)).expect (fun r => g r.1) = (reveal k' xs (aes_tab k' l)).expect fun r => g r.1 := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    intro l g
    simp only [reveal, aes_lazy_tab, expect_bind, expect_pure]
    congr 1; funext r
    exact ih r.2 fun v => g (r.1 :: v)

theorem aes_cnt_zero {t : Tab κ n} {k} (h : ∀ e ∈ t, e.k ≠ k) : cnt k t = 0 :=
  List.countP_eq_zero.2 fun e he => by simpa using h e he

theorem aes_one (a : BitVec n) (ys) (t : Tab κ n) (k) (ht : WF t) (h : ∀ e ∈ t, e.k ≠ k) :
    cexp t (fun E => ind ([a].map (E.enc k) = ys)) ≤ 1 / 2 ^ n := by
  have := cexp_window ht (k := k) (xs := [a]) (by simp) (fun e he e' => absurd e' (h e he)) (m := 0)
    (by simp [aes_cnt_zero h]) (Nat.two_pow_pos _) ys
  simpa [Rat.sub_eq_add_neg] using this

theorem aes_two (hn : 1 < 2 ^ n) {a b : BitVec n} (hab : a ≠ b) (ys) (t : Tab κ n) (k) (ht : WF t) (h : ∀ e ∈ t, e.k ≠ k) :
    cexp t (fun E => ind ([a, b].map (E.enc k) = ys)) ≤ 1 / 2 ^ n * (1 / (2 ^ n - 1)) := by
  have hp : (0 : Rat) ≤ 1 / (2 ^ n - 1) := by
    have := Rat.natCast_lt_natCast.2 hn
    simp only [Rat.natCast_pow, Rat.natCast_ofNat] at this
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (by grind))
  have s1 := cexp_step ht ⟨true, k, a⟩ fun v E => ind ([v] = ys.take 1) * ind ([b].map (E.enc k) = ys.drop 1)
  have s2 := cexp_step ht ⟨true, k, a⟩ fun v _ => 1 / (2 ^ n - 1) * ind ([v] = ys.take 1)
  have s3 := expect_mono_on (all_lazyE ht ⟨true, k, a⟩)
    (f := fun r => cexp r.2 fun E => ind ([r.1] = ys.take 1) * ind ([b].map (E.enc k) = ys.drop 1))
    (g := fun r => cexp r.2 fun _ => 1 / (2 ^ n - 1) * ind ([r.1] = ys.take 1)) fun r ⟨h1, _, h2⟩ => by
    rw [cexp_mul_left, cexp_const h1, Rat.mul_comm (1 / _)]
    refine Rat.mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
    have c : cnt k r.2 ≤ 1 ∧ ∀ e ∈ r.2, e.k = k → e.x ∉ [b] := by
      rcases h2 with g | ⟨-, -, g⟩ <;> rw [g]
      · exact ⟨by simp [aes_cnt_zero h], fun e he e' => absurd e' (h e he)⟩
      · refine ⟨?_, fun e he e' => ?_⟩
        · have := aes_cnt_zero h
          unfold cnt at *; rw [List.countP_cons, this]; split <;> omega
        · rcases List.mem_cons.1 he with rfl | he
          · simpa [mk] using hab
          · exact absurd e' (h e he)
    have := cexp_window h1 (k := k) (xs := [b]) (by simp) c.2 (m := 1) (by simpa using c.1) hn (ys.drop 1)
    simpa using this
  rw [← s1, ← s2, cexp_mul_left] at s3
  have s4 := Rat.mul_le_mul_of_nonneg_left (aes_one a (ys.take 1) t k ht h) hp
  rw [Rat.mul_comm (1 / 2 ^ n)]
  refine Rat.le_trans (cexp_mono fun E _ _ => ?_) (Rat.le_trans s3 s4)
  rw [← ind_and]
  exact ind_mono fun e => by subst e; exact ⟨rfl, rfl⟩

theorem aes_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

def aes_pts (β : Nat) (x : BitVec n) : List (BitVec n) := (List.range β).map fun b => x ^^^ .ofNat _ b

end Faest.Ideal.Ow
