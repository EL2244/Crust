import Rime.Counted.Proof.Samplers.Scale
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ}
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
namespace Samplers
def notches (y : Fin 256 → ℤ) (e : Fin 256) : ℕ × ℕ := (if y e < 0 then 256 - e.val else 512 - e.val, (y e).natAbs)
theorem times_notches (p y : Fin 256 → ℤ) (k : Fin 256) :
    Rime.times p y k = ((List.ofFn (notches y)).map fun h => (h.2 : ℤ) * thrice p (k + h.1)).sum := by
  rw [List.map_ofFn, List.sum_ofFn, Rime.times]
  refine sum_congr rfl fun d _ => ?_
  have e₁ : Fin.ofNat 256 (k + (256 - d)) = k - d := Fin.ext (by rw [Fin.val_sub]; simp; omega)
  have e₂ : Fin.ofNat 256 (k + (512 - d)) = k - d := Fin.ext (by rw [Fin.val_sub]; simp; omega)
  have := d.2; have := k.2
  simp only [Function.comp, notches, Fin.le_def]
  by_cases e : y d < 0
  · rw [if_pos e, thrice, e₁, Int.ofNat_natAbs_of_nonpos e.le]; split_ifs <;> first | omega | ring
  · rw [if_neg e, thrice, e₂, Int.natAbs_of_nonneg (not_lt.1 e)]; split_ifs <;> first | omega | ring
def hoisted (A : ℕ) (p : Fin 256 → ℤ) (m : Fin 640) : ℕ := if (256 ≤ m.val ∧ m.val < 512 ↔ p (.ofNat 256 m) < 0) then 2 ^ A + (p (.ofNat 256 m)).natAbs
  else 2 ^ A - (p (.ofNat 256 m)).natAbs
theorem hoisted_eq {A : ℕ} {p : Fin 256 → ℤ} (h : ∀ k, (p k).natAbs < 2 ^ A) (m : Fin 640) :
    (hoisted A p m : ℤ) = 2 ^ A + thrice p m ∧ hoisted A p m < 2 ^ (A + 1) := by
  have := h (.ofNat 256 m); have e : ((2 ^ A : ℕ) : ℤ) = 2 ^ A := by push_cast; rfl
  unfold hoisted thrice; rw [pow_succ]; generalize 2 ^ A = B at *; split_ifs <;> omega
theorem hoisted_made (A : ℕ) : Made (2 * A + 137) fun c => A ≤ 28 → ∀ E (p : Fin 256 → ℤ) w, table (sized 32) p w → (∀ k, (p k).natAbs < 2 ^ A) →
    Ev E w (hoisted A p) (table (sized (A + 2))) c 220000 :=
  ⟨_, fun hA E p w g b => by
    have : Has _ p w := ⟨g⟩; have : Fixed A := ⟨⟩
    have h := Ev.tab (E := E) (v := w) (f := hoisted A p) (r := sized _) fun i => Ev.as (e' := hoisted A p i.a) (Ev.once
      (x := (i.a.val, p ⟨i.a.val % 2 ^ 8, Nat.mod_lt _ (by decide)⟩)) (r := both (sized 11) (sized 32)) (r' := sized _)
      (f := fun z => if (256 ≤ z.1 ∧ z.1 < 512 ↔ z.2 < 0) then 2 ^ A + z.2.natAbs else 2 ^ A - z.2.natAbs)
      (have : Ev E (pair w i.w) (⟨i.a.val % 2 ^ 8, Nat.mod_lt _ (by decide)⟩ : Fin 256) (sized _) _ _ :=
        (inferInstance : Ev E (pair w i.w) (i.a.val % 2 ^ 8) _ _ _).fin rfl
      (inferInstance : Ev E (pair w i.w) (i.a.val, p _) (both (sized _) (sized _)) _ _).as fun _ e => ⟨sized_le (by decide +kernel) e.1, e.2⟩)
      fun z => inferInstance) fun _ => id
    refine h.mono (fun _ t i => ⟨(t i).1, (t i).1 ▸ size_lt.2 (hoisted_eq b i).2⟩) ?_
    clear h; simp only [wd_eq, sz, show Nat.size 640 = 10 ∧ Nat.size 8 = 4 by decide +kernel]; omega,
    Sized.out.trans (by simp only [sz, show Nat.size 640 = 10 ∧ Nat.size 8 = 4 by decide +kernel, Nat.size_pow]; omega)⟩
theorem weigh_made : Made 75 fun c => ∀ A E (l : List (ℕ × ℕ)) (T : Fin 640 → ℕ) (k : Fin 128) u t, many (both (upto 512) (sized (A + 1))) 256 l u →
    table (sized (A + 2)) T t → Ev E (pair (pair u t) (num k)) (l.map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum (sized (2 * A + 11)) c
      (256 * (A * A + 7 * A + 130) + 30) :=
  ⟨_, fun A E l T k u t p p' => by
    have L : Ev E (pair (pair u t) (num k)) l (many _ 256) (.comp .fst .fst) 3 := ⟨_, _, rfl, p, le_rfl⟩
    refine (L.walk (c'' := ap .add (.comp .snd .fst) (ap .mul (.comp .snd .snd) (ap .get (.comp .snd (.comp .fst (.comp .fst .fst)))
        (ap .add (.comp .snd (.comp .fst .fst)) (.comp .fst .snd))))) (m'' := A * A + 7 * A + 98)
      (fun d s => s = num (d.map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum ∧ (d.map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum ≤ d.length * 2 ^ (2 * A + 1))
      (ev_num 0 1) (fun _ e => ⟨e.1, by simp⟩) (fun d y r e a s q q' => ?_) fun s q => sized_num.2 ⟨q.1, size_lt.2 ?_⟩).le ?_
    · have l' := done_lt e p.1
      have B : 2 ^ (2 * A + 9) = 256 * 2 ^ (2 * A + 1) := by ring
      have S : Ev E (pair (pair (pair (pair u t) (num k)) s) a) (d.map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum (sized (2 * A + 10)) _ 3 :=
        Ev.soFar (sized_num.2 ⟨q'.1, size_lt.2 (q'.2.trans_lt (B ▸ Nat.mul_lt_mul_of_pos_right l' (by positivity)))⟩)
      have K : Ev E (pair (pair (pair (pair u t) (num k)) s) a) k.val (sized 8) (.comp .snd (.comp .fst .fst)) 5 :=
        ⟨_, _, rfl, ⟨rfl, fin_size (b := 7) le_rfl k⟩, le_rfl⟩
      have Y : Ev E (pair (pair (pair (pair u t) (num k)) s) a) y.1 (sized 11) (.comp .fst .snd) 3 :=
        ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized q.1), le_rfl⟩
      have Z : Ev E (pair (pair (pair (pair u t) (num k)) s) a) y.2 (sized (A + 1)) (.comp .snd .snd) 3 := ⟨_, _, rfl, q.2, le_rfl⟩
      have i : k + y.1 < 640 := by have := q.1.2; omega
      have I : Ev E _ (Fin.ofNat 640 (k + y.1)) (sized 11) _ _ := ((Ev.plus K Y).tight (size_lt.2 (show k + y.1 < 2 ^ 10 by omega))).fin (Nat.mod_eq_of_lt i)
      have R : Ev E (pair (pair (pair (pair u t) (num k)) s) a) T (table (sized (A + 2))) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 := ⟨_, _, rfl, p', le_rfl⟩
      have V : Ev E _ (T (.ofNat 640 (k + y.1))) (sized (A + 2)) _ _ := R.op .get I fun _ _ hu hu' => ⟨hu'.1 ▸ hu _, Nat.mul_le_mul_left 2 hu'.2⟩
      have b : y.2 * T (.ofNat 640 (k + y.1)) < 2 ^ (2 * A + 1) := by
        rw [show 2 * A + 1 = A + (A + 1) by ring, pow_add]; exact Nat.mul_lt_mul'' (size_lt.1 Z.bound) (size_lt.1 V.bound)
      have M := (inferInstance : Ev E (pair (pair (pair (pair u t) (num k)) s) a) (y.2 * T (.ofNat 640 (k + y.1))) (sized _) _ _).tight (size_lt.2 b)
      refine ((Ev.plus S M).as fun _ t => ⟨by rw [t.1]; simp [code], ?_⟩).le (by ring_nf; omega)
      have := q'.2
      simp only [List.map_append, List.sum_append, List.length_append, List.map_singleton, List.sum_singleton, List.length_singleton, add_one_mul d.length]; omega
    · exact (q.2.trans (Nat.mul_le_mul_right _ p.1)).trans_lt (by rw [show 2 * A + 10 = 2 * A + 1 + 9 by ring, pow_add (2 : ℕ) _ 9]; have := Nat.two_pow_pos (2 * A + 1); omega)
    · simp only [sz]; omega, Sized.out.trans (by decide +kernel)⟩
def lowHalf (p y : Fin 256 → ℤ) (k : Fin 128) : ℤ := Rime.times p y (k.castLE (by decide))
theorem low_eq {A : ℕ} {p : Fin 256 → ℤ} (h : ∀ k, (p k).natAbs < 2 ^ A) (k : Fin 128) : ∀ l : List (ℕ × ℕ), (∀ y ∈ l, y.1 ≤ 512) →
    (l.map fun h => (h.2 : ℤ) * thrice p (k + h.1)).sum = diff (l.map fun h => h.2 * hoisted A p (.ofNat 640 (k + h.1))).sum ((l.map (·.2)).sum * 2 ^ A)
  | [], _ => by simp [diff]
  | y :: l, g => by
    have := low_eq h k l fun z e => g z (by simp [e])
    have e := (hoisted_eq h (.ofNat 640 (k + y.1))).1
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := g y (by simp); omega)] at e
    simp only [diff, List.map_cons, List.sum_cons] at *; push_cast at *; rw [this, e]; ring
theorem abs_times {p y : Fin 256 → ℤ} {P Y : ℤ} (h : ∀ k, |p k| ≤ P) (h' : ∀ k, |y k| ≤ Y) (k) : |Rime.times p y k| ≤ 256 * (P * Y) :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun e _ => by
    rw [abs_mul]; exact mul_le_mul (by split_ifs <;> simp [h]) (h' e) (abs_nonneg _) ((abs_nonneg _).trans (h 0))).trans (by simp))
theorem low_made (A : ℕ) : Made (2 * A + 533) fun c => A ≤ 28 → ∀ E (p y : Fin 256 → ℤ) u w, table (sized 32) p u → table (sized 32) y w →
    (∀ k, (p k).natAbs < 2 ^ A) → (∀ k, (y k).natAbs < 2 ^ A) →
    Ev E (pair u w) (lowHalf p y) (table (sized (2 * A + 14))) c (32768 * (A * A + 7 * A + 130) + 450000) :=
  ⟨_, fun hA E p y u w g g' b b' => by
    have : Has _ y w := ⟨g'⟩
    have m (e) : (notches y e).1 ≤ 512 := by unfold notches; split_ifs <;> omega
    have L : Ev E (pair u w) (List.ofFn (notches y)) (many (both (upto 512) (sized (A + 1))) 256) _ _ :=
      ((Ev.tab (f := notches y) (r := both (sized (max (wd 256) (wd 512))) (sized 32)) fun i => by unfold notches; infer_instance).unload.as fun _ ⟨f, e, t⟩ =>
        many_spine ⟨f, e, fun i => ⟨⟨(t i).1.1, m i⟩, (t i).2.1, (t i).2.1 ▸ size_lt.2 (b' i)⟩⟩ le_rfl)
    have N : Ev E (pair u w) (((List.ofFn (notches y)).map (·.2)).sum * 2 ^ A) (sized 72) _ _ :=
      ((inferInstance : Ev E (pair u w) (∑ e, (y e).natAbs) (sized _) _ _).shl ((ev_cst (b := 5) (N := 28) hA (by decide)).as fun _ => upto_sized) hA).as
        fun _ t => by rw [List.map_ofFn, List.sum_ofFn]; exact sized_le (by decide +kernel) t
    have H := ((L.two ((ev_fst g).comp fun t q => (hoisted_made A).spec hA E p t q b)).two N).comp (r' := table (sized _))
      fun s ⟨_, n, e, ⟨u', t, e', q, q'⟩, q''⟩ => Ev.tab (f := lowHalf p y) (fun i =>
      ((Ev.comp (e := ()) (r := fun _ x => x = pair (pair u' t) (num i.a)) (c := .pair (.comp .fst .fst) .snd)
        ⟨_, 5, rfl, by rw [e, e', i.ok.1]; rfl, le_rfl⟩ fun _ x => x ▸ weigh_made.spec A E _ _ i.a u' t q q').via
        (⟨_, 3, rfl, by rw [e]; exact q'', le_rfl⟩ : Ev E (pair s i.w) (((List.ofFn (notches y)).map (·.2)).sum * 2 ^ A) (sized 72) (.comp .snd .fst) 3)
        (diff_made.spec _ 72 E _ _)).as fun _ t => by
          rw [lowHalf, times_notches]; exact (low_eq b i.a _ (List.forall_mem_ofFn_iff.2 m)).symm ▸ t)
    have B {z : ℤ} (h : z.natAbs < 2 ^ A) : |z| ≤ 2 ^ A := by rw [Int.abs_eq_natAbs]; exact_mod_cast h.le
    refine H.mono (fun _ t i => ⟨(t i).1, (t i).1 ▸ size_abs (n := 2 * A + 10) ((abs_times (fun k => B (b k)) (fun k => B (b' k)) _).trans_lt ?_)⟩) ?_
    · rw [show 2 * A + 10 = A + A + 10 by ring, pow_add, pow_add]; have : (0 : ℤ) < 2 ^ A * 2 ^ A := by positivity
      linarith
    · clear H; simp only [wd_eq, sz, sz', show Nat.size 28 = 5 by decide +kernel]; omega,
    Sized.out.trans (by simp only [wd_eq, sz, sz']; omega)⟩

end Samplers
end Rime.Counted
