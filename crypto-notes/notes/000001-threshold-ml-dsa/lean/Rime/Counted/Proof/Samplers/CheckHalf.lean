import Rime.Counted.Proof.Samplers.Accept
import Rime.Counted.Proof.Samplers.CheckLow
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
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ}
set_option maxRecDepth 20000
set_option exponentiation.threshold 400
namespace Samplers
def term (f : Fin 256 → ℤ) (k e : ℕ) : ℤ := ((notches f (.ofNat 256 e)).2 : ℤ) * thrice f (k + (notches f (.ofNat 256 e)).1)
theorem term_eq (f : Fin 256 → ℤ) {k e : ℕ} (hk : k < 256) (he : e < 256) :
    term f k e = (if e ≤ k then 1 else -1) * f (.ofNat 256 (k + 256 - e)) * f (.ofNat 256 e) := by
  have e₁ : Fin.ofNat 256 (k + (256 - e)) = Fin.ofNat 256 (k + 256 - e) := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have e₂ : Fin.ofNat 256 (k + (512 - e)) = Fin.ofNat 256 (k + 256 - e) := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  simp only [term, notches, Fin.val_ofNat, Nat.mod_eq_of_lt he]
  by_cases h : f (.ofNat 256 e) < 0
  · rw [if_pos h, thrice, e₁, Int.ofNat_natAbs_of_nonpos h.le]; split_ifs <;> first | omega | ring
  · rw [if_neg h, thrice, e₂, Int.natAbs_of_nonneg (not_lt.1 h)]; split_ifs <;> first | omega | ring
def across (k e : ℕ) : ℕ := if e ≤ k then k - e else k + 256 - e
theorem term_across (f : Fin 256 → ℤ) {k e : ℕ} (hk : k < 256) (he : e < 256) : term f k (across k e) = term f k e := by
  have l : across k e < 256 := by unfold across; split_ifs <;> omega
  have e₁ : Fin.ofNat 256 (k + 256 - across k e) = Fin.ofNat 256 e := Fin.ext (by simp only [Fin.val_ofNat, across]; split_ifs <;> omega)
  have e₂ : Fin.ofNat 256 (across k e) = Fin.ofNat 256 (k + 256 - e) := Fin.ext (by simp only [Fin.val_ofNat, across]; split_ifs <;> omega)
  have e₃ : across k e ≤ k ↔ e ≤ k := by unfold across; split_ifs <;> omega
  rw [term_eq f hk l, term_eq f hk he, e₁, e₂]; simp only [e₃]; ring
theorem sum_across (f : Fin 256 → ℤ) {k : ℕ} (hk : k < 256) {A B : Finset ℕ} (h : ∀ e ∈ A, e < 256 ∧ across k e ∈ B)
    (h' : ∀ e ∈ B, e < 256 ∧ across k e ∈ A) : ∑ e ∈ A, term f k e = ∑ e ∈ B, term f k e :=
  have back (e) (l : e < 256) : across k (across k e) = e := by unfold across; split_ifs <;> omega
  sum_nbij' (across k) (across k) (fun e m => (h e m).2) (fun e m => (h' e m).2) (fun e m => back e (h e m).1) (fun e m => back e (h' e m).1)
    fun e m => (term_across f hk (h e m).1).symm
theorem sum_map_range (g : ℕ → β) [AddCommMonoid β] : ∀ n, ((List.range n).map g).sum = ∑ i ∈ range n, g i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range g n, sum_range_succ]; simp
def alone (f : Fin 256 → ℤ) (k : ℕ) : ℕ :=
  if k % 2 ^ 1 = 0 then (f (.ofNat 256 (k / 2 ^ 1))).natAbs ^ 2 + (f (.ofNat 256 (k / 2 ^ 1 + 128))).natAbs ^ 2 else 0
theorem low_half (f : Fin 256 → ℤ) (k : Fin 128) : lowHalf f f k = 2 * ∑ j ∈ range 128, term f k (k.val / 2 ^ 1 + 1 + j) + alone f k := by
  have hk := k.2
  have all : lowHalf f f k = ∑ e ∈ range 256, term f k e := by
    rw [lowHalf, times_notches, List.map_ofFn, List.sum_ofFn, sum_range]
    exact sum_congr rfl fun e _ => by simp only [Function.comp, term, Fin.ofNat_val_eq_self, Fin.val_castLE]
  rw [show ∑ j ∈ range 128, term f k (k.val / 2 ^ 1 + 1 + j) = ∑ e ∈ Ico (k.val / 2 ^ 1 + 1) (k.val / 2 ^ 1 + 1 + 128), term f k e by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left], all, ← sum_sdiff (show Ico (k.val / 2 ^ 1 + 1) (k.val / 2 ^ 1 + 1 + 128) ⊆ range 256 from
      fun e m => by rw [mem_Ico] at m; rw [mem_range]; omega), alone]
  generalize (k : ℕ) = m at hk ⊢
  split_ifs with p
  · rw [← add_sum_erase _ _ (show m / 2 ^ 1 ∈ range 256 \ Ico (m / 2 ^ 1 + 1) (m / 2 ^ 1 + 1 + 128) by simp only [mem_sdiff, mem_range, mem_Ico]; omega),
      ← add_sum_erase _ _ (show m / 2 ^ 1 + 128 ∈ Ico (m / 2 ^ 1 + 1) (m / 2 ^ 1 + 1 + 128) by simp only [mem_Ico]; omega),
      sum_across f (by omega) (B := (Ico (m / 2 ^ 1 + 1) (m / 2 ^ 1 + 1 + 128)).erase (m / 2 ^ 1 + 128))
        (fun e => by simp only [mem_erase, mem_sdiff, mem_range, mem_Ico, across]; split_ifs <;> omega)
        (fun e => by simp only [mem_erase, mem_sdiff, mem_range, mem_Ico, across]; split_ifs <;> omega),
      term_eq f (by omega) (by omega), term_eq f (by omega) (by omega), if_pos (by omega), if_neg (by omega),
      show Fin.ofNat 256 (m + 256 - m / 2 ^ 1) = Fin.ofNat 256 (m / 2 ^ 1) from Fin.ext (by simp only [Fin.val_ofNat]; omega),
      show Fin.ofNat 256 (m + 256 - (m / 2 ^ 1 + 128)) = Fin.ofNat 256 (m / 2 ^ 1 + 128) from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
    simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]; ring
  · rw [sum_across f (by omega) (B := Ico (m / 2 ^ 1 + 1) (m / 2 ^ 1 + 1 + 128))
      (fun e => by simp only [mem_sdiff, mem_range, mem_Ico, across]; split_ifs <;> omega)
      (fun e => by simp only [mem_sdiff, mem_range, mem_Ico, across]; split_ifs <;> omega)]
    simp only [Nat.cast_zero]; ring
theorem window {γ : Type} (F : Fin 256 → γ) {a : ℕ} (h : a ≤ 128) :
    ((List.ofFn F).drop a).take 128 = (List.range 128).map fun j => F (.ofNat 256 (a + j)) :=
  List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn, List.length_map, List.length_range]; omega) fun i p q => by
    simp only [List.length_map, List.length_range] at q
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact congrArg F (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
def upToSum (f : Fin 256 → ℤ) (e : ℕ) : ℕ := ∑ i ∈ range e, (f (.ofNat 256 i)).natAbs
theorem half_eq {f : Fin 256 → ℤ} (b : ∀ k, (f k).natAbs < 2 ^ 28) (k : Fin 128) : lowHalf f f k =
    diff ((((((List.ofFn (notches f)).drop (k.val / 2 ^ 1 + 1)).take 128).map fun h => h.2 * hoisted 28 f (.ofNat 640 (k + h.1))).sum) * 2 ^ 1 + alone f k)
      ((upToSum f (k.val / 2 ^ 1 + 129) - upToSum f (k.val / 2 ^ 1 + 1)) * 2 ^ 29) := by
  have hk := k.2
  have m (e) : (notches f e).1 ≤ 512 := by unfold notches; split_ifs <;> omega
  have e := low_eq b k (((List.ofFn (notches f)).drop (k.val / 2 ^ 1 + 1)).take 128) fun y g => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop (List.mem_of_mem_take g)); exact m i
  have s : ((((List.ofFn (notches f)).drop (k.val / 2 ^ 1 + 1)).take 128).map (·.2)).sum = upToSum f (k.val / 2 ^ 1 + 129) - upToSum f (k.val / 2 ^ 1 + 1) := by
    rw [window _ (by omega), List.map_map, sum_map_range, upToSum, show k.val / 2 ^ 1 + 129 = k.val / 2 ^ 1 + 1 + 128 by omega, sum_range_add, upToSum,
      Nat.add_sub_cancel_left]; rfl
  have t : ((((List.ofFn (notches f)).drop (k.val / 2 ^ 1 + 1)).take 128).map fun h => (h.2 : ℤ) * thrice f (k + h.1)).sum =
      ∑ j ∈ range 128, term f k (k.val / 2 ^ 1 + 1 + j) := by rw [window _ (by omega), List.map_map, sum_map_range]; rfl
  rw [low_half, ← t, e, s]
  simp only [diff, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

theorem upToSum_lt {f : Fin 256 → ℤ} (b : ∀ k, (f k).natAbs < 2 ^ 28) {e : ℕ} (h : e ≤ 193) : upToSum f e < 2 ^ 36 :=
  (sum_le_card_nsmul _ _ (2 ^ 28) fun _ _ => (b _).le).trans_lt (by simp only [card_range, smul_eq_mul]; omega)
theorem sums_made : Made 120 fun c => ∀ E (f : Fin 256 → ℤ) w, table (sized 32) f w → (∀ k, (f k).natAbs < 2 ^ 28) →
    Ev E w (fun e : Fin 193 => upToSum f e) (table (sized 37)) c 33500 :=
  ⟨_, fun E f w p b => by
    have loop := Ev.upTo (E := E) (v := w) (n := 193) (x := ()) (e := ()) (r := fun _ s => s = pair (num 0) (num 0))
      (r' := fun _ s => table (sized 37) (fun e : Fin 193 => upToSum f e) s.snd) (c' := .pair (.num 0) (.num 0)) (m := 140) (m' := 3)
      (c := .pair (ap .add (.comp .fst .snd) (.comp .snd (ap .get (.comp .fst .fst) (.comp .snd .fst))))
        (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp .fst .snd))))
      (fun i s => s.fst = num (upToSum f i) ∧ ∀ j : Fin 193, j.val < i → s.snd.get (code j).path = num (upToSum f j))
      ⟨_, _, rfl, rfl, le_rfl⟩ (fun s e => ⟨by rw [e]; rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun i hi s ⟨g, g'⟩ => by
        have X : Ev E (pair (pair w (num i)) s) (upToSum f i) (sized 37) (.comp .fst .snd) 3 :=
          ⟨_, _, rfl, sized_num.2 ⟨g, size_lt.2 (upToSum_lt b hi.le)⟩, le_rfl⟩
        have I : Ev E (pair (pair w (num i)) s) (Fin.ofNat 256 i) (sized 9) (.comp .snd .fst) 3 :=
          ⟨_, _, rfl, ⟨congrArg num (Nat.mod_eq_of_lt (by omega)).symm, size_lt.2 (show i < 2 ^ 8 by omega)⟩, le_rfl⟩
        have R : Ev E (pair (pair w (num i)) s) f (table (sized 32)) (.comp .fst .fst) 3 := ⟨_, _, rfl, p, le_rfl⟩
        have V : Ev E (pair (pair w (num i)) s) (f (.ofNat 256 i)) (sized 32) _ _ := R.op .get I fun _ _ hu hu' => ⟨hu'.1 ▸ hu _, Nat.mul_le_mul_left 2 hu'.2⟩
        have Y := Ev.plus X (inferInstance : Ev E (pair (pair w (num i)) s) (f (.ofNat 256 i)).natAbs (sized 32) _ _)
        have : i.size ≤ 8 := Nat.size_le.2 (by omega)
        have Z : Ev E (pair (pair w (num i)) s) () (fun _ t => t = s.snd.put (num i).path s.fst)
            (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp .fst .snd))) 30 :=
          ⟨_, _, rfl, rfl, by simp only [Val.fst, Val.snd, Val.size] at *; omega⟩
        refine ((Y.two Z).le (by decide)).as fun _ ⟨a, t, e, q, q'⟩ => ?_
        subst e q'
        refine ⟨q.1.trans (congrArg num (sum_range_succ ..).symm), fun j hj => ?_⟩
        change (s.snd.put _ _).get _ = _
        rw [get_put]; split_ifs with e
        · rw [g, show j.val = i from Val.num.inj e]
        · exact g' j (lt_of_le_of_ne (by omega) fun e' => e (congrArg num e')))
      fun s ⟨_, g⟩ j => sized_num.2 ⟨g j j.2, size_lt.2 (upToSum_lt b j.2.le)⟩
    exact (loop.comp fun _ g => ev_snd' g).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem weighHalf_made : Made 120 fun c => ∀ E (l : List (ℕ × ℕ)) (T : Fin 640 → ℕ) (k : Fin 128) u t, many (both (upto 512) (sized 29)) 256 l u →
    128 ≤ l.length → table (sized 30) T t →
    Ev E (pair (pair u t) (num k)) ((l.take 128).map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum (sized 65) c 142200 :=
  ⟨_, fun E l T k u t p len p' => by
    have loop := Ev.upTo (E := E) (v := pair (pair u t) (num k)) (n := 128) (x := ()) (r := fun _ s => s = pair u (num 0))
      (e := ((l.take 128).map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum) (r' := fun y s => sized 65 y s.snd)
      (c' := .pair (.comp .fst .fst) (.num 0)) (m := 1077) (m' := 5)
      (c := .pair (.comp .snd (.comp .fst .snd)) (ap .add (.comp .snd .snd) (ap .mul (.comp .snd (.comp .fst (.comp .fst .snd)))
        (ap .get (.comp .snd (.comp .fst (.comp .fst .fst))) (ap .add (.comp .snd (.comp .fst .fst)) (.comp .fst (.comp .fst (.comp .fst .snd))))))))
      (fun i s => many (both (upto 512) (sized 29)) 256 (l.drop i) s.fst ∧ s.snd = num ((l.take i).map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum ∧
        ((l.take i).map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum ≤ i * (2 ^ 57 - 1))
      ⟨_, _, rfl, rfl, le_rfl⟩ (fun s e => by rw [e]; exact ⟨p, rfl, Nat.zero_le _⟩) (fun i hi s ⟨g, g', g''⟩ => by
        have hl : i < l.length := by omega
        rw [List.drop_eq_getElem_cons hl] at g
        obtain ⟨a, r, e, q, q'⟩ := g.split
        generalize e' : l[i] = y at q
        have S : Ev E (pair (pair (pair (pair u t) (num k)) (num i)) s) ((l.take i).map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum (sized 65) (.comp .snd .snd) 3 :=
          ⟨_, _, rfl, sized_num.2 ⟨g', size_lt.2 (by omega)⟩, le_rfl⟩
        have K : Ev E (pair (pair (pair (pair u t) (num k)) (num i)) s) k.val (sized 8) (.comp .snd (.comp .fst .fst)) 5 :=
          ⟨_, _, rfl, ⟨rfl, fin_size (b := 7) le_rfl k⟩, le_rfl⟩
        have Y : Ev E (pair (pair (pair (pair u t) (num k)) (num i)) s) y.1 (sized 11) (.comp .fst (.comp .fst (.comp .fst .snd))) 7 :=
          ⟨s.fst.fst.fst, _, rfl, by rw [e]; exact sized_le (by decide +kernel) (upto_sized q.1), le_rfl⟩
        have Z : Ev E (pair (pair (pair (pair u t) (num k)) (num i)) s) y.2 (sized 29) (.comp .snd (.comp .fst (.comp .fst .snd))) 7 :=
          ⟨s.fst.fst.snd, _, rfl, by rw [e]; exact q.2, le_rfl⟩
        have N : Ev E (pair (pair (pair (pair u t) (num k)) (num i)) s) () (fun _ x => x = r) (.comp .snd (.comp .fst .snd)) 5 :=
          ⟨s.fst.snd, _, rfl, by rw [e]; rfl, le_rfl⟩
        have j : k + y.1 < 640 := by have := q.1.2; omega
        have I : Ev E _ (Fin.ofNat 640 (k + y.1)) (sized 11) _ _ := ((Ev.plus K Y).tight (size_lt.2 (show k + y.1 < 2 ^ 10 by omega))).fin (Nat.mod_eq_of_lt j)
        have R : Ev E (pair (pair (pair (pair u t) (num k)) (num i)) s) T (table (sized 30)) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 := ⟨_, _, rfl, p', le_rfl⟩
        have V : Ev E _ (T (.ofNat 640 (k + y.1))) (sized 30) _ _ := R.op .get I fun _ _ hu hu' => ⟨hu'.1 ▸ hu _, Nat.mul_le_mul_left 2 hu'.2⟩
        have b : y.2 * T (.ofNat 640 (k + y.1)) < 2 ^ 57 :=
          (Nat.mul_lt_mul'' (size_lt.1 (show _ ≤ 28 + 1 from Z.bound)) (size_lt.1 (show _ ≤ 29 + 1 from V.bound))).trans_eq (by norm_num)
        have M := (inferInstance : Ev E (pair (pair (pair (pair u t) (num k)) (num i)) s) (y.2 * T (.ofNat 640 (k + y.1))) (sized _) _ _).tight (size_lt.2 b)
        refine ((N.two (Ev.plus S M)).le (by omega)).as fun _ ⟨_, _, e₁, e₂, z⟩ => ?_
        have w : ((l.take (i + 1)).map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum =
            ((l.take i).map fun h => h.2 * T (.ofNat 640 (k + h.1))).sum + y.2 * T (.ofNat 640 (k + y.1)) := by
          rw [List.take_add_one, List.getElem?_eq_getElem hl, e', List.map_append, List.sum_append]; simp only [Option.toList, List.map_singleton, List.sum_singleton]
        subst e₁ e₂
        exact ⟨q', z.1.trans (congrArg num w.symm), by rw [w]; omega⟩)
      fun s ⟨_, g, g'⟩ => sized_num.2 ⟨g, size_lt.2 (by omega)⟩
    exact (loop.comp fun _ g => ev_snd' g).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem alone_made : Made 400 fun c => ∀ E (f : Fin 256 → ℤ) (k : Fin 128) u w, table (sized 32) f u → sized 8 k w → (∀ k, (f k).natAbs < 2 ^ 28) →
    Ev E (pair u w) (alone f k) (sized 58) c 2000 :=
  ⟨_, fun E f k u w p p' b => by
    have : Has _ f u := ⟨p⟩; have : Has _ k w := ⟨p'⟩; have hk := k.2
    have I : Ev E (pair u w) (Fin.ofNat 256 (k.val / 2 ^ 1)) (sized 8) _ _ := (inferInstance : Ev E _ (k.val / 2 ^ 1) (sized _) _ _).fin (Nat.mod_eq_of_lt (by omega))
    have J : Ev E (pair u w) (Fin.ofNat 256 (k.val / 2 ^ 1 + 128)) (sized 9) _ _ :=
      ((inferInstance : Ev E _ (k.val / 2 ^ 1 + 128) (sized _) _ _).tight (size_lt.2 (show _ < 2 ^ 8 by omega))).fin (Nat.mod_eq_of_lt (by omega))
    have A := (inferInstance : Ev E (pair u w) (f (.ofNat 256 (k.val / 2 ^ 1))).natAbs (sized _) _ _).tight (size_lt.2 (b _))
    have B := (inferInstance : Ev E (pair u w) (f (.ofNat 256 (k.val / 2 ^ 1 + 128))).natAbs (sized _) _ _).tight (size_lt.2 (b _))
    have H := (Ev.beside' (ev_snd p') (Ev.beside' A B)).once (f := fun z => if z.1.val % 2 ^ 1 = 0 then z.2.1 ^ 2 + z.2.2 ^ 2 else 0) (r' := sized _)
      fun _ => inferInstance
    refine (Ev.tight (e := alone f k) H (size_lt.2 ?_)).le (by decide +kernel)
    have s (i) : (f i).natAbs ^ 2 < 2 ^ 56 := by rw [sq]; exact (Nat.mul_lt_mul'' (b i) (b i)).trans_eq (by norm_num)
    have := s (.ofNat 256 (k.val / 2 ^ 1)); have := s (.ofNat 256 (k.val / 2 ^ 1 + 128)); unfold alone; split_ifs <;> omega,
    Sized.out.trans (by decide +kernel)⟩
theorem halfAt_made : Made 900 fun c => ∀ E (f : Fin 256 → ℤ) (k : Fin 128) u t s w, many (both (upto 512) (sized 29)) 256 (List.ofFn (notches f)) u →
    table (sized 30) (hoisted 28 f) t → table (sized 37) (fun e : Fin 193 => upToSum f e) s → table (sized 32) f w → (∀ k, (f k).natAbs < 2 ^ 28) →
    Ev E (pair (pair (pair u t) (pair s w)) (num k)) (lowHalf f f k) (sized 70) c 149100 :=
  ⟨_, fun E f k u t s w p₁ p₂ p₃ p₄ b => by
    have hk := k.2
    have K : Ev E (pair (pair (pair u t) (pair s w)) (num k)) k.val (sized 8) .snd 1 := ev_snd ⟨rfl, fin_size (b := 7) le_rfl k⟩
    have H := (K.shr (ev_num 1 2)).tight (b := 7) (size_lt.2 (by omega))
    have H₁ := (Ev.plus H (ev_num 1 2)).tight (b := 8) (size_lt.2 (by omega))
    have H₂ := (Ev.plus H (ev_num 129 9)).tight (b := 9) (size_lt.2 (by omega))
    have L : Ev E (pair (pair (pair u t) (pair s w)) (num k)) (List.ofFn (notches f)) (many (both (upto 512) (sized 29)) 256) (.comp .fst (.comp .fst .fst)) 5 :=
      ⟨_, _, rfl, p₁, le_rfl⟩
    have D := (inferInstance : Ev E (pair (pair (pair u t) (pair s w)) (num k)) ((List.ofFn (notches f)).drop (k.val / 2 ^ 1 + 1)) (many _ 256) _ _)
    have W := ((D.two (⟨_, 5, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair u t) (pair s w)) (num k)) () (fun _ x => x = t) (.comp .snd (.comp .fst .fst)) 5)).two
      (⟨_, 1, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair u t) (pair s w)) (num k)) () (fun _ x => x = num k) .snd 1)).comp
      fun _ ⟨_, _, e, ⟨a, _, e', g, e₂⟩, e₃⟩ => by
        rw [e, e', e₂, e₃]; exact weighHalf_made.spec E _ _ k a t g (by rw [List.length_drop, List.length_ofFn]; omega) p₂
    have P : Ev E (pair (pair (pair u t) (pair s w)) (num k)) (fun e : Fin 193 => upToSum f e) (table (sized 37)) (.comp .fst (.comp .snd .fst)) 5 :=
      ⟨_, _, rfl, p₃, le_rfl⟩
    have P₁ : Ev E _ (upToSum f (k.val / 2 ^ 1 + 1)) (sized 37) _ _ := P.op .get H₁ fun _ _ hu hu' =>
      ⟨hu'.1 ▸ hu ⟨_, show k.val / 2 ^ 1 + 1 < 193 by omega⟩, Nat.mul_le_mul_left 2 hu'.2⟩
    have P₂ : Ev E _ (upToSum f (k.val / 2 ^ 1 + 129)) (sized 37) _ _ := P.op .get H₂ fun _ _ hu hu' =>
      ⟨hu'.1 ▸ hu ⟨_, show k.val / 2 ^ 1 + 129 < 193 by omega⟩, Nat.mul_le_mul_left 2 hu'.2⟩
    have A := (⟨_, 5, rfl, p₄, le_rfl⟩ : Ev E (pair (pair (pair u t) (pair s w)) (num k)) f (table (sized 32)) (.comp .snd (.comp .snd .fst)) 5).via
      (ev_snd (r := sized 8) ⟨rfl, fin_size (b := 7) le_rfl k⟩) fun a c g g' => alone_made.spec E f k a c g g' b
    have F := (Ev.plus (W.shl (ev_num 1 2) le_rfl) A).via ((Ev.minus P₂ P₁).shl (ev_num 29 6) le_rfl) (diff_made.spec 67 66 E _ _)
    rw [half_eq b]
    exact F.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem half_made : Made 1900 fun c => ∀ E (f : Fin 256 → ℤ) w, table (sized 32) f w → (∀ k, (f k).natAbs < 2 ^ 28) →
    Ev E w (lowHalf f f) (table (sized 70)) c 19420000 :=
  ⟨_, fun E f w g b => by
    have : Has _ f w := ⟨g⟩
    have m (e) : (notches f e).1 ≤ 512 := by unfold notches; split_ifs <;> omega
    have L : Ev E w (List.ofFn (notches f)) (many (both (upto 512) (sized 29)) 256) _ _ :=
      ((Ev.tab (f := notches f) (r := both (sized (max (wd 256) (wd 512))) (sized 32)) fun i => by unfold notches; infer_instance).unload.as fun _ ⟨f, e, t⟩ =>
        many_spine ⟨f, e, fun i => ⟨⟨(t i).1.1, m i⟩, (t i).2.1, (t i).2.1 ▸ size_lt.2 (b i)⟩⟩ le_rfl)
    have H := (Ev.beside' (Ev.beside' L ((hoisted_made 28).spec le_rfl E f w g b)) (Ev.beside' (sums_made.spec E f w g b) (ev_id g))).comp
      fun s q => Ev.tab (f := lowHalf f f) fun i =>
        Ev.comp (e := ()) (r := fun _ x => x = pair (pair (pair s.fst.fst s.fst.snd) (pair s.snd.fst s.snd.snd)) (num i.a))
          (c := .pair (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd (.comp .snd .fst)))) .snd)
          ⟨_, 25, rfl, congrArg (pair _) i.ok.1, le_rfl⟩ fun _ x => x ▸ halfAt_made.spec E f i.a _ _ _ _ q.1.1 q.1.2 q.2.1 q.2.2 b
    exact H.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Samplers
end Rime.Counted
