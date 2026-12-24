import Cost.Proof.Flurry.Checks
/-! # The strings that are kept for a list, and the steps that sign and test -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Front
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (onH bare rd ev_get ev_and ev_not ev_same ev_left ev_le up_num toll_ge)
open Cost.Nilas (ex_then ex_pure code_pair size_nat)
variable {F : Form} {Q σ τ α β : Type} {R : Q → Type} {J : Port Q R} {v w : Val} {c c' : Code} {n m b : ℕ}

/-! ## The name in a string -/
def nameIn (m : Bytes) : Bytes := (m.drop 2).take (m.getD 1 0).val
def restOf (m : Bytes) : Bytes := m.drop (2 + (m.getD 1 0).val)
def shaped (N a l : ℕ) (y : Bytes) : Prop := a = 0 ∧ N + 64 ≤ l ∧ (∀ j, j < N → (y.getD j 0).val ≤ 1) ∨ a = 1 ∧ 2 ≤ l ∧ (y.getD 0 0).val < N ∧ (y.getD 1 0).val < N
def keptIn (N : ℕ) (m : Bytes) : Prop := 2 + (m.getD 1 0).val ≤ m.length ∧ shaped N (m.getD 0 0).val (restOf m).length ((restOf m).take 128)
theorem parts_of (a : Fin 256) {h : Bytes} (y : Bytes) (l : h.length ≤ 64) : let m := a :: Fin.ofNat 256 h.length :: (h ++ y)
    nameIn m = h ∧ restOf m = y ∧ 2 + (m.getD 1 0).val ≤ m.length := by
  have e : (Fin.ofNat 256 h.length).val = h.length := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · change (h ++ y).take (Fin.ofNat 256 h.length).val = h; rw [e, List.take_left]
  · change (a :: _ :: (h ++ y)).drop (2 + (Fin.ofNat 256 h.length).val) = y; rw [e, Nat.add_comm]; exact List.drop_left
  · change 2 + (Fin.ofNat 256 h.length).val ≤ (h ++ y).length + 1 + 1; rw [e, List.length_append]; omega
theorem getD_take (y : Bytes) {j : ℕ} (h : j < 128) : (y.take 128).getD j 0 = y.getD j 0 := by simp [List.getD, List.getElem?_take, h]
theorem reserved_in {G : Setting} (k : Kit) (hN : G.N ≤ 128) {h m : Bytes} (l : h.length ≤ 64) : (strings G k).Reserved h (0 :: 1 :: m) ↔ nameIn m = h ∧ keptIn G.N m := by
  constructor
  · rintro (⟨r, e⟩ | ⟨x, e⟩)
    · rw [vouch_eq] at e; obtain rfl := (List.cons.inj (List.cons.inj e).2).2; obtain ⟨a, b, c⟩ := parts_of 0 (mask r.D ++ (List.ofFn r.kid ++ (r.pk ++ r.terms))) l
      refine ⟨a, c, b.symm ▸ .inl ⟨rfl, by simp [mask], fun j hj => ?_⟩⟩
      rw [getD_take _ (by omega), List.getD_append _ _ _ _ (by simpa [mask] using hj), List.getD_eq_getElem _ _ (by simpa [mask] using hj)]
      simp only [mask, List.getElem_ofFn]; split_ifs <;> decide
    · rw [pair_eq] at e; obtain rfl := (List.cons.inj (List.cons.inj e).2).2; obtain ⟨a, b, c⟩ := parts_of 1 (Fin.ofNat 256 x.1 :: Fin.ofNat 256 x.2.1 :: x.2.2) l
      exact ⟨a, c, b.symm ▸ .inr ⟨rfl, by simp, (Nat.mod_le _ _).trans_lt x.1.isLt, (Nat.mod_le _ _).trans_lt x.2.1.isLt⟩⟩
  · rintro ⟨rfl, u, s⟩
    obtain ⟨a, b, y, rfl⟩ : ∃ a b y, m = a :: b :: y := match m, u with | a :: b :: y, _ => ⟨a, b, y, rfl⟩
    have u : b.val ≤ y.length := by change 2 + b.val ≤ y.length + 1 + 1 at u; omega
    have e₁ : nameIn (a :: b :: y) = y.take b.val := rfl
    have e₂ : restOf (a :: b :: y) = y.drop b.val := by rw [restOf, Nat.add_comm]; rfl
    have e₃ : Fin.ofNat 256 (y.take b.val).length = b := Fin.ext (by rw [List.length_take, min_eq_left u]; exact Nat.mod_eq_of_lt b.isLt)
    rw [e₂] at s; rw [e₁]
    generalize hz : y.drop b.val = z at s
    have whole : y = y.take b.val ++ z := hz ▸ (List.take_append_drop _ _).symm
    rcases s with ⟨a0, len, bits⟩ | ⟨a1, len, p, p'⟩
    · refine .inl ⟨⟨{j | z.getD j 0 = 1}, fun i => (z.drop G.N).getD i 0, (z.drop G.N).drop 64, []⟩, ?_⟩
      rw [vouch_eq, e₃, show a = 0 from Fin.ext a0, List.append_nil]
      have m₁ : mask ({j | z.getD j 0 = 1} : Finset (Party G)) = z.take G.N := List.ext_getElem (by simp [mask]; omega) fun i h₁ h₂ => by
        have i' : i < G.N := by simpa [mask] using h₁
        have := bits i i'; rw [getD_take _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
        simp only [mask, List.getElem_ofFn, mem_filter, mem_univ, true_and, List.getElem_take, List.getD_eq_getElem _ _ (show i < z.length by omega)]
        split_ifs with e; exacts [e.symm, Fin.ext (by have : z[i].val ≠ 1 := fun x => e (Fin.ext x); simp only [Fin.val_zero]; omega)]
      have m₂ : (List.ofFn fun i : Fin 64 => (z.drop G.N).getD i 0) = (z.drop G.N).take 64 := List.ext_getElem (by simp only [List.length_ofFn, List.length_take, List.length_drop]; omega)
        fun i h₁ h₂ => by rw [List.getElem_ofFn, List.getElem_take, List.getD_eq_getElem]
      rw [m₁, m₂, List.take_append_drop, List.take_append_drop, ← whole]
    · obtain ⟨i, j, x, rfl⟩ : ∃ i j x, z = i :: j :: x := match z, len with | i :: j :: x, _ => ⟨i, j, x, rfl⟩
      refine .inr ⟨(⟨i, p⟩, ⟨j, p'⟩, x), ?_⟩
      rw [pair_eq, e₃, show a = 1 from Fin.ext a1, show Fin.ofNat 256 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
        show Fin.ofNat 256 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt), ← whole]
theorem shaped_made (N : ℕ) (hN : N ≤ 128) : Made 600 fun c => ∀ B a l y w, both (sized 9) (both (sized B) (sized 1026)) (a, l, y) w →
    Ev lib w (shaped N a l y) (sized 2) c (2 * B + 700000) := by
  have : Sized (.num N) 9 := Range.sized_num' (k := 8) (by omega)
  have : Sized (.num (N + 64)) 9 := Range.sized_num' (k := 8) (by omega)
  apply Exists.intro
  refine ⟨fun B a l y w p => ?_, ?_⟩
  · have a' := rd (E := lib) .fst 1 p.1; have l' := rd (E := lib) (.comp .fst .snd) 3 p.2.1; have y' := rd (E := lib) (.comp .snd .snd) 3 p.2.2
    have byte {u c c' k k'} {j : ℕ} (h : Ev lib u y (sized 1026) c k) (h' : Ev lib u j (sized 9) c' k') : Ev lib u (y.getD j 0).val (sized (wd 256)) _ _ :=
      (inferInstance : Ev lib u (y.getD j 0) (sized (wd 256)) _ _).as fun _ => id
    have all : Ev lib w (∀ j, j < N → (y.getD j 0).val ≤ 1) (sized 2) _ _ := evAllBelow (hn := up_num hN) (h := fun i =>
      ev_le (byte (ev_left y' i.w) ((ev_snd i.ok).as fun _ u => ⟨u.1, u.1 ▸ size_nat (k := 8) (u.2.trans_lt (by decide))⟩)) (ev_num 1 2))
    have n' := Range.ev_num (E := lib) (v := w) N 8 (by omega)
    have lt (j : ℕ) (hj : j < 2) : Ev lib w ((y.getD j 0).val < N) (sized 2) _ _ := (ev_not (ev_le n' (byte y' ((Range.ev_num j 1 hj).as fun _ => sized_le (by decide))))).test not_le
    have one := ev_and (ev_same a' (ev_num 0 1) (p := a = 0) (by simp [code])) (ev_and (ev_le (Range.ev_num (N + 64) 8 (by omega)) l') all)
    have two := ev_and (ev_same a' (ev_num 1 2) (p := a = 1) (by simp [code])) (ev_and (ev_le (ev_num 2 3) l') (ev_and (lt 0 (by decide)) (lt 1 (by decide))))
    exact ((ev_not (ev_and (ev_not one) (ev_not two))).test or_iff_not_and_not.symm).le (by
      norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem nameIn_made (N : ℕ) (hN : N ≤ 128) : Made 1500 fun c => ∀ (m : Bytes) B, (code m).size ≤ B →
    Ev lib (code m) (nameIn m, keptIn N m) (both (sized 2050) (sized 2)) c (100 * B + 710000) := by
  apply Exists.intro
  refine ⟨fun m B h => ?_, ?_⟩
  · have m' (u : Val) : Ev lib (pair (code m) u) m (sized B) .fst 1 := ⟨_, _, rfl, ⟨rfl, h⟩, le_rfl⟩
    have m₀ : Ev lib (code m) m (sized B) .id 1 := ev_id ⟨rfl, h⟩
    have byte {u c k} (j : ℕ) (hj : j < 2) (h : Ev lib u m (sized B) c k) : Ev lib u (m.getD j 0).val (sized 9) _ _ :=
      have := Range.ev_num (E := lib) (v := u) j 1 hj
      (inferInstance : Ev lib u (m.getD j 0) (sized (wd 256)) _ _).as fun _ x => ⟨x.1, x.1 ▸ size_nat (k := 8) (m.getD j 0).isLt⟩
    have : Fixed 128 := ⟨⟩
    have one : Ev lib (code m) (nameIn m, keptIn N m) (both (sized 2050) (sized 2)) _ _ := (byte 1 (by decide) m₀).keep fun u p => by
      have k := ev_snd (E := lib) (v := code m) p
      have k2 : Ev lib (pair (code m) u) (2 + (m.getD 1 0).val) (sized _) _ _ := have := ev_num (E := lib) (v := pair (code m) u) 2 3; inferInstance
      have := m' u
      have two := ev_num (E := lib) (v := pair (code m) u) 2 3
      have a : Ev lib (pair (code m) u) (nameIn m) (sized B) _ _ := (inferInstance : Ev lib _ ((m.drop 2).take (m.getD 1 0).val) (sized B) _ _)
      have a' : Ev lib (pair (code m) u) (nameIn m) (sized 2050) _ _ := a.as fun _ x => sized_pack.2 ⟨(sized_pack.1 x).1, by
        have := (m.getD 1 0).isLt; have : (nameIn m).length ≤ (m.getD 1 0).val := List.length_take_le ..; omega⟩
      have r : Ev lib (pair (code m) u) (restOf m) (sized B) _ _ := (inferInstance : Ev lib _ (m.drop (2 + (m.getD 1 0).val)) (sized B) _ _)
      have len : Ev lib (pair (code m) u) m.length (sized (wd B)) _ _ := inferInstance
      exact Short.ev_both a' (ev_and (ev_le k2 len) ((Short.ev_both (byte 0 (by decide) this) r).comp (m' := 14 * B + 30 * wd B + 701000) fun z x => by
        have r' := rd (E := lib) .snd 1 x.2
        exact ((Short.ev_both (rd .fst 1 x.1) (Short.ev_both (inferInstance : Ev lib z (restOf m).length (sized (wd B)) _ _)
          (inferInstance : Ev lib z ((restOf m).take 128) (sized (8 * 128 + 2)) _ _))).comp ((shaped_made N hN).spec (wd B) _ _ _)).le (by norm_num [wd_eq, size_log]; omega)))
    refine one.le ?_
    have := wd_le B; clear one byte m₀ m'; norm_num [wd_eq, size_log] at *; omega
  · exact Sized.out.trans (by decide +kernel)
def nameOf (m : Bytes) : Bytes := nameIn (m.drop 2)
def kept (N : ℕ) (m : Bytes) : Prop := m.take 2 = [0, 1] ∧ keptIn N (m.drop 2)
theorem reserved_iff {G : Setting} (k : Kit) (hN : G.N ≤ 128) {h m : Bytes} (l : h.length ≤ 64) : (strings G k).Reserved h m ↔ nameOf m = h ∧ kept G.N m := by
  by_cases e : m.take 2 = [0, 1]
  · rw [← List.take_append_drop 2 m, e]
    exact (reserved_in k hN l).trans ⟨fun u => ⟨u.1, rfl, u.2⟩, fun u => ⟨u.1, u.2.2⟩⟩
  · refine ⟨?_, fun u => absurd u.2.1 e⟩
    rintro (⟨r, rfl⟩ | ⟨x, rfl⟩)
    exacts [absurd (by rw [vouch_eq]; rfl) e, absurd (by rw [pair_eq]; rfl) e]
theorem name_made (N : ℕ) (hN : N ≤ 128) : Made 1700 fun c => ∀ (m : Bytes) B, (code m).size ≤ B →
    Ev lib (code m) (nameOf m, kept N m) (both (sized 2050) (sized 2)) c (130 * B + 712000) := by
  apply Exists.intro
  refine ⟨fun m B h => ?_, ?_⟩
  · have m₀ : Ev lib (code m) m (sized B) .id 1 := ev_id ⟨rfl, h⟩
    have two := ev_num (E := lib) (v := code m) 2 3
    have d : Ev lib (code m) (m.drop 2) (sized B) _ _ := inferInstance
    have one : Ev lib (code m) (nameOf m, kept N m) (both (sized 2050) (sized 2)) _ _ :=
      (d.comp fun z x => x.1 ▸ (nameIn_made N hN).spec (m.drop 2) B (x.1 ▸ x.2)).keep fun u p => by
        have m' : Ev lib (pair (code m) u) m (sized B) .fst 1 := ⟨_, _, rfl, ⟨rfl, h⟩, le_rfl⟩
        have two := ev_num (E := lib) (v := pair (code m) u) 2 3
        have : Fixed 2 := ⟨⟩
        have t : Ev lib (pair (code m) u) (m.take 2) (sized (8 * 2 + 2)) _ _ := inferInstance
        have w : Ev lib (pair (code m) u) ([0, 1] : Bytes) (sized (8 * 2 + 2)) _ _ := ev_word _ le_rfl
        exact Short.ev_both (rd (.comp .fst .snd) 3 p.1) (ev_and (ev_same t w (p := m.take 2 = [0, 1]) ⟨fun e => code_inj e, congrArg _⟩) (rd (.comp .snd .snd) 3 p.2))
    exact one.le (by have := wd_le B; clear one d m₀; generalize wd B = j at *; norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Flurry.Front
