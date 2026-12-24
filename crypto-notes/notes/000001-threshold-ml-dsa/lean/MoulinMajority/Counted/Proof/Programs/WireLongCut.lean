import MoulinMajority.Counted.Proof.Programs.WireLongWalk
open Common Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Counted.Programs.Wire
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val
open Cost.Data (code)
variable {E : Library} {v w : Val} {a b k m m' n : ℕ}

theorem wd_small (h : n < 2 ^ 257) : wd n ≤ 258 := by rw [wd_eq]; exact Nat.succ_le_succ (size_small h)
def halves (y : Bytes) : List Bytes := if y.length ≤ 1 then [y] else [y.take (y.length / 2), y.drop (y.length / 2)]
theorem halves_flatten : ∀ l : List Bytes, (l.flatMap halves).flatten = l.flatten
  | [] => rfl
  | y :: l => by
    rw [List.flatMap_cons, List.flatten_append, halves_flatten l, halves]; split_ifs <;> simp
theorem count_le : ∀ {l : List Bytes}, (∀ y ∈ l, 1 ≤ y.length) → l.length ≤ l.flatten.length
  | [], _ => le_rfl
  | y :: l, h => by
    have := count_le (l := l) fun z e => h z (by simp [e]); have := h y (by simp)
    simp only [List.length_cons, List.flatten_cons, List.length_append]; omega
theorem halves_mem {l : List Bytes} {j : ℕ} (h : ∀ y ∈ l, 1 ≤ y.length ∧ y.length ≤ 2 ^ (j + 1)) :
    ∀ y ∈ l.flatMap halves, 1 ≤ y.length ∧ y.length ≤ 2 ^ j := fun y e => by
  obtain ⟨x, m, e⟩ := List.mem_flatMap.1 e
  have := h x m; have := Nat.one_le_two_pow (n := j); rw [pow_succ] at *
  unfold halves at e; split_ifs at e with p
  · obtain rfl := List.mem_singleton.1 e; omega
  · rcases List.mem_pair.1 e with rfl | rfl <;> simp <;> omega
theorem half_made : Made 300 fun g => ∀ E (y : Bytes) (o : List Bytes) s u, ex y u → many ex o.length o s →
    Ev E (pair s u) ((halves y).reverse ++ o) (many ex ((halves y).reverse ++ o).length) g (400 * y.length + 500) := by
  apply Exists.intro; refine ⟨fun E y o s u p q => ?_, ?_⟩
  · have : Has (sized (8 * y.length + 2)) y u := ⟨ex_sized p⟩
    have S : Ev E (pair s u) o (many ex o.length) .fst 1 := ⟨_, _, rfl, q, le_rfl⟩
    have H : Ev E (pair s u) (y.length / 2) (sized _) _ _ := (Ev.wantCode (e := y.length)).shr (ev_num 1 2)
    have T : Ev E (pair s u) (y.take (y.length / 2)) (sized _) _ _ := Ev.wantCode
    have D : Ev E (pair s u) (y.drop (y.length / 2)) (sized _) _ _ := Ev.wantCode
    have := wd_le (8 * y.length + 2)
    apply Ev.le
    · apply H.branch (p := ¬ y.length ≤ 1) fun _ e => by rw [(sized_num.1 e).1, Val.num.injEq]; omega
      · refine fun e => (D.two (T.two S)).as ?_
        rintro _ ⟨_, _, rfl, d, _, _, rfl, t, z⟩
        rw [halves, if_neg e]; exact many.cons d.1 (many.cons t.1 z)
      · refine fun e => ((ev_snd p).two S).as ?_
        rintro _ ⟨_, _, rfl, d, z⟩
        rw [halves, if_pos (not_not.1 e)]; exact many.cons d z
    · omega
  · exact Sized.out.trans (by decide +kernel)
theorem split_made : Made 500 fun g => ∀ E (l : List Bytes) w k, l.flatten.length < 2 ^ 257 → (∀ y ∈ l, 1 ≤ y.length) → many ex k l w →
    Ev E w (l.flatMap halves) (many ex (l.flatMap halves).length) g (1500 * l.flatten.length + 100) := by
  apply Exists.intro; refine ⟨fun E l w k hl h1 h => ?_, ?_⟩
  · have c1 := count_le h1
    have c2 := count_le fun y e => (halves_mem (j := 257) (fun y e => ⟨h1 y e, ((List.sublist_flatten_of_mem e).length_le.trans hl.le).trans
      (Nat.pow_le_pow_right two_pos (by omega))⟩) y e).1
    rw [halves_flatten] at c2
    have A := walkOwed (E := E) (v := w) (n := 510) (e := (l.flatMap halves).reverse) (s₁ := many ex (l.flatMap halves).reverse.length)
      (c'' := .comp half_made.code (.pair (.comp .snd .fst) .snd))
      (fun d s => many ex (d.flatMap halves).reverse.length (d.flatMap halves).reverse s) (fun d => 400 * d.flatten.length) (c1.trans_lt hl)
      (ev_id (h.le le_rfl)) (evNil (r := ex) (k := 0)) (fun _ e => e) (fun d y t e u s p q => ⟨_, (((Ev.soFar q).two (ev_snd p)).comp
        fun _ ⟨_, _, e, z, z'⟩ => e ▸ half_made.spec E y _ _ _ z' z).as fun _ z => by simpa using z, by simp; omega⟩) fun _ => id
    have := evRev A (by rw [List.length_reverse]; omega)
    rw [List.reverse_reverse, List.length_reverse] at this
    exact this.le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem singles : ∀ {l : List Bytes}, (∀ y ∈ l, y.length = 1) → (l.map fun y => (y.getD 0 0).val) = l.flatten.map (·.val)
  | [], _ => rfl
  | y :: l, h => by
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (h y (by simp))
    rw [List.map_cons, singles (l := l) fun z e => h z (by simp [e])]; rfl
theorem cells_long : Made (2 ^ 12) fun g => ∀ E a (y : Bytes) w, a < 2 ^ 257 → sized a y w →
    Ev E w (y.map (·.val)) (fits (16 * a) (many (sized 9) a)) g (2 ^ 16 * a + 2 ^ 20) := by
  apply Exists.intro; refine ⟨fun E a y w ha h => ?_, ?_⟩
  · have hy := (sized_pack.1 h).2
    have : Has (sized a) y w := ⟨h⟩
    have Z : Ev E w (if y = [] then [] else [y]) (many (sized a) 1) _ _ := Ev.into' inferInstance
    have A := evRounds (E := E) (v := w) (f := (·.flatMap halves)) (x := if y = [] then [] else [y]) (g := split_made.code)
      (n := 1500 * y.length + 100) (fun i x s => many ex x.length x s ∧ x.flatten = y ∧ ∀ z ∈ x, 1 ≤ z.length ∧ z.length ≤ 2 ^ (257 - i))
      (fun _ => 0) (Z.as fun _ u => ⟨many_imp u fun _ _ _ g => g.1, by split_ifs <;> simp [*], by
        split_ifs with e <;> simp; exact ⟨List.length_pos_iff.2 e, by omega⟩⟩) fun i hi s p => by
        rw [Function.iterate_succ_apply']
        refine ⟨_, (split_made.spec E _ s _ (by rw [p.2.1]; omega) (fun z e => (p.2.2 z e).1) p.1).as fun _ z =>
          ⟨z, (halves_flatten _).trans p.2.1, halves_mem (by rw [show 257 - (i + 1) + 1 = 257 - i by omega]; exact p.2.2)⟩, by rw [p.2.1]⟩
    generalize (fun x : List Bytes => x.flatMap halves)^[257] _ = o at A
    obtain ⟨_, _, -, ⟨-, f, one⟩, -⟩ := A.out
    have one : ∀ z ∈ o, z.length = 1 := fun z e => by have := one z e; simp at this; omega
    have lo : o.length ≤ y.length := f ▸ count_le fun z e => (one z e).ge
    have B : Ev E w o (many (sized 10) y.length) _ _ := A.as fun _ u =>
      (many_imp u.1 fun z e _ g => sized_pack.2 ⟨g, by rw [one z e]⟩).le lo
    have C : Ev E w (o.map fun y => (y.getD 0 0).val) (many (sized _) _) _ _ := inferInstance
    rw [singles one, f] at C
    have s := size_small (show y.length < 2 ^ 257 by omega)
    refine C.mono (fun t u => ?_) ?_
    · have u' : many (sized 9) (y.map (·.val)).length (y.map (·.val)) t := many_imp u fun x e _ g => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 e; exact ⟨g.1, g.1 ▸ Nat.succ_le_succ (Nat.size_le.2 z.isLt)⟩
      have := (code_of_many u').2; rw [List.length_map] at this u'
      exact ⟨u'.le (by simp; omega), by omega⟩
    · have := Nat.mul_le_mul_left y.length s
      have := wd_small ha
      simp only [show wd 10 = 5 by rw [wd_eq]; decide, Nat.mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)

theorem code_bits : ∀ l : List Bytes, (code l).size = 8 * l.flatten.length + 3 * l.length + 1
  | [] => rfl
  | y :: l => by
    have := code_bits l; have := size_pack y
    change (Cost.pack y).size + 1 + (code l).size + 1 = _
    simp only [List.flatten_cons, List.length_append, List.length_cons]; omega
theorem encode_flat (l : List Bytes) : encode l = (l.map fun p => encode [p]).flatten := by
  simp [encode_form, List.flatMap_def]
theorem encode_long : Made (2 ^ 12) fun g => ∀ E B (l : List Bytes) w, B < 2 ^ 257 → sized B l w →
    Ev E w (encode l) (sized (6 * B)) g (2 ^ 15 * B + 2 ^ 20) := by
  apply Exists.intro; refine ⟨fun E B l w hB h => ?_, ?_⟩
  · have hb := code_bits l; have h2 := h.2; rw [h.1] at h2
    have hD := encode_bits' h
    have M : many ex l.length l w := h.1 ▸ many_code fun _ _ => rfl
    have A := walkOwed (E := E) (v := w) (n := 5100) (e := (l.map fun p => encode [p]).reverse) (s₁ := many ex l.length)
      (c'' := .pair (.comp encode_made.code (.pair .snd (.num 0))) (.comp .snd .fst))
      (fun d s => many ex d.length (d.map fun p => encode [p]).reverse s) (fun d => 1792 * d.flatten.length) (by omega)
      (ev_id M) (evNil (r := ex) (k := 0)) (fun _ e => e) (fun d y t e u s p q => ?_) fun _ => id
    · have R := evRev A (by simp; omega)
      rw [List.reverse_reverse] at R
      have F := R.comp fun t u => flat_made.spec E _ t _ (by simp; omega) u
      rw [← encode_flat] at F
      simp only [List.length_reverse, List.length_map] at F
      exact F.mono (fun _ u => sized_pack.2 ⟨u, hD⟩) (by omega)
    · have S : sized (8 * y.length + 4) [y] (pair u (num 0)) := ⟨p ▸ rfl, by have := (ex_sized p).2; simp only [Val.size, Nat.size_zero]; omega⟩
      have P : Ev E (pair (pair w s) u) [y] (strings (8 * y.length + 4) 1) (.pair .snd (.num 0)) 3 := ⟨_, _, rfl, ⟨S, le_rfl⟩, le_rfl⟩
      refine ⟨_, ((P.comp fun t z => encode_made.spec E _ 1 _ _ t z (encode_bits' S)).two (Ev.soFar q)).as ?_, by simp; omega⟩
      rintro _ ⟨_, _, rfl, z, z'⟩
      simpa using many.cons (r := ex) z.1 z'
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Wire
