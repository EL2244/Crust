import Cost.Proof.Leak.CodeAround
/-! # Code for the rest -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)
open Cost.Nilas (ex_bind')
open Cost.Short (ev_fst ev_ff ev_sf ev_both)
variable {E : Library} {v w : Val} {c c' : Code} {a b k m n : ℕ} {Q : Type} {R : Q → Type} {J : Port Q R}

def sofar (l : List ℕ) (i : ℕ) : ℕ := (running l).getD i 0
theorem running_snoc (d : List ℕ) (y : ℕ) : running (d ++ [y]) =
    running d ++ [y + (running d).getD ((running d).length - 9) 0 * (if 9 ≤ (running d).length then 1 else 0)] := List.foldl_append ..
theorem running_length (d : List ℕ) : (running d).length = d.length := by
  induction d using List.reverseRecOn with
  | nil => rfl
  | append_singleton d y ih => rw [running_snoc]; simp [ih]
theorem sofar_snoc (d : List ℕ) (y : ℕ) : sofar (d ++ [y]) = update (sofar d) d.length (if 9 ≤ d.length then y + sofar d (d.length - 9) else y) := by
  funext i
  have e := running_length d
  unfold sofar; rw [running_snoc, e, update_apply]
  rcases lt_trichotomy i d.length with h | rfl | h
  · rw [if_neg h.ne, List.getD_append _ _ _ _ (by omega)]
  · rw [if_pos rfl, List.getD_append_right _ _ _ _ e.le, e]; split_ifs <;> simp
  · rw [if_neg h.ne', List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
abbrev counted (K : ℕ) : Rep (ℕ × (ℕ → ℕ)) := both (upto K) (table (sized 657))
theorem lag_made : Made 100 fun k => ∀ E (n y : ℕ) (f : ℕ → ℕ) w s x, both (sized 16) (table (sized 657)) (n, f) s → sized 642 y x →
    Ev E (pair (pair w s) x) (n + 1, update f n (if 9 ≤ n then y + f (n - 9) else y)) (both (sized 20) (table (sized 660))) k 1600 :=
  ⟨_, fun E n y f w s x p p' => by
    have : Has _ y x := ⟨p'⟩
    have : Ev E (pair (pair w s) x) n (sized 16) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.1, le_rfl⟩
    have : Ev E (pair (pair w s) x) f (table (sized 657)) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.2, le_rfl⟩
    have : Source (pair (pair w s) x) f := ⟨⟩
    exact Ev.mono (r := both (sized _) (table (sized _))) inferInstance
      (fun _ q => ⟨sized_le (by decide +kernel) q.1, fun i => sized_le (by decide +kernel) (q.2 i)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem running_made : Made 160 fun k => ∀ E (K : ℕ) l w, many weight K l w → K ≤ 2 ^ 14 → Ev E w (l.length, sofar l) (counted K) k (K * 1700 + 100) :=
  ⟨_, fun E K l w p hK => by
    have s : K.size ≤ 16 := Nat.size_le.2 (by omega)
    let I (d : List ℕ) (t : Val) : Prop := t.fst = num d.length ∧ ∀ i, t.snd.get (num i).path = num (sofar d i) ∧ sofar d i ≤ d.length * one
    have fit {d : List ℕ} {t : Val} (h : I d t) (e : d.length ≤ K) : table (sized 657) (sofar d) t.snd := fun i => (h.2 i).1 ▸ held_lt
      ((h.2 i).2.trans_lt ((Nat.mul_le_mul_right _ (e.trans hK)).trans_lt (by norm_num)))
    have all := (ev_id (E := E) p).walk (x := ()) (s₀ := fun _ => I []) (e := (l.length, sofar l)) (s₁ := counted K) (m'' := 1600) (c'' := lag_made.code) I
      (⟨_, _, rfl, ⟨rfl, fun i => ⟨get_zero _, Nat.zero_le _⟩⟩, le_rfl⟩ : Ev E _ () _ (.pair (.num 0) (.num 0)) _) (fun _ => id)
      (fun d y t e x s g g' => by
        have l₁ := done_lt e p.1
        refine (lag_made.spec E d.length y (sofar d) w s x ⟨g'.1 ▸ held_lt (k := 15) (by omega), fit g' l₁.le⟩ (weight_sized g)).as fun t q =>
          ⟨q.1.1.trans (congrArg num (List.length_append (bs := [y])).symm), fun i => ?_⟩
        have a := (g'.2 i).2; have b := (g'.2 (d.length - 9)).2; have c := g.2
        rw [sofar_snoc, List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        refine ⟨(q.2 i).1, ?_⟩
        generalize one = N at a b c ⊢
        rw [update_apply]; split_ifs <;> omega)
      fun s h => ⟨⟨h.1, p.1⟩, fit h p.1⟩
    exact all.le (by
      have := Nat.mul_le_mul_left K (show 1600 + K.size + 23 ≤ 1700 by omega)
      simp only [Nat.size_zero] at *; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_div {x y m' : ℕ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') : Ev E v (x / y) (sized a) (ap .div c c') (m + m' + 1 + a * b + 1) := inferInstance
def mark (n : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ := s i * 2 ^ 640 / max 1 (s (n - 1 - (n - 1 - i) % 9))
theorem look_made : Made 250 fun k => ∀ E (r n i j : ℕ) s u w, sized 641 r u → both (sized 16) (table (sized 657)) (n, s) w → i < 2 ^ 15 → j < 2 ^ 15 →
    Ev E (pair (pair (pair u w) (num i)) (num j)) (if j < i then j else if r < mark n s i then i else i + 1) (sized 20) k 860000 :=
  ⟨_, fun E r n i j s u w p p' hi hj => by
    let z := pair (pair (pair u w) (num i)) (num j)
    have : Has _ r u := ⟨p⟩; have : Has (sized 16) i (num i) := ⟨held_lt hi⟩; have : Has (sized 16) j (num j) := ⟨held_lt hj⟩
    have : Ev E z n (sized 16) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, p'.1, le_rfl⟩
    have : Ev E z s (table (sized 657)) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, p'.2, le_rfl⟩
    have : Source z s := ⟨⟩
    have last (M : ℕ) (c : Code) (m : ℕ) (h : Ev E z M (sized (657 + 640)) c m) := (inferInstance : Ev E z (if j < i then j else if r < M then i else i + 1) (sized _) _ _)
    have big := ((inferInstance : Ev E z (s (n - 1 - (n - 1 - i) % 9)) (sized _) _ _).once (f := fun t => if t = 0 then 1 else t) (r' := sized _) fun _ => inferInstance).as
      (e' := max 1 (s (n - 1 - (n - 1 - i) % 9))) (r' := sized 657) fun _ q => by
        rw [show max 1 (s (n - 1 - (n - 1 - i) % 9)) = if s (n - 1 - (n - 1 - i) % 9) = 0 then 1 else s (n - 1 - (n - 1 - i) % 9) by split_ifs <;> omega]
        exact sized_le (by decide +kernel) q
    have top := (inferInstance : Ev E z (s i) (sized _) _ _).shl (ev_num 640 11) le_rfl
    exact (last (mark n s i) _ _ (ev_div top big)).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- On (the number drawn, the count and the running sums). -/
theorem above_made : Made 350 fun k => ∀ E (r K : ℕ) l u w, sized 641 r u → counted K (l.length, sofar l) w → K ≤ 2 ^ 14 →
    Ev E (pair u w) (firstAbove (marks l) r) (upto K) k (K * 860100 + 100) :=
  ⟨_, fun E r K l u w p p' hK => by
    have s : K.size ≤ 16 := Nat.size_le.2 (by omega)
    have hl : l.length ≤ K := p'.1.2
    let F (i : ℕ) := ((List.range i).map (mark l.length (sofar l))).findIdx (r < ·)
    have le (i) : F i ≤ i := List.findIdx_le_length.trans (by simp)
    have all := Ev.upToBy (E := E) (v := pair u w) (x := (0 : ℕ)) (e := firstAbove (marks l) r) (r' := upto K) (m := 860000) (c := look_made.code) (fun i t => t = num (F i))
      (⟨_, _, rfl, p'.1, le_rfl⟩ : Ev E (pair u w) l.length (upto K) (.comp .fst .snd) 3) (ev_num 0 1) (fun _ t => t.1)
      (fun i hi t h => h ▸ (look_made.spec E r _ i (F i) _ u w p ⟨p'.1.1 ▸ held_lt (by omega), p'.2⟩ (by omega) (by have := le i; omega)).as fun _ q => q.1.trans (congrArg num (by
        simp only [F, List.range_succ, List.map_append, List.findIdx_append, List.length_map, List.length_range, List.map_cons, List.map_nil, List.findIdx_cons,
          List.findIdx_nil]
        generalize mark l.length (sofar l) i = M
        by_cases e : r < M <;> simp [e, Nat.add_comm]))) fun t h => ⟨h, (le _).trans hl⟩
    exact all.le (by have := Nat.mul_le_mul_left K (show 860000 + 2 * K.size + 17 ≤ 860100 by omega); omega),
    Sized.out.trans (by decide +kernel)⟩
theorem bits_ex (k : ℕ) : Ex lib 0 J (pair (num 0) (num k)) (sample (unif (Fin (2 ^ k)))) (fun r w => sized (k + 1) r.val w) (.draw 1) (k + 1) :=
  Ex.coded (E := lib) (j := 1) (v := pair (num 0) (num k)) rfl fun r _ => held_lt r.isLt
theorem bits_made : Made 30 fun k => ∀ v, Draws v (unif (Fin (2 ^ 640))) (fun r w => sized 641 r.val w) k 700 :=
  ⟨.comp (.draw 1) (.pair (.num 0) (.num 640)), fun v Q R J => ((bits_ex 640).after (k := 13) rfl).mono (fun _ _ => id) (by decide), by decide +kernel⟩
theorem four_made : Made 350 fun k => ∀ E (T i : ℕ) (y : ℤ) u w z, sized 15 T u.snd.snd.fst → sized 651 y w.snd → i ≤ 2 ^ 14 →
    Ev E (pair (pair (pair u w) z) (num i)) ((i : ℤ) + 4 - T + y) (sized 700) k 9100 :=
  ⟨_, fun E T i y u w z p p' hi => by
    have : Has (sized 16) i (num i) := ⟨held_lt (by omega)⟩
    have four := (inferInstance : Ev E (pair (pair (pair u w) z) (num i)) (i + 4) (sized _) _ _)
    have all := (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair u w) z) (num i)) () (fun _ s => s = pair u w) (.comp .fst .fst) 3).via four
      (e := ((i + 4 : ℕ) : ℤ) - T + y) (r'' := sized 700) (g := placed_made.code) (k := 9000) fun _ s e e' => by
        rw [e, e'.1]; exact placed_made.spec E T (i + 4) y u w p p' (by omega)
    rw [Nat.cast_add] at all
    exact all.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On (the kit, the centre). -/
theorem restAt_made : Made 2200 fun k => ∀ (a d T K : ℕ) l (x : ℤ) u w, kit K (a, d, T, l.reverse) u → sized 530 x w → K ≤ 2 ^ 14 → T ≤ 2 ^ 14 →
    Draws (pair u w) (restAt' a d T l x) (sized 20) k (K * 1692000 + 35800000) :=
  ⟨_, fun a d T K l x u w p p' hK hT Q R J => by
    have rest (z : Val) (q : both (sized 513) (sized 651) ((x % 2 ^ 512).toNat, x / 2 ^ 512) z) :=
      ex_map (f := fun r : Fin (2 ^ 640) => (firstAbove (marks (moved a d l (x % 2 ^ 512).toNat)) r.val : ℤ) + 4 - T + x / 2 ^ 512) (r' := sized 20)
        (m' := K * 1691900 + 34520000) (bits_made.spec (pair u z) Q R J) fun r => by
          have run := (evAfter (v := pair (pair u z) r.w) (c' := .comp (.pair .fst (.comp .fst .snd)) .fst) (k := 7)
            (moved_made.spec lib a d T K _ l u _ p q.1 (by omega)) rfl).comp fun y t => running_made.spec lib K _ y t hK
          have found := (ev_snd r.ok).via run fun y y' t t' => above_made.spec lib r.a.val K _ y y' t t' hK
          exact (found.keep (c' := four_made.code) (m' := 9100) fun y t => by
            rw [t.1]; exact (four_made.spec lib T _ _ u z r.w p.2.2.1 q.2 (t.2.trans hK)).tight (shifted_le (p'.1 ▸ p'.2) le_rfl (t.2.trans hK) hT 4 (by decide))).le (by omega)
    exact (Ex.alike (alike_map _ _) (Ex.from ((ev_fst (r := fun (_ : Unit) y => y = u) (x := ()) rfl).two
      (evAfter (v := pair u w) (c' := .snd) (k := 1) (parts_made.spec lib x w (sized_le (by decide) p')) rfl)) fun _ ⟨_, z, e, e', q⟩ => e ▸ e' ▸ rest z q)).mono
        (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
instance evHalf : Ev E v ((2 : ℤ) ^ 511) (sized 516) (.pair (.num 0) (ap .shl (.num 1) (.num 511))) 545 :=
  ⟨pair (num 0) (num (1 * 2 ^ 511)), _, rfl, ⟨by rw [one_mul]; rfl, by decide +kernel⟩, by decide +kernel⟩
theorem negFrac_made : Made 600 fun k => ∀ E (x : ℤ) w, sized 530 x w → Ev E w (-frac x) (sized 530) k 900000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact ((by unfold frac; infer_instance : Ev E w (-frac x) (sized _) _ _).tight ((code_int (b := 512) (by unfold frac; omega)).trans (by decide))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem restCode : RestCode := fun large => by
  have facts : (left large).1 < 2 ^ 24 ∧ 0 < (left large).2 ∧ 4 * (left large).2 ≤ (left large).1 ∧ (left large).1 ≤ 2 ^ 18 * (left large).2 ∧
    window (left large).1 (left large).2 ≤ 730 ∧ (code (625, 1, (left large).1, (left large).2)).size ≤ 40 := by cases large <;> decide +kernel
  generalize (left large).1 = a at *; generalize (left large).2 = d at *
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := facts
  have h₇ : window 625 1 = 730 := by decide +kernel
  have : Sized (quote (code (625, 1, a, d))) 40 := ⟨(size_quote _).trans_le h₆⟩
  exact ⟨_, fun g w p Q R J => by
    have all (z : Val) (q : both (kit 1461) (kit 1461) ((625, 1, window 625 1, (base 625 1 (window 625 1)).reverse), a, d, window a d, (base a d (window a d)).reverse) z) :=
      ex_indep (v := pair z w) (m := 2510000000) (r := sized 20)
      (p := fun i => restAt' 625 1 (window 625 1) (base 625 1 (window 625 1)) (-frac (g.1 i))) (p' := fun i => restAt' a d (window a d) (base a d (window a d)) (-frac (g.2 i)))
      (fun i => (Ex.from ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib _ () (fun _ y => y = z.fst) (.comp .fst (.comp .fst .fst)) 5).two
        ((ev_place (i := i) (by decide) (⟨_, _, rfl, p.1, le_rfl⟩ : Ev lib (pair (pair z w) _) g.1 _ (.comp .fst (.comp .snd .fst)) 5)).comp (negFrac_made.spec lib _)))
          fun _ ⟨_, y, e, e', t⟩ => e ▸ e' ▸ restAt_made.spec 625 1 _ _ _ _ _ y q.1 t (by decide) (by omega) Q R J).mono (fun _ _ => id) (by decide))
      fun x i => (Ex.from ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib _ () (fun _ y => y = z.snd) (.comp .snd (.comp .fst (.comp .fst .fst))) 7).two
        ((ev_place (i := i) (by decide) (⟨_, _, rfl, p.2, le_rfl⟩ : Ev lib (pair (pair (pair z w) x) _) g.2 _ (.comp .snd (.comp .snd (.comp .fst .fst))) 7)).comp
          (negFrac_made.spec lib _))) fun _ ⟨_, y, e, e', t⟩ => e ▸ e' ▸ restAt_made.spec a d _ _ _ _ _ y q.2 t (by decide) (by omega) Q R J).mono (fun _ _ => id) (by decide)
    exact (Ex.from ((evAfter (v := w) (c' := .pair (quote (code (625, 1, a, d))) .id) (k := (code (625, 1, a, d)).size + 1 + 1)
      (kits_made.spec lib 625 1 a d 1461 w (by decide) h₁ (by decide) (by decide) h₂ h₃ (by decide) h₄ (by omega) (by omega) (by decide)) (by rw [run, run_quote]; rfl)).two
        (ev_id (r := fun (_ : Unit) y => y = w) (x := ()) rfl)) fun _ ⟨z, _, e, q, e'⟩ => e ▸ e' ▸ all z q).mono (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
end Cost.Leak
