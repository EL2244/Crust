import Cost.Proof.Nilas.Plan
/-! # The sampler of the specification -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open ShortLived
variable {E : Library} {v : Val} {Q : Type} {R : Q → Type} {J : Port Q R}

/-! ## The sampler -/
attribute [local irreducible] Draw.thresholds
abbrev marks : Rep Unit := fun _ w => many (sized 128) 143 Draw.thresholds w
theorem marks_length : Draw.thresholds.length = 143 := by decide +kernel
theorem size_count (u : ℕ) : Draw.size u = Draw.thresholds.countP (u < ·) := by
  have e (l : List ℕ) : l.countP (u < ·) = ((List.range l.length).map (l.getD · 0)).countP (u < ·) :=
    congrArg _ (List.ext_getElem (by simp) fun i h _ => by simp [h])
  rw [Draw.size, ← List.countP_eq_length_filter, e, List.countP_map, marks_length]
  exact congrArg (List.countP · _) rfl
theorem num_body (x : Fin 16 → Fin 256) : Draw.num x = body (List.ofFn x) := by
  have all : ∀ n (x : Fin n → Fin 256), ∑ i, (x i).val * 256 ^ i.val = body (List.ofFn x) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [List.ofFn_succ, body_cons, ← ih, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  exact all 16 x
def near (n : ℕ) : Rep ℤ := fun z w => w = code z ∧ z.natAbs ≤ n
theorem near_sized {n : ℕ} {z w} (h : near n z w) (e : n < 2 ^ 20) : sized 24 z w := ⟨h.1, by
  have : z.natAbs.size ≤ 20 := Nat.size_le.2 (h.2.trans_lt e)
  rw [h.1]; change (if z < 0 then 1 else 0 : ℕ).size + 1 + (z.natAbs.size + 1) + 1 ≤ _; split_ifs <;> simp <;> omega⟩
theorem signed_made : Made 300 fun c => ∀ E (x : ℕ) u w, marks () u → sized 130 x w → Ev E (pair u w) (Draw.signed x) (near 143) c 70000 :=
  ⟨_, fun E x u w p p' => by
    have a : Ev E (pair u w) (x / 2) (sized _) _ _ := (ev_snd p').once (f := (· / 2)) fun _ => inferInstance
    have n := (Short.ev_both (Short.ev_fst (r := many (sized 128) 143) p) a).once (f := fun y : List ℕ × ℕ => y.1.countP (y.2 < ·)) fun _ => inferInstance
    have h : Ev E (pair u w) (if x % 2 = 1 then -((Draw.thresholds.countP (x / 2 < ·) : ℕ) : ℤ) else (Draw.thresholds.countP (x / 2 < ·) : ℕ)) (sized _) _ _ :=
      Ev.once (x := (Draw.thresholds.countP (x / 2 < ·), x)) (f := fun y => if y.2 % 2 = 1 then -(y.1 : ℤ) else y.1)
        (Short.ev_both (n.as fun _ => upto_sized) (ev_snd p')) fun _ => inferInstance
    refine (h.as (r' := near 143) fun _ z => ⟨by rw [z.1, Draw.signed, size_count], ?_⟩).le (by decide +kernel)
    have : Draw.size (x / 2) ≤ 143 := (List.length_filter_le ..).trans (by simp)
    unfold Draw.signed; split_ifs <;> simpa, Sized.out.trans (by decide +kernel)⟩
theorem base_made : Made 500 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) w, marks () w → Ex lib 0 J w (sample Draw.base) (near 143) c 72000 :=
  ⟨_, fun Q R J w p => (Ex.alike (alike_map _ _) (Ex.mapBy (f := fun x => Draw.signed (Draw.num x))
    (inferInstance : Ex lib 0 J w (sample (unif (Fin 16 → Fin 256))) (sized _) _ _) fun y => by
      have a : Ev lib (pair w y.w) (List.ofFn y.a) (sized 130) .snd 1 := ⟨_, _, rfl, ⟨y.ok.1, y.ok.1 ▸ Small.out y.a⟩, le_rfl⟩
      rw [num_body]
      exact (Short.ev_fst (r := marks) p).via (a.body.as fun _ => sized_le (by decide)) (signed_made.spec _ _))).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ex_bind' {α β : Type} {p : Prog Q R α} {k : α → Prog Q R β} {r : Rep α} {r' : Rep β} {c c' m m'} (h : Ex E 0 J v p r c m)
    (h' : ∀ z : Held r, Ex E 0 J (pair v z.w) (k z.a) r' c' m') : Ex E 0 J v (p >>= k) r' (.comp c' (.pair .id c)) (m + m' + 3) :=
  Ex.bind (f := fun _ => r') (h := h) (h' := h')
theorem value_made (ws : List ℕ) (h : ws.sum < 2 ^ 12) : Made (ws.length * 750 + 10) fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) w, marks () w →
    Ex lib 0 J w (sample (Draw.value ws)) (near (143 * ws.sum)) c (ws.length * 75000 + 10) := by
  induction ws using List.reverseRecOn with
  | nil => exact ⟨.pair (.num 0) (.num 0), fun Q R J w _ => Ex.alike (.sure _ _) (Ex.pure (h := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩)), by decide⟩
  | append_singleton ws k ih =>
    rw [List.sum_append, List.sum_singleton] at h ⊢
    have ih := ih (by omega)
    have s : k.size ≤ 12 := Nat.size_le.2 (by omega)
    have : Sized (.num k) 13 := ⟨Nat.succ_le_succ s⟩
    apply Exists.intro
    refine ⟨fun Q R J w p => ?_, ?_⟩
    · rw [Draw.value, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Ex.alike (alike_bind _ _) (Ex.mono (ex_bind' (ih.spec Q R J w p) (fun x =>
        Ex.alike (alike_bind _ _) (ex_bind' (r' := near (143 * (ws.sum + k))) ((base_made.spec Q R J w p).after (c' := .fst) rfl) (fun y =>
          Ex.alike (.sure _ _) (Ex.pure (h := by
        have a : Ev lib (pair (pair w x.w) y.w) x.a (sized 24) _ _ := Short.ev_sf (near_sized x.ok (by omega))
        have b : Ev lib (pair (pair w x.w) y.w) y.a (sized 24) _ _ := ev_snd (near_sized y.ok (by omega))
        have d : Ev lib (pair (pair w x.w) y.w) k (sized 13) (.num k) 13 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ s⟩, Nat.succ_le_succ s⟩
        exact (inferInstance : Ev lib _ (x.a + k * y.a) (sized _) _ _).as fun _ z => ⟨z.1, (Int.natAbs_add_le ..).trans (by
          have := x.ok.2; have := Nat.mul_le_mul_left k y.ok.2
          rw [Int.natAbs_mul, Int.natAbs_natCast]; omega)⟩)))))) (fun _ _ => id)
        (by rw [List.length_append, List.length_singleton, Nat.succ_mul]; norm_num [wd_eq, size_log]; omega))
    · exact Sized.out.trans (by rw [List.length_append, List.length_singleton, Nat.succ_mul]; norm_num [wd_eq, size_log]; omega)
theorem pair_made (ws ws' : List ℕ) (h : ws.sum < 2 ^ 12 ∧ ws.length ≤ 5) (h' : ws'.sum < 2 ^ 12 ∧ ws'.length ≤ 5) :
    Made 30000 fun c => ∀ (Q : Type) (R : Q → Type) (J : Port Q R) v, Ex lib 0 J v (sample (Draw.pair ws ws')) (pairOf 24) c (2 ^ 30) := by
  have one := value_made ws h.1; have two := value_made ws' h'.1
  apply Exists.intro
  refine ⟨fun Q R J v => ?_, ?_⟩
  · let t := code Draw.thresholds
    have p : marks () t := (many_code (r := sized 128) fun x hx => ⟨rfl, (by decide +kernel : ∀ x ∈ Draw.thresholds, x.size + 1 ≤ 128) x hx⟩).le marks_length.le
    have a (i : Held (sized (wd (5 * 256)) : Rep (Fin (5 * 256)))) : Ex lib 0 J (pair t i.w) (sample (Draw.value ws)) (sized 24) _ (375010 + 2) :=
      ((one.spec Q R J t p).after (c' := .fst) rfl).mono (fun _ _ z => near_sized z (by omega)) (by omega)
    have b (x) (i : Held (sized (wd (6 * 256)) : Rep (Fin (6 * 256)))) : Ex lib 0 J (pair (pair t x) i.w) (sample (Draw.value ws')) (sized 24) _ (375010 + 4) :=
      ((two.spec Q R J t p).after (c' := .comp .fst .fst) rfl).mono (fun _ _ z => near_sized z (by omega)) (by omega)
    exact ((by unfold Draw.pair; infer_instance : Ex lib 0 J t (sample (Draw.pair ws ws')) (pairOf 24) _ _).after (v := v) (c' := quote t) (run_quote ..)).mono (fun _ _ => id) (by decide +kernel)
  · refine Sized.out.trans ?_
    have : (code Draw.thresholds).size ≤ 20000 := by decide +kernel
    norm_num [wd_eq, size_log]; omega
theorem ok_row {r : Row} (hr : r ∈ rows) {T : ℕ} (hT : T ≤ 128) : Ok (rowParams r T) := by
  have := Short.rows_small r hr
  have w : ∀ r ∈ rows, 0 < r.b ∧ ∀ l ∈ [r.s1, r.s2, r.y1, r.y2], l.sum < 2 ^ 12 ∧ l.length ≤ 5 := by decide +kernel
  have w := w r hr
  exact ⟨hT, this.2.2.2.1.trans (by decide), this.2.2.1, ⟨w.1, this.1⟩, this.2.1,
    pair_made _ _ (w.2 _ (by simp)) (w.2 _ (by simp)), pair_made _ _ (w.2 _ (by simp)) (w.2 _ (by simp))⟩

end Cost.Nilas
