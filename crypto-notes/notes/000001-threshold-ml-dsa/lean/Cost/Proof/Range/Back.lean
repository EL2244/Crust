import Cost.Proof.Range.SeedPlan
import Cost.Proof.Range.Procs
import Cost.Proof.Range.BackLaw
/-! # The draw back as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
namespace Back
open RangeKeys.Sampler (Blocks weights dealing)
open Cost.Nilas (ex_if ex_then ex_pure code_pair loadPair)
variable {E : Library} {v R T : Val} {c c' : Code} {a b m m' x y k s : ℕ} {Q : Type} {S : Q → Type} {J : Port Q S}

theorem nadd (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') : Ev E v (x + y) (sized (max a b + 1)) (ap .add c c') (m + m' + 1 + (a + b) + 1) := inferInstance
theorem nsub (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') : Ev E v (x - y) (sized a) (ap .sub c c') (m + m' + 1 + (a + b) + 1) := inferInstance
theorem nmul (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') : Ev E v (x * y) (sized (a + b)) (ap .mul c c') (m + m' + 1 + a * b + 1) := inferInstance
theorem held (h : x < 2 ^ k) : sized (k + 1) x (num x) := ⟨rfl, Nilas.size_nat h⟩
theorem held' (h : x ≤ 2 ^ k) : sized (k + 2) x (num x) := held (h.trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self))
theorem ex_below (h : Ev lib v x (sized b) c m) (hx : x ≠ 0) : Ex lib 0 J v (sample (below x)) (fun u w => w = num u ∧ u < x) (belowCode c) (m + 2 * b + 11) :=
  (Ex.from ((rd (E := lib) (v := v) (x := ()) (r := fun _ w => w = num 0) (.num 0) 1 rfl).two (nsub h (ev_num 1 1 (by decide)))) (n' := b + 1) fun _ ⟨_, w, e, p, p'⟩ => by
    obtain ⟨rfl, l⟩ := sized_num.1 p'
    subst e p
    exact (Ex.coded (j := 0) (l := below x) (by rw [below, PMF.map_comp]; rfl) fun u hu => ⟨rfl, below_lt hx hu⟩).mono (fun _ _ => id)
      (by change (x - 1).size + 1 + 1 ≤ b + 1; exact Nat.succ_le_succ l)).mono (fun _ _ => id) (by omega)
abbrev rowsAt (R : Val) : Prop := table asCode (fun i : Fin 287 => row i) R
theorem ev_row {i : ℕ} (hi : i < 287) (h : Ev E v () (fun _ => rowsAt) c m) (h' : Ev E v i (sized 10) c' m') : Ev E v (row i) asCode (ap .get c c') (m + m' + 22) :=
  ev_get (f := fun i : Fin 287 => row i) (x := ⟨i, hi⟩) (h.as fun _ => id) (h'.as fun _ => id)
theorem ev_wt {i : ℕ} (hi : i < 287) (h : Ev E v (row i) asCode c m) : Ev E v (wt i) (sized 129) (.comp .fst c) (m + 2) :=
  h.comp fun _ e => rd .fst 1 (held (row_facts.2 i hi).2.2.2) (by rw [show _ = code (row i) from e]; rfl)
/-- On ((the rows, the table of counts, a sum), a base value). -/
theorem part_made (a : ℕ) (ha : a < 2 ^ 11) : Made 100 fun c => ∀ E l (f : ℕ → ℕ) R T s i, rowsAt R → table (sized (128 * l + 2)) f T → s < 2 ^ 24 → i < 287 →
    Ev E (pair (pair R (pair T (num s))) (num i)) (part f a s i) (sized (128 * l + 131)) c (16512 * l + 800) := by
  have := sized_num' ha
  apply Exists.intro
  refine ⟨fun E l f R T s i hR hT hs hi => ?_, ?_⟩
  · let v := pair (pair R (pair T (num s))) (num i)
    have I : Ev E v i (sized 10) .snd 1 := rd _ _ (held (hi.trans (by decide)))
    have A := nmul (ev_num (E := E) (v := v) a 11 ha) I
    have P : Ev E v s (sized 25) (.comp .snd (.comp .snd .fst)) 5 := rd _ _ (held hs)
    have W := nmul (ev_wt hi (ev_row hi (rd (.comp .fst .fst) 3 hR) I)) (ev_get (rd (.comp .fst (.comp .snd .fst)) 5 hT) (nsub P A))
    exact ((ev_le A P).branch (p := a * i ≤ s) (e := part f a s i) (r := sized (128 * l + 131)) (fun _ => test_zero)
      (fun h => W.as fun _ u => by rw [part, if_pos h]; exact sized_le (by omega) u)
      fun h => rd (.num 0) 1 (by rw [part, if_neg h]; exact ⟨rfl, Nat.le_add_left ..⟩)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem some_le (f : ℕ → ℕ) {i : ℕ} (h : i ≤ 287) : ∑ j ∈ range i, f j ≤ ∑ j ∈ range 287, f j := sum_le_sum_of_subset (range_subset_range.2 h)
theorem s287 : Nat.size 287 = 9 := by decide +kernel
theorem sum_made (a : ℕ) (ha : a < 2 ^ 11) : Made 200 fun c => ∀ E l (f : ℕ → ℕ) R T s, rowsAt R → table (sized (128 * l + 2)) f T → s < 2 ^ 24 →
    ∑ i ∈ range 287, part f a s i ≤ 2 ^ (128 * (l + 1)) → Ev E (pair R (pair T (num s))) (∑ i ∈ range 287, part f a s i) (fun x w => w = num x) c (287 * (16768 * l + 1110) + 20) :=
  ⟨_, fun E l f R T s hR hT hs hb => (Ev.upTo (m := 16768 * l + 1070) (fun i w => w = num (∑ j ∈ range i, part f a s j)) (rd (x := ()) (r := fun _ w => w = num 0) (.num 0) 1 rfl)
    (fun _ e => e) (fun i hi w e => ((nadd (rd .snd 1 (e ▸ held' ((some_le _ hi.le).trans hb))) ((part_made a ha).spec E l f R T s i hR hT hs hi).inRound).as
      fun _ u => by rw [sum_range_succ]; exact u.1).le (by omega)) fun _ e => e).le (by rw [s287]; omega), Sized.out.trans (by decide +kernel)⟩
/-- The tables of counts for the weights and for each tail. -/
def laid : (k : ℕ) → (Fin k → ℕ) → Val → Prop
  | 0, w, t => table (sized 2) (cnt 0 w) t.fst | k + 1, w, t => table (sized (128 * (k + 1) + 2)) (cnt (k + 1) w) t.fst ∧ laid k (Fin.tail w) t.snd
theorem laid_top : ∀ {k w t}, laid k w t → table (sized (128 * k + 2)) (cnt k w) t.fst | 0, _, _, h => h | _ + 1, _, _, h => h.1
theorem tail_le {w : Fin (k + 1) → ℕ} (h : ∑ j, w j ≤ 1500) : w 0 < 2 ^ 11 ∧ ∑ j, Fin.tail w j ≤ 1500 := by
  rw [Fin.sum_univ_succ] at h; change _ ∧ ∑ j, w (Fin.succ j) ≤ _; omega
theorem entry_made (k : ℕ) (w : Fin (k + 1) → ℕ) (h : ∑ j, w j ≤ 1500) : Made 250 fun c => ∀ E R t i u, rowsAt R → laid k (Fin.tail w) t → i < 429001 →
    (∀ s, u.get (num s).path = num (if s < i then cnt (k + 1) w s else 0)) → Ev E (pair (pair (pair R t) (num i)) u) ()
      (fun _ u => ∀ s, u.get (num s).path = num (if s < i + 1 then cnt (k + 1) w s else 0)) c (287 * (16768 * k + 1110) + 90) := by
  apply Exists.intro
  refine ⟨fun E R t i u hR ht hi e => ?_, ?_⟩
  · have one := evAfter (v := pair (pair (pair R t) (num i)) u) (c' := .pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .snd .fst)))
      (k := 17) ((sum_made (w 0) (tail_le h).1).spec E k _ R _ i hR (laid_top ht) (by omega) (cnt_succ w i ▸ cnt_le (k + 1) w i)) rfl
    refine (((rd (x := ()) (r := fun _ z => z = u) .snd 1 rfl).op .put (k := 40) ((rd (x := ()) (r := fun _ z => z = num i) (.comp .snd .fst) 3 rfl).two one)
      fun _ _ e₁ ⟨_, _, e₂, e₃, e₄⟩ => ?_)).le (by omega)
    subst e₁ e₂ e₃ e₄
    refine ⟨fun s => ?_, by have := Nat.size_le.2 (show i < 2 ^ 19 by omega); change 2 * (i.size + 1) ≤ _; omega⟩
    change Val.get (Val.put _ (num i).path _) _ = _
    rw [get_put, e]
    by_cases x : s = i
    · rw [if_pos (congrArg num x), if_pos (by omega), x, cnt_succ]; rfl
    · rw [if_neg fun z => x (num.inj z)]; congr 1; exact if_congr (by omega) rfl rfl
  · exact Sized.out.trans (by decide +kernel)
theorem lay_made : ∀ (k : ℕ) (w : Fin k → ℕ), ∑ j, w j ≤ 1500 → Made (350 * k + 20) fun c => ∀ E R, rowsAt R →
    Ev E R () (fun _ => laid k w) c (429001 * 287 * (8384 * (k * k) + 1200 * k) + 20)
  | 0, w, _ => ⟨.pair (ap .put (.num 0) (.pair (.num 0) (.num 1))) (.num 0), fun E R _ => ⟨_, _, rfl, fun s => by
      change sized 2 _ (Val.get (Val.put (num 0) (num 0).path (num 1)) (num s).path)
      rw [get_put, get_zero, cnt_zero]; by_cases e : s = 0 <;> simp [e, sized, code, Val.size], by decide⟩, by decide⟩
  | k + 1, w, h => by
    have ih := lay_made k _ (tail_le h).2
    have : Sized (.num 429001) 20 := sized_num' (by decide)
    apply Exists.intro
    refine ⟨fun E R hR => ?_, ?_⟩
    · refine ((ih.spec E R hR).keep fun t ht => ((Ev.upTo (n := 429001) (m := 287 * (16768 * k + 1110) + 90)
        (fun i u => ∀ s, u.get (num s).path = num (if s < i then cnt (k + 1) w s else 0)) (rd (x := ()) (r := fun _ w => w = num 0) (.num 0) 1 rfl)
        (fun _ e s => by rw [e, get_zero]; rfl) (fun i hi u e => (entry_made k w h).spec E R t i u hR ht hi e) (e := ()) (r' := fun _ => table (sized (128 * (k + 1) + 2)) (cnt (k + 1) w)) fun u e s => ?_).two
        (rd (x := ()) (r := fun _ u => u = t) .snd 1 rfl)).as (r' := fun _ => laid (k + 1) w) fun _ ⟨_, _, e, p, p'⟩ => by subst e p'; exact ⟨p, ht⟩).le ?_
      · change sized _ _ (u.get (num s).path)
        rw [e, show (if s < 429001 then cnt (k + 1) w s else 0) = cnt (k + 1) w s from ite_eq_left_iff.2 fun x => (cnt_far _ _ _ (by omega)).symm]
        exact held' (cnt_le ..)
      · rw [show Nat.size 429001 = 19 by decide +kernel, show (k + 1) * (k + 1) = k * k + 2 * k + 1 by ring]; omega
    · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem turn_made (a : ℕ) (ha : a < 2 ^ 11) : Made 200 fun c => ∀ E l (f : ℕ → ℕ) R T s u i, rowsAt R → table (sized (128 * l + 2)) f T → s < 2 ^ 24 →
    ∑ i ∈ range 287, part f a s i ≤ 2 ^ (128 * (l + 1)) → u ≤ 2 ^ (128 * (l + 1)) → i < 287 →
    Ev E (pair (pair (pair (pair R (pair T (num s))) (num u)) (num i)) (pair (num (∑ j ∈ range i, part f a s j)) (num (pick (part f a s) i u)))) ()
      (fun _ w => w = pair (num (∑ j ∈ range (i + 1), part f a s j)) (num (pick (part f a s) (i + 1) u))) c (17024 * l + 1410) := by
  apply Exists.intro
  refine ⟨fun E l f R T s u i hR hT hs hb hu hi => ?_, ?_⟩
  · have n : pick (part f a s) i u < 2 ^ 9 := by
      rw [pick]; exact ((sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> omega).trans_lt (by simp; omega))
    let v := pair (pair (pair (pair R (pair T (num s))) (num u)) (num i)) (pair (num (∑ j ∈ range i, part f a s j)) (num (pick (part f a s) i u)))
    have one := evAfter (v := v) (c' := .pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) (k := 9) ((part_made a ha).spec E l f R T s i hR hT hs hi) rfl
    have A := rd (E := E) (v := pair v (num (∑ j ∈ range (i + 1), part f a s j))) .snd 1 (held' ((some_le _ hi).trans hb))
    have B := (ev_le A (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 (held' hu))).as (e' := if ∑ j ∈ range (i + 1), part f a s j ≤ u then 1 else 0) (r' := sized 2)
      fun _ p => ⟨p.1.trans (by simp [code]), p.2⟩
    have C := (A.two (nadd (rd (.comp .snd (.comp .snd .fst)) 5 (held n)) B)).as (e' := ())
      (r' := fun _ w => w = pair (num (∑ j ∈ range (i + 1), part f a s j)) (num (pick (part f a s) (i + 1) u))) fun _ ⟨_, _, e, p₁, p₂⟩ => by
        rw [e, p₁.1, p₂.1]; simp only [pick, sum_range_succ (n := i) fun i => ite (_ ≤ u) 1 0]; rfl
    exact ((nadd (rd (.comp .fst .snd) 3 (held' ((some_le _ hi.le).trans hb))) one).keep fun z p => by
      rw [← sum_range_succ] at p; rw [p.1]; exact C).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On ((the rows, the table of counts, a sum), a drawn number). -/
theorem pick_made (a : ℕ) (ha : a < 2 ^ 11) : Made 300 fun c => ∀ E l (f : ℕ → ℕ) R T s u, rowsAt R → table (sized (128 * l + 2)) f T → s < 2 ^ 24 →
    ∑ i ∈ range 287, part f a s i ≤ 2 ^ (128 * (l + 1)) → u ≤ 2 ^ (128 * (l + 1)) →
    Ev E (pair (pair R (pair T (num s))) (num u)) (pick (part f a s) 287 u) (fun x w => w = num x) c (287 * (17024 * l + 1450) + 30) :=
  ⟨_, fun E l f R T s u hR hT hs hb hu => ((Ev.upTo (n := 287) (fun i w => w = pair (num (∑ j ∈ range i, part f a s j)) (num (pick (part f a s) i u)))
    (rd (x := ()) (r := fun _ w => w = pair (num 0) (num 0)) (.pair (.num 0) (.num 0)) 3 rfl) (fun _ e => by rw [e, pick]; rfl)
    (fun i hi w e => e ▸ (turn_made a ha).spec E l f R T s u i hR hT hs hb hu hi)
    (e := ()) (r' := fun _ w => w.snd = num (pick (part f a s) 287 u)) fun _ e => by rw [e]; rfl).comp fun w e => rd .snd 1 e).le (by rw [s287]; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem code_block (h : x < 2 ^ 128) : code (block x) = num (x + 2 ^ 128) := by
  change num (pack (List.ofFn (block x))) = _
  rw [pack_eq, ← Nilas.num_body, num_block h, List.length_ofFn]
theorem code_cons (u : Sampler.Block) (f : Fin k → Sampler.Block) : code (Fin.cons u f : Fin (k + 1) → Sampler.Block) = code (u, f) := by
  change code (List.ofFn (Fin.cons u f : Fin (k + 1) → Sampler.Block)) = _; rw [List.ofFn_succ]; rfl
/-- On (the rows, the tables, a sum). -/
theorem draw_made : ∀ (k : ℕ) (w : Fin k → ℕ), ∑ j, w j ≤ 1500 → Made (700 * k + 10) fun c => ∀ (Q : Type) (S : Q → Type) (J : Port Q S) R t s, rowsAt R → laid k w t → cnt k w s ≠ 0 →
    Ex lib 0 J (pair R (pair t (num s))) (sample (draw k w s)) asCode c (287 * (8520 * (k * k) + 1500 * k) + 10)
  | 0, w, _ => ⟨.num 0, fun Q S J R t s _ _ _ => Ex.alike (.sure _ _) (ex_pure ⟨_, _, rfl, rfl, by decide⟩), by decide⟩
  | k + 1, w, h => by
    have ih := draw_made k _ (tail_le h).2
    have : Sized (.num (w 0)) 12 := sized_num' (tail_le h).1
    have : Sized (.num (2 ^ 128)) 130 := sized_num' (by decide)
    apply Exists.intro
    refine ⟨fun Q S J R t s hR ht hs => ?_, ?_⟩
    · have l : s < 2 ^ 24 := by have := mt (cnt_far _ w s) hs; omega
      have hc := cnt_le (k + 1) w s
      let v := pair R (pair t (num s))
      have last (i : ℕ) (hi : i < 287) (pos : cnt k (Fin.tail w) (s - w 0 * i) ≠ 0) (j : ℕ) (hj : j < wt i) : Ex lib 0 J (pair (pair v (num i)) (num j))
          (sample ((draw k (Fin.tail w) (s - w 0 * i)).map (Fin.cons (block (spelt i j)) : _ → Fin (k + 1) → Sampler.Block))) asCode _ (287 * (8520 * (k * k) + 1500 * k) + 1700) :=
        have I : Ev lib (pair (pair v (num i)) (num j)) i (sized 10) (.comp .snd .fst) 3 := rd _ _ (held (hi.trans (by decide)))
        have Rw := ev_row hi (rd (.comp .fst (.comp .fst .fst)) 5 hR) I
        have lt := spelt_lt hi hj; have f := row_facts.2 i hi
        have lo : Ev lib (pair (pair v (num i)) (num j)) (row i).2.1 (sized 129) _ _ := Rw.comp fun _ e => rd (.comp .fst .snd) 3
          (held ((Nat.le_add_right ..).trans_lt lt)) (by rw [show _ = code (row i) from e]; rfl)
        have st : Ev lib (pair (pair v (num i)) (num j)) (row i).2.2 (sized 3) _ _ := Rw.comp fun _ e => rd (.comp .snd .snd) 3
          (held (k := 2) (by omega)) (by rw [show _ = code (row i) from e]; rfl)
        have blk := (nadd (nadd lo (nmul st (rd .snd 1 (held (hj.trans f.2.2.2))))) (ev_num (2 ^ 128) 129 (by decide))).as (e' := block (spelt i j)) (r' := asCode)
          fun _ u => u.1.trans (code_block lt).symm
        have arg := (rd (E := lib) (v := pair (pair v (num i)) (num j)) (x := ()) (r := fun _ z => z = R) (.comp .fst (.comp .fst .fst)) 5 rfl).two
          ((rd (x := ()) (r := fun _ z => z = t.snd) (.comp .snd (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 rfl).two
            (nsub (rd (r := sized 25) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 (held l)) (nmul (ev_num (w 0) 11 (tail_le h).1) I)))
        have rest := Ex.from arg fun _ ⟨_, _, e, e₁, _, _, e₂, e₃, e₄⟩ => by
          rw [e, e₁, e₂, e₃, e₄.1]; exact ih.spec Q S J R t.snd _ hR ht.2 pos
        Ex.alike (alike_map _ _) ((Ex.mapBy rest fun z => (code_pair (ev_left blk z.w) (ev_snd z.ok)).as (r' := asCode) fun _ e => e.trans (code_cons ..).symm).mono
          (fun _ _ => id) (by omega))
      have mid (i : ℕ) (hi : i < 287) (pos : wt i * cnt k (Fin.tail w) (s - w 0 * i) ≠ 0) : Ex lib 0 J (pair v (num i)) (sample ((below (wt i)).bind fun j =>
          (draw k (Fin.tail w) (s - w 0 * i)).map (Fin.cons (block (spelt i j)) : _ → Fin (k + 1) → Sampler.Block))) asCode _ _ :=
        Ex.alike (alike_bind _ _) (ex_then (ex_below (ev_wt hi (ev_row hi (rd (.comp .fst .fst) 3 hR) (rd .snd 1 (held (hi.trans (by decide)))))) (left_ne_zero_of_mul pos))
          fun ⟨j, _, e, hj⟩ => by subst e; exact last i hi (right_ne_zero_of_mul pos) j hj)
      have top (u : ℕ) (hu' : u < cnt (k + 1) w s) :=
        have hu := hu'.trans_eq (cnt_succ w s)
        have hc := (cnt_succ w s).ge.trans hc
        have sp := pick_spec hu
        have P := evAfter (v := pair v (num u)) (c' := .pair (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .snd .fst)))) (.comp .snd (.comp .snd .fst)))) .snd)
          (k := 21) ((pick_made (w 0) (tail_le h).1).spec lib k _ R _ s u hR (laid_top ht.2) l hc (hu.le.trans hc)) rfl
        Ex.from ((rd (x := ()) (r := fun _ z => z = v) .fst 1 rfl).two P) fun _ ⟨_, _, e, e₁, e₂⟩ => by
          rw [e, e₁, e₂]; exact mid _ sp.1 fun z => sp.2 (by rw [part, z, ite_self])
      rw [draw_succ]
      exact Ex.alike (alike_bind _ _) ((ex_then (ex_below (ev_get (rd (.comp .fst (.comp .fst .snd)) 5 ht.1) (rd (r := sized 25) (.comp .snd .snd) 3 (held l))) hs)
        fun ⟨u, _, e, hu⟩ => by subst e; exact top u hu).mono (fun _ _ => id) (by rw [show (k + 1) * (k + 1) = k * k + 2 * k + 1 by ring]; omega))
    · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem spot_made (o : ℕ) (ho : o < 2 ^ 18) : Made 150 fun c => ∀ E (z : ℤ) w, sized 24 z w → Ev E w (spot o z) (sized 25) c 200 := by
  have := sized_num' ho
  apply Exists.intro
  refine ⟨fun E z w h => ?_, ?_⟩
  · obtain ⟨rfl, l⟩ := h
    have n : z.natAbs < 2 ^ 21 := Nat.size_le.1 (by have := size_int z; omega)
    have A : Ev E (code z) z.natAbs (sized 22) .snd 1 := rd _ _ (held n)
    have O := ev_num (E := E) (v := code z) o 18 ho
    exact ((rd (r := fun _ w => w = (code z).fst) (x := ()) .fst 1 rfl).branch (p := z < 0) (e := spot o z) (r := sized 25)
      (fun _ e => by rw [e]; by_cases u : z < 0 <;> simp [code, u, Val.fst])
      (fun u => (ev_le A O).branch (p := z.natAbs ≤ o) (fun _ => test_zero) (fun u' => (nsub O A).as fun _ p => by rw [spot, if_pos u, if_pos u']; exact sized_le (by decide) p)
        fun u' => (ev_num (2 ^ 23) 24 (by decide)).as fun _ p => by rw [spot, if_pos u, if_neg u']; exact p)
      fun u => (nadd O A).as fun _ p => by rw [spot, if_neg u]; exact sized_le (by decide) p).le (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem off_lt {w : Fin k → ℕ} (h : ∑ j, w j ≤ 1500) : off w < 2 ^ 18 := by unfold off; omega
/-- On (the tables, the coefficients): each count is positive. -/
theorem all_made (n k : ℕ) (hn : n ≤ 1536) (w : Fin k → ℕ) (h : ∑ j, w j ≤ 1500) : Made 300 fun c => ∀ E t (x : Fin n → ℤ) u, laid k w t → table (sized 24) x u →
    Ev E (pair t u) (∀ i, cnt k w (spot (off w) (x i)) ≠ 0) (sized 2) c 700000 := by
  have : Sized (.num n) 12 := sized_num' (hn.trans_lt (by decide))
  apply Exists.intro
  refine ⟨fun E t x u ht hu => ?_, ?_⟩
  · have one (i : Fin n) (s : Val) : Ev E (pair (pair (pair t u) (num i)) s) (cnt k w (spot (off w) (x i))) (sized (128 * k + 2)) _ _ :=
      ev_get (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 (laid_top ht)) ((ev_get (rd (.comp .snd (.comp .fst .fst)) 5 hu)
        (rd (x := i) (r := sized 12) (.comp .snd .fst) 3 (held (k := 11) (i.isLt.trans_le (hn.trans (by decide)))))).comp ((spot_made _ (off_lt h)).spec E _))
    let I (i : ℕ) (s : Val) : Prop := s = code (∀ j : Fin n, j.val < i → cnt k w (spot (off w) (x j)) ≠ 0)
    have step (i : ℕ) (hi : i < n) (s : Val) (e : I i s) : Ev E (pair (pair (pair t u) (num i)) s) () (fun _ => I (i + 1)) _ _ :=
      (one ⟨i, hi⟩ s).branch (p := cnt k w (spot (off w) (x ⟨i, hi⟩)) ≠ 0) (fun _ p => by rw [p.1]; simp [code])
        (fun p => rd (w := s) .snd 1 (e.trans (congrArg code (propext (show (∀ j : Fin n, j.val < i → _) ↔ ∀ j : Fin n, j.val < i + 1 → _ from
          ⟨fun a j l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (a j) fun z => (show j = ⟨i, hi⟩ from Fin.ext z) ▸ p, fun a j l => a j (by omega)⟩)))))
        fun p => rd (w := num 0) (.num 0) 1 (((test_zero (k := 2) ⟨rfl, Small.out _⟩).2 fun a : ∀ j : Fin n, j.val < i + 1 → cnt k w (spot (off w) (x j)) ≠ 0 => p (a ⟨i, hi⟩ (Nat.lt_succ_self _))).symm)
    exact (Ev.upToBy (N := 1536) I (up_num hn).ev (rd (x := ()) (r := fun _ s => s = num 1) (.num 1) 2 rfl) (fun _ e => by simp [I, e, code]) step
      fun _ e => ⟨e.trans (by simp), by rw [show _ = code _ from e]; exact Small.out _⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- On (the rows, the tables, the coefficients): the blocks of one part. -/
theorem half_made (n k : ℕ) (hn : n ≤ 1536) (hk : k ≤ 5) (w : Fin k → ℕ) (h : ∑ j, w j ≤ 1500) : Made 4000 fun c => ∀ (Q : Type) (S : Q → Type) (J : Port Q S) R t (x : Fin n → ℤ) u,
    rowsAt R → laid k w t → table (sized 24) x u → (∀ i, cnt k w (spot (off w) (x i)) ≠ 0) → Ex lib 0 J (pair R (pair t u))
      (sample (each n fun i => draw k w (spot (off w) (x i)))) asCode c (n * (287 * (8520 * (k * k) + 1500 * k)) + 1000000) := by
  have : Sized (.num n) 12 := sized_num' (hn.trans_lt (by decide))
  have : Sized (draw_made k w h).code 3510 := ⟨Sized.out.trans (by omega)⟩
  have s : n.size ≤ 11 := Nat.size_le.2 (by omega)
  apply Exists.intro
  refine ⟨fun Q S J R t x u hR ht hu hx => ?_, ?_⟩
  · have one := Ex.each (E := lib) (δ := 0) (J := J) (v := pair R (pair t u)) (N := n) (hk := up_num le_rfl) (s := fun _ => asCode) (f := fun i => sample (draw k w (spot (off w) (x i))))
      (h := fun i => Ex.from ((rd (x := ()) (r := fun _ z => z = R) (.comp .fst .fst) 3 rfl).two ((rd (x := ()) (r := fun _ z => z = t) (.comp .fst (.comp .snd .fst)) 5 rfl).two
        ((ev_get (rd (.comp .snd (.comp .snd .fst)) 5 hu) ((ev_snd i.ok).as (r' := sized 12) fun _ p => sized_le (by rw [wd_eq]; omega) p)).comp ((spot_made _ (off_lt h)).spec lib _))))
        fun _ ⟨_, _, e, e₁, _, _, e₂, e₃, e₄⟩ => by rw [e, e₁, e₂, e₃, e₄.1]; exact (draw_made k w h).spec Q S J R t _ hR ht (hx _))
    refine Ex.alike ((alike_each _ _).trans (by rw [id_map])) ((Ex.mapBy (f := id) one fun z => ev_store hn (ev_snd z.ok)).mono (fun _ _ => id) ?_)
    generalize 287 * (8520 * (k * k) + 1500 * k) = y
    have := Nat.mul_le_mul_left n (show 3 + (5 + (5 + 1 + 2 * 12 + 2 + 200 + 1) + 1) + 1 + (y + 10) + 1 + 4 * n.size + 28 ≤ y + 400 by omega)
    rw [show Nat.size 1536 = 11 by decide +kernel]; rw [Nat.mul_add n y] at this; omega
  · exact Sized.out.trans (by decide +kernel)
theorem any_made (n k : ℕ) (hn : n ≤ 1536) (hk : k ≤ 5) : Made 700 fun c => ∀ (Q : Type) (S : Q → Type) (J : Port Q S) v {_ : Fintype (Fin n → Fin k → Sampler.Block)}
    {_ : Nonempty (Fin n → Fin k → Sampler.Block)}, Ex lib 0 J v (sample (unif (Fin n → Fin k → Sampler.Block))) asCode c 9000000 := by
  have : Sized (.num n) 12 := sized_num' (hn.trans_lt (by decide))
  have : Sized (.num k) 4 := sized_num' (hk.trans_lt (by decide))
  apply Exists.intro
  refine ⟨fun Q S J v _ _ => ?_, ?_⟩
  · have one (v : Val) : Ex lib 0 J v (sample (each k fun _ => unif Sampler.Block)) asCode _ 5200 :=
      Ex.alike ((alike_each _ _).trans (by rw [id_map])) ((Ex.mapBy (f := id) (Ex.each (N := 5) (hk := up_num hk) (s := fun _ => asCode) (r' := asCode) (e := ⟨rfl⟩)
        (h := fun i => ((bytes_fixed 16).spec lib 0 Q S J _).mono (fun _ _ p => p.1) le_rfl)) fun z => ev_store hk (ev_snd z.ok)).mono (fun _ _ => id) (by decide +kernel))
    rw [show unif (Fin n → Fin k → Sampler.Block) = each n fun _ => each k fun _ => unif Sampler.Block by convert unif_pi.trans (congrArg _ (funext fun _ => unif_pi))]
    exact Ex.alike ((alike_each _ _).trans (by rw [id_map])) ((Ex.mapBy (f := id) (Ex.each (N := 1536) (hk := up_num hn) (s := fun _ => asCode) (r' := asCode) (e := ⟨rfl⟩)
      (h := fun i => one _)) fun z => ev_store hn (ev_snd z.ok)).mono (fun _ _ => id) (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
/-- On (the rows, the two tables, the vector). -/
theorem lot_made (ws ws' : List ℕ) (h : ∑ j, weights 5 ws j ≤ 1500) (h' : ∑ j, weights 4 ws' j ≤ 1500) : Made 11000 fun c => ∀ (Q : Type) (S : Q → Type) (J : Port Q S) R t t' (x : Pair) u,
    rowsAt R → laid 5 (weights 5 ws) t → laid 4 (weights 4 ws') t' → pairOf 24 x u →
      Ex lib 0 J (pair R (pair (pair t t') u)) (sample (if Reached ws ws' x then back ws ws' x else unif Blocks)) asCode c (2 ^ 38 - 2 ^ 20) := by
  apply Exists.intro
  refine ⟨fun Q S J R t t' x u hR ht ht' hu => ?_, ?_⟩
  · let v := pair R (pair (pair t t') u)
    have test := ev_and (evAfter (v := v) (c' := .pair (.comp .fst (.comp .fst .snd)) (.comp .fst (.comp .snd .snd))) (k := 11) ((all_made _ 5 (by decide) _ h).spec lib t x.1 _ ht hu.1) rfl)
      (evAfter (v := v) (c' := .pair (.comp .snd (.comp .fst .snd)) (.comp .snd (.comp .snd .snd))) (k := 11) ((all_made _ 4 le_rfl _ h').spec lib t' x.2 _ ht' hu.2) rfl)
    have yes (r : Reached ws ws' x) : Ex lib 0 J v (sample (back ws ws' x)) asCode _ _ := Ex.alike (alike_bind _ _) (ex_then
      (((half_made _ 5 (by decide) le_rfl _ h).spec Q S J R t x.1 _ hR ht hu.1 r.1).after (c' := .pair .fst (.pair (.comp .fst (.comp .fst .snd)) (.comp .fst (.comp .snd .snd)))) (k := 13) rfl)
      fun y => Ex.alike (alike_map _ _) (Ex.mapBy (((half_made _ 4 le_rfl (by decide) _ h').spec Q S J R t' x.2 _ hR ht' hu.2 r.2).after
        (c' := .comp (.pair .fst (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd (.comp .snd .snd)))) .fst) (k := 15) rfl) fun z =>
          code_pair (rd (.comp .snd .fst) 3 y.ok) (ev_snd z.ok)))
    have no : Ex lib 0 J v (sample ((unif _).bind fun a => (unif _).map (a, ·))) (asCode (α := Blocks)) _ _ :=
      Ex.alike (alike_bind _ _) (ex_then ((any_made _ 5 (by decide) le_rfl).spec Q S J v) fun y => Ex.alike (alike_map _ _)
        (Ex.mapBy ((any_made _ 4 le_rfl (by decide)).spec Q S J _) fun z => code_pair (rd (.comp .snd .fst) 3 y.ok) (ev_snd z.ok)))
    rw [apply_ite (sample : _ → Prog Q S Blocks), unif_pair]
    exact (ex_if test yes fun _ => no).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem rows_made : Made 80000 fun c => ∀ E v, Ev E v () (fun _ => rowsAt) c 200000 := by
  have s : (code fun i : Fin 287 => row i).size ≤ 79000 := by decide +kernel
  have : Sized (quote (code fun i : Fin 287 => row i)) 79000 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E v => ((ev_load (N := 287) le_rfl (⟨_, _, run_quote E v _, rfl, s⟩ : Ev E v (fun i : Fin 287 => row i) asCode _ 79000)).as (e' := ()) (r' := fun _ => rowsAt) fun _ => id).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Back
open Back RangeKeys.Sampler in
theorem backCode (F : Form) [h : Roomy F] : Seeds.BackCode F := by
  obtain ⟨a, b, c, d⟩ := (by decide +kernel : ∀ r ∈ rows, ∑ j, weights 5 r.s1 j ≤ 1500 ∧ ∑ j, weights 4 r.s2 j ≤ 1500 ∧ ∑ j, weights 5 r.y1 j ≤ 1500 ∧
    ∑ j, weights 4 r.y2 j ≤ 1500) _ h.out.1
  obtain ⟨-, -, -, -, -, hΛ, hk, -⟩ := h.out
  have : Sized (.num F.ks) 15 := sized_num' (hk.trans_lt (by decide))
  refine ⟨fun w => rowsAt w.fst ∧ (laid 5 (weights 5 F.r.s1) w.snd.fst.fst ∧ laid 4 (weights 4 F.r.s2) w.snd.fst.snd) ∧
      laid 5 (weights 5 F.r.y1) w.snd.snd.fst ∧ laid 4 (weights 4 F.r.y2) w.snd.snd.snd,
    .comp (.pair .id (.pair (.pair (lay_made 5 _ a).code (lay_made 4 _ b).code) (.pair (lay_made 5 _ c).code (lay_made 4 _ d).code))) rows_made.code,
    .comp (.ite (.ite (ap .sub (.num F.ks) (.comp .fst (.comp .snd .fst))) (.num 0) (.num 1))
      (.comp (lot_made _ _ c d).code (.pair (.comp .fst (.comp .fst .fst)) (.pair (.comp (.pair .fst .snd) (.comp .snd (.comp .snd (.comp .fst .fst)))) .snd)))
      (.comp (lot_made _ _ a b).code (.pair (.comp .fst (.comp .fst .fst)) (.pair (.comp (.pair .fst .snd) (.comp .fst (.comp .snd (.comp .fst .fst)))) .snd))))
      (.pair .id (.comp Nilas.loadPair.code (.comp .snd .snd))),
    Sized.out.trans (by decide +kernel), Sized.out.trans (by decide +kernel), fun v => ?_, fun Q R J V k e x w ⟨h₀, ⟨h₁, h₂⟩, h₃, h₄⟩ hx => ?_⟩
  · exact ((rows_made.spec lib v).comp fun R hR => ((rd (x := ()) (r := fun _ z => z = R) .id 1 rfl).two ((((lay_made 5 _ a).spec lib R hR).two ((lay_made 4 _ b).spec lib R hR)).two
      (((lay_made 5 _ c).spec lib R hR).two ((lay_made 4 _ d).spec lib R hR)))).as fun _ ⟨_, _, e, e₁, _, _, e₂, ⟨_, _, e₃, p⟩, _, _, e₄, p'⟩ => by
        subst e e₁ e₂ e₃ e₄; exact ⟨hR, p, p'⟩).le (by decide +kernel)
  · have law : (Full.Own.law (X := dealing V.G F.r k) (.bits e x)).map Subtype.val = if F.ks ≤ e.2.2.val then
        (if Reached F.r.y1 F.r.y2 x then Back.back F.r.y1 F.r.y2 x else unif Blocks) else if Reached F.r.s1 F.r.s2 x then Back.back F.r.s1 F.r.s2 x else unif Blocks := by
      by_cases l : F.ks ≤ e.2.2.val
      · rw [if_pos l]; exact @giving _ _ c d x _ (fun _ => by simp only [dealing, if_neg (not_lt.2 l)]) _ (Full.Giving.nonempty (X := dealing V.G F.r k) e.2.2 x)
      · rw [if_neg l]; exact @giving _ _ a b x _ (fun _ => by simp only [dealing, if_pos (not_le.1 l)]) _ (Full.Giving.nonempty (X := dealing V.G F.r k) e.2.2 x)
    erw [law, apply_ite (sample : _ → Prog Q R Blocks) (F.ks ≤ e.2.2.val)]
    exact (Ex.from ((rd (x := ()) (r := fun _ z => z = pair w (code (e.2.2, x))) .id 1 rfl).two (evAfter (c' := .comp .snd .snd) (k := 3) (Nilas.loadPair.spec lib 24 x hx) rfl))
      fun _ ⟨_, u, e₁, e₂, p⟩ => by
        rw [e₁, e₂]
        exact Nilas.ex_if (ev_le (ev_num F.ks 14 (hk.trans_lt (by decide))) (rd (x := e.2.2.val) (.comp .fst (.comp .snd .fst)) 5 (Back.held (k := 13) (e.2.2.isLt.trans_le hΛ))))
          (fun _ => ((lot_made _ _ c d).spec Q R J _ _ _ x u h₀ h₃ h₄ p).after (k := 19) rfl)
          fun _ => ((lot_made _ _ a b).spec Q R J _ _ _ x u h₀ h₁ h₂ p).after (k := 19) rfl).mono (fun _ _ => id) (by decide +kernel)
end Cost.Range
