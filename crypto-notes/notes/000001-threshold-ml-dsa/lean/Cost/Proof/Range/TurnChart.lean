import Cost.Proof.Range.TurnBase
/-! # The renaming of places, and weights for the true places -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open RangeKeys.Lists (playTurn forward meet ownCode mine send keep tell shift movedDeal movedPlan firstWith Got filledShares flush onHold)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf ev_ff)
open Seeds (wts through_wts)
variable {α β' : Type} {v : Val} {c c' c'' : Code} {m m' m'' b n N : ℕ} {E : Library}

/-! ## Ranks -/
def key (S : Finset (Fin n)) (j : Fin n) : ℕ := if j ∈ S then j.val else j.val + 128
theorem rank_eq (hn : n ≤ 128) (S : Finset (Fin n)) (i : Fin n) : ((Tuple.sort fun i => if i ∈ S then (0 : ℕ) else 1).symm i).val = #{j | key S j < key S i} := by
  let f : Fin n → ℕ := fun i => if i ∈ S then 0 else 1
  obtain ⟨mono, tie⟩ := (Tuple.eq_sort_iff (f := f)).1 rfl
  have up : StrictMono fun k => key S (Tuple.sort f k) := fun a b h => by
    have := mono h.le; have := tie a b h; have := (Tuple.sort f a).isLt; have := (Tuple.sort f b).isLt
    simp only [f, key, Function.comp] at *
    split_ifs at * <;> simp_all <;> omega
  change ((Tuple.sort f).symm i).val = _
  rw [← Fin.card_Iio]
  exact card_bij (fun k _ => Tuple.sort f k) (fun k hk => mem_filter.2 ⟨mem_univ _, by simpa using up (mem_Iio.1 hk)⟩) (fun _ _ _ _ e => (Tuple.sort f).injective e)
    fun j hj => ⟨(Tuple.sort f).symm j, mem_Iio.2 (up.lt_iff_lt.1 (by simpa using (mem_filter.1 hj).2)), by simp⟩
theorem sort_first (k : ℕ) : (Tuple.sort fun i : Fin n => if i ∈ ({i | i.val < k} : Finset (Fin n)) then (0 : ℕ) else 1) = 1 :=
  (Tuple.eq_sort_iff.2 ⟨fun a b h => by have : a.val ≤ b.val := h; simp only [Function.comp, Equiv.Perm.coe_one, id, mem_filter, mem_univ, true_and]; split_ifs <;> omega,
    fun _ _ h _ => h⟩).symm
theorem ev_key' (hn : n ≤ 128) {S : Finset (Fin n)} {j : Fin n} (h : Ev E v (fun i => decide (i ∈ S)) (table asCode) c m) (h' : Ev E v j (sized 8) c' m') :
    Ev E v (key S j) (sized 10) (.ite (ap .get c c') c' (ap .add c' (.num 128))) (m + 2 * m' + 60) := by
  have a : Ev E v j.val (sized 8) c' m' := h'.as fun _ => id
  have k := ev_num (E := E) (v := v) 128 8 (by decide)
  exact (Range.ev_if (((ev_get h h').as (e' := j ∈ S) (r' := sized 2) fun _ u => ⟨u.trans ((code_bool _).trans (by simp)), u ▸ Small.out _⟩))
    (a.as fun _ => sized_le (by decide)) ((inferInstance : Ev E v (j.val + 128) (sized _) _ _).as fun _ => sized_le (by decide))).le (by omega)
/-- On a table of members: the rank of each place, with the members first. -/
theorem ranks_made (hn : n ≤ 128) : Made 200 fun c => ∀ (S : Finset (Fin n)) (σ : Fin n → Fin n) w, (∀ i, (σ i).val = #{j | key S j < key S i}) →
    table asCode (fun i => decide (i ∈ S)) w → Ev lib w σ (table (sized 8)) c (2 ^ 23) := by
  have := sized_num hn
  apply Exists.intro
  refine ⟨fun S σ w e h => ?_, ?_⟩
  · have s (i : Fin n) : sized 8 i (code i) := ⟨rfl, size_nat (k := 7) (i.isLt.trans_le hn)⟩
    exact (ev_table (r := sized 8) hn (m := 40000) fun i => ((evCount (g := fun j => key S j < key S i) (d := fun _ => ⟨inferInstance⟩) (hn := up_num hn) (h := fun ⟨j, _, ok⟩ => by
      obtain ⟨rfl, -⟩ := ok
      exact (ev_not (ev_le (ev_key' hn (rd (.comp .fst .fst) 3 h) (rd (.comp .snd .fst) 3 (s i))) (ev_key' hn (rd (.comp .fst .fst) 3 h) (rd .snd 1 (s j))))).test not_le)).as
        (e' := σ i) (r' := sized 8) fun _ u => by rw [u.1, ← e]; exact s _).le (by decide +kernel)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem inverse_made (hn : n ≤ 128) : Made 60 fun c => ∀ (σ : Equiv.Perm (Fin n)) w, table (sized 8) (σ : Fin n → Fin n) w → Ev lib w (σ.symm : Fin n → Fin n) (table (sized 8)) c 20000 := by
  have := sized_num hn
  refine ⟨upToBy (.num n) (.num 0) (ap .put .snd (.pair (ap .get (.comp .fst .fst) (.comp .snd .fst)) (.comp .snd .fst))), fun σ w h => ?_, Sized.out.trans (by decide +kernel)⟩
  have s (i : Fin n) : (code i).size ≤ 8 := size_nat (k := 7) (i.isLt.trans_le hn)
  refine (Ev.upToBy (N := 128) (x := ()) (r := fun _ _ => True) (m := 60) (fun k t => ∀ i : Fin n, i.val < k → t.get (code (σ i)).path = code i) (up_num hn).ev
    ⟨_, _, rfl, trivial, le_rfl⟩ (fun _ _ _ e => absurd e (Nat.not_lt_zero _)) (fun k hk t u => ?_) fun t u j => ?_).le (by decide +kernel)
  · have g : w.get (num k).path = code (σ ⟨k, hk⟩) := (h ⟨k, hk⟩).1
    have a := s ⟨k, hk⟩; have a' := s (σ ⟨k, hk⟩)
    refine ⟨t.put (w.get (num k).path).path (num k), 1 + (3 + 3 + 1 + 2 * (num k).size + 1 + 3 + 1) + 1 + 2 * (w.get (num k).path).size + 1, rfl, fun i hi => ?_, by
      rw [g]; change (num k).size ≤ 8 at a; omega⟩
    rw [g, get_put]
    by_cases e : i = ⟨k, hk⟩
    · subst e; rw [if_pos rfl]; rfl
    · rw [if_neg fun x => e (σ.injective (code_inj x))]; exact u i (by have : i.val ≠ k := fun x => e (Fin.ext x); omega)
  · have := u (σ.symm j) (σ.symm j).isLt
    rw [Equiv.apply_symm_apply] at this
    exact ⟨this, this ▸ s _⟩

/-! ## Weights -/
theorem ev_prod {f : Fin n → Fq} (hn : n ≤ 42) (h : ∀ i, Ev E (pair v (code i)) (f i) (sized 24) c m) :
    Ev E v (∏ i, f i) (sized 24) (upToBy (.num n) (.num 1) (ap .mod (ap .mul .snd (.comp c .fst)) (.num q))) (42 * (m + 1900) + 30) := by
  let g (j : ℕ) : Fq := if e : j < n then f ⟨j, e⟩ else 1
  have one (x : Fq) : (code x).size ≤ 24 := (Small.out x).trans (by decide +kernel)
  refine (Ev.upToBy (N := 42) (x := ()) (r := fun _ s => s = num 1) (m := m + 1850) (fun i s => s = code (∏ j ∈ range i, g j)) (up_num hn).ev ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ u => u.trans (by rw [range_zero, prod_empty]; rfl)) (fun i e s u => ?_) fun s u => ⟨by rw [u, prod_range]; simp [g], u ▸ one _⟩).le (by norm_num [size_log]; omega)
  have h1 : Ev E (pair (pair v (num i)) s) (∏ j ∈ range i, g j).val (sized 24) .snd 1 := ⟨_, _, rfl, ⟨u, u ▸ one _⟩, le_rfl⟩
  have h2 : Ev E (pair (pair v (num i)) s) (f ⟨i, e⟩).val (sized 24) (.comp c .fst) (m + 2) := (ev_left (h ⟨i, e⟩) s).as fun _ => id
  exact ((inferInstance : Ev E _ ((∏ j ∈ range i, g j).val * (f ⟨i, e⟩).val % lit q) _ _ _).as fun _ u' => by
    rw [u'.1, prod_range_succ]; simp [g, e, code, lit, ZMod.val_mul]).le (by rw [show wd q = 24 by decide +kernel]; omega)
def gap (d : Fin 257) : Fq × Fq := (((d.val : ℕ) : Fq) - 128, (((d.val : ℕ) : Fq) - 128)⁻¹)
theorem gaps_made : Made 14000 fun c => ∀ v, Ev lib v gap (table (both (sized 24) (sized 24))) c 60000 := by
  have one (x : Fq) : (code x).size ≤ 24 := (Small.out x).trans (by decide +kernel)
  have s : (code gap).size ≤ 12851 := size_fn (b := 49) fun d => Nat.succ_le_succ (Nat.add_le_add (one _) (one _))
  have : Sized (quote (code gap)) 12851 := ⟨(size_quote _).trans_le s⟩
  have := sized_num (le_refl 257)
  exact ⟨_, fun v => ((ev_load le_rfl (⟨_, _, run_quote lib v (code gap), rfl, s⟩ : Ev lib v gap asCode _ 12851)).as fun _ u d => by
    rw [show _ = code (gap d) from u d]; exact ⟨⟨rfl, one _⟩, rfl, one _⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def factor (x a y : ℕ) : Fq := if y = a then 1 else ((x : Fq) - y) / ((a : Fq) - y)
theorem ev_gap {a y : ℕ} (ha : a ≤ 128) (hy : y ≤ 128) (h : Ev E v gap (table (both (sized 24) (sized 24))) c m) (h' : Ev E v a (sized 9) c' m') (h'' : Ev E v y (sized 9) c'' m'') :
    Ev E v ((a : Fq) - y, ((a : Fq) - y)⁻¹) (both (sized 24) (sized 24)) (ap .get c (ap .sub (ap .add c' (.num 128)) c'')) (m + m' + m'' + 100) := by
  have k := ev_num (E := E) (v := v) 128 8 (by decide)
  have d : Ev E v (a + 128 - y) (sized _) _ _ := inferInstance
  have e : gap ⟨a + 128 - y, by omega⟩ = ((a : Fq) - y, ((a : Fq) - y)⁻¹) := by
    have : (((a + 128 - y : ℕ) : Fq) - 128) = (a : Fq) - y := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [gap, this]
  exact e ▸ (ev_get h (d.as (e' := (⟨a + 128 - y, by omega⟩ : Fin 257)) fun _ => id)).le (by norm_num; omega)
/-- On (the table of gaps, (x, a), y). -/
theorem factor_made : Made 150 fun c => ∀ E (x a y : ℕ) w, x ≤ 128 → a ≤ 128 → y ≤ 128 → table (both (sized 24) (sized 24)) gap w →
    Ev E (pair w (pair (pair (num x) (num a)) (num y))) (factor x a y) (sized 24) c 2200 := by
  apply Exists.intro
  refine ⟨fun E x a y w hx ha hy h => ?_, ?_⟩
  · let v := pair w (pair (pair (num x) (num a)) (num y))
    have s {z : ℕ} (e : z ≤ 128) : sized 9 z (num z) := ⟨rfl, size_nat (k := 8) (by omega)⟩
    have t : Ev E v gap _ _ _ := rd .fst 1 h
    have x₁ : Ev E v x _ _ _ := rd (.comp .fst (.comp .fst .snd)) 5 (s hx)
    have a₁ : Ev E v a _ _ _ := rd (.comp .snd (.comp .fst .snd)) 5 (s ha)
    have y₁ : Ev E v y _ _ _ := rd (.comp .snd .snd) 3 (s hy)
    have p := (ev_both ((ev_gap hx hy t x₁ y₁).comp (c' := .fst) (r' := sized 24) (e' := (x : Fq) - y) fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩)
      ((ev_gap ha hy t a₁ y₁).comp (c' := .snd) (r' := sized 24) (e' := ((a : Fq) - y)⁻¹) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩)).once (f := fun z : Fq × Fq => z.1 * z.2) fun _ => inferInstance
    exact (Range.ev_if (ev_same (p := y = a) y₁ a₁ ⟨code_inj, congrArg _⟩) (rd (r := sized 24) (x := (1 : Fq)) (.num 1) 2 ⟨rfl, by decide⟩)
      (p.as (e' := ((x : Fq) - y) / ((a : Fq) - y)) fun _ u => ⟨u.1, u.1 ▸ (Small.out (α := Fq) _).trans (by decide +kernel)⟩)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def weight {f : ℕ} (pt : Fin f → ℕ) (x a : ℕ) : Fq := factor x a 0 * ∏ k, factor x a (pt k)
/-- On ((the table of gaps, the points), (x, a)). -/
theorem weight_made (f : ℕ) (hf : f ≤ 42) : Made 500 fun c => ∀ E (pt : Fin f → ℕ) (x a : ℕ) w w', x ≤ 128 → a ≤ 128 → (∀ k, pt k ≤ 128) → table (both (sized 24) (sized 24)) gap w →
    table asCode pt w' → Ev E (pair (pair w w') (pair (num x) (num a))) (weight pt x a) (sized (wd q)) c 180000 := by
  have := sized_num hf
  apply Exists.intro
  refine ⟨fun E pt x a w w' hx ha hp h h' => ?_, ?_⟩
  · let v := pair (pair w w') (pair (num x) (num a))
    have a₀ := evAfter (v := v) (c' := .pair (.comp .fst .fst) (.pair .snd (.num 0))) (k := 7) (factor_made.spec E x a 0 w hx ha (Nat.zero_le _) h) rfl
    have one (k : Fin f) : Ev E (pair v (code k)) (factor x a (pt k)) (sized 24) _ _ :=
      (ev_get (rd (.comp .snd (.comp .fst .fst)) 5 h') (rd (r := sized 7) .snd 1 ⟨rfl, size_nat (k := 6) (by omega)⟩)).keep fun z (e : z = num (pt k)) => by
        subst e
        exact evAfter (c' := .pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.pair (.comp .snd (.comp .fst .fst)) .snd)) (k := 15) (factor_made.spec E x a (pt k) w hx ha (hp k) h) rfl
    have a₁ := ev_prod (f := fun k => factor x a (pt k)) hf one
    exact ((ev_both a₀ a₁).once (f := fun z : Fq × Fq => z.1 * z.2) fun _ => inferInstance).mono (fun _ u => ⟨u.1, u.1 ▸ Small.out (α := Fq) _⟩) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem wts_eq {G : Setting} (T : Fin G.f ↪ Party G) (l : Party G) :
    wts T l = (weight (fun k => (T k).val + 1) (l.val + 1) 0, fun k => weight (fun k => (T k).val + 1) (l.val + 1) ((T k).val + 1)) := by
  let n : Option (Fin G.f) → ℕ := fun o => o.elim 0 fun k => (T k).val + 1
  have nd (o) : node T o = (n o : ℕ) := by cases o; exacts [Nat.cast_zero.symm, rfl]
  have inj : Injective n := by
    rintro (_ | a) (_ | b) e <;> simp only [n, Option.elim] at e <;> first | rfl | omega | exact congrArg _ (T.injective (Fin.ext (by omega)))
  have all (o) : ∏ o' ∈ univ.erase o, (((l.val + 1 : ℕ) : Fq) - node T o') / (node T o - node T o') = weight (fun k => (T k).val + 1) (l.val + 1) (n o) := by
    refine .trans ?_ (Fintype.prod_option fun o' => factor (l.val + 1) (n o) (n o'))
    rw [← prod_erase (a := o) univ (f := fun o' => factor (l.val + 1) (n o) (n o')) (if_pos rfl)]
    exact prod_congr rfl fun o' h => by rw [factor, if_neg fun e => (mem_erase.1 h).1 (inj e), nd, nd]
  exact Prod.ext (all none) (funext fun k => all (some k))
/-- On (the table of gaps, the points): the weights at each party. -/
theorem weights_made' (n f : ℕ) (hn : n ≤ 128) (hf : f ≤ 42) : Made 1300 fun c => ∀ (pt : Fin f → ℕ) w w', (∀ k, pt k ≤ 128) → table (both (sized 24) (sized 24)) gap w → table asCode pt w' →
    Ev lib (pair w w') (fun l : Fin n => (weight pt (l.val + 1) 0, fun k => weight pt (l.val + 1) (pt k))) (table (weighed f)) c (2 ^ 30) := by
  have := sized_num hf; have := sized_num hn
  apply Exists.intro
  refine ⟨fun pt w w' hp h h' => ?_, ?_⟩
  · have two (l : Fin n) (hl : l.val + 1 ≤ 128) (k : Fin f) : Ev lib (pair (pair (pair (pair w w') (code l)) (num (l.val + 1))) (code k)) (weight pt (l.val + 1) (pt k)) (sized (wd q)) _ _ :=
      (ev_get (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 h') (rd (r := sized 7) .snd 1 ⟨rfl, size_nat (k := 6) (by omega)⟩)).keep fun z (e : z = num (pt k)) => by
        subst e
        exact evAfter (c' := .pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.pair (.comp .snd (.comp .fst .fst)) .snd)) (k := 15) ((weight_made f hf).spec lib pt _ (pt k) w w' hl (hp k) hp h h') rfl
    have one (l : Fin n) : Ev lib (pair (pair w w') (code l)) (weight pt (l.val + 1) 0, fun k => weight pt (l.val + 1) (pt k)) (weighed f) _ _ :=
      have hl : l.val + 1 ≤ 128 := l.isLt.trans_le hn
      have a : Ev lib (pair (pair w w') (code l)) l.val (sized 8) .snd 1 := rd _ _ ⟨rfl, size_nat (k := 7) (by omega)⟩
      (inferInstance : Ev lib _ (l.val + 1) (sized _) _ _).keep fun x e => by
        obtain rfl : x = num (l.val + 1) := e.1
        exact ev_both (evAfter (c' := .pair (.comp .fst .fst) (.pair .snd (.num 0))) (k := 7) ((weight_made f hf).spec lib pt _ 0 w w' hl (Nat.zero_le _) hp h h') rfl)
          (ev_table hf (two l hl))
    exact (ev_table hn one).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Functions on places, in another order -/
theorem size_sum [Data α] (f : Fin n → α) : (code f).size = ∑ i, ((code (f i)).size + 1) + 1 := by
  have all (l : List α) : (code l).size = (l.map fun x => (code x).size + 1).sum + 1 := by
    induction l with
    | nil => rfl
    | cons x l ih => change (code x).size + (code l).size + 1 = _; rw [ih, List.map_cons, List.sum_cons]; omega
  exact (all (List.ofFn f)).trans (by rw [List.map_ofFn, List.sum_ofFn]; rfl)
theorem size_perm [Data α] (f : Fin n → α) (σ : Equiv.Perm (Fin n)) : (code (f ∘ σ)).size = (code f).size := by
  rw [size_sum, size_sum, ← Equiv.sum_comp σ fun i => (code (f i)).size + 1]; rfl
/-- On (a table of places, the code of a function). -/
theorem reorder_made (hn : n ≤ 128) : Made 200 fun c => ∀ (α : Type) [Data α] (f : Fin n → α) (σ : Fin n → Fin n) w, table (sized 8) σ w →
    Ev lib (pair w (code f)) (f ∘ σ) asCode c 40000 := by
  have := sized_num hn
  apply Exists.intro
  refine ⟨fun α _ f σ w h => ?_, ?_⟩
  · exact ((ev_load hn (ev_snd rfl)).keep fun t u => ev_store hn (ev_table hn fun i => ev_get (rd (.comp .snd .fst) 3 u) (ev_get (rd (.comp .fst (.comp .fst .fst)) 5 h)
      (rd (r := sized 8) .snd 1 ⟨rfl, size_nat (k := 7) (i.isLt.trans_le hn)⟩)))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- On (a table of places, the code of a list of places). -/
theorem rename_made (hn : n ≤ 128) : Made 300 fun c => ∀ k ≤ 128, ∀ (f : Fin k → Fin n) (σ : Fin n → Fin n) w, table (sized 8) σ w →
    Ev lib (pair w (code f)) (σ ∘ f) (sized 1153) c 20000 := by
  apply Exists.intro
  refine ⟨fun k hk f σ w h => ?_, ?_⟩
  · have s (i : Fin n) : (code i).size ≤ 8 := size_nat (k := 7) (i.isLt.trans_le hn)
    have l : Ev lib (pair w (code f)) (List.ofFn f) (many (sized 8) 128) .snd 1 := ev_snd (Nilas.many_bound (by simpa using hk) fun x _ => s x)
    have one (z : Held (sized 8 : Rep (Fin n))) : Ev lib (pair (pair w (code f)) z.w) (σ z.a) (sized 8) _ _ := ev_get (rd (.comp .fst .fst) 3 h) (ev_snd z.ok)
    exact ((inferInstance : Ev lib _ ((List.ofFn f).map σ) (many (sized 8) 128) _ _).as fun _ u => by
      have e := (code_of_many u).1
      rw [List.map_ofFn] at e
      exact ⟨e, e ▸ (size_fn (f := σ ∘ f) fun i => s _).trans (by omega)⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The parts -/
variable {P : Pool} (κ : Fin P.G.U) (S : Finset (Party P.G))
theorem bad_eq : (P.list κ S).bad = S := Finset.ext fun i => by
  refine mem_filter.trans ((and_iff_right (mem_univ _)).trans ?_)
  change (if i ∈ S then none else some i) = none ↔ _
  split_ifs with h <;> simp [h]
theorem perm_eq : (P.list κ S).perm = (Tuple.sort fun i : Fin P.N => if i ∈ S then (0 : ℕ) else 1).symm := by
  have e : RangeKeys.Lists.leading (G := P.H) P.H.C = 1 := by
    refine .trans ?_ (sort_first (n := P.N) P.H.f)
    unfold RangeKeys.Lists.leading; congr
  rw [Listing.perm, e, bad_eq]
  unfold RangeKeys.Lists.leading
  exact (Equiv.trans_refl _).trans (congrArg (fun f => (Tuple.sort f).symm) (funext fun _ => by congr))
variable [Sound P]
theorem places : P.N ≤ 128 := (ranges (F := P.form)).2.1
theorem points : P.H.f ≤ 42 := few (F := P.form)
variable (P)
omit κ S in
theorem firsts_made : Made 3600 fun c => ∀ v, Ev lib v (fun l => ((wts (G := P.H) P.E l).1)⁻¹) (table (sized 24)) c 20000 := by
  have one (x : Fq) : (code x).size ≤ 24 := (Small.out x).trans (by decide +kernel)
  have hN := places (P := P)
  have := sized_num hN
  have s : (code fun l : Fin P.N => ((wts (G := P.H) P.E l).1)⁻¹).size ≤ 3201 := (size_fn fun _ => one _).trans (by omega)
  have : Sized (quote (code fun l : Fin P.N => ((wts (G := P.H) P.E l).1)⁻¹)) 3201 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun v => ((ev_load hN (⟨_, _, run_quote lib v _, rfl, s⟩ : Ev lib v (fun l : Fin P.N => ((wts (G := P.H) P.E l).1)⁻¹) asCode _ 3201)).as fun _ u d =>
    ⟨u d, u d ▸ one _⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
omit κ S in
theorem chartCode : ChartCode P := by
  have hN := places (P := P); have hf := points (P := P)
  have := sized_num hN; have := sized_num hf
  apply Exists.intro
  refine ⟨fun κ S => ?_, ?_⟩
  · have a : Ev lib (code S) (moved κ S) (table (sized 8)) _ _ := (ev_load (f := fun i : Fin P.N => decide (i ∈ S)) hN (ev_id rfl)).comp fun w u =>
      (ranks_made hN).spec S (moved κ S) w (fun i => by rw [moved, perm_eq]; exact rank_eq hN S i) u
    have pts (t : Val) (u : table (sized 8) (unmoved κ S) t) (z : Val) : Ev lib (pair z t) (fun k : Fin P.H.f => (trueAt κ S k).val + 1) (table asCode) _ _ :=
      ev_table hf fun k => by
        have g : Ev lib (pair (pair z t) (code k)) (trueAt κ S k).val (sized 8) _ _ := (ev_get (x := (P.E k : Spot P)) (rd (.comp .snd .fst) 3 u)
          (rd (r := sized 8) .snd 1 ⟨rfl, size_party (F := P.form) _⟩)).as fun _ => id
        exact code_of_sized (inferInstance : Ev lib _ ((trueAt κ S k).val + 1) (sized _) _ _)
    exact (a.keep fun t u => (evAfter (c' := .snd) (k := 1) ((inverse_made hN).spec (P.list κ S).perm t u) rfl).keep (y := ()) (r' := chart κ S) fun t' u' =>
      ((rd (x := ()) (r := fun _ z => z = t) (.comp .snd .fst) 3 rfl).two ((rd (x := ()) (r := fun _ z => z = t') .snd 1 rfl).two
        (((gaps_made.spec _).via (pts t' u' _) fun w w' p p' => (weights_made' P.N P.H.f hN hf).spec _ w w' (fun k => (trueAt κ S k).isLt.trans_le hN) p p').two
        (((Seeds.wts_made (V := P.inner) P.first).spec _).two ((firsts_made P).spec _))))).as fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, _, _, e₄, p₄, p₅⟩ => by
          subst e₁ e₂ e₃ e₄ p₁ p₂
          exact ⟨u, u', fun l => (wts_eq (G := P.H) (trueAt κ S) l).symm ▸ p₃ l, p₄, p₅⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit κ S in
theorem shiftCode : ShiftCode P := by
  have hf := points (P := P)
  have := sized_num hf
  have wq : wd q = 24 := by decide +kernel
  have one (x : Fq) : (code x).size ≤ wd q := Small.out x
  apply Exists.intro
  refine ⟨fun κ S w l' l h => ?_, ?_⟩
  · let v := pair w (pair (code l') (code l))
    have i : Ev lib v l' (sized 8) _ _ := rd (.comp .fst .snd) 3 ⟨rfl, size_party (F := P.form) _⟩
    have j : Ev lib v l (sized 8) _ _ := rd (.comp .snd .snd) 3 ⟨rfl, size_party (F := P.form) _⟩
    have x := ev_get (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 h.2.2.1) j
    have y := ev_get (rd (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 h.2.2.2.1) i
    have z := ev_get (rd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 h.2.2.2.2) i
    let X := wts (G := P.H) (trueAt κ S) l; let Y := wts (G := P.H) P.E l'
    have a : Ev lib v (X.1 * Y.1⁻¹) (sized (wd q)) _ _ := ((ev_both (x.comp (c' := .fst) (r' := sized (wd q)) (e' := X.1) fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩) z).once
      (f := fun p : Fq × Fq => p.1 * p.2) fun _ => inferInstance).as fun _ u => ⟨u.1, u.1 ▸ one _⟩
    have row (t₁ t₂ t₃ : Val) (p₁ : sized (wd q) (X.1 * Y.1⁻¹) t₁) (p₂ : weighed P.H.f X t₂) (p₃ : weighed P.H.f Y t₃) (k : Fin P.H.f) :
        Ev lib (pair (pair t₁ (pair t₂ t₃)) (code k)) (X.2 k - X.1 * Y.1⁻¹ * Y.2 k) (sized (wd q)) _ _ :=
      have hk : Ev lib (pair (pair t₁ (pair t₂ t₃)) (code k)) k (sized 7) .snd 1 := rd _ _ ⟨rfl, size_nat (k := 6) (by omega)⟩
      ((ev_both (ev_get (rd (.comp .snd (.comp .fst (.comp .snd .fst))) 7 p₂.2) hk) ((ev_both (rd (.comp .fst .fst) 3 p₁) (ev_get (rd (.comp .snd (.comp .snd (.comp .snd .fst))) 7 p₃.2) hk)).once
        (f := fun p : Fq × Fq => p.1 * p.2) fun _ => inferInstance)).once (f := fun p : Fq × Fq => p.1 - p.2) fun _ => inferInstance).as fun _ u => ⟨u.1, u.1 ▸ one _⟩
    exact ((a.two (x.two y)).comp fun _ ⟨t₁, _, e, p₁, t₂, t₃, e', p₂, p₃⟩ => by
      subst e e'
      exact ev_both (rd .fst 1 p₁) (ev_table hf (row t₁ t₂ t₃ p₁ p₂ p₃))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit κ S in
theorem deal_moved : Made 1000 fun c => ∀ κ (S : Finset (Party P.G)) w (d : Deal (P.at κ S).G), chart κ S () w →
    Ev lib (pair w (code d)) (movedDeal (P.list κ S) d) (fun x z => z = code x ∧ z.size ≤ (code d).size) c (2 ^ 20) := by
  have hN := places (P := P)
  let at' (c : Code) : Code := .comp (reorder_made hN).code (.pair (.comp .fst (.comp .snd .fst)) c)
  refine ⟨.pair (at' (.comp .fst .snd)) (.pair (at' (.comp .fst (.comp .snd .snd))) (.pair (at' (.comp .fst (.comp .snd (.comp .snd .snd)))) (at' (.comp .snd (.comp .snd (.comp .snd .snd)))))),
    fun κ S w d h => ?_, Sized.out.trans (by decide +kernel)⟩
  have part {α : Type} [Data α] (f : Fin P.N → α) (c : Code) (k : ℕ) (e : run lib c (pair w (code d)) = pure (code f, k)) :
      Ev lib (pair w (code d)) (f ∘ unmoved κ S) asCode (at' c) (k + 40007) :=
    (evAfter (k := 5 + k + 1) ((reorder_made hN).spec α f _ _ h.2.1) (by simp only [run, e]; rfl)).le (by omega)
  have cnt : (fun i : Fin P.N => decide (i ∈ d.counted)) ∘ unmoved κ S = fun i => decide (i ∈ (movedDeal (P.list κ S) d).counted) :=
    funext fun i => decide_eq_decide.2 (mem_map_equiv (f := (P.list κ S).perm)).symm
  have sz {α : Type} [Data α] (f : Fin P.N → α) : (code (f ∘ unmoved κ S)).size = (code f).size := size_perm f (P.list κ S).perm.symm
  refine ((code_pair (part (fun i => decide (i ∈ d.counted)) _ 3 rfl) (code_pair (part d.cm _ 5 rfl) (code_pair (part d.key _ 7 rfl) (part (listed d) _ 7 rfl)))).as fun z u => ?_).le (by decide)
  obtain rfl : z = _ := u
  refine ⟨congrArg (fun f => pair (code f) _) cnt, le_of_eq ?_⟩
  exact congrArg₂ (· + · + 1) (sz fun i => decide (i ∈ d.counted)) (congrArg₂ (· + · + 1) (sz d.cm) (congrArg₂ (· + · + 1) (sz d.key) (sz (listed d))))
omit κ S in
theorem movedCode : MovedCode P := by
  have hN := places (P := P)
  refine ⟨deal_moved P, ?_⟩
  apply Exists.intro
  refine ⟨fun κ S w π h => ?_, ?_⟩
  · let v := pair w (code π)
    have a := evAfter (v := v) (c' := .pair .fst (.comp .fst .snd)) (k := 5) ((deal_moved P).spec κ S w π.deal h) rfl
    have b := evAfter (v := v) (c' := .pair (.comp .fst .fst) (.comp .fst (.comp .snd (.comp .snd .snd)))) (k := 11)
      ((rename_made hN).spec _ (plan_small (F := P.form) π) π.P (moved κ S) _ h.1) rfl
    have d := evAfter (v := v) (c' := .pair (.comp .fst .fst) (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd))))) (k := 13)
      ((rename_made hN).spec _ ((ranges (F := P.form)).2.2.2.2.2.2.2.2.trans (by decide)) π.K (moved κ S) _ h.1) rfl
    refine ((a.two ((rd (x := π.r) (r := asCode) (.comp .fst (.comp .snd .snd)) 5 rfl).two (b.two (d.two
      (rd (x := π.sum) (r := asCode) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) 9 rfl))))).as
        fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, _, _, e₃, p₃, _, _, e₄, p₄, p₅⟩ => ?_).le (by decide)
    have D := (ranges (F := P.form)).2.2.2.2.2.2.2.2
    have k : (code (moved κ S ∘ π.K)).size ≤ P.form.G.D * (8 + 1) + 1 := size_fn fun _ => size_party (F := P.form) _
    obtain ⟨rfl, s₁⟩ := p₁; obtain ⟨rfl, s₃⟩ := p₃; obtain ⟨rfl, -⟩ := p₄
    subst e₁ e₂ e₃ e₄ p₂ p₅
    refine ⟨rfl, ?_⟩
    have s₁ : (code (movedDeal (P.list κ S) π.deal)).size ≤ (code π.deal).size := s₁
    have s₃ : (code (moved κ S ∘ π.P)).size ≤ 1153 := s₃
    change (code (movedDeal (P.list κ S) π.deal)).size + ((code π.r).size + ((code (moved κ S ∘ π.P)).size + ((code (moved κ S ∘ π.K)).size + (code π.sum).size + 1) + 1) + 1) + 1 ≤
      (code π.deal).size + ((code π.r).size + ((code (π.P : _ → _)).size + ((code (π.K : _ → _)).size + (code π.sum).size + 1) + 1) + 1) + 1 + 2 ^ 11
    omega
  · exact Sized.out.trans (by decide +kernel)
def found {n : ℕ} (p : Fin n → Prop) (i : ℕ) : Option (Fin n) := ((List.finRange n).take i).find? fun j => decide (p j)
omit [Sound P] in
theorem found_step {n : ℕ} (p : Fin n → Prop) (i : ℕ) (hi : i < n) : found p (i + 1) = (found p i).or (if p ⟨i, hi⟩ then some ⟨i, hi⟩ else none) := by
  rw [found, List.take_succ_eq_append_getElem (by simpa using hi), List.find?_append]
  congr 1
  by_cases h : p ⟨i, hi⟩ <;> simp [h]
omit κ S in
theorem firstCode : FirstCode P := by
  have hN := places (P := P)
  have := sized_num hN
  have : Sized (.num P.form.G.f) _ := sized_num (points (P := P))
  apply Exists.intro
  refine ⟨fun κ S W a s n z l h => ?_, ?_⟩
  · let v := pair z (code l)
    let p (j : Spot P) : Prop := ¬ (P.list κ S).Filled j ∧ (s.proc κ j).deal = (s.proc κ l).deal
    have sp (j : Spot P) : sized 8 j (code j) := ⟨rfl, size_party (F := P.form) j⟩
    have deal (j i : Spot P) (c : Code) (k : ℕ) (e : Ev lib (pair v (code j)) i asCode c k) : Ev lib (pair v (code j)) (s.proc κ i).deal (sized (2 ^ 30)) _ _ :=
      (ev_deal (ev_proc (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 h.2.2.1) (sized_of_code (code_pair
        (rd (x := κ) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))) 11 h.2.2.2.2) e) (size_pair (F := P.form) κ i)))).as
          fun _ u => ⟨u.1, u.1 ▸ (size_some (size_deal (F := P.form))).trans (by decide)⟩
    have test (j : Spot P) : Ev lib (pair v (code j)) (p j) (sized 2) _ _ := ev_and (ev_not (ev_filled (rd (.comp .fst (.comp .fst .fst)) 5 h.1) (ev_snd (sp j))))
      (ev_same (deal j j _ _ (rd .snd 1 rfl)) (deal j l _ _ (rd (.comp .snd .fst) 3 rfl)) ⟨fun e => by
        have t := (h.2.2.1.2.1 (κ, j)).2.1.2; have t' := (h.2.2.1.2.1 (κ, l)).2.1.2
        cases x : (s.proc κ l).deal with
        | none => rw [x] at e; cases y : (s.proc κ j).deal; exacts [rfl, by rw [y] at e; exact Val.noConfusion e]
        | some d => rw [x] at e; exact (some_same t (t' d x)).1 e, congrArg _⟩)
    have step (i : ℕ) (hi : i < P.N) (t : Val) (u : maybe (sized 8) (found p i) t) :
        Ev lib (pair (pair v (num i)) t) () (fun _ => maybe (sized 8) (found p (i + 1))) _ (2 ^ 31 + 2 ^ 12) :=
      have new := Range.ev_if (r := maybe (sized 8)) (ev_left (test ⟨i, hi⟩) t) (rd (x := some (⟨i, hi⟩ : Spot P)) (w := pair (num 1) (num i)) (.pair (.num 1) (.comp .snd .fst)) 6 ⟨rfl, sp ⟨i, hi⟩⟩) (rd (x := none) (.num 0) 1 rfl)
      (Ev.branch (p := found p i ≠ none) (t := ()) (rt := fun _ w => w = t) (m' := 1) (rd .snd 1 rfl)
        (fun _ e => by
          clear new; subst e; revert u
          cases found p i
          exacts [fun u => ⟨fun _ x => x rfl, fun _ => u⟩, fun u => ⟨fun x => by subst x; exact absurd u.1 (by simp [Val.fst]), fun x => (x nofun).elim⟩])
        (fun e => rd (w := t) .snd 1 (by
          clear new; rw [found_step p i hi]; revert u e
          cases found p i
          exacts [fun _ e => (e rfl).elim, fun u _ => u]))
        fun e => new.as fun _ x => by rw [found_step p i hi, not_not.1 e, Option.none_or]; exact x).le (by decide +kernel)
    refine (Ev.upToBy (N := 128) (x := ()) (r := fun _ t => t = num 0) _ (up_num hN).ev (rd (.num 0) 1 rfl) (fun _ e => e) step fun t u => ?_).le (by decide +kernel)
    rw [found, List.take_of_length_le (by simp)] at u
    rw [firstWith]
    convert u
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range.Lists
