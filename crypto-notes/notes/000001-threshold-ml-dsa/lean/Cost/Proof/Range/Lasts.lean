import Cost.Proof.Range.Procs
import Cost.Proof.Nilas.Lasts
/-! # The last steps of the forger and of the solver of MSIS -/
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
open Cost.Nilas (code_pair code_of_sized sized_of_code ev_join find_product)
variable {F : Form} {E : Library} {v : Val}

theorem parts {G : Setting} [Data G.Γ.Sig] (f : Forgery G) : (code f.terms).size + (code f.vouches).size + (code f.msg).size + (code f.sigs).size ≤ (code f).size := by
  change _ ≤ _ + ((code f.terms).size + (_ + ((code f.vouches).size + ((code f.msg).size + (code f.sigs).size + 1) + 1) + 1) + 1) + 1
  omega
theorem key_load : Made 700 fun c => ∀ E (k : PK), Ev E (code k) k pkey c 1000000 :=
  ⟨_, fun E k => ((Short.ev_both (rd (r := bytes32) .fst 1 ⟨rfl, Small.out k.rho⟩) (Short.ev_both (evAfter (c' := .comp .fst .snd) (k := 3) (loadMat.spec E k.A) rfl)
    (((rd (x := k.t1) (r := sized 20000) (.comp .snd .snd) 3 ⟨rfl, (Small.out k.t1).trans (by decide +kernel)⟩).as (r' := Cost.listed (sized (wd 1024)))
      fun _ x => listed_of_code x fun y _ => ⟨rfl, Small.out y⟩).load (N := 6 * 256) fun z => ev_id z.ok))).as (e' := k) (r' := pkey) fun _ => id).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The place of party i on the card, or 0. -/
def seat (i : Party F.G) (who : Fin F.G.D ↪ Party F.G) : Fin F.G.D := if e : ∃ n, who n = i then e.choose else 0
def vouched (i : Party F.G) (f : Forgery F.G) : Bytes × Sig := (F.pre ++ f.pk.encode ++ f.terms, f.vouches (seat i f.who))
variable [Fine F]
theorem seat_made (i : Party F.G) : Made 100 fun c => ∀ E (who : Fin F.G.D ↪ Party F.G), Ev E (code (who : _ → _)) (seat i who) (sized 7) c 40000 := by
  have d := (ranges (F := F)).2.2.2.2.2.2.2.2
  have : Sized (.num i.val) 8 := ⟨size_party i⟩
  apply Exists.intro
  refine ⟨fun E who => ?_, ?_⟩
  · let x := seat i who
    have hx (j : Fin F.G.D) (e : who j = i) : x = j := by
      have u : ∃ n, who n = i := ⟨j, e⟩
      exact who.injective (by rw [show x = u.choose from dif_pos u, u.choose_spec, e])
    let I (j : ℕ) (s : Val) : Prop := s = num (if x.val < j ∧ who x = i then x.val else 0)
    have step (j) (hj : j < F.G.D) (s) (u : I j s) :=
      have a := ev_nth (E := E) (v := pair (pair (code (who : _ → _)) (num j)) s) (f := (who : _ → _)) (i := ⟨j, hj⟩) d (rd (.comp .fst .fst) 3 rfl)
        (rd (r := sized 7) (.comp .snd .fst) 3 ⟨rfl, size_place ⟨j, hj⟩⟩)
      have t := ev_same (p := who ⟨j, hj⟩ = i) (sized_of_code a (size_party _)) (rd (x := i) (r := sized 8) (.num i.val) _ ⟨rfl, size_party i⟩) ⟨code_inj, congrArg _⟩
      (Ev.branch (e := ()) (r := fun _ => I (j + 1)) (m' := 3) (m'' := 1) t (fun _ => test_zero)
        (fun h => rd (w := num j) (.comp .snd .fst) 3 (by have := hx _ h; simp only [I, this, h]; simp))
        fun h => rd .snd 1 (u.trans (congrArg num (if_congr (and_congr_left fun e => ⟨Nat.lt_succ_of_lt, fun l => lt_of_le_of_ne (Nat.le_of_lt_succ l) fun w =>
          h ((congrArg who (Fin.ext w.symm)).trans e)⟩) rfl rfl)))).le (n := 700) (by have := size_party i; change i.val.size + 1 ≤ 8 at this; omega)
    exact (Ev.upToBy (N := 43) I (up_num d).ev (rd (x := ()) (r := fun _ s => s = num 0) (.num 0) 1 rfl) (fun _ e => e.trans (by simp)) step fun s u => by
      have : s = code x := u.trans (congrArg num (by
        by_cases e : who x = i
        · rw [if_pos ⟨x.2, e⟩]
        · rw [if_neg fun w => e w.2, show x = 0 from dif_neg fun ⟨n, w⟩ => e (hx n w ▸ w)]; rfl))
      exact ⟨this, this ▸ size_place x⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem vouched_made (i : Party F.G) : Made 6000 fun c => ∀ E (f : Forgery F.G),
    Ev E (code f) (vouched i f) (sized (17000 + (code f).size)) c (6500000 + 4 * (code f).size) := by
  have d := (ranges (F := F)).2.2.2.2.2.2.2.2
  have p : F.pre.length ≤ 90 := (Fine.out (F := F)).2.2.2.2.2.2.2.2.2
  have : Sized (word F.pre) 722 := ⟨by change (pack F.pre).size + 1 ≤ _; rw [size_pack]; omega⟩
  apply Exists.intro
  refine ⟨fun E f => ?_, ?_⟩
  · have := parts f
    have a := ev_join (ev_join (ev_word (E := E) (v := code f) (k := 90) F.pre p) ((evAfter (c' := .fst) (key_load.spec E f.pk) rfl).comp (pkEncode_made.spec E _)))
      (rd (x := f.terms) (r := sized (code f.terms).size) (.comp .fst .snd) 3 ⟨rfl, le_rfl⟩)
    have b := ev_nth (E := E) (v := code f) (f := (f.vouches : _ → Sig)) d (rd (.comp .fst (.comp .snd (.comp .snd .snd))) 7 rfl)
      (evAfter (c' := .comp .fst (.comp .snd .snd)) (k := 5) ((seat_made i).spec E f.who) rfl)
    have c : (code (f.vouches (seat i f.who) : Sig)).size ≤ (code (f.vouches : _ → Sig)).size := part_le (l := List.ofFn f.vouches) (List.mem_ofFn.2 ⟨_, rfl⟩)
    have e := a.bound
    exact (sized_of_code (code_pair (code_of_sized a) b) (by change (code (F.pre ++ f.pk.encode ++ f.terms)).size + (code (f.vouches (seat i f.who) : Sig)).size + 1 ≤ _; omega)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## MSIS -/
def Solves (A : Mat) (s : Vec 5 Fq × Vec 6 Fq) : Prop :=
  s ≠ 0 ∧ A.app s.1 + s.2 = 0 ∧ Common.size (centred s.1) ≤ 1048182 ∧ Common.size (centred s.2) ≤ 1047554
def good (A : Mat) (x : Vec 5 Fq × Vec 5 Fq) : Bool := Solves A (short A x.1 (some x.2))
omit [Fine F] in
theorem good_made : Made 7000 fun c => ∀ E A x y u w w', mat A u → vec 5 x w → vec 5 y w' → Ev E (pair u (pair w w')) (good A (x, y)) (sized 2) c 313000000 := by
  apply Exists.intro
  refine ⟨fun E A x y u w w' p p' p'' => ?_, ?_⟩
  · let s := short A x (some y)
    refine ((evAfter (c' := .pair .fst (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd .snd)))) (k := 12)
      (short_made.spec E A x (some y) (pair u (pair w (pair (num 1) w'))) ⟨p, p', rfl, p''⟩) rfl).comp fun z e => by
        obtain ⟨rfl, -⟩ := e
        exact (((evAfter (v := code s) (c' := .fst) (loadFive.spec E s.1) rfl).comp (centred5.spec E _)).keep fun t q₁ => by
          have : Has _ (centred s.1) t := ⟨q₁⟩
          have b : Ev E (pair (code s) t) (centred s.2) _ _ _ := (evAfter (c' := .comp .snd .fst) (k := 3) (loadSix.spec E s.2) rfl).comp (centred6.spec E _)
          exact (inferInstance : Ev E (pair (code s) t) (¬ Common.size (centred s.1) < 1 ∧ Common.size (centred s.1) < 1048183 ∧ Common.size (centred s.2) < 1047555) (sized _) _ _).bool (by
            simp only [Nat.lt_succ_iff]
            refine decide_eq_true_iff.trans (and_congr (not_congr ⟨fun h => ?_, fun h => ?_⟩) ⟨fun h => h.2, fun h => ⟨add_neg_cancel _, h⟩⟩)
            · change Common.size (centred s.1) ≤ 0
              rw [show s = 0 from h, ← Nat.lt_succ_iff, size_lt_iff Nat.one_pos]; intro i; simp [centred]
            · have z : s.1 = 0 := funext fun i => by
                have := (size_lt_iff Nat.one_pos).1 (Nat.lt_succ_iff.2 h) i; simpa [centred] using this
              exact Prod.ext z (by change -A.app s.1 = 0; rw [z]; funext i; simp [Mat.app, ringMul])))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def solution (A : Mat) (l : List (Vec 5 Fq)) : Vec 5 Fq × Vec 6 Fq := ((l.product l).find? (good A)).elim 0 fun x => short A x.1 (some x.2)
omit [Fine F] in
theorem solution_made : Made 20000 fun c => ∀ E k A l u w, mat A u → many (vec 5) k l w →
    Ev E (pair u w) (solution A l) (sized 71000) c ((k + 1) ^ 2 * (313000200 + 2 * k) + 311100000) := by
  apply Exists.intro
  refine ⟨fun E k A l u w p p' => ?_, ?_⟩
  · have s : k.size ≤ k := Nat.size_le.2 k.lt_two_pow_self
    have t (x : Held (vec 5)) (y : Held (vec 5)) : Ev E (pair (pair (pair u w) x.w) y.w) (good A (x.a, y.a)) (sized 2) _ _ :=
      evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd)) (k := 11) (good_made.spec E A _ _ _ _ _ p x.ok y.ok) rfl
    have l₁ : Ev E (pair u w) l (many (vec 5) k) .snd 1 := ev_snd p'
    have l₂ (x : Val) : Ev E (pair (pair u w) x) l (many (vec 5) k) (.comp .snd .fst) 3 := Short.ev_sf p'
    have f (x : Held (vec 5)) : Ev E (pair (pair u w) x.w) (l.find? fun y => good A (x.a, y)) (maybe (vec 5)) _ (k * (313000100 + k) + 20) :=
      Ev.le inferInstance (Nat.add_le_add_right (k := 16) (show 3 + 1 + _ ≤ k * (313000100 + k) + 4 from
        (Nat.add_comm ..).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _)))
    have a (x : Held (vec 5)) : Ev E (pair (pair u w) x.w) (l.any fun y => good A (x.a, y)) (sized 2) _ (k * (313000100 + k) + 30) :=
      ((inferInstance : Ev E (pair (pair u w) x.w) (l.find? fun y => good A (x.a, y)).isSome (sized 2) _ _).as fun _ e => by
        rwa [show (l.any fun y => good A (x.a, y)) = (l.find? fun y => good A (x.a, y)).isSome from Bool.eq_iff_iff.2 (by simp)]).le (by omega)
    have g : Ev E (pair u w) (l.find? fun x => l.any fun y => good A (x, y)) (maybe (vec 5)) _ (k * (k * (313000100 + k) + 100 + k) + 18) :=
      Ev.le inferInstance (Nat.add_le_add_right (k := 16) (show 1 + 1 + _ ≤ k * (k * (313000100 + k) + 100 + k) + 2 from
        (Nat.add_comm ..).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _)))
    have z (y) : Ev E y (A, (0 : Vec 5 Fq), (none : Option (Vec 5 Fq))).2 (both (vec 5) (maybe (vec 5))) (.num 0) 1 :=
      ⟨_, _, rfl, ⟨fun i => by change sized _ _ ((num 0).get _); rw [get_zero]; exact ⟨rfl, Small.out (0 : Fq)⟩, rfl⟩, le_rfl⟩
    have h := Ev.caseOption (r' := both (vec 5) (maybe (vec 5))) (fun o : Option (Vec 5 Fq) => (o.bind fun x => (l.find? fun y => good A (x, y)).map (x, ·)).elim ((0 : Vec 5 Fq), none) fun x => (x.1, some x.2))
        g (z _) fun x => Ev.caseOption (fun o : Option (Vec 5 Fq) => (o.map (x.a, ·)).elim ((0 : Vec 5 Fq), none) fun x => (x.1, some x.2)) (f x) (z _) fun y =>
          (⟨pair x.w (pair (num 1) y.w), _, rfl, ⟨x.ok, rfl, y.ok⟩, le_rfl⟩ : Ev E (pair (pair (pair u w) x.w) y.w) (x.a, some y.a) _
            (.pair (.comp .snd .fst) (.pair (.num 1) .snd)) 8)
    refine (((Short.ev_both (Short.ev_fst p) h).comp fun y e => short_made.spec E A _ _ y e).as fun y e => ?_).le ?_
    · unfold solution
      rw [← find_product] at e
      cases e' : (l.product l).find? (good A) <;> rw [e'] at e
      · rwa [show Ladder.short A 0 none = 0 from Prod.ext (sub_self _) (by simp only [Ladder.short, Option.getD_none, sub_self]; funext i; simp [Mat.app, ringMul])] at e
      · exact e
    · have e : (k + 1) ^ 2 * (313000200 + 2 * k) = k * (k * (313000100 + k) + 100 + k) + k * (313000100 + k) + (k * k * (100 + k) + k * (313000202 + 2 * k) + 313000200) := by ring
      omega
  · exact Sized.out.trans (by decide +kernel)
/-- The value that a choice gives where nothing can be chosen. -/
def fallback : Vec 5 Fq := epsilon fun _ => False
def candidates {G : Setting} (f : Forgery G) : List (Vec 5 Fq) := fallback :: 0 :: f.sigs.map (·.z)
omit [Fine F] in
theorem lastMsis_made : Made 53000 fun c => ∀ E (G : Setting) [Data G.Γ.Sig] (a : Rho × Mat) (f : Forgery G) u, world a u →
    Ev E (pair (code f) u) (solution a.2 (candidates f)) (sized 71000) c ((f.sigs.length + 3) ^ 2 * (313200000 + 4 * (code f).size) + 312000000) := by
  have s : (code fallback).size ≤ 32001 := (Small.out fallback).trans (by decide +kernel)
  have : Sized (quote (code fallback)) 32001 := ⟨(size_quote _).trans_le s⟩
  apply Exists.intro
  refine ⟨fun E G _ a f u h => ?_, ?_⟩
  · let k := f.sigs.length; let v := pair (code f) u
    have := parts f
    have len : k < (code f.sigs).size := (many_of_code f.sigs le_rfl).2
    have sz : k.size ≤ k := Nat.size_le.2 k.lt_two_pow_self
    have sg : Ev E v f.sigs (many asCode k) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 := ⟨_, _, rfl, many_code fun x hx => rfl, le_rfl⟩
    have one (z : Held (asCode : Rep Sig)) : Ev E (pair v z.w) z.a.z (vec 5) _ _ :=
      evAfter (c' := .comp .fst (.comp .snd .snd)) (k := 5) (loadFive.spec E z.a.z) (by rw [show z.w = _ from z.ok]; rfl)
    have zs : Ev E v (f.sigs.map (·.z)) (many (vec 5) k) _ _ := inferInstance
    have x₀ : Ev E v fallback (vec 5) _ _ := (⟨_, _, run_quote E v (code fallback), rfl, s⟩ : Ev E v fallback asCode _ 32001).comp fun _ e => e ▸ loadFive.spec E _
    have x₁ : Ev E v (0 : Vec 5 Fq) (vec 5) (.num 0) 1 := ⟨_, _, rfl, fun i => by rw [get_zero]; exact ⟨rfl, Small.out (0 : Fq)⟩, le_rfl⟩
    have l : Ev E v (candidates f) (many (vec 5) (k + 1 + 1)) _ _ := (x₀.two (x₁.two zs)).as fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => e ▸ e' ▸ many.cons p (many.cons p' p'')
    refine ((rd (x := a.2) (r := mat) (.comp .snd .snd) 3 h.2).via l (solution_made.spec E _ _ _)).le ?_
    change _ ≤ (k + 3) ^ 2 * _ + _
    have a₁ := Nat.mul_le_mul_left k (show 5 + (160000 + 5 + 1) + 1 + 3 + 1 + k.size + 23 ≤ 160100 + (code f).size by omega)
    have a₂ := Nat.mul_le_mul_left k (show 5 + k.size + 23 ≤ 30 + (code f).size by omega)
    have a₃ := Nat.mul_le_mul_left ((k + 3) ^ 2) (show 313000200 + 2 * (k + 1 + 1) + (160130 + 2 * (code f).size) ≤ 313200000 + 4 * (code f).size by omega)
    have a₄ := Nat.mul_le_mul_right (160130 + 2 * (code f).size) (show k ≤ (k + 3) ^ 2 by nlinarith)
    have a₅ : k * (160100 + (code f).size) + k * (30 + (code f).size) = k * (160130 + 2 * (code f).size) := by ring
    rw [Nat.mul_add] at a₃
    rw [show k + 1 + 1 + 1 = k + 3 from rfl]; omega
  · exact Sized.out.trans (by decide +kernel)
omit [Fine F] in
theorem solution_wins {A : Mat} {l : List (Vec 5 Fq)} {x y} (hx : x ∈ l) (hy : y ∈ l) (h : Solves A (x - y, -A.app (x - y))) : Solves A (solution A l) := by
  unfold solution
  cases e : (l.product l).find? (good A) with
  | none => exact absurd (decide_eq_true h) (List.find?_eq_none.1 e (x, y) (List.pair_mem_product.2 ⟨hx, hy⟩))
  | some z => exact of_decide_eq_true (List.find?_some (p := good A) e)
end Cost.Range
