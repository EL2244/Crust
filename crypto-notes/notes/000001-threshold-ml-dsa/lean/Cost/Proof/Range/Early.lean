import Cost.Proof.Range.Tests
/-! # Range keys on the machine: the steps up to the opening of the key -/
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
open Cost.Nilas (size_fn size_nat dig_size vec_size pad_size code_pair code_some code_of_sized sized_of_code ex_if ex_then ex_opt)
variable {Q α β : Type} {R : Q → Type} {J : Port Q R} {F : Form} {V : View F} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n N W φ : ℕ} {y : Fees}

theorem s128 : Nat.size 128 = 8 := by decide +kernel
theorem s8192 : Nat.size 8192 = 14 := by decide +kernel

/-! ## Loops with calls, and the port of a step -/
/-- The code of the results of `n` programs, each of which is charged `φ` and takes `a` steps more. -/
theorem ex_coded [Data α] {f : Fin n → Prog Q R α} (hn : n ≤ N) (h : ∀ i, Ex E 0 J (pair v (code i)) (f i) (sized b) c (φ + a)) :
    Ex E 0 J v (each n f) (sized (n * (b + 1) + 1)) (.comp (stored n .snd) (.pair .id (times (.num n) (.num 0) (eachBody c))))
      (n * φ + N * (a + 11 * N.size + 75) + 2 * N.size + 40) := by
  have e := Ex.each (f := f) (s := fun _ => sized b) (hk := up_num (le_refl n)) (h := fun ⟨i, _, ok⟩ => by obtain ⟨rfl, -⟩ := ok; exact h i)
  have e' := Ex.mapBy (f := id) (r' := sized (n * (b + 1) + 1)) e fun z => (ev_store hn (ev_snd (r := table asCode) fun i => (z.ok i).1)).as
    fun _ u => ⟨u, u ▸ size_fn fun i => (z.ok i).1 ▸ (z.ok i).2⟩
  rw [id_map] at e'
  have s := Nat.size_le_size hn
  have := Nat.mul_le_mul hn (show a + 4 * n.size + 28 ≤ a + 4 * N.size + 28 by omega)
  refine e'.mono (fun _ _ => id) ?_
  rw [show φ + a + 4 * n.size + 28 = φ + (a + 4 * n.size + 28) by omega, Nat.mul_add n φ, show a + 11 * N.size + 75 = (a + 4 * N.size + 28) + (7 * N.size + 47) by omega,
    Nat.mul_add N (a + 4 * N.size + 28)]
  omega
theorem ex_asked {G : Setting} {x : Need G} (h : Ev lib v () (fun _ w => w = needed x ∧ w.size ≤ b) c m) (hs : Ready W x)
    (hr : ∀ r w, (stepPort G W y).reply x r w → sized a r w) : Ex lib 0 (stepPort G W y) v (call x) (sized a) (.comp .ask c) ((stepPort G W y).fee x + (m + b + 1)) :=
  (ex_step h hs).mono hr (by omega)
theorem tag_of [Data α] {x : α} (t : ℕ) (ht : t < 8) (h : Ev E v x asCode c m) (e : (code x).size ≤ b) :
    Ev E v () (fun _ w => w = code (t, x) ∧ w.size ≤ b + 5) (.pair (.num t) c) (m + 5) :=
  have s : t.size ≤ 3 := Nat.size_le.2 ht
  (h.tag t fun _ u => by subst u; exact ⟨rfl, by change t.size + 1 + (code x).size + 1 ≤ _; omega⟩).le (by omega)

theorem ev_if {p : Prop} {_ : Decidable p} {x x' : α} {r : Rep α} (h : Ev E v p (sized b) c m) (h' : Ev E v x r c' m') (h'' : Ev E v x' r c'' m'') :
    Ev E v (if p then x else x') r (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (fun _ => test_zero) (fun hp => h'.as fun _ e => by rw [if_pos hp]; exact e) fun hp => h''.as fun _ e => by rw [if_neg hp]; exact e

/-! ## Sizes and zeros -/
theorem opening_size (x : Fin 17 → Fq) : (code x).size ≤ 426 := (Small.out x).trans (by decide +kernel)
theorem dealt_size (x : Dealt) : (code x).size ≤ 32428 := by
  have := opening_size x.1; have : (code x.2).size ≤ 32001 := (Small.out x.2).trans (by decide +kernel)
  change (code x.1).size + (code x.2).size + 1 ≤ _; omega
theorem spare_size (x : Dealt × Pair × (Fin 17 → Fq)) (h : Little 24 x.2.1) : (code x).size ≤ 103300 := by
  have := dealt_size x.1; have := opening_size x.2.2; have := size_fn h.1; have := size_fn h.2
  change (code x.1).size + ((code x.2.1.1).size + (code x.2.1.2).size + 1 + (code x.2.2).size + 1) + 1 ≤ _; omega
theorem zeros {k : ℕ} (n : ℕ) : Ev E v (0 : Fin n → ZMod k) asCode (stored n (.num 0)) (n * (7 * n.size + 47) + n.size + 15) :=
  (ev_store le_rfl (⟨_, _, rfl, fun i => (get_zero _).trans (congrArg num ZMod.val_zero.symm), le_rfl⟩ : Ev E v _ (table asCode) (.num 0) 1)).le (by omega)
theorem zeros' (n : ℕ) : Ev E v (0 : Fin n → ℤ) asCode (stored n (upToBy (.num n) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp (.pair (.num 0) (.num 0)) .fst)))))
    (n * (11 * n.size + 78) + 2 * n.size + 25) :=
  (ev_store le_rfl (ev_table (f := (0 : Fin n → ℤ)) le_rfl fun i => rd (r := asCode) (.pair (.num 0) (.num 0)) 3 rfl)).le (by
    rw [show 11 * n.size + 78 = 7 * n.size + 47 + (3 + 4 * n.size + 28) by omega, Nat.mul_add n (7 * n.size + 47)]; omega)
theorem zeroDealt_made : Made 150 fun c => ∀ E v, Ev E v (0 : Dealt) asCode c (2 ^ 18) :=
  ⟨_, fun E v => (code_pair (zeros 17) (zeros (5 * 256))).le (by norm_num [size_log]), Sized.out.trans (by decide +kernel)⟩
theorem zeroSpare_made : Made 500 fun c => ∀ E v, Ev E v (0 : Dealt × Pair × (Fin 17 → Fq)) asCode c (2 ^ 20) :=
  ⟨_, fun E v => (code_pair (zeroDealt_made.spec E v) (code_pair (code_pair (zeros' (5 * 256)) (zeros' (6 * 256))) (zeros 17))).le (by norm_num [size_log]),
    Sized.out.trans (by decide +kernel)⟩
variable [h : Roomy F]
include h
theorem sealed_size (x : Dig × Vec 6 Fq × Pad F.r.b) : (code x).size ≤ 69701 := by
  have := dig_size x.1; have := vec_size x.2.1; have := pad_size (small (F := F)).2.1 x.2.2
  change (code x.1).size + ((code x.2.1).size + (code x.2.2).size + 1) + 1 ≤ _; omega
theorem wide_ge : 2 ^ 19 ≤ wide F := by
  have := Nat.mul_le_mul (Nat.le_add_left 1 F.N) (Nat.le_add_left 2 F.Λ); unfold wide; omega

/-! ## The steps -/
variable {s : State V.G} {κ : Fin F.U} {l : Fin F.N} {t u w : Val}
theorem refuse [Data α] (hs : Ev E v s (full V W) c m) : Ev E v ((none : Option α), s) (left' V W) (.pair (.num 0) c) (m + 2) :=
  (Short.ev_both (rd (r := sized (wide F)) (.num 0) 1 ⟨rfl, le_trans (show 1 ≤ _ by decide) wide_ge⟩) hs).le (by omega)
theorem accept [Data α] {x : α} (hx : Ev E v x (sized b) c m) (hs : Ev E v s (full V W) c' m') (e : b + 3 ≤ wide F) :
    Ev E v (some x, s) (left' V W) (.pair (.pair (.num 1) c) c') (m + m' + 4) :=
  (Short.ev_both ((codeSome (h := hx)).as fun _ => sized_le e) hs).le (by omega)
theorem done (hs : Ev E v s (full V W) c m) : Ev E v (some (), s) (left' V W) (.pair (.pair (.num 1) (.num 0)) c) (m + 5) :=
  (accept (rd (r := sized 1) (.num 0) 1 ⟨rfl, le_rfl⟩) hs (le_trans (by decide) wide_ge)).le (by omega)
/-- The input of a step, with the field `t` of the request. -/
abbrev input (κ : Fin F.U) (l : Fin F.N) (j : ℕ) (t u w : Val) : Val := pair (pair (code κ) (pair (code l) (pair (num j) t))) (pair u w)
abbrev stateAt : Code := .comp .snd .snd
abbrev nameAt : Code := .pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst))
abbrev fieldAt : Code := .comp .snd (.comp .snd (.comp .snd .fst))
variable {j : ℕ}
theorem ev_name : Ev E (input κ l j t u w) (κ, l) (sized 523) nameAt 9 := rd _ _ ⟨rfl, size_pair κ l⟩
omit h in
theorem ev_state (hs : full V W s w) : Ev E (input κ l j t u w) s (full V W) stateAt 3 := rd _ _ hs
theorem ev_here (hs : full V W s w) : Ev E (input κ l j t u w) (s.proc κ l) (process W) (ap .get (.comp (.comp .fst .snd) stateAt) nameAt) 1100 :=
  (ev_proc (ev_state hs) ev_name).le (by decide)
/-- The bound on each of these steps. -/
def earlyFee (F : Form) (y : Fees) (x : Ask V.G) : ℕ := lots F x * y.φ + dealt' F x * y.φ' + y.ψ + 2 ^ 40
variable (F)
/-- Code for the request `x`, whose field has the code `t`. -/
abbrev Serves (V : View F) (c : Code) (j : ℕ) (x : Ask V.G) (t : Val) : Prop := ∀ W y a u s w (κ : Fin F.U) (l : Party V.G), full V W s w →
  Ex lib 0 (stepPort V.G W y) (input κ l j t u w) (act s κ l a x) (left' V W) c (earlyFee F y x)
theorem give_made : Made 5400 fun c => ∀ {V : View F} i cm, Serves F V c 2 (.give i cm) (code (i, cm)) := by
  apply Exists.intro
  refine ⟨fun {V} i cm W y a u s w κ l hs => ?_, ?_⟩
  · let v := input κ l 2 (code (i, cm)) u w
    have p := ev_here (E := lib) (κ := κ) (l := l) (j := 2) (t := code (i, cm)) (u := u) hs
    have hi : Ev lib v i (sized 8) _ _ := rd (.comp .fst fieldAt) 9 ⟨rfl, size_party i⟩
    have test := ev_and (ev_bad' (ev_state hs) hi) (ev_none (ev_get (ev_got p) hi))
    have yes := done (ev_put (ev_state hs) ev_name (set_got (ev_update (ev_got p) hi (code_some (rd (x := cm) (.comp .snd fieldAt) 9 rfl))) p))
    exact (Nilas.ex_pure (ev_if test yes (refuse (ev_state hs)))).mono (fun _ _ => id) (by unfold earlyFee; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem echoDeal_made : Made 1200 fun c => ∀ {V : View F} d, Tidy d → Serves F V c 3 (.echoDeal d) (code d) := by
  have N := (ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun {V} d t W y a u s w κ l hs => ?_, ?_⟩
  · let v := input κ l 3 (code d) u w
    have p := ev_here (E := lib) (κ := κ) (l := l) (j := 3) (t := code d) (u := u) hs
    have hd : Ev lib v d asCode _ _ := rd fieldAt 7 rfl
    have all := ev_all (E := lib) (v := v) (up_num (n := F.N) N) fun i => by
      have hi : Ev lib (pair v (code i)) i (sized 8) .snd 1 := ev_snd ⟨rfl, size_party i⟩
      exact (ev_not (ev_and (ev_counted (ev_left hd _) hi) (ev_not (ev_same (p := (s.proc κ l).got i = some (d.cm i))
        (sized_of_code (ev_get (ev_got (ev_left p _)) hi) (size_some size_digests))
        (sized_of_code (code_some (ev_nth (n := F.N) (f := d.cm) N (ev_part (ev_left hd _) (.comp .fst .snd) 3) hi)) (size_some size_digests)) ⟨code_inj, congrArg _⟩)))).test
        (p' := i ∈ d.counted → (s.proc κ l).got i = some (d.cm i)) (by tauto)
    have test := ev_and (ev_none ((ev_deal p).as fun _ e => e.1)) (ev_and (hd.comp fun _ e => e ▸ (dealOk_made F).spec lib d t) all)
    have yes := done (ev_put (ev_state hs) ev_name (set_deal (x := some d) ((code_some hd).as fun _ e => ⟨e, fun _ e => Option.some.inj e ▸ t⟩) p))
    exact (Nilas.ex_pure (ev_if test yes (refuse (ev_state hs)))).mono (fun _ _ => id) (by simp only [earlyFee, lots, dealt', s128, s8192]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem echoPlan_made : Made 6200 fun c => ∀ {V : View F} (π : Plan V.G), Tidy π.deal → Serves F V c 5 (.echoPlan π) (code π) := by
  apply Exists.intro
  refine ⟨fun {V} π t W y a u s w κ l hs => ?_, ?_⟩
  · let v := input κ l 5 (code π) u w
    have p := ev_here (E := lib) (κ := κ) (l := l) (j := 5) (t := code π) (u := u) hs
    have hd : Ev lib v π asCode _ _ := rd fieldAt 7 rfl
    have holds : Ev lib v _ _ _ _ := evAfter (c' := .pair nameAt (.pair (.comp .fst fieldAt) stateAt)) ((holdsDeal_made F).spec lib W s w κ l π.deal hs t) rfl
    have test := ev_and (ev_none ((ev_plan p).as fun _ e => e.1)) (ev_and holds (hd.comp fun _ e => e ▸ (planOk_made F).spec lib π))
    have yes := done (ev_put (ev_state hs) ev_name (set_plan (x := some π) ((code_some hd).as fun _ e => ⟨e, fun _ e => Option.some.inj e ▸ t⟩) p))
    exact (Nilas.ex_pure (ev_if test yes (refuse (ev_state hs)))).mono (fun _ _ => id) (by unfold earlyFee; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem openKey_made : Made 5800 fun c => ∀ {V : View F}, Serves F V c 6 .openKey (num 0) := by
  have D := (ranges (F := F)).2.2.2.2.2.2.2.2
  apply Exists.intro
  refine ⟨fun {V} W y a u s w κ l hs => ?_, ?_⟩
  · let v := input κ l 6 (num 0) u w
    have D' : V.G.D ≤ 43 := D
    have p := ev_here (E := lib) (κ := κ) (l := l) (j := 6) (t := num 0) (u := u) hs
    have holds (π : Plan V.G) (t : Tidy π.deal) : Ev lib (pair v (code π)) _ _ _ _ :=
      evAfter (c' := .pair (.comp nameAt .fst) (.pair .snd (.comp stateAt .fst))) ((holdsPlan_made F).spec lib W s w κ l π hs t) rfl
    have ask (π : Plan V.G) (t : Tidy π.deal) := ex_asked (y := y) (W := W) (x := .openings κ π none l) (v := pair v (code π)) (a := 43 * 427 + 1)
      (tag_of 6 (by decide) (rd (x := (κ, π, (none : Option (ℕ × Request V.G)), l))
      (.pair (.comp .fst (.comp .fst .fst)) (.pair .snd (.pair (.num 0) (.comp .fst (.comp .snd (.comp .fst .fst)))))) 17 rfl) (b := 2 ^ 30 + 600) (by
        have := size_session κ; have := size_plan π; have := size_party l
        change (code κ).size + ((code π).size + (1 + (code l).size + 1) + 1) + 1 ≤ _; omega)) ⟨t, nofun⟩
      fun r w e => ⟨e.1, e.1 ▸ (size_fn fun i => opening_size (r i)).trans (by omega)⟩
    have inner (π : Plan V.G) (t : Tidy π.deal) : Ex lib 0 (stepPort V.G W y) (pair v (code π))
        (if s.HoldsPlan κ l π then (some ·, s) <$> call (Need.openings κ π none l) else pure (none, s)) (left' V W) _ (y.ψ + 2 ^ 39 + 2 ^ 31) := (ex_if (holds π t) (fun _ => Ex.mapBy (f := (some ·, s)) (ask π t) fun z =>
      accept (ev_snd z.ok) (ev_left (ev_left (ev_state hs) _) _) (le_trans (by decide) wide_ge))
      fun _ => Nilas.ex_pure (refuse (ev_left (ev_state hs) _))).mono (fun _ _ => id) (by change _ + max (y.ψ + _ + _ + _) _ + _ ≤ _; omega)
    let f (o : Option (Plan V.G)) : Step V.G (Option (Fin V.G.D → Fin 17 → Fq) × State V.G) := o.elim (pure (none, s)) fun π =>
      if s.HoldsPlan κ l π then (some ·, s) <$> call (Need.openings κ π none l) else pure (none, s)
    rw [show act s κ l a .openKey = f (s.proc κ l).plan by rw [act]; cases (s.proc κ l).plan <;> rfl]
    exact (ex_opt f ((ev_plan p).as fun _ e => e.1 ▸ maybe_code e.2) (fun _ => Nilas.ex_pure (refuse (ev_state hs))) fun ⟨π, z, ok⟩ _ => ok.1 ▸ inner π ok.2).mono
      (fun _ _ => id) (by unfold earlyFee; omega)
  · exact Sized.out.trans (by decide +kernel)
variable {F} in
theorem ex_sealed {i : Party V.G} (hκ : ∀ t, Ev lib (pair v t) κ asCode c m) (hi : ∀ t, Ev lib (pair v t) i asCode c' m') :
    Ex lib 0 (stepPort V.G W y) v (each F.Λ fun b => call (Need.sealed (κ, i, b))) (sized (F.Λ * (69701 + 1) + 1))
      (.comp (stored F.Λ .snd) (.pair .id (times (.num F.Λ) (.num 0) (eachBody (.comp .ask (.pair (.num 3) (.pair c (.pair c' .snd))))))))
      (F.Λ * y.φ + 8192 * (m + m' + 900)) :=
  (ex_coded (N := 8192) (φ := y.φ) ranges.2.2.2.1 fun b => ex_asked (x := .sealed (κ, i, b)) (tag_of 3 (by decide) (code_pair (hκ _) (code_pair (hi _) (rd .snd 1 rfl)))
    (size_label _)) trivial fun r w e => ⟨e.1, e.1 ▸ sealed_size r⟩).mono (fun _ _ => id) (by simp only [s8192]; omega)
theorem take_made : Made 5900 fun c => ∀ {V : View F} i, Serves F V c 1 (.take i) (code i) := by
  obtain ⟨-, N, -, L, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} i W y a u s w κ l hs => ?_, ?_⟩
  · let v := input κ l 1 (code i) u w
    have p := ev_here (E := lib) (κ := κ) (l := l) (j := 1) (t := code i) (u := u) hs
    have hi : Ev lib v i (sized 8) _ _ := rd fieldAt 7 ⟨rfl, size_party i⟩
    have test := ev_and (ev_not (ev_bad' (ev_state hs) hi)) (ev_and (ev_dealt (κ := κ) (l := i) (ev_state hs)
      (rd (r := sized 523) (.pair (.comp .fst .fst) fieldAt) 11 ⟨rfl, size_pair κ i⟩)) (ev_none (ev_get (ev_got p) hi)))
    have ask := ex_sealed (y := y) (W := W) (v := v) (κ := κ) (i := i) (fun _ => rd (.comp .fst (.comp .fst .fst)) 5 rfl) fun _ => rd (.comp fieldAt .fst) 9 rfl
    have firsts (o : Lot V.G → Dig × Cover V.G) : Ev lib (pair v (code o)) (fun b => (o b).1) asCode _ _ :=
      ev_store (n := F.Λ) L ((ev_load (n := F.Λ) L (rd (x := o) .snd 1 rfl)).keep fun z hz => ev_table (n := F.Λ) (f := fun b => (o b).1) (r := asCode) L fun b =>
        ev_part (ev_get (rd (.comp .snd .fst) 3 hz) (rd (r := sized 14) .snd 1 ⟨rfl, size_lot b⟩)) .fst 1)
    have yes (o : Lot V.G → Dig × Cover V.G) := done (ev_put (ev_left (ev_state hs) (code o)) (ev_left ev_name _) (set_got (ev_update (ev_got (ev_left p _))
      (ev_left hi _) (code_some (firsts o))) (ev_left p _)))
    exact (ex_if test (fun _ => ex_then ask fun ⟨o, _, ok⟩ => ok.1 ▸ Nilas.ex_pure (yes o)) fun _ => Nilas.ex_pure (refuse (α := Unit) (ev_state (u := u) hs))).mono
      (fun _ _ => id) (by simp only [earlyFee, lots, dealt', s128, s8192]; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On ((the code of the points, (the code of the corrupt set, the code of 0)), a lot): the points of the corrupt parties. -/
theorem shown_made : Made 5300 fun c => ∀ {V : View F} E (x : Lot V.G → Party V.G → Dealt) z t (b : Lot V.G), table asCode x z → asSet V.C t →
    Ev E (pair (pair z (pair t (code (0 : Dealt)))) (code b)) (fun j => if j ∈ V.C then x b j else 0) asCode c (2 ^ 20) := by
  have N := (ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun {V} E x z t b hz ht => ?_, ?_⟩
  · let v := pair (pair z (pair t (code (0 : Dealt)))) (code b)
    have hj (j : Party V.G) : Ev E (pair v (code j)) j (sized 8) .snd 1 := ev_snd ⟨rfl, size_party j⟩
    have one (j : Party V.G) : Ev E (pair v (code j)) (if j ∈ V.C then x b j else 0) asCode _ _ := ev_if (evMem (h := rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 ht) (h' := hj j)) (ev_nth (n := F.N) (f := x b) N (ev_get (rd (.comp .fst (.comp .fst .fst)) 5 hz)
      (rd (r := sized 14) (.comp .snd .fst) 3 ⟨rfl, size_lot b⟩)) (hj j)) (rd (x := (0 : Dealt)) (r := asCode) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 rfl)
    exact (ev_store (n := F.N) N (ev_table (n := F.N) N one)).le (by norm_num [size_log])
  · exact Sized.out.trans (by decide +kernel)
theorem deal_made : Made 6200 fun c => ∀ {V : View F}, Serves F V c 0 .deal (num 0) := by
  obtain ⟨-, N, -, L, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} W y a u s w κ l hs => ?_, ?_⟩
  · let v := input κ l 0 (num 0) u w
    have one := ex_sealed (y := y) (W := W) (v := v) (κ := κ) (i := l) (fun _ => rd (.comp .fst (.comp .fst .fst)) 5 rfl)
      fun _ => rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 rfl
    have two (z : Val) := ex_coded (N := 8192) (φ := y.φ') (v := pair v z) L fun b => ex_asked (y := y) (W := W) (x := .points (κ, l, b)) (a := F.N * (32428 + 1) + 1) (tag_of 4 (by decide)
      (rd (x := (κ, l, b)) (.pair (.comp .fst (.comp .fst (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) .snd)) 19 rfl)
      (size_label _)) trivial fun r w e => ⟨e.1, e.1 ▸ size_fn fun j => dealt_size (r j)⟩
    have cut (z : Val) (x : Lot V.G → Party V.G → Dealt) : Ev lib (pair (pair v z) (code x)) (fun b j => if j ∈ V.C then x b j else 0) (sized (F.Λ * (F.N * (32428 + 1) + 1 + 1) + 1)) _ _ :=
      sized_of_code (((ev_load (n := F.Λ) L (rd (x := x) .snd 1 rfl)).two ((rd (r := asSet) (x := V.C) (.comp (.comp .fst (.comp .fst (.comp .snd .snd))) (.comp stateAt (.comp .fst .fst))) 15
        hs.2.2.2.1).two (zeroDealt_made.spec lib _))).comp fun _ ⟨t, _, e, p, t', _, e', q, p'⟩ => by
        subst e e' p'; exact ev_store (n := F.Λ) L (ev_table (n := F.Λ) (r := asCode) L fun b => (shown_made F).spec lib x t t' b p q)) (size_fn fun b => size_fn fun j => dealt_size _)
    have new {v c c' m m'} (a : Ev lib v s (full V W) c m) (b : Ev lib v (κ, l) (sized 523) c' m') : Ev lib v { s with dealt := update s.dealt κ (update (s.dealt κ) l True) } (full V W)
        (.pair (ap .put (.comp .fst c) (.pair c' (.num 1))) (.comp .snd c)) (2 * m + m' + 1100) :=
      (((ev_update (f := fun e : Fin F.U × Party V.G => s.dealt e.1 e.2) (r := asCode) (a.comp fun _ u => rd .fst 1 u.1) b (code_of_sized (ev_true trivial))).two
        (a.comp (e' := ()) (r' := fun _ t => ∃ w, full V W s w ∧ t = w.snd) fun w u => rd .snd 1 ⟨w, u, rfl⟩)).as fun _ ⟨_, _, e, p, w, p', e'⟩ => by
          subst e e'; exact ⟨(update_pair s.dealt True).symm ▸ p, p'.2⟩).le (by omega)
    refine (ex_if (ev_dealt (ev_state hs) ev_name) (fun _ => Nilas.ex_pure (refuse (ev_state hs))) fun _ => ex_then one fun o => ex_then (two o.w) fun ⟨x, _, ok⟩ => by
      obtain ⟨rfl, -⟩ := ok
      exact Nilas.ex_pure (accept (codePair (h := rd (.comp .snd .fst) 3 o.ok) (h' := cut _ x)) (new (rd (.comp stateAt (.comp .fst .fst)) 7 hs)
        (ev_left (ev_left ev_name _) _)) (by unfold wide; nlinarith))).mono (fun _ _ => id) ?_
    change _ + max _ (_ + (F.Λ * y.φ' + _ + _ + _ + _ + _) + _) + _ ≤ _
    simp only [earlyFee, lots, dealt', s128, s8192]; omega
  · exact Sized.out.trans (by decide +kernel)
/-- On ((the code of the deal, the code of 0), (the dealer, the set of its kept lots), a lot): the test before a spare is shown. -/
theorem spare_step : Made 5200 fun c => ∀ {V : View F} E (d : Deal V.G) z (i : Party V.G) t (b : Lot V.G), asSet V.C z.fst.snd.snd.snd.snd.fst.fst → asSet (List.ofFn fun n : Fin F.ny => d.kept i n) t →
    Ev E (pair (pair (pair (pair z (code d)) (code i)) t) (code b)) (i ∉ V.C ∧ d.Spare i b) (sized 2) c 10000 := by
  apply Exists.intro
  refine ⟨fun {V} E d z i t b hC ht => ?_, ?_⟩
  · let v := pair (pair (pair (pair z (code d)) (code i)) t) (code b)
    have hi : Ev E v i (sized 8) _ _ := rd (.comp .snd (.comp .fst .fst)) 5 ⟨rfl, size_party i⟩
    have hd : Ev E v d asCode _ _ := rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl
    have hb : Ev E v b (sized 14) _ _ := rd .snd 1 ⟨rfl, size_lot b⟩
    have kept := (ev_not (evMem (h := rd (.comp .snd .fst) 3 ht) (h' := hb))).test (p' := ∀ n < F.ny, b ≠ d.kept i n) (by
      simp only [List.mem_ofFn, not_exists]
      exact ⟨fun u n hn e => u ⟨n, hn⟩ e.symm, fun u n e => u n n.isLt e.symm⟩)
    exact (ev_and (ev_not (evMem (h := rd (.comp (.comp .fst (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))) (.comp .fst (.comp .fst (.comp .fst .fst)))) 21 hC) (h' := hi))) (ev_and (ev_counted hd hi) (ev_and (ev_not (ev_same (p := b = d.key i) hb (ev_keyLot hd hi) ⟨code_inj, congrArg _⟩)) kept))).le
      (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem spares_made : Made 12000 fun c => ∀ {V : View F}, Serves F V c 4 .spares (num 0) := by
  obtain ⟨-, N, -, L, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun {V} W y a u s w κ l hs => ?_, ?_⟩
  · let v := input κ l 4 (num 0) u w
    let zero := code (0 : Dealt × Pair × (Fin 17 → Fq))
    have p := ev_here (E := lib) (κ := κ) (l := l) (j := 4) (t := num 0) (u := u) hs
    have holds (d : Deal V.G) (t : Tidy d) : Ev lib (pair v (code d)) _ _ _ _ :=
      evAfter (c' := .pair (.comp nameAt .fst) (.pair .snd (.comp stateAt .fst))) ((holdsDeal_made F).spec lib W s w κ l d hs t) rfl
    let g (d : Deal V.G) (i : Party V.G) (b : Lot V.G) : Step V.G (Dealt × Pair × (Fin 17 → Fq)) :=
      if i ∉ V.C ∧ d.Spare i b then call (Need.spare (κ, i, b) l) else pure 0
    have lot (d : Deal V.G) (i : Party V.G) (t : Val) (ht : asSet (List.ofFn fun n : Fin F.ny => d.kept i n) t) (b : Lot V.G) :
        Ex lib 0 (stepPort V.G W y) (pair (pair (pair (pair (pair v zero) (code d)) (code i)) t) (code b)) (g d i b) (sized 103300) _ (y.φ + 11000) :=
      (ex_if ((spare_step F).spec lib d (pair v zero) i t b hs.2.2.2.1 ht) (fun _ => ex_asked (x := .spare (κ, i, b) l) (tag_of 5 (by decide) (rd (x := ((κ, i, b), l))
        (.comp (.pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst)) (.pair (.comp (.pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst)))
          (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) (.pair (.comp .snd (.comp .fst .fst)) .snd))) 37 rfl) (b := 549) (by
          have := size_label (κ, i, b); have := size_party l; change (code (κ, i, b)).size + (code l).size + 1 ≤ _; omega)) trivial
        fun r w e => ⟨e.1, e.1 ▸ spare_size r e.2⟩) fun _ => Nilas.ex_pure (rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9
          ⟨rfl, spare_size 0 ⟨fun _ => (by decide : (code (0 : ℤ)).size ≤ 24), fun _ => (by decide : (code (0 : ℤ)).size ≤ 24)⟩⟩)).mono (fun _ _ => id)
        (by change _ + max (y.φ + _) _ + _ ≤ _; omega)
    have row (d : Deal V.G) (i : Party V.G) : Ex lib 0 (stepPort V.G W y) (pair (pair (pair v zero) (code d)) (code i)) (each F.Λ (g d i))
        (sized (F.Λ * (103300 + 1) + 1)) _ (F.Λ * y.φ + 2 ^ 27) :=
      (Ex.from ((ev_id (r := fun _ z => z = pair (pair (pair v zero) (code d)) (code i)) (x := ()) rfl).two (ev_keptList (evAfter (c' := .pair (.comp .snd .fst) .snd)
        ((keptTable_made F).spec lib d i) rfl)).members) fun _ ⟨_, t, e, e', ht⟩ => e ▸ e' ▸ ex_coded (n := F.Λ) (N := 8192) L (lot d i t ht)).mono (fun _ _ => id)
        (by simp only [s8192]; omega)
    have all (d : Deal V.G) : Ex lib 0 (stepPort V.G W y) (pair v (code d)) (each F.N fun i => each F.Λ (g d i)) (sized (F.N * (F.Λ * (103300 + 1) + 1 + 1) + 1)) _ _ :=
      Ex.from ((((rd (x := ()) (r := fun _ z => z = v) .fst 1 rfl).two (zeroSpare_made.spec lib _)).two (rd (x := d) (r := asCode) .snd 1 rfl)).as (e' := ())
        (r' := fun _ z => z = pair (pair v zero) (code d)) fun _ ⟨_, _, e, ⟨_, _, e₁, e₂, e₃⟩, e'⟩ => by subst e e₁ e₂ e₃ e'; rfl)
        fun _ e => e ▸ ex_coded (n := F.N) (N := 128) N (row d)
    have inner (d : Deal V.G) (t : Tidy d) : Ex lib 0 (stepPort V.G W y) (pair v (code d)) (if s.HoldsDeal κ l d then (each F.N fun i => each F.Λ (g d i)) >>= fun r =>
        pure (some r, s) else pure (none, s)) (left' V W) _ (F.N * (F.Λ * y.φ) + 2 ^ 39 + 2 ^ 36) :=
      (ex_if (holds d t) (fun _ => ex_then (f := fun r => pure (some r, s)) (all d) fun z => Nilas.ex_pure (accept (ev_snd z.ok) (ev_left (ev_left (ev_state hs) _) _) (by unfold wide; nlinarith)))
        fun _ => Nilas.ex_pure (refuse (ev_left (ev_state hs) _))).mono (fun _ _ => id) (by simp only [s128]; omega)
    let f (o : Option (Deal V.G)) : Step V.G (Option (Party V.G → Lot V.G → Dealt × Pair × (Fin 17 → Fq)) × State V.G) := o.elim (pure (none, s)) fun d =>
      if s.HoldsDeal κ l d then (each F.N fun i => each F.Λ (g d i)) >>= fun r => pure (some r, s) else pure (none, s)
    rw [show act s κ l a .spares = f (s.proc κ l).deal by rw [act]; cases (s.proc κ l).deal <;> rfl]
    have : F.N * (F.Λ * y.φ) = lots F (G := V.G) .spares * y.φ := (Nat.mul_assoc ..).symm
    exact (ex_opt f ((ev_deal p).as fun _ e => e.1 ▸ maybe_code e.2) (fun _ => Nilas.ex_pure (refuse (ev_state hs))) fun ⟨d, z, ok⟩ _ => ok.1 ▸ inner d ok.2).mono
      (fun _ _ => id) (by unfold earlyFee; omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The step for each tag. -/
def earlyBy : ℕ → Code
  | 0 => (deal_made F).code | 1 => (take_made F).code | 2 => (give_made F).code | 3 => (echoDeal_made F).code | 4 => (spares_made F).code
  | 5 => (echoPlan_made F).code | _ => (openKey_made F).code
abbrev tagAt : Code := .comp .fst (.comp .snd (.comp .snd .fst))
/-- Runs ‹f j› for the tag ‹j›, from ‹k› on. -/
def choose (f : ℕ → Code) : ℕ → ℕ → Code | k, 0 => f k | k, n + 1 => .ite (ap .eq tagAt (.num k)) (f k) (choose f (k + 1) n)
omit h in
variable {F} in
theorem ex_choose {f : ℕ → Code} {p : Prog Q R α} {r : Rep α} (hj : j < 8) (e : Ex E 0 J (input κ l j t u w) p r (f j) m) :
    ∀ n k, k ≤ j → j ≤ k + n → k + n < 8 → Ex E 0 J (input κ l j t u w) p r (choose f k n) (m + 30 * n)
  | 0, k, a, b, _ => by obtain rfl : k = j := by omega
                        exact e
  | n + 1, k, a, b, c => by
    have : j.size ≤ 3 := Nat.size_le.2 hj; have : k.size ≤ 3 := Nat.size_le.2 (by omega)
    have r : run E (ap .eq tagAt (.num k)) (input κ l j t u w) = pure (num (if num j = num k then 1 else 0), 7 + (k.size + 1) + 1 + (j.size + 1 + (k.size + 1)) + 1) := rfl
    by_cases x : j = k
    · subst x; rw [if_pos rfl] at r; exact (ex_pos r (by simp) e).mono (fun _ _ => id) (by omega)
    · rw [if_neg fun z => x (num.inj z)] at r
      exact (ex_zero r (ex_choose hj e n (k + 1) (by omega) (by omega) (by omega))).mono (fun _ _ => id) (by omega)
theorem earlyCode : StepCode F early := by
  refine ⟨choose (earlyBy F) 0 6, fun {V} W y a u s w κ l x hx neat _ _ hs => ?_, ?_⟩
  · have close {j t} (hj : j < 7) (e : Serves F V (earlyBy F j) j x t) : Ex lib 0 (stepPort V.G W y) (input κ l j t u w) (act s κ l a x) (left' V W)
        (choose (earlyBy F) 0 6) (actFee F W y x - 2 ^ 20) :=
      Ex.mono (ex_choose (by omega) (e W y a u s w κ l hs) 6 0 (Nat.zero_le _) (by omega) (by decide)) (fun _ _ => id) (by
        unfold actFee earlyFee; rw [Nat.add_mul]; omega)
    cases x
    case deal => exact close (j := 0) (by decide) (deal_made F).spec
    case take => exact close (j := 1) (by decide) ((take_made F).spec _)
    case give => exact close (j := 2) (by decide) ((give_made F).spec _ _)
    case echoDeal => exact close (j := 3) (by decide) ((echoDeal_made F).spec _ neat)
    case spares => exact close (j := 4) (by decide) (spares_made F).spec
    case echoPlan => exact close (j := 5) (by decide) ((echoPlan_made F).spec _ neat)
    case openKey => exact close (j := 6) (by decide) (openKey_made F).spec
    all_goals exact hx.elim
  · simp only [choose, earlyBy]
    exact Sized.out.trans (by decide +kernel)
end Cost.Range
