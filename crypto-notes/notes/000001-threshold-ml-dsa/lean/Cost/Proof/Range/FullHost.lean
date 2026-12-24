import Cost.Proof.Range.Route
/-! # The host of the game with seeds, on true coins -/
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
open Cost.Nilas (code_pair code_some code_of_sized sized_of_code ex_bind' ex_if ex_then ex_opt ex_pure size_fn)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open Seeds (ev_coded ev_tabled ev_loaded ev_store_nums ev_lot ev_party parties Row3 row3 weigh)
variable {F : Form} {V : View F} {E : Library} {v : Val} {γ α δ β k W m m' : ℕ} {c c' : Code} {A : Type}

theorem ex_tabled {Q : Type} {R : Q → Type} {J : Port Q R} {n : ℕ} {f : Fin n → Prog Q R A} {r : Rep A} (hn : n ≤ 8192) (h : ∀ i, Ex lib 0 J (pair v (code i)) (f i) r c m) :
    Ex lib 0 J v (each n f) (table r) (times (.num n) (.num 0) (eachBody c)) (n * (m + 100) + 40) := by
  have s : n.size ≤ 14 := Nat.size_le.2 (by omega)
  exact (Ex.each (f := f) (s := fun _ => r) (hk := up_num (le_refl n)) (h := fun ⟨i, _, ok⟩ => by obtain ⟨rfl, -⟩ := ok; exact h i)).mono (fun _ _ => id)
    (by have := Nat.mul_le_mul_left n (show m + 4 * n.size + 28 ≤ m + 100 by omega); omega)
theorem ex_after {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R A} {r r' : Rep A} (h : Ex lib 0 J v p r c m) (h' : ∀ a w, r a w → Ev lib w a r' c' m') :
    Ex lib 0 J v p r' (.comp c' c) (m + m' + 1) := by
  have := ex_chain h (k := pure) fun a w u => ex_pure (h' a w u)
  rwa [bind_pure] at this
theorem rows_made (n k : ℕ) (hn : n ≤ 42) (hk : k ≤ 17) : Made 200 fun c => ∀ E (u : Fin n → Fin k → Fq), Ev E (code u) u (table (nums k)) c 80000 := by
  have := sized_num hn
  exact ⟨_, fun E u => (((ev_id (listed_code (r := asCode) (fun _ => rfl) u)).load (hn := up_num hn) (r' := nums k) fun z =>
    ev_code (ev_id z.ok) ((loadNums k 17 hk (by decide)).spec E _))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable [Roomy F]
abbrev powers (F : Form) (l : Fin F.N) (j : Fin F.G.f) : Fq := ((l.val + 1 : ℕ) : Fq) ^ (j.val + 1)
abbrev Line (F : Form) (k : ℕ) := (Fin k → Fq) × (Fin F.G.f → Fin k → Fq)
abbrev line (F : Form) (k : ℕ) : Rep (Line F k) := both (nums k) (table (nums k))
omit [Roomy F] in
theorem poly_eq (x : Line F k) (l : Fin F.N) : Full.poly (G := V.G) x l = mixed (F := F) (powers F l) x.1 x.2 :=
  funext fun i => by simp [Full.poly, mixed, Finset.sum_apply, powers]; try rfl
variable (F) in
theorem party_made : Made 300 fun c => ∀ E (l : Fin F.N), Ev E (code l) (powers F l) (table (sized (wd q))) c 101000 :=
  ⟨_, fun E l => have a : Ev E (code l) l.val (sized 8) .id 1 := ⟨_, _, rfl, ⟨rfl, party_size l⟩, le_rfl⟩
    ((inferInstance : Ev E (code l) ((l.val + 1 : ℕ) : Fq) (sized _) _ _).comp fun _ u => u.1 ▸ (powers_made (F := F)).spec E _).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
variable (F) in
theorem line_made (k : ℕ) (hk : k ≤ 17) : Made 400 fun c => ∀ E (x : Line F k), Ev E (code x) x (line F k) c 82000 :=
  ⟨_, fun E x => (ev_both (evAfter (c' := .fst) (k := 1) ((loadNums k 17 hk (by decide)).spec E x.1) rfl)
    (evAfter (c' := .snd) (k := 1) ((rows_made _ k (small (F := F)).2.2.2.2.2 hk).spec E x.2) rfl)).le (n := 82000) (by decide), Sized.out.trans (by decide +kernel)⟩
variable (F) in
/-- On (the powers of a party's point, a polynomial): its value there. -/
theorem poly_made (k : ℕ) (hk : k ≤ 17) : Made 700 fun c => ∀ E (l : Fin F.N) (x : Line F k) u w, table (sized (wd q)) (powers F l) u → line F k x w →
    Ev E (pair u w) (mixed (F := F) (powers F l) x.1 x.2) (nums k) c 2220000 := by
  have := sized_num hk
  apply Exists.intro
  refine ⟨fun E l x u w p p' => ?_, ?_⟩
  · have := up_of hk E
    exact (evAfter (c' := .pair .fst (.pair (.comp .fst .snd) (.comp .snd .snd))) (k := 9) (mix_ev (N := 17) (c := .num k) (by decide +kernel) p p'.1 p'.2) rfl).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_poly (hk : k ≤ 17) {l : Fin F.N} {x : Line F k} (h : Ev E v (powers F l) (table (sized (wd q))) c m) (h' : Ev E v x (line F k) c' m') :
    Ev E v (Full.poly (G := V.G) x l) asCode (.comp (storeNums k 17 hk (by decide)).code (.comp (poly_made F k hk).code (.pair c c'))) (m + m' + 2230000) := by
  rw [poly_eq]; exact (ev_store_nums hk (by decide) (h.via h' ((poly_made F k hk).spec E l x))).le (by omega)
abbrev J (V : View F) (k γ α δ β : ℕ) := fullPort V.G (dealing V.G F.r k) γ α δ β
variable (F) in
/-- On the code of a label: its seed with the coefficients. -/
theorem seed_made : Made 500 fun c => ∀ (V : View F) k γ α δ β (e : Label V.G), Ex lib 0 (J V k γ α δ β) (code e) (Full.read (.seed e)) (line F 17) c (β + 83000) :=
  ⟨_, fun V k γ α δ β e => (ex_after (m' := 82002) (ask_tag (.seed e) 3 (by decide) rfl (ev_id rfl) (Seeds.size_label e) (n := β) rfl) fun a w u =>
    ev_code (α := Line F 17) (ev_id (r := asCode) (u :)) ((line_made F 17 le_rfl).spec lib a)).mono (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
variable (F) in
/-- On the code of (a session, a dealer): the seeds of its lots, and its masks. -/
theorem seeds_made : Made 700 fun c => ∀ (V : View F) k γ α δ β (κ : Fin F.U) (i : Fin F.N), Ex lib 0 (J V k γ α δ β) (code (κ, i))
    (each F.Λ fun b => Full.read (.seed (κ, i, b))) (table (line F 17)) c (F.Λ * (β + 83200) + 40) :=
  ⟨_, fun V k γ α δ β κ i => (ex_tabled Seeds.lots fun b => ((seed_made F).spec V k γ α δ β (κ, i, b)).after (c' := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (k := 9) rfl).mono
    (fun _ _ => id) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _), Sized.out.trans (by decide +kernel)⟩
variable (F) in
theorem mask_made (k : ℕ) (hk : k ≤ 17) : Made 500 fun c => ∀ (V : View F) γ α δ β (κ : Fin F.U) (i : Fin F.N),
    Ex lib 0 (J V k γ α δ β) (code (κ, i)) (Full.read (.mask κ i)) (line F k) c (β + 83000) := by
  apply Exists.intro
  refine ⟨fun V γ α δ β κ i => ?_, ?_⟩
  · have one := ask_tag (G := V.G) (X := dealing V.G F.r k) (γ := γ) (α := α) (δ := δ) (β := β) (y := (κ, i)) (.mask κ i) 5 (by decide) rfl (ev_id rfl) (Seeds.size_pair (κ, i)) (n := β) rfl
    exact (ex_after (r' := line F k) one fun a w u => ev_code (α := Line F k) (ev_id (r := asCode) (u :)) ((line_made F k hk).spec lib a)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Points -/
def pointsOf (V : View F) (σ : Fin F.Λ → Line F 17) (x : Line F k) : Party V.G → (Lot V.G → Fin 17 → Fq) × (Fin k → Fq) :=
  fun j => if j ∈ V.C then (fun b => Full.poly (G := V.G) (σ b) j, Full.poly (G := V.G) x j) else 0
variable (F) in
/-- On (the corrupt set, the seeds, the masks). -/
theorem points_made (k : ℕ) (hk : k ≤ 17) : Made 3500 fun c => ∀ (V : View F) σ (x : Line F k) t u w, asSet V.C t → table (line F 17) σ u → line F k x w →
    Ev lib (pair t (pair u w)) (pointsOf V σ x) asCode c (F.Λ * 290000000 + 310000000) := by
  have N := (Seeds.ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun V σ x t u w p₁ p₂ p₃ => ?_, ?_⟩
  · have e : pointsOf V σ x = fun j => (fun b => if j ∈ V.C then Full.poly (G := V.G) (σ b) j else 0, if j ∈ V.C then Full.poly (G := V.G) x j else 0) :=
      funext fun j => by unfold pointsOf; split_ifs <;> rfl
    rw [e]
    let z := pair t (pair u w)
    have one (j : Fin F.N) (y : Val) (hy : table (sized (wd q)) (powers F j) y) (b : Fin F.Λ) : Ev lib (pair (pair (pair z (code j)) y) (code b))
        (if j ∈ V.C then Full.poly (G := V.G) (σ b) j else 0) asCode _ 2231000 :=
      Ev.le (ev_if (evMem (h := rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 p₁) (h' := ev_party (rd (.comp .snd (.comp .fst .fst)) 5 rfl)))
        (ev_poly le_rfl (ev_sf hy) (ev_get (rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 p₂) (ev_lot (ev_snd rfl))))
        (ev_store_nums le_rfl (by decide) (rd (.num 0) 1 (nums_zero 17)))) (by decide)
    have two (j : Fin F.N) (y : Val) (hy : table (sized (wd q)) (powers F j) y) : Ev lib (pair (pair z (code j)) y) (if j ∈ V.C then Full.poly (G := V.G) x j else 0) asCode _ 2231000 :=
      Ev.le (ev_if (evMem (h := rd (.comp .fst (.comp .fst .fst)) 5 p₁) (h' := ev_party (ev_sf rfl))) (ev_poly hk (ev_snd hy) (rd (.comp .snd (.comp .snd (.comp .fst .fst))) 7 p₃))
        (ev_store_nums hk (by decide) (rd (.num 0) 1 (nums_zero k)))) (by decide)
    refine (ev_coded (n := F.N) parties (m := F.Λ * 2232000 + 2340000) fun j => ((evAfter (c' := .snd) (k := 1) ((party_made F).spec lib j) rfl).keep fun y hy =>
      code_pair (ev_coded (n := F.Λ) Seeds.lots (one j y hy)) (two j y hy)).le (by omega)).le ?_
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ N) _).trans (by omega)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Scores -/
/-- The seed, opening and vector of a lot at place 0 of its polynomial, or their coefficient `j`. -/
def holding (σ : Line F 17) (x : Coins V.G) : Option (Fin F.G.f) → (Fin 17 → Fq) × Dealt | none => (σ.1, x.op, modq x.x.1) | some j => (σ.2 j, x.coef j)
def scored (φ : Full.Weights V.G (dealing V.G F.r k)) (σ : Fin F.Λ → Line F 17) (x : Fin F.Λ → Coins V.G) (y : Line F k) : Line F k :=
  (y.1 + ∑ b, weigh (Seeds.rowsOf φ b) (holding (σ b) (x b) none), fun j => y.2 j + ∑ b, weigh (Seeds.rowsOf φ b) (holding (σ b) (x b) (some j)))
omit [Roomy F] in
theorem scored_eq (φ : Full.Weights V.G (dealing V.G F.r k)) (σ x) (y : Line F k) (l : Fin F.N) :
    Full.poly (G := V.G) (scored φ σ x y) l = Full.poly (G := V.G) y l + Seeds.applied φ fun b => (Full.poly (G := V.G) (σ b) l, (x b).share l) := by
  have e : (fun b => (Full.poly (G := V.G) (σ b) l, (x b).share l)) = (fun b => holding (σ b) (x b) none) + ∑ j : Fin F.G.f, powers F l j • fun b => holding (σ b) (x b) (some j) := by
    funext b
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, holding]
    exact Prod.ext (by simp [Full.poly, Prod.fst_sum, powers]; try rfl) (by simp [Coins.share, Prod.snd_sum, powers]; try rfl)
  simp only [scored, Seeds.applied_eq, Seeds.applied]
  rw [e, map_add, map_sum]
  simp only [Full.poly, map_smul]
  have all (a b : Fin k → Fq) (p : Fin F.G.f → Fq) (u u' : Fin F.G.f → Fin k → Fq) : a + b + ∑ j, p j • (u j + u' j) = a + ∑ j, p j • u j + (b + ∑ j, p j • u' j) := by
    simp only [smul_add, sum_add_distrib]; exact add_add_add_comm ..
  exact all _ _ (powers F l) _ _
variable (F) in
/-- On ((the rows of the matrix, the seeds, the coins), the masks). -/
theorem scored_made (k : ℕ) (hk : k ≤ 16) : Made 5000 fun c => ∀ (V : View F) (φ : Full.Weights V.G (dealing V.G F.r k)) σ x y z₁ z₂ z₃ w, table (row3 k) (Seeds.rowsOf φ) z₁ →
    table (line F 17) σ z₂ → table coin x z₃ → line F k y w → Ev lib (pair (pair z₁ (pair z₂ z₃)) w) (scored φ σ x y) (line F k) c (F.Λ * 2520000000 + 2000000) := by
  have f := (small (F := F)).2.2.2.2.2
  apply Exists.intro
  refine ⟨fun V φ σ x y z₁ z₂ z₃ w p₁ p₂ p₃ p₄ => ?_, ?_⟩
  · let z := pair (pair z₁ (pair z₂ z₃)) w
    have mix {v c₁ c₂ c₃ n₁ n₂ n₃} {u : Row3 k} {s : Fin 17 → Fq} {d : Dealt} (h₁ : Ev lib v u (row3 k) c₁ n₁) (h₂ : Ev lib v s (nums 17) c₂ n₂) (h₃ : Ev lib v d dealt c₃ n₃) :
        Ev lib v (weigh u (s, d)) (nums k) _ (n₁ + n₂ + n₃ + 58400010) := ((h₁.two (h₂.two (h₃.comp (storeDealt.spec lib _)))).comp fun _ ⟨_, _, e₁, q₁, _, _, e₂, q₂, q₃⟩ => by
          subst e₁ e₂ q₃; exact (Seeds.weigh_made k hk).spec lib _ _ _ _ _ q₁ q₂).le (by omega)
    have zero (b : Fin F.Λ) : Ev lib (pair z (code b)) (weigh (Seeds.rowsOf φ b) (holding (σ b) (x b) none)) (nums k) _ 58401000 :=
      Ev.le (mix (ev_get (rd (.comp .fst (.comp .fst .fst)) 5 p₁) (ev_lot (ev_snd rfl)))
        ((ev_get (rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 p₂) (ev_lot (ev_snd rfl))).comp fun _ u => rd .fst 1 u.1)
        ((ev_get (rd (.comp .snd (.comp .snd (.comp .fst .fst))) 7 p₃) (ev_lot (ev_snd rfl))).comp fun _ u =>
          ev_both (rd (.comp .fst .snd) 3 u.2.1) (rd (.comp .fst (.comp .snd .snd)) 5 u.2.2.1))) (by decide)
    have hj (j : Fin F.G.f) : sized 7 j (code j) := ⟨rfl, Nilas.size_nat (k := 6) (j.isLt.trans_le (f.trans (by decide)))⟩
    have one (j : Fin F.G.f) (b : Fin F.Λ) : Ev lib (pair (pair z (code j)) (code b)) (weigh (Seeds.rowsOf φ b) (holding (σ b) (x b) (some j))) (nums k) _ 58401000 :=
      Ev.le (mix (ev_get (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 p₁) (ev_lot (ev_snd rfl)))
        (ev_get ((ev_get (rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 p₂) (ev_lot (ev_snd rfl))).comp fun _ u => rd .snd 1 u.2) (ev_sf (hj j)))
        (ev_get ((ev_get (rd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 p₃) (ev_lot (ev_snd rfl))).comp fun _ u => rd (.comp .snd (.comp .snd .snd)) 5 u.2.2.2)
          (ev_sf (hj j)))) (by decide)
    have a := (rd (E := lib) (v := z) (.comp .fst .snd) 3 p₄.1).via ((ev_tabled (n := F.Λ) Seeds.lots zero).comp fun _ s => (Seeds.sum_made F.Λ k Seeds.lots hk).spec lib _ _ s)
      ((Seeds.add_made k hk).spec lib _ _)
    have d (j : Fin F.G.f) := (ev_get (rd (E := lib) (v := pair z (code j)) (.comp .snd (.comp .snd .fst)) 5 p₄.2) (ev_snd (hj j))).via
      ((ev_tabled (n := F.Λ) Seeds.lots (one j)).comp fun _ s => (Seeds.sum_made F.Λ k Seeds.lots hk).spec lib _ _ s) ((Seeds.add_made k hk).spec lib _ _)
    refine (ev_both a (ev_tabled (f.trans (by decide)) (m := F.Λ * 58420000 + 24000) fun j => (d j).le (by omega))).le ?_
    have := Nat.mul_le_mul_right (F.Λ * 58420000 + 24000 + 90) f
    omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range.Lists
