import Cost.Proof.Range.SeedActs
/-! # Sizes, constants and the weights of scores -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
variable {F : Form} {G : Setting} {α β : Type} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n k : ℕ}

theorem ev_if {p : Prop} {_ : Decidable p} {x x' : α} {r : Rep α} (h : Ev E v p (sized b) c m) (h' : Ev E v x r c' m') (h'' : Ev E v x' r c'' m'') :
    Ev E v (if p then x else x') r (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (fun _ => test_zero) (fun hp => h'.as fun _ e => by rw [if_pos hp]; exact e) fun hp => h''.as fun _ e => by rw [if_neg hp]; exact e
theorem op_size (x : Fin 17 → Fq) : (code x).size ≤ 426 := (Small.out x).trans (by decide +kernel)
theorem nums_size (x : Fin k → Fq) : (code x).size ≤ k * 25 + 1 := size_fn fun _ => (Small.out _).trans (by decide +kernel)
theorem table_zero {r : Rep β} [Data α] [Zero β] (h : r 0 (num 0)) : table r (0 : α → β) (num 0) := fun _ => (get_zero _).symm ▸ h
/-- The Lagrange weights of the point 0 and of the parties in `P`, at each party. -/
def wts (P : Fin G.f ↪ Party G) (l : Party G) : Fq × (Fin G.f → Fq) :=
  let w (o : Option (Fin G.f)) := ∏ o' ∈ univ.erase o, (((l.val + 1 : ℕ) : Fq) - node P o') / (node P o - node P o')
  (w none, fun k => w (some k))
theorem through_wts {M : Type} [AddCommGroup M] [Module Fq M] (P : Fin G.f ↪ Party G) (x : M) (u : Fin G.f → M) (l) :
    RangeKeys.through P x u l = (wts P l).1 • x + ∑ k, (wts P l).2 k • u k := by
  rw [RangeKeys.through, Fintype.sum_option]; rfl
/-- On (numbers, a table of rows): the sum of the rows with these numbers as weights. -/
theorem dot_made (n N k : ℕ) (hn : n ≤ N) (hN : N ≤ 2048) (hk : k ≤ 16) : Made 300 fun c => ∀ E (x : Fin n → Fq) (u : Fin n → Fin k → Fq) w₁ w₂,
    nums n x w₁ → table (nums k) u w₂ → Ev E (pair w₁ w₂) (∑ i, x i • u i) (nums k) c (N * 44000 + 3000) := by
  have := sized_num (hn.trans hN); have := sized_num hk
  have s : N.size ≤ 12 := Nat.size_le.2 (by omega)
  apply Exists.intro
  refine ⟨fun E x u w₁ w₂ p₁ p₂ => ?_, ?_⟩
  · have e : ∑ i, x i • u i = fun j => ∑ i, x i * u i j := funext fun j => by simp [Finset.sum_apply]
    rw [e]
    have one (j : Fin k) (i : Held (sized (wd N) : Rep (Fin n))) : Ev E (pair (pair (pair w₁ w₂) (code j)) i.w) (x i.a * u i.a j) (sized 24) _ 1900 :=
      have hi : sized 13 i.a i.w := sized_le (by rw [wd_eq]; omega) i.ok
      have hj : sized 6 j (code j) := ⟨rfl, size_nat (k := 5) (by omega)⟩
      ((ev_both (ev_at (rd (E := E) (v := pair (pair (pair w₁ w₂) (code j)) i.w) (.comp .fst (.comp .fst .fst)) 5 p₁) (ev_snd hi))
        (ev_at (ev_at (rd (.comp .snd (.comp .fst .fst)) 5 p₂) (ev_snd hi)) (ev_sf hj))).once
        (f := fun y : Fq × Fq => y.1 * y.2) fun _ => inferInstance).mono (fun _ p => ⟨p.1, p.1 ▸ (Small.out (α := Fq) _).trans (by decide +kernel)⟩)
        (by decide +kernel)
    have wq : wd q = 24 := by decide +kernel
    have two (j : Fin k) : Ev E (pair (pair w₁ w₂) (code j)) (∑ i, x i * u i j) (sized (wd q)) _ (N * 2700 + 60) :=
      (evSum (N := N) (hn := up_num hn) (h := one j)).le (by
        have := Nat.mul_le_mul_left N (show 1 + (1 + 1900 + 1) + 1 + (24 + 24) + 1 + 24 + 1 + (24 + 1) * 24 + 1 + 2 * N.size + 17 ≤ 2700 by omega)
        rw [wq, max_self]; omega)
    exact (ev_table hk two).le (by rw [show Nat.size 16 = 5 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem add_made (k : ℕ) (hk : k ≤ 16) : Made 100 fun c => ∀ E (x y : Fin k → Fq) w₁ w₂, nums k x w₁ → nums k y w₂ → Ev E (pair w₁ w₂) (x + y) (nums k) c 20000 := by
  have := sized_num hk
  apply Exists.intro
  refine ⟨fun E x y w₁ w₂ p₁ p₂ => ?_, ?_⟩
  · exact (ev_table (r := sized (wd q)) (f := x + y) hk (m := 1000) fun j => by
      have hj : sized 6 j (code j) := ⟨rfl, size_nat (k := 5) (by omega)⟩
      exact ((ev_both (ev_at (rd (E := E) (v := pair (pair w₁ w₂) (code j)) (.comp .fst .fst) 3 p₁) (ev_snd hj)) (ev_at (rd (.comp .snd .fst) 3 p₂) (ev_snd hj))).once
        (f := fun y : Fq × Fq => y.1 + y.2) fun _ => inferInstance).mono (fun _ p => ⟨p.1, p.1 ▸ Small.out (α := Fq) _⟩) (by decide +kernel)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem rows_made (n N k : ℕ) (hn : n ≤ N) (hN : N ≤ 2048) (hk : k ≤ 16) : Made 200 fun c => ∀ E (u : Fin n → Fin k → Fq), Ev E (code u) u (table (nums k)) c (N * 1600 + 40) := by
  have := sized_num (hn.trans hN)
  have s : N.size ≤ 12 := Nat.size_le.2 (by omega)
  refine ⟨_, fun E u => (((ev_id (listed_code (r := asCode) (fun _ => rfl) u)).load (hn := up_num hn) (r' := nums k) fun z =>
    ev_code (ev_id z.ok) ((loadNums k 16 hk (by decide)).spec E _))).le ?_, Sized.out.trans (by decide +kernel)⟩
  have := Nat.mul_le_mul_left N (show 1 + (16 * 90 + 40) + 1 + 2 * N.size + 23 + 2 * N.size + 17 ≤ 1600 by omega); omega
abbrev Row3 (k : ℕ) := (Fin 17 → Fin k → Fq) × (Fin 17 → Fin k → Fq) × (Fin (5 * 256) → Fin k → Fq)
abbrev row3 (k : ℕ) : Rep (Row3 k) := both (table (nums k)) (both (table (nums k)) (table (nums k)))
theorem row3_made (k : ℕ) (hk : k ≤ 16) : Made 700 fun c => ∀ E (u : Row3 k), Ev E (code u) u (row3 k) c 2200000 :=
  ⟨_, fun E u => Ev.le (ev_both (evAfter (c' := .fst) (k := 1) ((rows_made 17 17 k le_rfl (by decide) hk).spec E u.1) rfl) (ev_both
    (evAfter (c' := .comp .fst .snd) (k := 3) ((rows_made 17 17 k le_rfl (by decide) hk).spec E u.2.1) rfl)
    (evAfter (c' := .comp .snd .snd) (k := 3) ((rows_made (5 * 256) 1280 k le_rfl (by decide) hk).spec E u.2.2) rfl))) (by decide), Sized.out.trans (by decide +kernel)⟩
/-- The mask that a row of the matrix gives a seed, an opening and a vector. -/
def weigh (u : Row3 k) (x : (Fin 17 → Fq) × Dealt) : Fin k → Fq := ∑ i, x.1 i • u.1 i + (∑ i, x.2.1 i • u.2.1 i + ∑ i, x.2.2 i • u.2.2 i)
theorem apply_matrix {X : Full.Dealing G} (φ : Full.Weights G X) (x : Lot G → (Fin 17 → Fq) × Dealt) : φ x = ∑ b, weigh (matrix φ b) (x b) := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine sum_congr rfl fun b _ => ?_
  have e : x b = ∑ i, (x b).1 i • ((Pi.single i 1, 0) : (Fin 17 → Fq) × Dealt) + (∑ i, (x b).2.1 i • ((0, Pi.single i 1, 0) : (Fin 17 → Fq) × Dealt) +
      ∑ i, (x b).2.2 i • ((0, 0, Pi.single i 1) : (Fin 17 → Fq) × Dealt)) := by
    have one {n : ℕ} (y : Fin n → Fq) : ∑ i, y i • (Pi.single i 1 : Fin n → Fq) = y := by
      conv_rhs => rw [← Finset.univ_sum_single y]
      exact sum_congr rfl fun i _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum, Prod.snd_sum, one]
  have s (y : (Fin 17 → Fq) × Dealt) : φ (Pi.single b y) = (φ ∘ₗ LinearMap.single Fq (fun _ : Lot G => (Fin 17 → Fq) × Dealt) b) y := rfl
  rw [s, e, map_add, map_add, map_sum, map_sum, map_sum]
  simp only [map_smul]
  rw [← e]; rfl
/-- On (a row of the matrix, a seed, the code of an opening and a vector). -/
theorem weigh_made (k : ℕ) (hk : k ≤ 16) : Made 1500 fun c => ∀ E (u : Row3 k) (σ : Fin 17 → Fq) (y : Dealt) w₁ w₂, row3 k u w₁ → nums 17 σ w₂ →
    Ev E (pair w₁ (pair w₂ (code y))) (weigh u (σ, y)) (nums k) c 58200000 := by
  apply Exists.intro
  refine ⟨fun E u σ y w₁ w₂ p₁ p₂ => ?_, ?_⟩
  · let v := pair w₁ (pair w₂ (code y))
    have a := (rd (E := E) (v := v) (.comp .fst .snd) 3 p₂).via (rd (.comp .fst .fst) 3 p₁.1) ((dot_made 17 17 k le_rfl (by decide) hk).spec E _ _)
    have b := (evAfter (v := v) (c' := .comp .fst (.comp .snd .snd)) (k := 5) ((loadNums 17 17 le_rfl (by decide)).spec E y.1) rfl).via
      (rd (.comp .fst (.comp .snd .fst)) 5 p₁.2.1) ((dot_made 17 17 k le_rfl (by decide) hk).spec E _ _)
    have d := (evAfter (v := v) (c' := .comp .snd (.comp .snd .snd)) (k := 5) ((loadNums (5 * 256) 1280 le_rfl (by decide)).spec E y.2) rfl).via
      (rd (.comp .snd (.comp .snd .fst)) 5 p₁.2.2) ((dot_made (5 * 256) 1280 k le_rfl (by decide) hk).spec E _ _)
    exact (a.via (b.via d ((add_made k hk).spec E _ _)) ((add_made k hk).spec E _ _)).le (by decide)
  · exact Sized.out.trans (by decide +kernel)

variable [h : Roomy F] {V : View F}
include h
theorem ranges : 1 ≤ F.N ∧ F.N ≤ 128 ∧ F.U ≤ 2 ^ 512 ∧ F.Λ ≤ 8192 ∧ F.ny < 8192 ∧ (F.N - 1) / 3 ≤ 42 := by
  obtain ⟨-, a, b, c, -, d, -, f, -⟩ := h.out
  exact ⟨a, b, c, d, f, by omega⟩
theorem few : V.G.f ≤ 42 := (ranges (F := F)).2.2.2.2.2
theorem size_party (i : Fin F.N) : (code i).size ≤ 8 := size_nat (k := 7) (i.isLt.trans_le ranges.2.1)
theorem size_lot (i : Fin F.Λ) : (code i).size ≤ 14 := size_nat (k := 13) (i.isLt.trans_le ranges.2.2.2.1)
theorem size_session (κ : Fin F.U) : (code κ).size ≤ 513 := size_nat (k := 512) (κ.isLt.trans_le ranges.2.2.1)
theorem size_pair (e : Fin F.U × Fin F.N) : (code e).size ≤ 522 := by
  have := size_session e.1; have := size_party e.2; change (code e.1).size + (code e.2).size + 1 ≤ _; omega
theorem size_label (e : Label V.G) : (code e).size ≤ 537 := by
  have := size_session e.1; have := size_party e.2.1; have := size_lot e.2.2
  change (code e.1).size + ((code e.2.1).size + (code e.2.2).size + 1) + 1 ≤ _; omega
instance (priority := 1100) : Sized (.num F.N) 9 := sized_num' (ranges.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.Λ) 15 := sized_num' (ranges.2.2.2.1.trans_lt (by decide))
instance (priority := 1100) : Sized (.num F.ny) 15 := sized_num' (ranges.2.2.2.2.1.trans (by decide))
instance (priority := 1100) : Sized (.num (F.ny + 1)) 15 := sized_num' (by have := (ranges (F := F)).2.2.2.2.1; omega)
instance (priority := 1100) : Sized (.num V.G.f) 7 := sized_num' ((few (V := V)).trans_lt (by decide))
theorem set_made (C : Finset (Fin F.N)) : Made 5000 fun c => ∀ E v, Ev E v C asSet c 5000 := by
  have n := (ranges (F := F)).2.1
  have s := settled_spec (C.map Fin.valEmbedding) 127
  rw [wd_eq] at s
  refine ⟨settledCode (C.map Fin.valEmbedding) 127, fun E v => ⟨_, _, run_quote E v _, fun i => (s.1 i.val).trans (congrArg code (propext ?_)),
    s.2.trans (by norm_num [size_log])⟩, (size_quote _).trans_le (s.2.trans (by norm_num [size_log]))⟩
  have := i.isLt
  simp [Fin.val_inj]; omega
theorem ev_in_C {l : Party V.G} (h' : Ev E v l asCode c m) : Ev E v (l ∈ V.C) (sized 2) (ap .get (set_made V.C).code c) (m + 5020) :=
  (evMem (h := (set_made V.C).spec E v) (h' := sized_of_code h' (size_party l))).le (by omega)
theorem wts_made (P : Fin V.G.f ↪ Party V.G) : Made 150000 fun c => ∀ v, Ev lib v (wts P) (table (weighed V.G.f)) c 1000000 := by
  have hN := (ranges (F := F)).2.1
  have s : (code (wts P)).size ≤ 140000 := (size_fn (b := 1080) fun l => by
    have a : (code (wts P l).1).size ≤ 24 := (Small.out _).trans (by decide +kernel)
    have b := nums_size (wts P l).2
    have := few (V := V)
    change (code (wts P l).1).size + (code (wts P l).2).size + 1 ≤ _; omega).trans (by change F.N * _ + 1 ≤ _; omega)
  have : Sized (quote (code (wts P))) 140000 := ⟨(size_quote _).trans_le s⟩
  refine ⟨_, fun v => (((⟨_, _, run_quote lib v (code (wts P)), listed_code (r := asCode) (fun _ => rfl) _, s⟩ :
    Ev lib v (wts P) (Cost.listed asCode) _ 140000).load (hn := up_of hN _ _) (r' := weighed V.G.f) fun z =>
      ev_both (sized_of_code (Nilas.Core.code_fst (ev_id z.ok)) (Small.out _)) (ev_code (Nilas.Core.code_snd (ev_id z.ok)) ((loadNums _ 42 few (by decide)).spec lib _)))).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem place_made (P : Fin V.G.f ↪ Party V.G) : Made 500 fun c => ∀ E v (j : Fin V.G.f), Ev E (pair v (code j)) (P j) asCode c 1100 := by
  have s : (code (P : _ → _)).size ≤ 400 := (size_fn fun i => size_party (P i)).trans (by have := few (V := V); omega)
  have : Sized (quote (code (P : _ → _))) 400 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E v j => (ev_nth (f := P) (N := 42) few (⟨_, _, run_quote E _ (code (P : _ → _)), rfl, s⟩ : Ev E _ _ asCode _ 400)
    (rd (r := sized 7) .snd 1 ⟨rfl, size_nat (k := 6) (j.isLt.trans_le (few.trans (by decide)))⟩)).le (by decide), Sized.out.trans (by decide +kernel)⟩
variable (V) in
/-- On (the code of a deal, the code of a dealer): the set of its kept lots. -/
theorem kept_made : Made 400 fun c => ∀ E (d : Deal V.G) (i : Party V.G), Ev E (pair (code d) (code i)) (List.ofFn fun n : Fin F.ny => d.kept i n) asSet c 3000000 := by
  obtain ⟨-, N, -, -, y, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun E d i => ?_, ?_⟩
  · have row := ev_nth (E := E) (v := pair (code d) (code i)) (f := listed d) (i := i) N (rd (.comp .snd (.comp .snd (.comp .snd .fst))) 7 rfl)
      (rd (r := sized 8) .snd 1 ⟨rfl, size_party i⟩)
    have t := (ev_load (N := 8192) y row).as (e' := fun n : Fin F.ny => d.kept i n) (r' := table (sized 14)) fun _ u n => ⟨u n.castSucc, u n.castSucc ▸ size_lot _⟩
    exact ((t.unload (hn := up_num (N := 8192) y.le)).as fun _ g => many_spine g y.le).members.le (by norm_num [size_log])
  · exact Sized.out.trans (by decide +kernel)
variable (V) in
/-- On ((the code of a deal, the dealer), the set of its kept lots, a lot). -/
theorem spare_made : Made 5300 fun c => ∀ E (d : Deal V.G) (i : Party V.G) t (b : Lot V.G), asSet (List.ofFn fun n : Fin F.ny => d.kept i n) t →
    Ev E (pair (pair (code d) (code i)) (pair t (code b))) (i ∉ V.C ∧ d.Spare i b) (sized 2) c 10000 := by
  have N := (ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun E d i t b ht => ?_, ?_⟩
  · let v := pair (pair (code d) (code i)) (pair t (code b))
    have hi : Ev E v i (sized 8) _ _ := rd (.comp .snd .fst) 3 ⟨rfl, size_party i⟩
    have hb : Ev E v b (sized 14) _ _ := rd (.comp .snd .snd) 3 ⟨rfl, size_lot b⟩
    have kept := (ev_not (evMem (h := rd (.comp .fst .snd) 3 ht) (h' := hb))).test (p' := ∀ n < F.ny, b ≠ d.kept i n) (by
      simp only [List.mem_ofFn, not_exists]
      exact ⟨fun u n hn e => u ⟨n, hn⟩ e.symm, fun u n e => u n n.isLt e.symm⟩)
    have cnt : Ev E v (i ∈ d.counted) (sized 2) _ _ := (ev_nth (f := fun j => decide (j ∈ d.counted)) N (rd (.comp .fst (.comp .fst .fst)) 5 rfl) hi).as fun _ u =>
      ⟨u.trans ((code_bool _).trans (by simp)), u ▸ Small.out _⟩
    have key := sized_of_code (ev_nth (f := d.key) N (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 rfl) hi) (size_lot _)
    exact (ev_and (ev_not (ev_in_C (code_of_sized hi))) (ev_and cnt (ev_and (ev_not (ev_same (p := b = d.key i) hb key ⟨code_inj, congrArg _⟩)) kept))).le (by decide)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range.Seeds
