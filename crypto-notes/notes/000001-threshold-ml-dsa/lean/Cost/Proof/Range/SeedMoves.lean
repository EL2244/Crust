import Cost.Proof.Range.SeedSteps
/-! # Points, scores and seeds as steps on the desk -/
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
variable {F : Form} {V : View F} {K : Keying V.G} {k : ℕ} {α β : Type} {v : Val} {c c' : Code} {n m m' : ℕ}

theorem ev_coded [Data α] {E} {f : Fin n → α} (hn : n ≤ 8192) (h : ∀ i, Ev E (pair v (code i)) (f i) asCode c m) :
    Ev E v f asCode (stored n (upToBy (.num n) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst))))) (n * (m + 240) + 60) := by
  have s : n.size ≤ 14 := Nat.size_le.2 (by omega)
  refine (ev_store le_rfl (ev_table le_rfl h)).le ?_
  have := Nat.mul_le_mul_left n (show 7 * n.size + 47 + (m + 4 * n.size + 28) ≤ m + 240 by omega); rw [Nat.mul_add] at this; omega
theorem ev_tabled {E} {r : Rep α} {f : Fin n → α} (hn : n ≤ 8192) (h : ∀ i, Ev E (pair v (code i)) (f i) r c m) :
    Ev E v f (table r) (upToBy (.num n) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))) (n * (m + 90) + 30) := by
  have s : n.size ≤ 14 := Nat.size_le.2 (by omega)
  exact (ev_table le_rfl h).le (by have := Nat.mul_le_mul_left n (show m + 4 * n.size + 28 ≤ m + 90 by omega); omega)
theorem ev_loaded [Data α] {E} {f : Fin n → α} (hn : n ≤ 8192) (h : Ev E v f asCode c m) : Ev E v f (table asCode) (loaded n c) (n * 100 + m + 30) := by
  have s : n.size ≤ 14 := Nat.size_le.2 (by omega)
  exact (ev_load le_rfl h).le (by have := Nat.mul_le_mul_left n (show 4 * n.size + 41 ≤ 100 by omega); omega)
theorem ev_store_nums {E N} {x : Fin k → Fq} (hk : k ≤ N) (hK : N ≤ 2048) (h : Ev E v x (nums k) c m) :
    Ev E v x asCode (.comp (storeNums k N hk hK).code c) (m + N * 140 + 41) := (h.comp fun _ p => (storeNums k N hk hK).spec E _ _ p).le (by omega)
theorem sum_made (n k : ℕ) (hn : n ≤ 8192) (hk : k ≤ 16) : Made 200 fun c => ∀ E (u : Fin n → Fin k → Fq) w, table (nums k) u w → Ev E w (∑ i, u i) (nums k) c (n * 14000 + 3000) := by
  have := sized_num hn; have := sized_num hk
  have s : n.size ≤ 14 := Nat.size_le.2 (by omega)
  apply Exists.intro
  refine ⟨fun E u w p => ?_, ?_⟩
  · rw [show ∑ i, u i = fun j => ∑ i, u i j from funext fun j => Finset.sum_apply ..]
    have wq : wd q = 24 := by decide +kernel
    have two (j : Fin k) : Ev E (pair w (code j)) (∑ i, u i j) (sized (wd q)) _ (n * 850 + 60) :=
      Ev.le (evSum (N := n) (hn := up_num le_rfl) (h := fun i => ev_get (ev_get (rd (.comp .fst .fst) 3 p) (ev_snd (sized_le (show wd n ≤ 15 by rw [wd_eq]; omega) i.ok)))
        (ev_sf (r := sized 6) ⟨rfl, size_nat (k := 5) (j.isLt.trans_le (hk.trans (by decide)))⟩))) (by
        have := Nat.mul_le_mul_left n (show 1 + (1 + (3 + 1 + 2 * 15 + 2 + 3 + 2 * 6 + 2) + 1) + 1 + (24 + 24) + 1 + 24 + 1 + (24 + 1) * 24 + 1 + 2 * n.size + 17 ≤ 850 by omega)
        rw [wq, max_self]; omega)
    exact (ev_table hk two).le (by rw [show Nat.size 16 = 5 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ex_both {Q : Type} {R : Q → Type} {P : Port Q R} {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {_ : Fintype (A × B)} {_ : Nonempty (A × B)} {u}
    {r : Rep A} {r' : Rep B} (h : ∀ u, Ex lib 0 P u (sample (unif A)) r c m) (h' : ∀ u, Ex lib 0 P u (sample (unif B)) r' c' m') :
    Ex lib 0 P u (sample (unif (A × B))) (both r r') (.comp (.comp (.pair (.comp .snd .fst) .snd) (.pair .id c')) (.pair .id c)) (m + m' + 11) := by
  rw [unif_pair]
  refine Ex.alike (alike_bind _ _) ((ex_then (h u) fun x => Ex.alike (alike_map _ _) (Ex.mapBy (m' := 5) (h' _) fun y =>
    ⟨pair x.w y.w, 5, rfl, ⟨x.ok, y.ok⟩, le_rfl⟩)).mono (fun _ _ => id) (by omega))
variable [Roomy F]
theorem lots : F.Λ ≤ 8192 := (ranges (F := F)).2.2.2.1
theorem parties : F.N ≤ 8192 := (ranges (F := F)).2.1.trans (by decide)
theorem ev_lot {E} {b : Fin F.Λ} (h : Ev E v b asCode c m) : Ev E v b (sized 14) c m := sized_of_code h (size_lot b)
theorem ev_party {E} {b : Fin F.N} (h : Ev E v b asCode c m) : Ev E v b (sized 8) c m := sized_of_code h (size_party b)
variable (K) in
/-- On the code of (a session, a dealer): the points of its seeds, and those of its masks. -/
theorem both_made (k : ℕ) (hk : k ≤ 16) : Made 1500 fun c => ∀ J (Z : Fixed K k) (y : Fin F.U × Fin F.N), Does J (At Z) (code y)
    (each F.Λ (fun b => still (Full.own (.seed (y.1, y.2, b)))) >>= fun σ => (σ, ·) <$> still (Full.own (.mask y.1 y.2)))
    (both (table (table (nums 17))) (table (nums k))) c (F.Λ * 204000 + 204000) 0 := by
  apply Exists.intro
  refine ⟨fun J Z y => ?_, ?_⟩
  · exact ((Does.each lots (d := 0) (table_zero (nums_zero 17)) fun b => does_seed (e := (y.1, y.2, b)) (kc := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (m := 9) rfl).bind
      fun σ => (does_mask (hk.trans (by decide)) (kc := .fst) (m := 1) rfl).map fun z => ev_both (ev_sf σ.ok) (ev_snd z.ok)).le (by omega) (by omega)
  · exact Sized.out.trans (by decide +kernel)
def pointsOf (P : Fin V.G.f ↪ Party V.G) (y : (Lot V.G → Fin V.G.f → RangeKeys.Op) × (Fin V.G.f → Fin k → Fq)) : Party V.G → (Lot V.G → RangeKeys.Op) × (Fin k → Fq) :=
  fun j => if j ∈ V.C then (fun b => through P 0 (y.1 b) j, through P 0 y.2 j) else 0
variable (V) in
/-- On (the points of seeds and masks, the weights). -/
theorem points_made (k : ℕ) (hk : k ≤ 16) : Made 12500 fun c => ∀ (P : Fin V.G.f ↪ Party V.G) y u w, both (table (table (nums 17))) (table (nums k)) y u →
    table (weighed V.G.f) (wts P) w → Ev lib (pair u w) (pointsOf P y) asCode c (F.Λ * 260000000 + 250000000) := by
  have N := (ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun P y u w p p' => ?_, ?_⟩
  · have e : pointsOf P y = fun j => (fun b => if j ∈ V.C then through P 0 (y.1 b) j else 0, if j ∈ V.C then through P 0 y.2 j else 0) :=
      funext fun j => by unfold pointsOf; split_ifs <;> rfl
    rw [e]
    have one (j : Party V.G) (b : Lot V.G) : Ev lib (pair (pair (pair u w) (code j)) (code b)) (if j ∈ V.C then through P 0 (y.1 b) j else 0) asCode _ 1979700 :=
      Ev.le (ev_store_nums le_rfl (by decide) (ev_if (ev_in_C (ev_sf rfl)) (ev_through (N := 17) le_rfl (by decide) (rd (.comp .snd (.comp .fst .fst)) 5 p') (ev_sf rfl) (rd (.num 0) 1 (nums_zero 17))
        (ev_get (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 p.1) (ev_lot (ev_snd rfl)))) (rd (.num 0) 1 (nums_zero 17)))) (by decide)
    have two (j : Party V.G) : Ev lib (pair (pair u w) (code j)) (if j ∈ V.C then through P 0 y.2 j else 0) asCode _ 1865000 :=
      Ev.le (ev_store_nums hk (by decide) (ev_if (ev_in_C (ev_snd rfl)) (ev_through hk (by decide) (ev_sf p') (ev_snd rfl) (rd (.num 0) 1 (nums_zero k))
        (rd (.comp .snd (.comp .fst .fst)) 5 p.2)) (rd (.num 0) 1 (nums_zero k)))) (by decide)
    refine (ev_coded (n := F.N) parties (m := F.Λ * 1980000 + 1870000) fun j => (code_pair (ev_coded (n := F.Λ) lots (one j)) (two j)).le (by omega)).le ?_
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ N) _).trans (by omega)
  · exact Sized.out.trans (by decide +kernel)
def rowsOf (φ : Full.Weights V.G (Y V k)) : Lot V.G → Row3 k := matrix φ
def applied (φ : Full.Weights V.G (Y V k)) (x : Lot V.G → RangeKeys.Op × Dealt) : Fin k → Fq := φ x
omit [Roomy F] in
theorem applied_eq (φ : Full.Weights V.G (Y V k)) (x) : ∑ b, weigh (rowsOf φ b) (x b) = applied φ x := (apply_matrix φ x).symm
def scoresOf (P : Fin V.G.f ↪ Party V.G) (φ : Full.Weights V.G (Y V k)) (u : Lot V.G → Party V.G → Dealt) (y : (Lot V.G → Fin V.G.f → RangeKeys.Op) × (Fin V.G.f → Fin k → Fq))
    (t : (Fin k → Fq) × (Fin V.G.f → Fin k → Fq)) : Party V.G → Fin k → Fq :=
  RangeKeys.through P t.1 fun j => if P j ∈ V.C then y.2 j + applied φ fun b => (y.1 b j, u b (P j)) else t.2 j
variable (V) in
/-- On (((the points of seeds and masks, the drawn values), the weights of shares), the rows of the matrix, the points of the lots). -/
theorem inner_made (k : ℕ) (hk : k ≤ 16) (P : Fin V.G.f ↪ Party V.G) : Made 9000 fun c => ∀ φ u y t a a' w z₁ z₂, both (table (table (nums 17))) (table (nums k)) y a →
    both (nums k) (table (nums k)) t a' → table (weighed V.G.f) (wts P) w → table (row3 k) (rowsOf φ) z₁ → table asCode u z₂ →
    Ev lib (pair (pair (pair a a') w) (pair z₁ z₂)) (scoresOf P φ u y t) asCode c (F.Λ * 2460000000 + 250000000) := by
  have N := (ranges (F := F)).2.1
  have f := few (V := V)
  apply Exists.intro
  refine ⟨fun φ u y t a a' w z₁ z₂ p p' p'' hA hB => ?_, ?_⟩
  · let v' := pair (pair (pair a a') w) (pair z₁ z₂)
    have hj (j : Fin V.G.f) : sized 7 j (code j) := ⟨rfl, size_nat (k := 6) (j.isLt.trans_le (f.trans (by decide)))⟩
    have one (j : Fin V.G.f) (b : Lot V.G) : Ev lib (pair (pair (pair v' (code j)) (code (P j))) (code b)) (weigh (rowsOf φ b) (y.1 b j, u b (P j))) (nums k) _ 58202100 :=
      Ev.le (((ev_get (rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 hA) (ev_lot (ev_snd rfl))).two
        ((ev_get (ev_get (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 p.1) (ev_lot (ev_snd rfl)))
          (rd (.comp .snd (.comp .fst .fst)) 5 (hj j))).two (ev_nth N (ev_get (rd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 hB) (ev_lot (ev_snd rfl)))
            (ev_party (ev_sf rfl))))).comp fun _ ⟨_, _, e₁, q₁, _, _, e₂, q₂, q₃⟩ => by subst e₁ e₂ q₃; exact (weigh_made k hk).spec lib _ _ _ _ _ q₁ q₂) (by decide)
    have S (j : Fin V.G.f) : Ev lib (pair v' (code j)) (∑ b, weigh (rowsOf φ b) (y.1 b j, u b (P j))) (nums k) _ (F.Λ * 58220000 + 5000) :=
      Ev.le (((place_made P).spec lib v' j).keep fun x hx => hx ▸ (ev_tabled (n := F.Λ) lots (one j)).comp fun _ s => (sum_made F.Λ k lots hk).spec lib _ _ s) (by omega)
    have S' (j : Fin V.G.f) := applied_eq φ (fun b => (y.1 b j, u b (P j))) ▸ S j
    have two (j : Fin V.G.f) : Ev lib (pair v' (code j)) (if P j ∈ V.C then y.2 j + applied φ fun b => (y.1 b j, u b (P j)) else t.2 j) (nums k) _ (F.Λ * 58300000 + 40000) :=
      Ev.le (ev_if (ev_in_C ((place_made P).spec lib v' j)) ((ev_get (rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 p.2) (ev_snd (hj j))).via (S' j)
        ((add_made k hk).spec lib _ _)) (ev_get (rd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 p'.2) (ev_snd (hj j)))) (by omega)
    have last (x : Val) (hx : table (nums k) (fun j => if P j ∈ V.C then y.2 j + applied φ fun b => (y.1 b j, u b (P j)) else t.2 j) x) (l : Party V.G) :
        Ev lib (pair (pair v' x) (code l)) (scoresOf P φ u y t l) asCode _ 1860000 :=
      Ev.le (ev_store_nums hk (by decide) (ev_through hk (by decide) (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 p'') (ev_snd rfl)
        (rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 p'.1) (ev_sf hx))) (by decide)
    refine ((ev_tabled (f.trans (by decide)) two).keep fun x hx => ev_coded (n := F.N) parties (last x hx)).le ?_
    have := Nat.mul_le_mul_right (F.Λ * 58300000 + 40000 + 90) f
    omega
  · exact Sized.out.trans (by decide +kernel)
variable (V) in
/-- On ((the weights of the test, the points of the lots), (the points of seeds and masks, the drawn values), the weights of shares). -/
theorem scores_made (k : ℕ) (hk : k ≤ 16) (P : Fin V.G.f ↪ Party V.G) : Made 10200 fun c => ∀ φ u y t a a' w, both (table (table (nums 17))) (table (nums k)) y a →
    both (nums k) (table (nums k)) t a' → table (weighed V.G.f) (wts P) w →
    Ev lib (pair (pair (code (rowsOf φ)) (code u)) (pair (pair a a') w)) (scoresOf P φ u y t) asCode c (F.Λ * (2 ^ 31 + 2 ^ 29) + 2 ^ 28) := by
  apply Exists.intro
  refine ⟨fun φ u y t a a' w p p' p'' => ?_, ?_⟩
  · let v := pair (pair (code (rowsOf φ)) (code u)) (pair (pair a a') w)
    have A := (ev_loaded (E := lib) (v := v) (n := F.Λ) (f := rowsOf φ) lots (rd (.comp .fst .fst) 3 rfl)).comp fun z hz => ev_tabled (n := F.Λ) (f := rowsOf φ) lots fun b =>
      ev_code (ev_get (ev_fst hz) (ev_lot (ev_snd rfl))) ((row3_made k hk).spec lib _)
    have B := ev_loaded (E := lib) (v := v) (n := F.Λ) (f := u) lots (rd (.comp .snd .fst) 3 rfl)
    exact (((rd (x := ()) (r := fun _ z => z = pair (pair a a') w) .snd 1 rfl).two (A.two B)).comp fun _ ⟨_, _, e, e', z₁, z₂, e'', hA, hB⟩ => by
      subst e e' e''; exact (inner_made V k hk P).spec φ u y t a a' w z₁ z₂ p p' p'' hA hB).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
def sharing (P : Fin V.G.f ↪ Party V.G) (κ : Fin F.U) (l : Party V.G) (x : Party V.G → Lot V.G → Dealt × Pair × RangeKeys.Op) (d : Deal V.G) :
    StateT (Full.Shown V.G (Y V k)) (Full.Lower V.G (Y V k)) (Party V.G → Lot V.G → RangeKeys.Op) :=
  each F.N fun i => each F.Λ fun b => if i ∉ V.C ∧ d.Spare i b then Full.seedShare P (κ, i, b) l (x i b).2 else pure 0
variable (K) in
/-- On ((a session, a party), the spare lots, the deal). -/
theorem sharing_made (c : Code) : Made (c.size + 11200) fun c' => ∀ k J (Z : Fixed K k), Backs Z c → (∀ u, Z.Φ u) → ∀ κ l x d, (∀ i b, Little 24 (x i b).2.1) →
    Does J (At Z) (pair (code (κ, l)) (pair (code x) (code d))) (some <$> lift (sharing Z.P κ l x d)) asCode c' (F.N * F.Λ * 2 ^ 39 + 400000000) (F.N * F.Λ) := by
  have N := (ranges (F := F)).2.1
  have : Sized c c.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun k J Z hc hZ κ l x d hx => ?_, ?_⟩
  · let v := pair (code (κ, l)) (pair (code x) (code d))
    simp only [sharing, lift_each, apply_ite lift]
    have lot (i : Party V.G) (t t' : Val) (p : asSet (List.ofFn fun n : Fin F.ny => d.kept i n) t) (p' : table asCode (x i) t') (b : Lot V.G) :
        Does J (At Z) (pair (pair (pair v (code i)) (pair t t')) (code b)) (if i ∉ V.C ∧ d.Spare i b then lift (Full.seedShare Z.P (κ, i, b) l (x i b).2) else lift (pure 0))
          (nums 17) _ _ 1 :=
      Does.ite (evAfter (c' := .pair (.pair (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp .snd (.comp .fst .fst)))
        (.pair (.comp .fst (.comp .snd .fst)) .snd)) (k := 23) ((spare_made V).spec lib d i t b p) rfl)
        (fun _ => Does.from (r := asCode) (x := ((κ, i, b), l, (x i b).2)) (code_pair (rd (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (.pair (.comp .snd (.comp .fst .fst)) .snd)) 17 rfl)
          (code_pair (rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl) (Nilas.Core.code_snd (ev_get (rd (.comp .snd (.comp .snd .fst)) 5 p') (ev_lot (ev_snd rfl))))))
          fun _ z => z ▸ (share_made K c).spec k J Z hc hZ _ l _ (hx i b))
        fun _ => Does.le (does_pure (rd (.num 0) 1 (nums_zero 17))) (by omega) (by omega)
    have row (i : Party V.G) : Does J (At Z) (pair v (code i)) (each F.Λ fun b => if i ∉ V.C ∧ d.Spare i b then lift (Full.seedShare Z.P (κ, i, b) l (x i b).2) else lift (pure 0))
        (table (nums 17)) _ (F.Λ * (2 ^ 38 + 2 ^ 23) + 3010000) (F.Λ * 1) :=
      Does.le (Does.keep ((evAfter (c' := .pair (.comp .snd (.comp .snd .fst)) .snd) (k := 7) ((kept_made V).spec lib d i) rfl).two
        (ev_loaded lots (ev_nth (f := x) N (rd (.comp .fst (.comp .snd .fst)) 5 rfl) (ev_party (ev_snd rfl))))) fun _ ⟨t, t', e, p, p'⟩ =>
          e ▸ Does.each lots (d := 0) (nums_zero 17) (lot i t t' p p')) (by omega) le_rfl
    have out (z : Held (table (table (nums 17)) : Rep (Party V.G → Lot V.G → RangeKeys.Op))) (i : Party V.G) (b : Lot V.G) :
        Ev lib (pair (pair (pair v z.w) (code i)) (code b)) (z.a i b) asCode _ _ :=
      ev_store_nums le_rfl (by decide) (ev_get (ev_get (rd (.comp .snd (.comp .fst .fst)) 5 z.ok) (ev_party (ev_sf rfl))) (ev_lot (ev_snd rfl)))
    refine ((Does.each parties (d := 0) (table_zero (nums_zero 17)) row).map fun z => code_some (ev_coded parties fun i => ev_coded lots (out z i))).le ?_ (by rw [Nat.mul_one])
    simp only [Nat.mul_add F.N, ← Nat.mul_assoc F.N]; omega
  · exact Sized.out.trans (by norm_num [size_log]; omega)
end Cost.Range.Seeds
