import Faest.QProof.IcmMuA1
import Faest.QProof.IcmResample
/-! Relations between two ways to continue that survive each step of a program. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal MuA
variable {κ n d : Nat}

def Lip (F : QState d → Rat) : Prop := ∀ t ψ χ,
  4 * t * F ψ + 2 * t * qnorm χ ≤ 4 * t * F χ + 2 * t * qnorm ψ + 2 * t * t * (qnorm ψ + qnorm χ) + qnorm (qsub ψ χ)

abbrev Rel (κ n d : Nat) := Nat → Nat → Rec κ n → Cont κ n d → Cont κ n d → Prop

/-- `Q j p`: there remain `j` calls and `p` cipher calls in superposition. -/
structure Steps (b ρ : Nat) (K : Rat) (Q : Rel κ n d) : Prop where
  refl : ∀ j p R {F}, (∀ E ψ, 0 ≤ F E ψ) → Q j p R F F
  map : ∀ {j p R F G} {g : QState d → QState d}, Q j p R F G → (∀ ψ, qnorm (g ψ) ≤ qnorm ψ) →
    (∀ ψ χ, qnorm (qsub (g ψ) (g χ)) ≤ qnorm (qsub ψ χ)) → Q j p R (fun E ψ => F E (g ψ)) fun E ψ => G E (g ψ)
  cut : ∀ {j p R F G F' G'}, Q j p R F G → Q j p R F' G' → ∀ f, Q j p R
    (fun E ψ => F E (cut f true ψ) + F' E (cut f false ψ)) fun E ψ => G E (cut f true ψ) + G' E (cut f false ψ)
  super : ∀ {j p R F G}, Q j p R F G → ∀ u : SuperQ κ n d,
    Q j (p + 1) R (fun E ψ => F E (sup u E.answer ψ)) fun E ψ => G E (sup u E.answer ψ)
  avg : ∀ {j p R i} {F G : Fin (i + 1) → Cont κ n d}, (∀ i, Q j p R (F i) (G i)) →
    Q j p R (fun E ψ => avg fun i => F i E ψ) fun E ψ => avg fun i => G i E ψ
  one : ∀ {j p R} (c : CipherQ κ n) {F G : BitVec n → Cont κ n d}, (∀ r E, F r E (fun _ => 0) = 0) →
    (∀ r E, G r E (fun _ => 0) = 0) → (∀ r, Q j p (point c r :: R) (F r) (G r)) →
    Q j p R (fun E => F (E.answer c) E) fun E => G (E.answer c) E
  call : ∀ {j p R} {Ω : Type} (μ : Prog Sig.empty Ω) (l : Ω → List (Triple κ n)) {F G : Ω → Cont κ n d},
    (∀ ω E, QF (F ω E) ∧ Lip (F ω E)) → (∀ ω E, QF (G ω E)) →
    All (fun ω => (l ω).length ≤ b ∧ Q j p R (F ω) (G ω)) μ → R.length ≤ ρ →
    (∀ (i : Nat) T, μ.expect (fun ω => ind ((l ω)[i]? = some T)) ≤ K / (2 ^ κ * 2 ^ n * 2 ^ n)) →
    Q (j + 1) p R (fun E ψ => μ.expect fun ω => F ω E ψ) fun E ψ => μ.expect fun ω => G ω ((l ω).foldl Cipher.swapIn E) ψ

variable {b ρ : Nat} {K : Rat} {Q : Rel κ n d} {j p : Nat} {R : Rec κ n}

theorem Steps.list (S : Steps b ρ K Q) (k : BitVec κ) (xs : List (BitVec n)) {F G : List (BitVec n) → Cont κ n d}
    (zF : ∀ r E, F r E (fun _ => 0) = 0) (zG : ∀ r E, G r E (fun _ => 0) = 0)
    (h : ∀ r R', R'.length = R.length + xs.length → Q j p R' (F r) (G r)) :
    Q j p R (fun E => F (xs.map (E.enc k)) E) fun E => G (xs.map (E.enc k)) E := by
  induction xs generalizing R F G with
  | nil => exact h [] R rfl
  | cons x xs ih =>
    exact S.one ⟨true, k, x⟩ (F := fun r E => F (r :: xs.map (E.enc k)) E) (G := fun r E => G (r :: xs.map (E.enc k)) E)
      (fun _ _ => zF _ _) (fun _ _ => zG _ _) fun r =>
        ih (F := fun l => F (r :: l)) (G := fun l => G (r :: l)) (fun _ _ => zF _ _) (fun _ _ => zG _ _)
          fun l R' e => h _ R' (by simp only [List.length_cons] at e ⊢; omega)

theorem Steps.lists (S : Steps b ρ K Q) {τ : Type} (cs : List (BitVec κ × List (BitVec n) × τ))
    {F G : List (List (BitVec n)) → Cont κ n d}
    (zF : ∀ r E, F r E (fun _ => 0) = 0) (zG : ∀ r E, G r E (fun _ => 0) = 0)
    (h : ∀ r R', R'.length = R.length + (cs.map (·.2.1)).flatten.length → Q j p R' (F r) (G r)) :
    Q j p R (fun E => F (cs.map fun a => a.2.1.map (E.enc a.1)) E) fun E => G (cs.map fun a => a.2.1.map (E.enc a.1)) E := by
  induction cs generalizing R F G with
  | nil => exact h [] R rfl
  | cons a ks ih =>
    simp only [List.map_cons]
    refine S.list a.1 a.2.1 (F := fun r E => F (r :: ks.map fun a => a.2.1.map (E.enc a.1)) E)
      (G := fun r E => G (r :: ks.map fun a => a.2.1.map (E.enc a.1)) E) (fun r E => zF _ E) (fun r E => zG _ E) ?_
    intro r R1 e1
    exact ih (R := R1) (F := fun l => F (r :: l)) (G := fun l => G (r :: l)) (fun l E => zF (r :: l) E)
      (fun l E => zG (r :: l) E) fun l R' e => h (r :: l) R' (by
        rw [List.map_cons, List.flatten_cons, List.length_append, e, e1, Nat.add_assoc])

def eps (κ n : Nat) : Rat := 8 / (2 ^ κ * 2 ^ n)
def hit (κ n b ρ : Nat) (K : Rat) : Rat := b * (2 * K * ρ / (2 ^ κ * 2 ^ n))

theorem two_pos : (0 : Rat) < 2 ^ κ * 2 ^ n := Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))
theorem eps_nn : 0 ≤ eps κ n := Rat.le_of_lt (div_pos' (by decide) two_pos)
theorem cast_nn (a : Nat) : (0 : Rat) ≤ a := Rat.natCast_nonneg
theorem hit_nn (hK : 0 ≤ K) : 0 ≤ hit κ n b ρ K := by
  unfold hit; rw [Rat.div_def]
  exact mul_nn (cast_nn _) (mul_nn (mul_nn (mul_nn (by decide) hK) (cast_nn _)) (Rat.le_of_lt (Rat.inv_pos.2 two_pos)))

theorem steps_good (hK : 0 ≤ K) : Steps (κ := κ) (n := n) (d := d) b ρ K fun j p =>
    Good (j * hit κ n b ρ K) (j * (j * (b * b * K))) (j * (j * (b * b * K) * p * eps κ n)) := by
  have β : (0 : Rat) ≤ b * b * K := mul_nn (mul_nn (cast_nn _) (cast_nn _)) hK
  have a (j : Nat) := mul_nn (cast_nn j) (hit_nn (κ := κ) (n := n) (b := b) (ρ := ρ) hK)
  have x (j : Nat) := mul_nn (cast_nn j) β
  have y (j p : Nat) := mul_nn (mul_nn (x j) (cast_nn p)) (eps_nn (κ := κ) (n := n))
  refine ⟨fun j p R F h => .refl h (a j) (mul_nn (cast_nn j) (x j)) (mul_nn (cast_nn j) (y j p)),
    fun h => h.map (a _) (mul_nn (cast_nn _) (x _)) (mul_nn (cast_nn _) (y _ _)), fun h h' => h.cut h',
    fun {j p} _ _ _ h u => (h.super (mul_nn (cast_nn _) (x _)) u).mono Rat.le_refl Rat.le_refl ?_, fun h => .avg h,
    fun c _ _ => .one c (mul_nn (cast_nn _) (x _)), fun {j p R Ω} μ l F G hF hG h hR hp =>
      (Good.call μ l (fun ω E => (hF ω E).1) (fun ω E => (hG ω E).nonneg) (a j) (x j) (y j p) hK h hR hp).mono ?_ ?_ ?_⟩
  · unfold eps; push_cast; grind
  · unfold hit; push_cast; grind
  · push_cast; grind
  · refine mul_le_l ?_ (cast_nn _)
    have := mul_nn (mul_nn β (cast_nn p)) (eps_nn (κ := κ) (n := n))
    push_cast; grind

def Lin (A X : Rat) (R : Rec κ n) (F G : Cont κ n d) : Prop := ∀ Φ : CState κ n d,
  icm (fun E => F E (Φ E)) ≤ icm (fun E => G E (Φ E)) + X * pot R Φ + A * nn Φ

variable {A X : Rat}

theorem Lin.refl {F : Cont κ n d} (a : 0 ≤ A) (x : 0 ≤ X) : Lin A X R F F := fun Φ => by
  have := mul_nn a (MuA.nn_nonneg Φ)
  have := mul_nn x (pot_nonneg (R := R) (Ψ := Φ))
  grind

theorem Lin.map {F G : Cont κ n d} (h : Lin A X R F G) (a : 0 ≤ A) (x : 0 ≤ X) {g : QState d → QState d}
    (h1 : ∀ ψ, qnorm (g ψ) ≤ qnorm ψ) (h2 : ∀ ψ χ, qnorm (qsub (g ψ) (g χ)) ≤ qnorm (qsub ψ χ)) :
    Lin A X R (fun E ψ => F E (g ψ)) fun E ψ => G E (g ψ) := fun Φ => by
  have e : nn (fun E => g (Φ E)) ≤ nn Φ := expect_mono _ fun _ => h1 _
  have e1 := mul_le_l e a
  have e2 := mul_le_l (pot_map (R := R) (Ψ := Φ) h2) x
  have := h fun E => g (Φ E)
  grind

theorem Lin.cut {F G F' G' : Cont κ n d} (h : Lin A X R F G) (h' : Lin A X R F' G') (f : Fin d → Bool) :
    Lin A X R (fun E ψ => F E (cut f true ψ) + F' E (cut f false ψ))
      fun E ψ => G E (cut f true ψ) + G' E (cut f false ψ) := fun Φ => by
  have e : nn (fun E => Faest.cut f true (Φ E)) + nn (fun E => Faest.cut f false (Φ E)) = nn Φ := by
    unfold nn icm; rw [← expect_add]; simp only [qnorm_cut]
  have e2 := pot_cut (R := R) (Ψ := Φ) f
  have t := h fun E => Faest.cut f true (Φ E)
  have t' := h' fun E => Faest.cut f false (Φ E)
  unfold icm at t t' ⊢
  rw [expect_add, expect_add, ← e, ← e2]; grind

theorem Lin.super {F G : Cont κ n d} (h : Lin A X R F G) (x : 0 ≤ X) (u : SuperQ κ n d) :
    Lin (A + X * eps κ n) X R (fun E ψ => F E (sup u E.answer ψ)) fun E ψ => G E (sup u E.answer ψ) := fun Φ => by
  have e : nn (fun E => sup u E.answer (Φ E)) = nn Φ := by unfold nn; simp only [qn_sup]
  have e2 := mul_le_l (pot_super (R := R) (Ψ := Φ) u) x
  have t := h fun E => sup u E.answer (Φ E)
  rw [e] at t
  unfold eps; grind

theorem Lin.avg {ι : Type} [Enum ι] [Nonempty ι] {F G : ι → Cont κ n d} (h : ∀ i, Lin A X R (F i) (G i)) :
    Lin A X R (fun E ψ => avg fun i => F i E ψ) fun E ψ => avg fun i => G i E ψ := fun Φ => by
  have t := avg_mono fun i => h i Φ
  rw [avg_add, avg_add, avg_const, avg_const] at t
  unfold icm at t ⊢
  rw [expect_avg_comm, expect_avg_comm]
  exact t

theorem Lin.one (c : CipherQ κ n) {F G : BitVec n → Cont κ n d} (x : 0 ≤ X) (zF : ∀ r E, F r E (fun _ => 0) = 0)
    (zG : ∀ r E, G r E (fun _ => 0) = 0) (h : ∀ r, Lin A X (point c r :: R) (F r) (G r)) :
    Lin A X R (fun E => F (E.answer c) E) fun E => G (E.answer c) E := fun Φ => by
  have e : nn Φ = lsum Enum.elems fun r => nn (part c r Φ) := split c (F := fun _ _ ψ => qnorm ψ) (fun _ _ => qnorm_zero) Φ
  have t := lsum_mono (l := Enum.elems) fun r _ => h r (part c r Φ)
  simp only [lsum_add, lsum_mul_left, ← e] at t
  have e2 := mul_le_l (pot_call (R := R) (Ψ := Φ) c) x
  rw [split c zF, split c zG]
  grind

theorem drawn {Ω : Type} (μ : Prog Sig.empty Ω) (l : Ω → List (Triple κ n)) (hK : 0 ≤ K) (hR : R.length ≤ ρ)
    (hp : ∀ (i : Nat) T, μ.expect (fun ω => ind ((l ω)[i]? = some T)) ≤ K / (2 ^ κ * 2 ^ n * 2 ^ n))
    (Φ : CState κ n d) {x y : Ω → Rat} {a e : Rat} (ha : 0 ≤ a) (he : 0 ≤ e) (hx : ∀ r, x r ≤ nn Φ) (hy : ∀ r, 0 ≤ y r)
    (h : All (fun r => (l r).length ≤ b ∧ ((∀ T ∈ l r, Miss R T) →
      x r ≤ y r + a * dist (fun E => Φ ((l r).reverse.foldl Cipher.swapIn E)) Φ + e)) μ) :
    μ.expect x ≤ μ.expect y + a * (b * b * K) * pot R Φ + e + hit κ n b ρ K * nn Φ := by
  have hm := fun i : Nat => expect_moved (R := R) (Ψ := Φ) μ (fun r => (l r)[i]?) (K := K) (hp i)
  have hN := MuA.nn_nonneg Φ
  have key : μ.expect x ≤ μ.expect fun r => y r + e +
      a * b * lsum (List.range b) (fun i => (l r)[i]?.elim 0 fun T => ind (Miss R T) * moved T Φ) +
      nn Φ * lsum (List.range b) fun i => (l r)[i]?.elim 0 fun T => ind (¬Miss R T) := by
    refine expect_mono_on h fun r ⟨hr, hxy⟩ => ?_
    rw [← QI.lsum_index _ hr, ← QI.lsum_index _ hr]
    have p1 : 0 ≤ lsum (l r) fun T => ind (Miss R T) * moved T Φ :=
      lsum_nonneg fun T _ => Rat.mul_nonneg (ind_nonneg _) (moved_nonneg' T Φ)
    have p2 := Rat.mul_nonneg (Rat.mul_nonneg ha (Rat.natCast_nonneg (a := b))) p1
    by_cases hM : ∀ T ∈ l r, Miss R T
    · have d1 := dist_foldl (Ψ := Φ) (l r).reverse
      rw [lsum_perm (List.reverse_perm _), List.length_reverse,
        lsum_congr (g := fun T => ind (Miss R T) * moved T Φ) fun T hT => by rw [ind_true (hM T hT), Rat.one_mul]] at d1
      have d2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hr) p1
      have d3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans d1 d2) ha
      have d4 := Rat.mul_nonneg hN (lsum_nonneg (l := l r) fun T _ => ind_nonneg (¬Miss R T))
      have := hxy hM
      grind
    · obtain ⟨T, hT⟩ := Classical.not_forall.1 hM
      obtain ⟨hT, hT'⟩ := Classical.not_imp.1 hT
      have d1 := le_lsum_of_mem (f := fun T => ind (¬Miss R T)) (fun T _ => ind_nonneg _) hT
      simp only [ind_true hT'] at d1
      have d2 := Rat.mul_le_mul_of_nonneg_left d1 hN
      have := hx r
      have := hy r
      grind
  simp only [expect_add, expect_mul_left, expect_const, expect_lsum] at key
  have q : 2 * K * R.length / (2 ^ κ * 2 ^ n) ≤ 2 * K * ρ / (2 ^ κ * 2 ^ n) :=
    div_le_div_right' (Rat.le_of_lt two_pos) (mul_le_l (Rat.natCast_le_natCast.2 hR) (by grind))
  have s1 := lsum_le_length_mul (l := List.range b) fun i _ => (hm i).1
  have s2 := lsum_le_length_mul (l := List.range b) fun i _ => Rat.le_trans (hm i).2 q
  rw [List.length_range] at s1 s2
  have t1 := Rat.mul_le_mul_of_nonneg_left s1 (Rat.mul_nonneg ha (Rat.natCast_nonneg (a := b)))
  have t2 := Rat.mul_le_mul_of_nonneg_left s2 hN
  unfold hit
  generalize 2 * K * ρ / (2 ^ κ * 2 ^ n) = z at *
  grind

theorem near_icm {F : Cont κ n d} (hF : ∀ E, Lip (F E)) {v t : Rat} (hv : 0 < v) (e : v * (4 * t) = 1)
    {Φ Φ' : CState κ n d} (h : nn Φ' = nn Φ) :
    icm (fun E => F E (Φ E)) ≤ icm (fun E => F E (Φ' E)) + v * dist Φ Φ' + t * nn Φ := by
  have k := expect_mono (idealCipher κ n) fun E => hF E t (Φ E) (Φ' E)
  simp only [expect_add, expect_mul_left] at k
  unfold nn icm at h
  rw [h] at k
  have := quarter hv e k
  rwa [Rat.one_mul] at this

theorem steps_lin (hK : 0 ≤ K) {v t : Rat} (hv : 0 < v) (ht : 0 < t) (e : v * (4 * t) = 1) :
    Steps (κ := κ) (n := n) (d := d) b ρ K fun j p R F G =>
      let X := j * (v * (b * b * K))
      let A := j * (hit κ n b ρ K + t) + X * p * eps κ n
      Lin A X R F G ∧ Lin A X R G F := by
  have β : (0 : Rat) ≤ v * (b * b * K) := mul_nn (Rat.le_of_lt hv) (mul_nn (mul_nn (cast_nn _) (cast_nn _)) hK)
  have a0 := hit_nn (κ := κ) (n := n) (b := b) (ρ := ρ) hK
  have x (j : Nat) := mul_nn (cast_nn j) β
  have a (j p : Nat) : 0 ≤ j * (hit κ n b ρ K + t) + j * (v * (b * b * K)) * p * eps κ n :=
    Rat.add_nonneg (mul_nn (cast_nn j) (by grind)) (mul_nn (mul_nn (x j) (cast_nn p)) eps_nn)
  refine ⟨fun j p R F h => ⟨.refl (a _ _) (x _), .refl (a _ _) (x _)⟩,
    fun h h1 h2 => ⟨h.1.map (a _ _) (x _) h1 h2, h.2.map (a _ _) (x _) h1 h2⟩, fun h h' f => ⟨h.1.cut h'.1 f, h.2.cut h'.2 f⟩,
    fun {j p} _ _ _ h u => ?_, fun h => ⟨.avg fun i => (h i).1, .avg fun i => (h i).2⟩,
    fun c _ _ zF zG h => ⟨.one c (x _) zF zG fun r => (h r).1, .one c (x _) zG zF fun r => (h r).2⟩,
    fun {j p R Ω} μ l F G hF hG h hR hp => ?_⟩
  · have e : j * (hit κ n b ρ K + t) + j * (v * (b * b * K)) * (p + 1 : Nat) * eps κ n =
        j * (hit κ n b ρ K + t) + j * (v * (b * b * K)) * p * eps κ n + j * (v * (b * b * K)) * eps κ n := by
      push_cast; grind
    dsimp only; rw [e]
    exact ⟨h.1.super (x _) u, h.2.super (x _) u⟩
  · have y := mul_nn (mul_nn β (cast_nn p)) (eps_nn (κ := κ) (n := n))
    have aj := a j p
    have xj := x j
    have ea : (j + 1 : Nat) * (hit κ n b ρ K + t) + (j + 1 : Nat) * (v * (b * b * K)) * p * eps κ n =
      (j * (hit κ n b ρ K + t) + j * (v * (b * b * K)) * p * eps κ n) + (hit κ n b ρ K + t) +
        v * (b * b * K) * p * eps κ n := by push_cast; grind
    have ex : (j + 1 : Nat) * (v * (b * b * K)) = j * (v * (b * b * K)) + v * (b * b * K) := by push_cast; grind
    dsimp only at h ⊢
    rw [ea, ex]
    generalize j * (hit κ n b ρ K + t) + j * (v * (b * b * K)) * p * eps κ n = A at *
    generalize j * (v * (b * b * K)) = X at *
    generalize v * (b * b * K) * p * eps κ n = Y at *
    have facts (Φ : CState κ n d) (r) : nn (fun E => Φ ((l r).reverse.foldl Cipher.swapIn E)) = nn Φ ∧
        icm (fun E => G r E (Φ ((l r).reverse.foldl Cipher.swapIn E))) = icm fun E => G r ((l r).foldl Cipher.swapIn E) (Φ E) :=
      ⟨MuA.icm_foldl (l r).reverse fun E => qnorm (Φ E), by rw [← MuA.icm_foldl (l r)]; simp only [foldl_reverse]⟩
    have pt (Φ : CState κ n d) (r) (e : ∀ T ∈ l r, Miss R T) :=
      pot_foldl (R := R) (l := (l r).reverse) (fun T m => e T (List.mem_reverse.1 m)) Φ
    constructor <;> intro Φ <;> have n0 := MuA.nn_nonneg Φ <;> have n1 := mul_nn y n0 <;>
      have he : 0 ≤ X * pot R Φ + A * nn Φ + t * nn Φ := (by
        have := mul_nn xj (pot_nonneg (R := R) (Ψ := Φ))
        have := mul_nn aj n0
        have := mul_nn (Rat.le_of_lt ht) n0
        grind)
    · have := drawn (b := b) μ l hK hR hp Φ (x := fun r => icm fun E => F r E (Φ E))
        (y := fun r => icm fun E => G r ((l r).foldl Cipher.swapIn E) (Φ E)) (Rat.le_of_lt hv) he
        (fun r => expect_mono _ fun E => (hF r E).1.le _) (fun r => expect_nonneg _ fun E => (hG r _).nonneg _)
        (h.mono fun r k => ⟨k.1, fun m => by
          have t1 := near_icm (fun E => (hF r E).2) hv e (facts Φ r).1
          have t2 := k.2.1 fun E => Φ ((l r).reverse.foldl Cipher.swapIn E)
          rw [(facts Φ r).1, (facts Φ r).2, pt Φ r m] at t2
          rw [dist_comm] at t1
          grind⟩)
      unfold icm at this ⊢
      rw [expect_comm, expect_comm (idealCipher κ n)]
      grind
    · have := drawn (b := b) μ l hK hR hp Φ (y := fun r => icm fun E => F r E (Φ E))
        (x := fun r => icm fun E => G r ((l r).foldl Cipher.swapIn E) (Φ E)) (Rat.le_of_lt hv) he
        (fun r => expect_mono _ fun E => (hG r _).le _) (fun r => expect_nonneg _ fun E => (hF r _).1.nonneg _)
        (h.mono fun r k => ⟨k.1, fun m => by
          have t1 := near_icm (fun E => (hF r E).2) hv e (facts Φ r).1.symm
          have t2 := k.2.2 fun E => Φ ((l r).reverse.foldl Cipher.swapIn E)
          rw [(facts Φ r).1, (facts Φ r).2, pt Φ r m] at t2
          rw [(facts Φ r).1] at t1
          grind⟩)
      unfold icm at this ⊢
      rw [expect_comm, expect_comm (idealCipher κ n)]
      grind

end Faest.QI.Perm
