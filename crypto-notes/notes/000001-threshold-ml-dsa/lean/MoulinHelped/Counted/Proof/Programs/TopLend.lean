import Moulin.Counted.Box
import Moulin.Counted.SoundTermAll
import MoulinHelped.Counted.Library
import MoulinHelped.Counted.Proof.Programs.Base
open Cost Moulin Moulin.Sampler MoulinMajority.IdealSigner
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinHelped.Counted
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
variable {G : Setup} (k : Kit G) (D : Val → PMF ℤ) (x : Caps) (y : Prices)

structure Meets : Prop where
  (ok : k.Ok) (cut : 1 / 2 ^ 1000 ≤ x.ε) (samples : Samples D x.ε)
  (caps : G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts + k.m + x.M + x.B < 2 ^ 256) (home : ∀ j, G.committee j < 2 ^ 256)
  (t : ∀ ρ, G.threshold ρ < 2 ^ 256) (keys : ∀ s, (k.K.gen s).1.length ≤ 4096 ∧ (k.K.gen s).2.length ≤ 4096)
def bits : ℕ := x.B + 2 ^ 20
abbrev kemBits : ℕ := 49155
def price : ℕ := bits x + y.γ + y.σ + y.κ * kemBits + 2
theorem base_le : bits x + y.γ + y.σ + 2 ≤ price x y := by unfold price; generalize y.κ * kemBits = m; omega
theorem kem_le {n : ℕ} (h : n ≤ kemBits) : y.κ * n + 1 ≤ price x y := by
  have := Nat.mul_le_mul_left y.κ h
  unfold price; generalize y.κ * kemBits = m at *; omega
theorem ev_lent {A C : Type} [Data A] [Inj A] [Data C] {E : Library} {f : A → C} {j n : ℕ} {a : A} {r : _root_.Cost.Rep C} (hb : E.box j = lent f)
    (hf : E.fee j (code a) + 1 ≤ n) (hr : r (f a) (code (f a))) : Ev E (code a) (f a) r (.box j) n := by
  refine ⟨code (f a), _, ?_, hr, hf⟩
  change Prog.bind ((E.box j (code a)).via _) _ = _
  rw [hb, lent, boxed_code']; rfl
theorem size_num {n b : ℕ} (h : n < 2 ^ b) : (code n).size ≤ b + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
theorem size_list {A : Type} [Data A] {b : ℕ} : ∀ {l : List A}, (∀ a ∈ l, (code a).size ≤ b) → (code l).size ≤ l.length * (b + 1) + 1
  | [], _ => by simp [code, Val.size]
  | a :: l, h => by
    have := size_list (l := l) fun z hz => h z (by simp [hz])
    have := h a (by simp)
    change (code a).size + (code l).size + 1 ≤ _
    simp only [List.length_cons, Nat.succ_mul]; omega
theorem card_on (h : G.Ok) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := Finset.card_le_card_of_injOn (s := G.members ρ) (t := Icc 1 128) G.point (fun j _ => by simpa using h.1 j) (h.2 ρ).1.injOn
  simpa using this
theorem size_bytes' (z : Bytes) : (code z).size ≤ 8 * z.length + 2 := Nat.succ_le_succ (size_pack z).le
theorem size_two {A C : Type} [Data A] [Data C] (a : A) (c : C) : (code (a, c)).size = (code a).size + (code c).size + 1 := rfl
theorem size_both {A C : Type} [Data A] [Data C] (p : A × C) : (code p).size = (code p.1).size + (code p.2).size + 1 := rfl
theorem size_fun' {n : ℕ} (f : Fin n → Fin 256) : (code f).size ≤ 8 * n + 2 := (size_bytes' (List.ofFn f)).trans (by rw [List.length_ofFn])
theorem fee_kem {t} {v : Val} (h : v.size ≤ 49155) : let E : Library := { library k D y with toll := t }
    E.fee 9 v + 1 ≤ price x y ∧ E.fee 10 v + 1 ≤ price x y := ⟨kem_le x y h, kem_le x y h⟩
variable {k D x}
theorem lends (h : Meets k D x) (t) : Lends { library k D y with toll := t } G k (bits x) (price x y) where
  below _ := ⟨rfl, rfl⟩
  bits _ := ⟨rfl, rfl⟩
  ok := h.ok
  large := by have := h.caps; have := base_le x y; simp only [bits] at *; omega
  caps := by have := h.caps; omega
  mat _ := ⟨rfl, by change 7680 * 25 ≤ _; norm_num⟩
  seat j := by
    have c := h.caps
    have a : (code j).size ≤ 257 := size_num (n := j.val) (by have := j.isLt; omega)
    refine ev_lent (f := fun j => (G.committee j, G.point j, j ∈ G.corrupt, k.host j)) rfl ?_ ⟨rfl, ?_⟩
    · have := a.trans (show 257 ≤ bits x by simp only [bits]; omega)
      change y.σ + (code j).size + 1 ≤ _; have := base_le x y; omega
    · have a1 := size_num (h.home j); have a2 := size_num (n := G.point j) (b := 8) (by have := (h.ok.1.1 j).2; omega)
      have a3 : (code (k.host j)).size ≤ 257 := size_num (n := (k.host j).val) (by have := (k.host j).isLt; omega)
      have a4 : (code (j ∈ G.corrupt)).size ≤ 2 := Small.out _
      simp only [size_two]; omega
  roster ρ e := by
    have c := h.caps
    refine ev_lent (f := fun ρ => (G.threshold ρ, G.params ρ, (G.members ρ).sort (· ≤ ·))) rfl ?_ ⟨rfl, ?_⟩
    · change y.σ + (code ρ).size + 1 ≤ _; have := base_le x y; omega
    · have a1 := size_num (h.t ρ)
      have a2 : (code (G.params ρ)).size ≤ 2 := by cases G.params ρ <;> simp [code, Val.size]
      have a3 := size_list (l := (G.members ρ).sort (· ≤ ·)) (b := 257) fun j _ => size_num (n := j.val) (by have := j.isLt; omega)
      have := card_on h.ok.1 ρ
      rw [Finset.length_sort] at a3
      simp only [size_two]; omega
  bears ρ e := ev_lent (f := fun ρ => G.f ρ % 256) rfl (by change y.σ + (code ρ).size + 1 ≤ _; have := base_le x y; omega)
    ⟨rfl, size_num (b := 8) (Nat.mod_lt _ (by norm_num))⟩
  small := h.home
  gen s := by
    have a : (code s).size ≤ 49155 := (size_fun' s).trans (by norm_num)
    have b : (code (k.K.gen s)).size ≤ 2 ^ 17 := by
      have a1 := size_bytes' (k.K.gen s).1; have a2 := size_bytes' (k.K.gen s).2; have a3 := h.keys s
      have a4 := size_both (k.K.gen s)
      generalize (code (k.K.gen s)).size = p at *
      omega
    exact ev_lent (f := k.K.gen) rfl (fee_kem k D x y a).1 ⟨rfl, b⟩
  short := h.keys
  enc z m e := by
    have a : (code m).size ≤ 258 := size_fun' m
    have b : (code (k.K.enc z m)).size ≤ 2 ^ 14 := by
      have a1 := size_bytes' (k.K.enc z m).1; have a2 := h.ok.2.2.2 z m
      have a3 : (code (k.K.enc z m).2).size ≤ 258 := size_fun' _
      have a4 := size_both (k.K.enc z m)
      generalize (code (k.K.enc z m)).size = p at *
      omega
    exact ev_lent (f := fun x : Bytes × Coins => k.K.enc x.1 x.2) (a := (z, m)) rfl
      (fee_kem k D x y (by rw [size_two]; omega)).2 ⟨rfl, b⟩
  dec z ct e e' := ev_lent (f := fun x : Bytes × Bytes => k.K.dec x.1 x.2) (a := (z, ct)) rfl
    (kem_le x y (show (code z).size + (code ct).size + 1 ≤ 49155 by omega)) ⟨rfl, size_fun' _⟩
  key z e := ev_lent (f := k.K.key) rfl (kem_le x y (show (code z).size ≤ 49155 by omega)) ⟨rfl, Small.out _⟩
  ct z e := ev_lent (f := k.K.ct) rfl (kem_le x y (show (code z).size ≤ 49155 by omega)) ⟨rfl, Small.out _⟩
theorem ex_draw (h : Meets k D x) {t} {Q : Type} {R : Q → Type} {J : Port Q R} (i : ℕ) (hi : i < 135) (u : ℤ) (hu : |u| < 2 ^ 80)
    {s : ℝ} {b n : ℕ} (e : width i = s) (hs : s ≤ 2 ^ b) (hb : 40 ≤ b ∧ b + 11 ≤ n := by omega) :
    _root_.Cost.Ex { library k D y with toll := t } x.ε J (code (i, u)) (sample (gauss s (u / Moulin.P))) (sized n) (.draw 4) (price x y) := by
  subst e
  obtain ⟨h1, h2⟩ := h.samples ⟨i, hi⟩ u hu
  replace h2 : ∀ S, (gauss (width i) (u / Moulin.P)).toOuterMeasure S ≤ (D (code (i, u))).toOuterMeasure S + x.ε := h2
  refine ⟨?_⟩
  change Sim _ _ _ (.draw _ .ret) (.draw ((D (code (i, u))).map code) _)
  refine Sim.nearBy' 1 (by simpa using h2) code fun z hz => .ret ⟨⟨rfl, ?_⟩, ?_⟩
  · have a : |(u : ℝ) / Moulin.P| ≤ 2 ^ b := by
      have : |(u : ℝ)| ≤ 2 ^ 80 := by exact_mod_cast hu.le
      refine le_trans ?_ (pow_le_pow_right₀ one_le_two hb.1)
      rw [abs_div, div_le_iff₀ (by norm_num)]
      exact this.trans (by norm_num)
    have p : (0 : ℝ) < 2 ^ b := by positivity
    have b' : |(z : ℝ)| < 2 ^ (b + 7) := by
      have := h1 z hz; have := abs_sub_abs_le_abs_sub (z : ℝ) (u / Moulin.P); rw [pow_add]; dsimp only at *; linarith
    have c : z.natAbs < 2 ^ (b + 7) := by
      have : |z| < 2 ^ (b + 7) := by exact_mod_cast b'
      rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    exact (size_int z).2.1.trans (by have := Nat.size_le.2 c; omega)
  · change y.γ + 1 + (0 + 1) ≤ _; have := base_le x y; omega
def squares (d : ℕ × ℕ) : ℕ := ((weights d.1 d.2).map (· ^ 2)).sum
theorem dev_sq (d : ℕ × ℕ) : dev d ^ 2 = 13.2 ^ 2 * squares d := by
  have cast (l : List ℕ) : ((l.map fun k : ℕ => (k : ℝ) ^ 2).sum) = ((l.map (· ^ 2)).sum : ℕ) := by
    rw [Nat.cast_list_sum, List.map_map]; congr 1; exact List.map_congr_left fun a _ => by simp
  rw [dev, spread, mul_pow, cast, Real.sq_sqrt (by positivity)]; rfl
theorem dev_le (d : ℕ × ℕ) (b : ℕ) (e : squares d ≤ 2 ^ (2 * b)) : dev d ≤ 2 ^ (b + 4) := by
  have : (squares d : ℝ) ≤ (2 ^ b) ^ 2 := by rw [← pow_mul, mul_comm]; exact_mod_cast e
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [dev_sq, pow_add, mul_pow]; nlinarith [sq_nonneg ((2 : ℝ) ^ b)]
theorem excess_le (f : ℕ) (d d' : ℕ × ℕ) (e : (f + 1) * squares d ≤ 2 ^ 110) :
    √((f + 1) * dev d ^ 2 - dev d' ^ 2) ≤ 2 ^ 59 := by
  have : ((f : ℝ) + 1) * squares d ≤ 2 ^ 110 := by exact_mod_cast e
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := sq_nonneg (dev d')
  rw [dev_sq d]; nlinarith
theorem width_le (d : ℕ × ℕ) (e : squares d ≤ 2 ^ (2 * 55)) : Chain.width d ≤ 2 ^ 43 := by
  unfold Chain.width
  rw [div_le_iff₀ (by norm_num)]
  exact (dev_le d 55 e).trans (by norm_num)
theorem thin_le : ∀ f < 64, 1 ≤ f → (f + 1) * squares (narrowChain f Class.c32.row.d1) ≤ 2 ^ 110 ∧
    (f + 1) * squares (narrowChain f Class.c32.row.d2) ≤ 2 ^ 110 := by decide +kernel
theorem gauss_of (h : Meets k D x) (t) : Gauss { library k D y with toll := t } x.ε (price x y) where
  slack := by
    have := ENNReal.coe_le_coe.2 h.cut
    simpa [ENNReal.coe_inv] using this
  wide Q R J := by
    have := ex_draw y h (t := t) (J := J) (n := 64) 0 (by omega) 0 (by norm_num) rfl (dev_le (13, 0) 39 (by decide +kernel))
    rwa [Int.cast_zero, zero_div] at this
  near Q R J c two u hu := by
    cases c <;> cases two
    exacts [ex_draw y h 1 (by omega) u hu rfl (width_le _ (by decide +kernel)), ex_draw y h 2 (by omega) u hu rfl (width_le _ (by decide +kernel)),
      ex_draw y h 3 (by omega) u hu rfl (width_le _ (by decide +kernel)), ex_draw y h 4 (by omega) u hu rfl (width_le _ (by decide +kernel))]
  full Q R J c two := by
    have one (i) (hi : i < 135) (d) (e : width i = dev d) (l : squares d ≤ 2 ^ (2 * 55)) := by
      have := ex_draw y h (t := t) (J := J) (n := 70) i hi 0 (by norm_num) e (dev_le d 55 l)
      rwa [Int.cast_zero, zero_div] at this
    cases c <;> cases two
    exacts [one 5 (by omega) _ rfl (by decide +kernel), one 6 (by omega) _ rfl (by decide +kernel),
      one 7 (by omega) _ rfl (by decide +kernel), one 8 (by omega) _ rfl (by decide +kernel)]
  excess Q R J f two h1 h2 := by
    intro d
    have l := thin_le f (by omega) h1
    have b : two.toNat ≤ 1 := two.toNat_le
    have := ex_draw y h (t := t) (J := J) (n := 70) (7 + 2 * f + two.toNat) (by omega) 0 (by norm_num)
      (s := √((f + 1) * dev (narrowChain f d) ^ 2 - dev d ^ 2)) (by
        rw [width, if_neg (by omega), if_neg (by omega), if_neg (by omega), show (7 + 2 * f + two.toNat - 7) / 2 = f by omega,
          show (7 + 2 * f + two.toNat - 7) % 2 = two.toNat by omega]
        cases two <;> rfl) (excess_le f _ _ (by cases two; exacts [l.1, l.2]))
    rwa [Int.cast_zero, zero_div] at this
end MoulinHelped.Counted
