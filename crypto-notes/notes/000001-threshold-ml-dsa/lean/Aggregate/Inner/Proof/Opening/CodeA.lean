import Aggregate.Inner.Proof.ListBound.Fold
import Aggregate.Inner.Statement.OpeningWords
import Aggregate.Outer.Proof.Fold.List
import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Statement.Basis
open Aggregate.Circuit.ListBound

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

namespace CodeA

theorem N_le {c : Code} (hc : c.Ok) : c.N ≤ 2 ^ 32 :=
  Nat.pow_le_pow_right (by norm_num) hc.2.2.2.2.2.1

theorem d_pos {c : Code} (hc : c.Ok) : 7 ≤ c.d := by
  have : 2 ^ 3 ≤ 2 ^ c.n := Nat.pow_le_pow_right (by norm_num) hc.1
  unfold Code.d
  omega

theorem two_d_le {c : Code} (hc : c.Ok) : 2 * c.d ≤ c.N := by
  have h0 := hc.2.1
  have h1 : 2 ^ (c.n + 1) ≤ 2 ^ (c.n + c.rate) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (c.n + 1) = 2 * 2 ^ c.n := by ring
  unfold Code.d Code.N
  omega

theorem johnson {c : Code} (hc : c.Ok) : c.N * c.d < c.agree ^ 2 := by
  have h := hc.2.2.2.1
  have hd := d_pos hc
  have hN := two_d_le hc
  have hNd : 0 < c.N * c.d := Nat.mul_pos (by omega) (by omega)
  by_contra hle
  have h1 : (2 * c.mp * c.agree) ^ 2 = (2 * c.mp) ^ 2 * c.agree ^ 2 := by ring
  have h2 : (2 * c.mp) ^ 2 * c.agree ^ 2 ≤ (2 * c.mp) ^ 2 * (c.N * c.d) :=
    Nat.mul_le_mul_left _ (not_lt.mp hle)
  have h3 : (2 * c.mp) ^ 2 * (c.N * c.d) < (2 * c.mp + 1) ^ 2 * (c.N * c.d) :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by norm_num)) hNd
  omega

theorem d_lt {c : Code} (hc : c.Ok) : c.d < c.agree := by
  have h := johnson hc
  have hd := d_pos hc
  have h1 := two_d_le hc
  by_contra hle
  have h2 : c.agree ^ 2 ≤ c.d ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
  have h3 : c.d ^ 2 < c.N * c.d := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

omit [Algebra (ZMod 2) K] in
theorem cm_inj {cm : ℕ → K} (hcm : Cantor cm) {c : Code} (hc : c.Ok) :
    Function.Injective (fun x : Fin c.N => cm x) := fun x y h =>
  Fin.ext (hcm.1 (lt_of_lt_of_le x.2 (N_le hc)) (lt_of_lt_of_le y.2 (N_le hc)) h)

omit [Algebra (ZMod 2) K] [CharP E 2] in
theorem pts_inj {cm : ℕ → K} (hcm : Cantor cm) {c : Code} (hc : c.Ok) :
    Function.Injective (fun x : Fin c.N => pts E cm x) := fun _ _ h =>
  cm_inj hcm hc ((algebraMap K E).injective h)

section Poly
variable {F : Type} [Field F]

theorem overP_zero (n : ℕ) (o : ℕ → F) : overP n 0 o = 0 := by simp [overP]

theorem natDegree_encP (n : ℕ) (a : ℕ → F) : (encP n a).natDegree ≤ 2 ^ n - 1 := by
  have h := natDegree_encP_add_overP (n := n) (k := 0) (Nat.zero_le _) a 0
  rwa [overP_zero, add_zero, add_zero] at h

theorem coord_encP {n j : ℕ} (hj : j < 2 ^ n) (a : ℕ → F) : coord j (encP n a) = a j := by
  have h := coord_encP_add_overP (n := n) (k := 0) (Nat.zero_le _) hj a 0
  rwa [overP_zero, add_zero] at h

theorem enc_coord {n : ℕ} {P : F[X]} (hP : P.natDegree ≤ 2 ^ n - 1) (z : F) :
    enc n (fun j => coord j P) z = P.eval z := by
  have h := eq_encP_add_overP (n := n) (k := 0) (Nat.zero_le _) (P := P) (by simpa using hP)
  rw [overP_zero, add_zero] at h
  rw [← eval_encP, ← h]

theorem enc_congr {n : ℕ} {a b : ℕ → F} (h : ∀ k < 2 ^ n, a k = b k) (z : F) :
    enc n a z = enc n b z :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]

end Poly

theorem div_lt {n m u : ℕ} (hu : u < 2 ^ (n + m)) : u / 2 ^ n < 2 ^ m := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]
  exact hu

theorem index_lt {n m k j : ℕ} (hk : k < 2 ^ n) (hj : j < 2 ^ m) : k + 2 ^ n * j < 2 ^ (n + m) := by
  have h : 2 ^ n * (j + 1) ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left _ hj
  rw [pow_add]
  rw [mul_add, mul_one] at h
  omega

theorem index_mod {n k : ℕ} (hk : k < 2 ^ n) (j : ℕ) : (k + 2 ^ n * j) % 2 ^ n = k := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

theorem index_div {n k : ℕ} (hk : k < 2 ^ n) (j : ℕ) : (k + 2 ^ n * j) / 2 ^ n = j := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hk, zero_add]

theorem exists_finset {N A : ℕ} {P : Fin N → Prop} (h : A ≤ Set.ncard {x | P x}) :
    ∃ S : Finset (Fin N), A ≤ S.card ∧ ∀ x ∈ S, P x :=
  ⟨(Set.toFinite {x | P x}).toFinset, by rwa [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)],
    fun x hx => by simpa using hx⟩

theorem le_ncard {N A : ℕ} {P : Fin N → Prop} {S : Finset (Fin N)} (hA : A ≤ S.card)
    (h : ∀ x ∈ S, P x) : A ≤ Set.ncard {x | P x} := by
  rw [← Set.ncard_coe_finset] at hA
  exact hA.trans (Set.ncard_le_ncard (fun x hx => h x hx) (Set.toFinite _))

end CodeA

open Aggregate.Iop.Inner.Open.CodeA

theorem inL_encard {cm : ℕ → K} (hcm : Cantor cm) {c : Code} (hc : c.Ok) (m : ℕ)
    (F : ℕ → ℕ → E) : {T | InL (pts E cm) c m F T}.encard ≤ c.L := by
  let φ : (ℕ → E) → (Fin (2 ^ m) → E[X]) := fun T j => encP c.n fun k => T (k + 2 ^ c.n * j)
  apply encard_le_of_finsets
  intro L hL
  have hinj : Set.InjOn φ (L : Set (ℕ → E)) := by
    intro T hT T' hT' e
    funext u
    by_cases hu : u < 2 ^ (c.n + m)
    · have hk : u % 2 ^ c.n < 2 ^ c.n := Nat.mod_lt _ (by positivity)
      have e' := congrArg (fun f => coord (u % 2 ^ c.n) (f ⟨u / 2 ^ c.n, div_lt hu⟩)) e
      simp only [φ, coord_encP hk, Nat.mod_add_div] at e'
      exact e'
    · rw [(hL hT).1 u (not_lt.mp hu), (hL hT').1 u (not_lt.mp hu)]
  rw [← card_image_of_injOn hinj]
  have key := list_size (ι := Fin c.N) (W := Fin (2 ^ m)) (fun x => pts E cm x) (pts_inj hcm hc)
    c.d c.agree (by rw [Fintype.card_fin]; exact johnson hc) (fun x j => F x j) (L.image φ)
    (fun P hP w => by
      obtain ⟨T, -, rfl⟩ := mem_image.mp hP
      exact natDegree_encP _ _)
    (fun P hP => by
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hP
      obtain ⟨S, hS, hag⟩ := exists_finset (hL hT).2
      exact ⟨S, hS, fun x hx w => (eval_encP _ _ _).trans (hag x hx w w.2)⟩)
  rw [Fintype.card_fin] at key
  exact key

theorem listAt_encard {cm : ℕ → K} (hcm : Cantor cm) (g : Group) (q mp : ℕ)
    (hc : (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).Ok) (ids : Finset ℕ) (f : Tab K) :
    (listAt cm g ids f).encard ≤ (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).L := by
  let φ : Tab K → (ids → K[X]) := fun a j => encP g.logMsg (a j)
  apply encard_le_of_finsets
  intro L hL
  have hinj : Set.InjOn φ (L : Set (Tab K)) := by
    intro a ha a' ha' e
    funext j k
    by_cases hjk : j ∉ ids ∨ 2 ^ g.logMsg ≤ k
    · rw [(hL ha).1 j k hjk, (hL ha').1 j k hjk]
    · push Not at hjk
      have e' := congrArg (fun F => coord k (F ⟨j, hjk.1⟩)) e
      simpa only [φ, coord_encP hjk.2] using e'
  rw [← card_image_of_injOn hinj]
  have key := list_size (W := ids) _ (cm_inj hcm hc) _ g.agree
    (by rw [Fintype.card_fin]; exact johnson hc) (fun x j => f x j) (L.image φ)
    (fun P hP w => by
      obtain ⟨a, -, rfl⟩ := mem_image.mp hP
      exact natDegree_encP _ _)
    (fun P hP => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hP
      obtain ⟨S, hS, hag⟩ := exists_finset (hL ha).2
      exact ⟨S, hS, fun x hx w => (eval_encP _ _ _).trans (hag x hx w w.2)⟩)
  rw [Fintype.card_fin] at key
  exact key

theorem inL_fold [Fintype E] {cm : ℕ → K} (hcm : Cantor cm) {c : Code} (hc : c.Ok) (m : ℕ)
    (F : ℕ → ℕ → E) :
    Compressed.chance {y : E | ∃ T', InL (pts E cm) c m (foldW m y F) T' ∧
      ¬ ∃ T, InL (pts E cm) c (m + 1) F T ∧ T' = foldT (c.n + m) y T} ≤ c.X / Fintype.card E := by
  let ω : Fin c.N → E := fun x => pts E cm x
  let f : Fin c.N → Fin (2 ^ m) × Bool → E := fun x w => F x (if w.2 then w.1 + 2 ^ m else w.1)
  let u : ℕ → Fin c.N → Fin (2 ^ m) → E :=
    fun j x w => if j = 0 then f x (w, false) else f x (w, true) - f x (w, false)
  let Z : Finset E := univ.filter fun z => ExceptionalW ω c.d c.agree 1 u z
  have hω : Function.Injective ω := pts_inj hcm hc
  have hZ := mca_cor2_nat ω hω c.d c.agree 1 c.mp (d_pos hc)
    (by rw [Fintype.card_fin]; exact two_d_le hc) le_rfl hc.2.2.1
    (by rw [Fintype.card_fin]; exact hc.2.2.2.2.1) (by rw [Fintype.card_fin]; exact hc.2.2.2.1)
    u Z (fun z hz => (mem_filter.mp hz).2)
  rw [Fintype.card_fin, one_mul] at hZ
  have hsub : {y : E | ∃ T', InL (pts E cm) c m (foldW m y F) T' ∧
      ¬ ∃ T, InL (pts E cm) c (m + 1) F T ∧ T' = foldT (c.n + m) y T} ⊆ (Z : Set E) := by
    rintro y ⟨T', hT', hno⟩
    by_contra hy
    have hr : ¬ ExceptionalW ω c.d c.agree 1 u y :=
      fun h => hy (mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h⟩))
    obtain ⟨S, hS, hag⟩ := exists_finset hT'.2
    obtain ⟨P, ⟨hdeg, S', hS', hag'⟩, hP⟩ := (list_fold ω hω c.d c.agree (d_lt hc) f y hr
      (fun w => encP c.n fun k => T' (k + 2 ^ c.n * w))).mp ⟨fun w => natDegree_encP _ _, S, hS,
        fun x hx w => by
          rw [eval_encP, hag x hx w w.2]
          simp only [foldW, f, if_true, Bool.false_eq_true, if_false, CharTwo.sub_eq_add]
          ring⟩
    let Q : ℕ → E[X] := fun j => if h : j < 2 ^ m then P (⟨j, h⟩, false) else
      if h' : j - 2 ^ m < 2 ^ m then P (⟨j - 2 ^ m, h'⟩, true) else 0
    let T : ℕ → E := fun v => if v < 2 ^ (c.n + (m + 1)) then coord (v % 2 ^ c.n) (Q (v / 2 ^ c.n)) else 0
    have hT : ∀ k j, k < 2 ^ c.n → j < 2 ^ (m + 1) → T (k + 2 ^ c.n * j) = coord k (Q j) := by
      intro k j hk hj
      simp only [T, if_pos (index_lt hk hj), index_mod hk, index_div hk]
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    refine hno ⟨T, ⟨fun v hv => if_neg (not_lt.mpr hv), le_ncard hS' fun x hx j hj => ?_⟩, ?_⟩
    · rw [enc_congr fun k hk => hT k j hk hj]
      by_cases h : j < 2 ^ m
      · have hQ : Q j = P (⟨j, h⟩, false) := dif_pos h
        rw [hQ]
        exact (enc_coord (hdeg _) _).trans (hag' x hx _)
      · have h' : j - 2 ^ m < 2 ^ m := by omega
        have hQ : Q j = P (⟨j - 2 ^ m, h'⟩, true) := (dif_neg h).trans (dif_pos h')
        rw [hQ]
        refine (enc_coord (hdeg _) _).trans ((hag' x hx _).trans ?_)
        show F x (j - 2 ^ m + 2 ^ m) = F x j
        rw [Nat.sub_add_cancel (not_lt.mp h)]
    · funext v
      by_cases hv : v < 2 ^ (c.n + m)
      · have hk : v % 2 ^ c.n < 2 ^ c.n := Nat.mod_lt _ (by positivity)
        have hj := div_lt hv
        have e := congrArg (fun g => coord (v % 2 ^ c.n) (g ⟨v / 2 ^ c.n, hj⟩)) hP
        simp only [coord_encP hk, Nat.mod_add_div, map_add, OpBasis.coord_C_mul,
          CharTwo.sub_eq_add] at e
        have e₀ := hT _ _ hk (hj.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))
        have e₁ := hT _ _ hk (h2 ▸ Nat.add_lt_add_right hj (2 ^ m) : v / 2 ^ c.n + 2 ^ m < 2 ^ (m + 1))
        have q₀ : Q (v / 2 ^ c.n) = P (⟨v / 2 ^ c.n, hj⟩, false) := dif_pos hj
        have q₁ : Q (v / 2 ^ c.n + 2 ^ m) = P (⟨v / 2 ^ c.n, hj⟩, true) := by
          have h' : v / 2 ^ c.n + 2 ^ m - 2 ^ m < 2 ^ m := by rw [Nat.add_sub_cancel]; exact hj
          refine (dif_neg (not_lt.mpr (Nat.le_add_left _ _))).trans ((dif_pos h').trans ?_)
          simp only [Nat.add_sub_cancel]
        rw [Nat.mod_add_div, q₀] at e₀
        rw [mul_add, ← add_assoc, Nat.mod_add_div, ← pow_add, q₁] at e₁
        rw [foldT, if_pos hv, e₀, e₁, e]
        ring
      · rw [hT'.1 v (not_lt.mp hv), foldT, if_neg hv]
  refine (chance_mono hsub).trans ?_
  rw [OpFrame.chance_eq, Set.ncard_coe_finset]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hd : (0 : ℚ) < c.d := by have := d_pos hc; exact_mod_cast (by omega : 0 < c.d)
  have hN : (0 : ℚ) < c.N := by
    have := d_pos hc
    have := two_d_le hc
    exact_mod_cast (by omega : 0 < c.N)
  have hq : (3 : ℚ) * c.d * Z.card ≤ (c.N : ℚ) ^ 2 * (2 * c.mp + 1) ^ 3 := by exact_mod_cast hZ.le
  have hX : c.X = (c.N : ℚ) ^ 2 * (2 * c.mp + 1) ^ 3 / (3 * c.d) := by
    unfold Code.X
    field_simp
    ring
  rw [hX, le_div_iff₀ (by positivity)]
  linarith

theorem inL_group {cm : ℕ → K} (hcm : Cantor cm) (g : Group) (q mp : ℕ)
    (hc : (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).Ok) {ids : Finset ℕ}
    (hids : ids ⊆ range (2 ^ g.kappa)) (f : Tab K) (T : ℕ → E)
    (hT : InL (pts E cm) ⟨g.logMsg, g.rate, q, g.agree, mp⟩ g.kappa (wordE E ids f) T) :
    ∃ a ∈ listAt cm g ids f, T = flat E g.logMsg g.kappa a := by
  obtain ⟨S, hS, hag⟩ := exists_finset hT.2
  have hdS : 2 ^ g.logMsg - 1 < S.card := lt_of_lt_of_le (d_lt hc) hS
  let P : ℕ → E[X] := fun j => encP g.logMsg fun k => T (k + 2 ^ g.logMsg * j)
  have hdeg : ∀ j, (P j).natDegree ≤ 2 ^ g.logMsg - 1 := fun j => natDegree_encP _ _
  have hev : ∀ j < 2 ^ g.kappa, ∀ x ∈ S, (P j).eval (pts E cm x) = wordE E ids f x j :=
    fun j hj x hx => (eval_encP _ _ _).trans (hag x hx j hj)
  have hzero : ∀ j < 2 ^ g.kappa, j ∉ ids → P j = 0 := by
    intro j hj hnot
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.map ⟨_, pts_inj (E := E) hcm hc⟩) ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
      exact (hev j hj x hx).trans (if_neg hnot)
    · rw [card_map]
      exact lt_of_le_of_lt (hdeg j) hdS
  have hsub : ∀ j ∈ ids, ∃ p₀ : K[X], p₀.map (algebraMap K E) = P j := fun j hj =>
    list_subfield (F := E) _ (cm_inj hcm hc) _ (fun x => f x j) (P j) (hdeg j) S hdS
      fun x hx => (hev j (mem_range.mp (hids hj)) x hx).trans (if_pos hj)
  choose! p₀ hp₀ using hsub
  let a : Tab K := fun j k => if j ∈ ids ∧ k < 2 ^ g.logMsg then coord k (p₀ j) else 0
  have hTa : ∀ j k, k < 2 ^ g.logMsg → j < 2 ^ g.kappa →
      T (k + 2 ^ g.logMsg * j) = algebraMap K E (a j k) := by
    intro j k hk hj
    have h1 : T (k + 2 ^ g.logMsg * j) = coord k (P j) :=
      (coord_encP hk fun k => T (k + 2 ^ g.logMsg * j)).symm
    by_cases hji : j ∈ ids
    · have ha : a j k = coord k (p₀ j) := if_pos ⟨hji, hk⟩
      rw [h1, ← hp₀ j hji, coord_map, ha]
    · have ha : a j k = 0 := if_neg fun h => hji h.1
      rw [h1, hzero j hj hji, map_zero, ha, map_zero]
  refine ⟨a, ⟨fun j k hjk => if_neg fun h => ?_, le_ncard hS fun x hx j hj => ?_⟩, ?_⟩
  · rcases hjk with h' | h'
    · exact h' h.1
    · exact absurd h.2 (not_lt.mpr h')
  · have hjk : j < 2 ^ g.kappa := mem_range.mp (hids hj)
    apply (algebraMap K E).injective
    rw [← enc_map (algebraMap K E), ← enc_congr fun k hk => hTa j k hk hjk]
    exact (hag x hx j hjk).trans (if_pos hj)
  · funext u
    by_cases hu : u < 2 ^ (g.logMsg + g.kappa)
    · have h := hTa (u / 2 ^ g.logMsg) (u % 2 ^ g.logMsg) (Nat.mod_lt _ (by positivity)) (div_lt hu)
      rw [Nat.mod_add_div] at h
      rw [h, flat, if_pos hu]
    · rw [hT.1 u (not_lt.mp hu), flat, if_neg hu]

end Aggregate.Iop.Inner.Open
