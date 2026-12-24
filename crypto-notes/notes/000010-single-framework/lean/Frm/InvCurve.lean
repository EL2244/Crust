import Frm.InvEcdsa
import Standards.Sp800186
namespace Frm.Inv
open Comp Lean.Grind Classical
attribute [local instance] Semiring.natCast

/-- Affine coordinates in F of the points other than 0, on y² = x³ + a x + b, and a numbering of F by numbers below q. -/
structure Curve (F G : Type) [Field F] [Zero G] (q : Nat) where
  a : F
  b : F
  x : G → F
  y : G → F
  on : ∀ R, R ≠ 0 → y R * y R = x R * x R * x R + a * x R + b
  inj : ∀ R R', R ≠ 0 → R' ≠ 0 → x R = x R' → y R = y R' → R = R'
  num : F → Nat
  num_lt : ∀ c, num c < q
  num_inj : ∀ c c', num c = num c' → c = c'
/-- The abscissa as a number, reduced modulo the characteristic of K. -/
def Curve.conv {F G : Type} [Field F] [Zero G] {q : Nat} (E : Curve F G q) (K : Type) [Field K] (R : G) : K := (E.num (E.x R) : K)
/-- ⌈q / p⌉. -/
def ceilDiv (q p : Nat) : Nat := (q + p - 1) / p

theorem length_le_of_fibres {α : Type} (f : α → Nat) (t : Nat) : ∀ (M : Nat) (l : List α), (∀ x ∈ l, f x < M) →
    (∀ j, (l.filter fun x => f x == j).length ≤ t) → l.length ≤ t * M
  | 0, l, h, _ => by cases l with | nil => simp | cons x l => exact absurd (h x (by simp)) (by omega)
  | M + 1, l, h, h' => by
    have a := List.length_eq_countP_add_countP (fun x => f x == M) (l := l)
    simp only [List.countP_eq_length_filter] at a
    have b := length_le_of_fibres f t M (l.filter fun x => decide ¬ (f x == M) = true)
      (fun x hx => by have := List.mem_filter.1 hx; have := h x this.1; simp at *; omega)
      fun j => Nat.le_trans ((List.filter_sublist.filter _).length_le) (h' j)
    have := h' M
    rw [Nat.mul_succ]; omega
theorem length_le_two {α : Type} {l : List α} (hn : l.Nodup) (h : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a = b ∨ a = c ∨ b = c) : l.length ≤ 2 := by
  match l, hn, h with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_succ _
  | [_, _], _, _ => exact Nat.le_refl _
  | a :: b :: c :: _, hn, h =>
    have := h a (by simp) b (by simp) c (by simp)
    simp only [List.nodup_cons, List.mem_cons, _root_.not_or] at hn
    grind

variable {Pt K F G In HX HY A C : Type} [Field K] [Field F] [Mod K G] {p q : Nat}
/-- Each abscissa belongs to at most two points. -/
theorem Curve.two_points (E : Curve F G q) {R S T : G} (hR : R ≠ 0) (hS : S ≠ 0) (hT : T ≠ 0) (h : E.x R = E.x S) (h' : E.x R = E.x T) :
    R = S ∨ R = T ∨ S = T := by
  have a := E.on R hR; have b := E.on S hS; have c := E.on T hT
  rw [← h] at b; rw [← h'] at c
  have : E.y R = E.y S ∨ E.y R = E.y T ∨ E.y S = E.y T := by
    generalize E.y R = r at *; generalize E.y S = s at *; generalize E.y T = t at *
    have e1 : (r - s) * (r + s) = 0 := by grind
    have e2 : (r - t) * (r + t) = 0 := by grind
    grind
  exact this.imp (E.inj _ _ hR hS h) (Or.imp (E.inj _ _ hR hT h') (E.inj _ _ hS hT (h.symm.trans h')))
/-- **t ≤ 2 ⌈q / p⌉**: at most ⌈q / p⌉ abscissas have a given residue modulo p, and each belongs to at most two points. -/
theorem curve_fibres [IsCharP K p] (hp : 0 < p) (E : Curve F G q) {u : List K} (hu : u.Nodup) {g : G} (hg : g ≠ 0) :
    Fibres u g (E.conv K) (2 * ceilDiv q p) := fun c => by
  have nz0 : ∀ k : K, k ≠ 0 → k •• g ≠ 0 := fun k hk z => hk (free hg z)
  refine length_le_of_fibres (fun k => E.num (E.x (k •• g)) / p) 2 _ _ (fun k _ => ?_) fun j => length_le_two ((hu.filter _).filter _ |>.filter _) ?_
  · have := E.num_lt (E.x (k •• g))
    have a := Nat.div_add_mod (q + p - 1) p
    have b := Nat.mod_lt (q + p - 1) hp
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]; unfold ceilDiv; omega
  · have m : ∀ k ∈ (((nz u).filter fun k => decide (E.conv K (k •• g) = c)).filter fun k => E.num (E.x (k •• g)) / p == j),
        k ≠ 0 ∧ E.conv K (k •• g) = c ∧ E.num (E.x (k •• g)) / p = j := fun k hk => by
      have a := List.mem_filter.1 hk; have b := List.mem_filter.1 a.1
      exact ⟨by simpa using (List.mem_filter.1 b.1).2, by simpa using b.2, by simpa using a.2⟩
    have same : ∀ {k k' : K}, E.conv K (k •• g) = c ∧ E.num (E.x (k •• g)) / p = j →
        E.conv K (k' •• g) = c ∧ E.num (E.x (k' •• g)) / p = j → E.x (k •• g) = E.x (k' •• g) := fun {k k'} a b => by
      have r := (IsCharP.natCast_ext_iff (α := K) p).1 (a.1.trans b.1.symm)
      refine E.num_inj _ _ ?_
      rw [← Nat.div_add_mod (E.num (E.x (k •• g))) p, ← Nat.div_add_mod (E.num (E.x (k' •• g))) p, r, a.2, b.2]
    have inj : ∀ {k k' : K}, k •• g = k' •• g → k = k' := fun {k k'} e => by
      have : (k + -1 * k') •• g = 0 := by rw [Mod.add_smul, Mod.mul_smul, e, Lss.add_neg]
      have := free hg this; grind
    intro a ha b hb d hd
    have a' := m a ha; have b' := m b hb; have d' := m d hd
    exact (E.two_points (nz0 a a'.1) (nz0 b b'.1) (nz0 d d'.1) (same a'.2 b'.2) (same a'.2 d'.2)).imp inj (Or.imp inj inj)

theorem nz_length {u : List K} (hu : All u) : (nz u).length = u.length - 1 := by
  have a := List.length_eq_countP_add_countP (fun x : K => decide (x ≠ 0)) (l := u)
  have b : u.countP (fun x => decide ¬ decide (x ≠ 0) = true) = u.count 0 := by
    rw [List.count_eq_countP]; congr 1; funext x; by_cases c : x = 0 <;> simp [c]
  rw [b, hu.nodup.count, if_pos (hu.mem 0), List.countP_eq_length_filter] at a
  unfold nz; omega

variable (P : Pol Pt) (n : Nat) (uY : List HY) (pt : In → HX) (hs : HY → K) {u : List K} {g : G}
/-- **ECDSA on a curve of order p over a field of q elements**: the error for each slot is 2 ⌈q / p⌉ / (p − 1) for the signer
with no second draw, and twice that for the signer of the standards. -/
theorem ecdsa_curve [IsCharP K p] (E : Curve F G q) (hu : All u) (hl : u.length = p) (hg : g ≠ 0) :
    let D := ecdsaLate u g (E.conv K) pt hs
    let ε : Rat := ((p - 1 : Nat) : Rat)⁻¹ * (2 * ceilDiv q p : Nat)
    Realizes (n * ε) (ideal D.prg P z4 uY (D.src n)) ((simA P n).comp ((ecdsa u g (E.conv K) pt hs).simB n))
      (((ecdsa u g (E.conv K) pt hs).alg (Pt := Pt)).res P true uY) ∧
    Realizes (n * (2 * ε)) (ideal D.prg P z4 uY (D.src n)) ((simA P n).comp ((ecdsaStd u g (E.conv K) pt hs).simB n))
      (((ecdsaStd u g (E.conv K) pt hs).alg (Pt := Pt)).res P true uY) := by
  have ht := curve_fibres (hl ▸ List.length_pos_of_mem (hu.mem 0)) E hu.nodup hg
  have a := ecdsa_late P n uY u g _ pt hs ht
  have b := ecdsa_standard u g _ pt hs uY P n ht
  unfold slotErr at b
  rw [nz_length hu, hl] at a b
  exact ⟨a, b⟩

/-- The order of the group and the size of the field, for P-256 and for secp256k1. -/
def p256 : Nat × Nat := (Standards.Sp800186.P256.n, Standards.Sp800186.P256.p)
def secp256k1 : Nat × Nat := (Standards.Sp800186.secp256k1.n, Standards.Sp800186.secp256k1.p)
/-- For both curves t = 4, and t / (p − 1) lies between 2^-254 and 2^-253. -/
theorem curve_numbers : ∀ c ∈ [p256, secp256k1], 2 * ceilDiv c.2 c.1 = 4 ∧
    1 / 2 ^ 254 < ((c.1 - 1 : Nat) : Rat)⁻¹ * (2 * ceilDiv c.2 c.1 : Nat) ∧
    ((c.1 - 1 : Nat) : Rat)⁻¹ * (2 * ceilDiv c.2 c.1 : Nat) < 1 / 2 ^ 253 := by decide +kernel
/-- At these sizes at most t = 2 ⌈q / p⌉ nonces share an r, and 2^64 slots give an error of at most 2^-188. -/
theorem curve_error [IsCharP K p] (hc : (p, q) ∈ [p256, secp256k1]) (E : Curve F G q) (hu : All u) (hl : u.length = p) (hg : g ≠ 0)
    (hn : n ≤ 2 ^ 64) : Fibres u g (E.conv K) (2 * ceilDiv q p) ∧ n * (2 * slotErr u (2 * ceilDiv q p)) ≤ 1 / 2 ^ 188 := by
  refine ⟨curve_fibres (hl ▸ List.length_pos_of_mem (hu.mem 0)) E hu.nodup hg, ?_⟩
  have b : slotErr u (2 * ceilDiv q p) < 1 / 2 ^ 253 := by
    unfold slotErr; rw [nz_length hu, hl]; exact (curve_numbers _ hc).2.2
  have c : (n : Rat) ≤ (2 ^ 64 : Nat) := Rat.natCast_le_natCast.2 hn
  have d := Rat.mul_le_mul_of_nonneg_right c (slotErr_nonneg u (2 * ceilDiv q p))
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt b) (Rat.natCast_nonneg (a := 2 ^ 64))
  have f : ((2 ^ 64 : Nat) : Rat) * (1 / 2 ^ 253) * 2 = 1 / 2 ^ 188 := by decide +kernel
  rw [← f]; generalize ((2 ^ 64 : Nat) : Rat) * (1 / 2 ^ 253) = z at *; grind
/-- **Threshold ECDSA at the sizes of P-256 and secp256k1**, on any MPC layer with error δ and up to 2^64 slots: a forgery is
an EUF-CMA forgery of ECDSA, up to δ + 2^-188. -/
theorem ecdsa_256 [IsCharP K p] (hc : (p, q) ∈ [p256, secp256k1]) (E : Curve F G q) (hu : All u) (hl : u.length = p) (hg : g ≠ 0)
    (hn : n ≤ 2 ^ 64) (B : BoxPar Pt (V K) (W K G)) (hP : B.cor = P.cor) (hB : B.Reads) (h0 : B.x0 = z4) {δ : Rat}
    {R : Res (BH Pt (Lab Nat In) (V K) (W K G)) (BB (Pub Pt G Unit) (W K G)) A C} {σ}
    (h : Realizes δ R σ ((box B).on ((ecdsaLate u g (E.conv K) pt hs).src n))) (T) :
    forge P true (ecdsaVf g (E.conv K) pt hs) (scheme (ecdsaLate u g (E.conv K) pt hs).prg P uY R) T ≤
      cma (ecdsaStd u g (E.conv K) pt hs).alg (ecdsaVf g (E.conv K) pt hs) uY (Ev.toCma (((((σ.left HX HY).right _ _).comp
        (simRun (ecdsaLate u g (E.conv K) pt hs).prg P B _ _)).comp
        ((simA P n).comp ((ecdsaStd u g (E.conv K) pt hs).simB n))).absorb T)) + (δ + 1 / 2 ^ 188) := by
  have c := curve_error n hc E hu hl hg hn
  exact Rat.le_trans (ecdsa_engine u g _ pt hs uY P n c.1 B hP hB h0 h T) (Rat.add_le_add_left.2 (Rat.add_le_add_left.2 c.2))

section small
open Arith
instance : FermatPrime 101 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 101 → r ≠ 0 → r ^ 100 % 101 = 1 := by decide +kernel
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩
instance : FermatPrime 103 := ⟨by decide, fun x hx => by
  have : ∀ r, r < 103 → r ≠ 0 → r ^ 102 % 103 = 1 := by decide +kernel
  rw [Nat.pow_mod]; exact this _ (Nat.mod_lt _ (by decide)) hx⟩
end small

end Frm.Inv
