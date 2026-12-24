import Common.Hops.Proof.LawVal
import Graupel.Proof.TwoRowsCycle
import Graupel.Witness.RowsSpec
open Graupel.Proof
/-! # Graupel: the rows of the two problems, and the controls -/
noncomputable section
namespace Graupel.RowWitness
open Classical Finset Function Common
open Common (mean ext_mean mean_map mean_bind mean_bind' mean_pure' mean_unif_congr mean_unif_prod)
open Graupel.Proof.Rows (elt_zero elt_times)
open scoped ENNReal
variable {α β : Type}

/-! ## Payloads -/
theorem sbar_zero (i) : keyRowSum i 0 = 0 := by
  funext a k; simp [keyRowSum, Rows.poly_zero, polyConj]
theorem padded_zero {n : ℕ} : padded (0 : Fin n → ℤ) = 0 := by funext k; simp [padded]
theorem payload_zero (sk) (i : Fin rowsUnderSk.length) (h : ¬ switching rowsUnderSk[i]) : payloadSk (sk, 0) 0 0 i = 0 := by
  have ne : rowsUnderSk[i].kind ≠ .switch := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem i.2)).2
  show rowsUnderSk[i].payload (sk, 0) 0 0 = 0
  generalize rowsUnderSk[i] = r at h ne
  have z (p : ℕ) : r.limb (sk, 0) 0 0 p = 0 := by
    unfold switching at h
    unfold Row.limb
    cases k : r.kind <;> simp_all [elt_zero, elt_times, sbar_zero, padded_zero]
  simp [Row.payload, z]
theorem payload_switching {r : Row} (h : switching r) (sk w s γ) : r.payload (sk, w) s γ = r.payload (sk, 0) 0 0 := by
  unfold switching at h
  unfold Row.payload Row.limb
  cases k : r.kind <;> simp_all
theorem payload_unseeded {r : Row} (h : ¬ seeded r) (sk w s γ) : r.payload (sk, w) s γ = r.payload (sk, 0) s γ := by
  unfold seeded at h
  unfold Row.payload Row.limb
  cases k : r.kind <;> simp_all
theorem payloads : Payloads := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun r => ?_, fun i => ?_⟩
  · unfold Row.width seeded
    cases r.kind <;> rfl
  split_ifs with h
  · have target : Rows.Name.S = rowsUnderSk[i].kind.target := by
      unfold switching at h
      revert h
      cases rowsUnderSk[i].kind <;> simp [RowKind.target]
    obtain ⟨x, y, ne⟩ := (Two.Rows.cycle_held.1 _ (List.mem_filter.1 (List.getElem_mem i.2)).1 .S).2 target
    exact ⟨y.S, x.S, fun e => ne ((payload_switching h ..).trans (e.trans (payload_switching h ..).symm))⟩
  · exact fun sk => payload_zero sk i h

/-! ## The dealer's rows -/
attribute [local irreducible] rowsUnderSk
theorem each_push {n : ℕ} (p : Fin n → PMF α) (f : Fin n → α → β) :
    (each n fun i => (p i).map (f i)) = (each n p).map fun v i => f i (v i) := by
  induction n with
  | zero => exact (congrArg PMF.pure (funext fun i => i.elim0)).trans (PMF.pure_map ..).symm
  | succ n ih =>
    refine ext_mean fun g => ?_
    simp only [each, mean_map, mean_bind', mean_pure', ih]
    exact congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg g (funext fun i => Fin.cases rfl (fun _ => rfl) i)))
def cutRows (e : Fin rowsUnderSk.length → Parts) : rowsSk.R := fun i => RingSk.reduce _ (RingSk.element (e i))
theorem off_cut (p : Fin rowsUnderSk.length → PMF Parts) : ((each _ p).map cutRows).map offSeeds =
    (each _ fun i => (p i).map fun v => if seeded rowsUnderSk[i] then 0 else v).map cutRows := by
  rw [each_push, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun e => funext fun i => ?_)
  simp only [comp_apply, offSeeds, cutRows]
  split_ifs
  · rw [elt_zero, map_zero]
  · rfl
theorem off_error (r : Row) : ((partsOf (gauss (Row.width r))).map fun v => if seeded r then 0 else v) =
    r.error.map fun v => if seeded r then 0 else v := by
  unfold Row.width Row.error seeded
  cases r.kind <;> first | rfl | exact (PMF.map_const ..).trans (PMF.map_const ..).symm
theorem noise_off : circularRows.noise.map offSeeds = rowsSk.noise.map offSeeds := by
  have a : circularRows.noise = (each _ fun i : Fin rowsUnderSk.length => partsOf (gauss (Row.width rowsUnderSk[i]))).map cutRows := rfl
  have b : rowsSk.noise = (each _ fun i : Fin rowsUnderSk.length => rowsUnderSk[i].error).map cutRows := rfl
  rw [a, b, off_cut, off_cut]
  simp only [off_error]
theorem off_add (y y' : rowsSk.R) : offSeeds (y + y') = offSeeds y + offSeeds y' := funext fun i => by
  simp only [offSeeds, Pi.add_apply]
  split_ifs
  · rw [add_zero]
  · rfl
theorem dealt : Dealt := fun sk w => ext_mean fun g => by
  have pay : offSeeds (payloadSk (sk, w) 0 0) = offSeeds (payloadSk (sk, 0) 0 0) := funext fun i =>
    ite_congr rfl (fun _ => rfl) fun h => payload_unseeded h ..
  have side (T : Rows) (x m) (f : T.R → rowsSk.R) (add : ∀ y y', f (y + y') = f y + f y') :
      mean ((T.samples true x m).map (Prod.map f f)) g =
        mean (unif T.R) fun a => mean (T.noise.map f) fun e => g (f a, f (-(a * T.into x)) + e + f m) := by
    simp only [Rows.samples, Rows.body, if_true, mean_map, mean_bind, Prod.map, add]
  refine (side circularRows _ _ _ off_add).trans (Eq.trans ?_ (side rowsSk _ _ _ off_add).symm)
  rw [noise_off, pay]

/-! ## The controls -/
theorem chance_once {Q S : Type} {R : Q → Type} [∀ x, Nonempty (R x)] (secret : PMF S) (answer : S → (x : Q) → PMF (R x))
    (x : Q) (f : R x → Bool) : (oracleGame 1 secret answer).chance (fun _ => f <$> call x) =
      (mean secret fun s => mean (answer s x) fun y => if f y then 1 else 0).toReal := by
  rw [oracleGame, Hop.chance_on]
  refine congrArg _ (Eq.trans (b := (secret.bind fun s => (answer s x).map f) true) rfl ?_)
  simp only [PMF.bind_apply, PMF.map_apply, mean, mul_ite, mul_one, mul_zero, eq_comm (a := true)]
/-- An event that never holds at both x and x + u has chance at most 1/2. -/
theorem half {A : Type} [AddGroup A] [Fintype A] (E : A → Prop) (u : A) (h : ∀ x, E x → ¬ E (x + u)) :
    mean (unif A) (fun x => if E x then 1 else 0) ≤ 1 / 2 := by
  have two := mean_unif_congr (Equiv.addRight u) fun x => if E x then (1 : ℝ≥0∞) else 0
  rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_two]
  nth_rw 2 [← two]
  rw [mean, mean, ← ENNReal.tsum_add]
  refine (ENNReal.tsum_le_tsum fun x => ?_).trans (unif A).tsum_coe.le
  by_cases e : E x
  · simp [e, h x e]
  · by_cases e' : E (x + u) <;> simp [e, e']
theorem cross_wins (T : Rows) {S : Type} [CommRing S] [Nontrivial S] (p q : T.R →+* S) (m : T.Sec → T.R)
    (secret : ∀ x, p (T.into x) = q (T.into x)) (zero : ∀ x, p (m x) = 0 ∧ q (m x) = 0)
    {u : T.R} (hu : p u = 1 ∧ q u = 0) : 1 / 4 ≤ advantage
      (fun real => oracleGame 1 T.secret fun x _ => (noiseless T).samples real x (m x)) (crossTest p q) := by
  have real : (oracleGame 1 T.secret fun x _ => (noiseless T).samples true x (m x)).chance (fun _ => crossTest p q) = 1 := by
    refine (chance_once ..).trans ?_
    have one (x a) : p (-(a * T.into x) + 0 + m x) * q a = q (-(a * T.into x) + 0 + m x) * p a := by
      simp only [map_add, map_neg, map_zero, map_mul, secret, zero]; ring
    simp only [Rows.samples, Rows.body, if_true, mean_map, mean_bind, mean_pure', one, decide_true, mean_const,
      ENNReal.toReal_one]
  have ideal : (oracleGame 1 T.secret fun x _ => (noiseless T).samples false x (m x)).chance (fun _ => crossTest p q) ≤ 3 / 4 := by
    refine (chance_once ..).trans_le (ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_)
    simp only [Rows.samples, Bool.false_eq_true, if_false, mean_const, mean_unif_prod, decide_eq_true_eq]
    have inner (a : T.R) : (mean (unif T.R) fun b => if p b * q a = q b * p a then 1 else 0) ≤
        1 / 2 + 1 / 2 * if q a = 0 then 1 else 0 := by
      split_ifs with z
      · rw [mul_one, ENNReal.add_halves]
        exact mean_le _ fun b _ => by split_ifs <;> simp
      · refine le_add_right ((le_of_eq ?_).trans (half (fun b => p b * q a = q b * p a) u fun b e e' => z ?_))
        · congr
        · rw [map_add, map_add, hu.1, hu.2] at e'
          linear_combination e' - e
    have outer := half (fun a => q a = 0) 1 fun a e e' => by
      rw [map_add, e, map_one, zero_add] at e'; exact one_ne_zero e'
    calc _ ≤ mean (unif T.R) fun a => 1 / 2 + 1 / 2 * if q a = 0 then 1 else 0 := mean_mono _ fun a _ => inner a
      _ = 1 / 2 + 1 / 2 * mean (unif T.R) fun a => if q a = 0 then 1 else 0 := by
        rw [mean_add, mean_const, mean_mul]
      _ ≤ 1 / 2 + 1 / 2 * (1 / 2) := by gcongr
      _ = .ofReal (3 / 4) := by
        rw [show (1 / 2 : ℝ≥0∞) = .ofReal (1 / 2) by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  exact le_trans (by linarith) (le_abs_self _)
theorem openingControl : OpeningControl := by
  have : Nontrivial LockRing := ⟨LockRing.element 1, LockRing.element 0, fun e => absurd
    ((ZMod.intCast_eq_intCast_iff ..).1 ((Two.Rows.cut8_iff ..).1 e 0)) (by decide +kernel)⟩
  exact cross_wins openingRows (Pi.evalRingHom _ 0) (Pi.evalRingHom _ 1) (fun _ => 0)
    (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) (u := Pi.single 0 1) ⟨by simp, by simp⟩
/-- An element modulo Q, read modulo M = Q. -/
def recast {Q M : ℕ} (h : Q = M) : RingSk.Mod Q →+* RingSk.Mod M := h ▸ RingHom.id _
theorem recast_out {Q M : ℕ} (h : Q = M) (y : RingSk.Mod Q) : RingSk.reduce M y.out = recast h y := by
  subst h; exact Ideal.Quotient.mk_out y
theorem recast_cut {Q M : ℕ} (h : Q = M) (y) : recast h (RingSk.reduce Q y) = RingSk.reduce M y := by subst h; rfl
theorem nontrivial_mod {Q : ℕ} (h : 1 < Q) : Nontrivial (RingSk.Mod Q) := ⟨RingSk.reduce _ (RingSk.element 0), RingSk.reduce _ (RingSk.element 1), fun e => by
  have := Int.le_of_dvd one_pos ((Rows.cut_elt_iff ..).1 e 0 0).dvd
  omega⟩
theorem two_rows : ∃ i j : Fin rowsUnderSk.length, j ≠ i ∧ rowsUnderSk[j].Q = rowsUnderSk[i].Q ∧ 1 < rowsUnderSk[i].Q ∧ ¬ switching rowsUnderSk[i] ∧
    ¬ switching rowsUnderSk[j] := ⟨⟨36, by decide +kernel⟩, ⟨37, by decide +kernel⟩, by decide +kernel⟩
/-- Row i of a table, in the ring modulo M. -/
def rowHom {M : ℕ} (i : Fin rowsUnderSk.length) (e : rowsUnderSk[i].Q = M) : rowsSk.R →+* RingSk.Mod M :=
  (recast e).comp (Pi.evalRingHom _ i)
theorem rowHom_apply {M : ℕ} (i : Fin rowsUnderSk.length) (e : rowsUnderSk[i].Q = M) (y : rowsSk.R) : rowHom i e y = recast e (y i) := rfl
theorem read_eq {M : ℕ} (i : Fin rowsUnderSk.length) (e : rowsUnderSk[i].Q = M) : readRow M i = ⇑(rowHom i e) :=
  funext fun _ => recast_out e _
theorem rowHom_into {M : ℕ} (i : Fin rowsUnderSk.length) (e : rowsUnderSk[i].Q = M) (sk) :
    rowHom i e (circularRows.into sk) = RingSk.reduce M (RingSk.element sk) := recast_cut e _
theorem rowHom_payload {M : ℕ} (i : Fin rowsUnderSk.length) (e : rowsUnderSk[i].Q = M) (k : ¬ switching rowsUnderSk[i]) (sk) :
    rowHom i e (payloadSk (sk, 0) 0 0) = 0 := by
  rw [rowHom_apply, payload_zero sk i k, map_zero]
theorem circular_wins {M : ℕ} {i j : Fin rowsUnderSk.length} (ne : j ≠ i) (e : rowsUnderSk[i].Q = M) (e' : rowsUnderSk[j].Q = M) (big : 1 < M)
    (k : ¬ switching rowsUnderSk[i]) (k' : ¬ switching rowsUnderSk[j]) : 1 / 4 ≤ advantage (fun real => oracleGame 1 circularRows.secret
      fun sk _ => (noiseless circularRows).samples real sk (payloadSk (sk, 0) 0 0)) (crossTest (readRow M i) (readRow M j)) := by
  have := nontrivial_mod big
  have a : rowHom i e (Pi.single i 1) = 1 := by rw [rowHom_apply, Pi.single_eq_same, map_one]
  have b : rowHom j e' (Pi.single i 1) = 0 := by rw [rowHom_apply, Pi.single_eq_of_ne ne, map_zero]
  rw [read_eq i e, read_eq j e']
  exact cross_wins circularRows (rowHom i e) (rowHom j e') (fun sk => payloadSk (sk, 0) 0 0)
    (fun sk => (rowHom_into i e sk).trans (rowHom_into j e' sk).symm)
    (fun sk => ⟨rowHom_payload i e k sk, rowHom_payload j e' k' sk⟩) ⟨a, b⟩
theorem circularControl : CircularControl :=
  let ⟨i, j, ne, e, big, k, k'⟩ := two_rows
  ⟨_, i, j, circular_wins ne rfl e big k k'⟩
end Graupel.RowWitness
