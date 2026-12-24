import Faest.QProof.IcmSanity
import Faest.QProof.QSanityDeutsch
import Faest.QProof.IcmCipher
/-! Deutsch's algorithm on two cipher calls. -/
namespace Faest.QI
open Prog hiding pure bind
open Deutsch Ideal
variable {S : Sig} {κ n m d : Nat} {α : Type}

def cs (c0 c1 : CipherQ κ n) (w : Fin 4) : CipherQ κ n := if w.val < 2 then c0 else c1
def flip (t : BitVec n → Bool) (y : BitVec n) (w : Fin 4) : Fin 4 := if t y then sw w else w

def two (c0 c1 : CipherQ κ n) (t : BitVec n → Bool) : SuperQ κ n 4 where
  c := cs c0 c1
  put := flip t
  keeps y w := by
    have : ∀ w, (sw w).val < 2 ↔ w.val < 2 := by decide
    have : ∀ w, sw (sw w) = w := by decide
    unfold flip cs; cases t y <;> simp [*]

/-- Outputs whether `t` agrees on the two answers. -/
def same (c0 c1 : CipherQ κ n) (t : BitVec n → Bool) : QProg (S.qcipher κ n 4) m 4 Bool :=
  .gate prep prep_short (.query (S := S.qcipher κ n 4) (.super (two c0 c1 t)) fun _ => .gate had had_short
    (.measure (fun w => decide (w.val < 2)) .pure))

/-- The weight of each outcome. -/
theorem same_weight (c0 c1 : CipherQ κ n) (t) (g : CipherQ κ n → BitVec n) (v : Bool) :
    qnorm (cut (fun w => decide (w.val < 2)) v (applyGate had fun i =>
      applyGate prep (qinit 4) (flip t (g (cs c0 c1 i)) i))) = b2r (v == (t (g c0) == t (g c1))) := by
  have e0 : cs c0 c1 0 = c0 := rfl
  have e1 : cs c0 c1 1 = c0 := rfl
  have e2 : cs c0 c1 2 = c1 := rfl
  have e3 : cs c0 c1 3 = c1 := rfl
  simp only [qnorm, cut, applyGate, sum4, e0, e1, e2, e3, flip]
  cases t (g c0) <;> cases t (g c1) <;> cases v <;> decide +kernel

theorem calls_same (c0 c1 : CipherQ κ n) (t) : (same (S := S) (m := m) c0 c1 t).Calls 1 0 :=
  ⟨⟨Nat.le_refl _, fun _ _ => trivial⟩, fun _ _ => trivial⟩

theorem prob_const {p : QProg (RO m) m d Bool} {c : Rat} (h : ∀ H, p.run H (qinit d) b2r = c) : probQROM p = c := by
  obtain ⟨N, hN⟩ := probQROM_large p
  obtain ⟨L, _, hL⟩ := exists_covers N
  rw [hN L hL, funext h]
  exact Es_of_free (free_const (fun _ => True) c) (fun _ _ => trivial) _

theorem run_same (H : Fn m) (c0 c1 : CipherQ κ n) (t) (E : Cipher κ n) (f : Bool → Bool) :
    (((same (S := RO m) c0 c1 t).given E).bind fun b => .pure (f b)).run H (qinit 4) b2r =
      b2r (f (t (E.answer c0) == t (E.answer c1))) := by
  simp only [same, QProg.given, QProg.bind, QProg.run, QProg.runK, Laws.apply_perm, two, same_weight]
  cases (t (E.answer c0) == t (E.answer c1)) <;> simp [b2r] <;> grind

/-- The weight of a right answer. -/
noncomputable def right (H : Fn m) (B : QProg ((RO m).qcipher 1 1 d) m d Bool) (E : Cipher 1 1) (ψ : QState d) : Rat :=
  (B.given E).runK H ψ fun b χ => b2r (b == (E.enc 0 0 == E.dec 1 0)) * qnorm χ

theorem pair_le {H : Fn m} {B : QProg ((RO m).qcipher 1 1 d) m d Bool} (h : B.Calls 0 0) {E E' : Cipher 1 1}
    (e : (E'.enc 0 0 == E'.dec 1 0) = !(E.enc 0 0 == E.dec 1 0)) (ψ) : right H B E ψ + right H B E' ψ ≤ qnorm ψ := by
  unfold right
  rw [given_indep h E' E, ← runK_add, e]
  refine Rat.le_trans (runK_mono H _ (fun a χ => ?_) ψ) (runK_norm H _ ψ)
  cases a <;> cases (E.enc 0 0 == E.dec 1 0) <;> simp [b2r] <;> grind

theorem swap_bit (a b : BitVec 1) : (swap 0 1 a == b) = !(a == b) ∧ (a == swap 0 1 b) = !(a == b) := by
  revert a b; decide

theorem half_of {f g : Cipher 1 1 → Rat} {c} (e : icm g = icm f) (h : ∀ E, f E + g E ≤ c) : icm f ≤ c / 2 := by
  have : icm (fun E => f E + g E) ≤ c := expect_le _ h
  rw [show icm (fun E => f E + g E) = icm f + icm g from expect_add _ _ _] at this
  grind

theorem right_le (H : Fn m) (B : QProg ((RO m).qcipher 1 1 d) m d Bool) (h : B.Calls 0 1) (ψ) :
    icm (fun E => right H B E ψ) ≤ qnorm ψ / 2 := by
  induction B generalizing ψ with
  | pure a =>
    refine half_of (icm_swapIn (1, 0, 1) _) fun E => pair_le (B := .pure a) ⟨trivial, trivial⟩ ?_ ψ
    exact (swap_bit _ _).2
  | unif j k ih =>
    refine Rat.le_trans (Std.le_of_eq (expect_avg_comm _ fun E i => right H (k i) E ψ)) ?_
    exact avg_le fun i => ih i ⟨h.1 i, h.2 i⟩ ψ
  | query q k ih =>
    cases q with
    | ask q => exact ih _ ⟨h.1 _, h.2 _⟩ ψ
    | super u => exact absurd h.1.1 (by decide)
    | call c =>
      have h0 r : (k r).Calls 0 0 := ⟨h.1 r, h.2.2 r⟩
      show icm (fun E => right H (k (E.answer c)) E ψ) ≤ _
      by_cases e : c.key = 0
      · refine half_of (icm_swapIn (1, 0, 1) _) fun E => ?_
        have : (E.swapIn (1, 0, 1)).answer c = E.answer c := by simp [Cipher.answer, Cipher.swapIn, e]
        rw [this]; exact pair_le (h0 _) (swap_bit _ _).2 ψ
      · refine half_of (icm_swapOut 0 0 1 _) fun E => ?_
        have : (swapOut E 0 0 1).answer c = E.answer c := by simp only [Cipher.answer, swapOut, ite_eq_right e]
        rw [this]; exact pair_le (h0 _) (swap_bit _ _).1 ψ
  | gate U hU k ih => have := ih h (applyGate U ψ); have := hU ψ; show icm (fun E => right H k E (applyGate U ψ)) ≤ _; grind
  | measure b k ih =>
    have h1 := ih true ⟨h.1 _, h.2 _⟩ (cut b true ψ)
    have h2 := ih false ⟨h.1 _, h.2 _⟩ (cut b false ψ)
    have := H3.qn_cut b ψ
    refine Rat.le_trans (Std.le_of_eq (expect_add _ (fun E => right H (k true) E (cut b true ψ))
      fun E => right H (k false) E (cut b false ψ))) ?_
    unfold icm at h1 h2; grind
  | qquery x put hk k ih =>
    have := ih ⟨by simpa [QProg.AtMost] using h.1, by simpa [QProg.AtMost] using h.2⟩ fun w => ψ (put (H (x w)) w)
    rwa [H3.qn_put hk] at this

theorem qCipherDeutsch : QCipherDeutsch := fun m => by
  refine ⟨⟨same ⟨true, 0, 0⟩ ⟨false, 1, 0⟩ (· == 1), calls_same .., fun h => absurd h.1.1 (by decide), fun E =>
    prob_const fun H => ?_⟩, fun d B h => ?_⟩
  · rw [run_same]
    show b2r (((E.enc 0 0 == 1) == (E.dec 1 0 == 1)) == _) = 1
    generalize E.enc 0 0 = a; generalize E.dec 1 0 = b
    revert a b; decide +kernel
  · obtain ⟨N, hN⟩ := expect_large (idealCipher 1 1) fun E => (B.given E).bind fun b => .pure (b == (E.enc 0 0 == E.dec 1 0))
    obtain ⟨L, _, hL⟩ := exists_covers N
    refine Rat.le_trans (Std.le_of_eq (hN L hL)) (Es_le fun H => ?_)
    have := right_le H B h (qinit d)
    have := qn_qinit (d := d)
    simp only [run_bind]
    show icm (fun E => right H B E (qinit d)) ≤ _
    grind

/-! ### Two keys with one call -/

def search (C : Ctx) : C.QAdv C.QPrpSig 4 Bool :=
  .query (S := C.QPrpSig.qcipher C.P.lam 128 4) (.ask (.prp 0)) fun (y : Block) =>
    (same ⟨true, 0, 0⟩ ⟨true, 1, 0⟩ (· == y)).bind fun b => .pure (!b)

def one (E : Cipher κ 128) (y : Block) : Rat := b2r (!((E.enc 0 0 == y) == (E.enc 1 0 == y)))

theorem real_search (C : Ctx) (E : C.Ciph) : (C.withE E).qPrpReal ((search C).given E) = avg fun k => one E (E.enc k 0) := by
  rw [Ctx.qPrpReal, probQROM_bits]
  refine avg_congr fun k => prob_const fun H => ?_
  exact run_same H ⟨true, 0, 0⟩ ⟨true, 1, 0⟩ (· == E.enc k 0) E (!·)

theorem ev_noOracle (H : Fn m) (p : Prog Sig.empty α) (f) : (p.noOracle : Prog (RO m) α).ev H f = p.expect f := by
  induction p with
  | pure a => rfl
  | unif j k ih => rw [expect_unif]; exact avg_congr ih
  | query q _ _ => exact nomatch q

theorem ideal_search (C : Ctx) (E : C.Ciph) : C.qPrpIdeal ((search C).given E) = avg (one E) := by
  refine prob_const fun H => ?_
  have lp (f : Block → Rat) : (lazyPerm 0 []).expect (fun r => f r.1) = avg f := by
    rw [expect_lazyPerm_fresh (t := []) rfl List.nodup_nil (Nat.two_pow_pos _), ← Guess.lsum_unused]
    simp only [List.map_nil, List.length_nil]
    congr 1; decide +kernel
  rw [← lp, ← ev_noOracle H]
  simp only [search, QProg.given, QProg.simulate, Ctx.qPrpIdealOracle, QProg.bind_assoc, QProg.run, runK_ofProg_bind]
  exact congrArg _ (funext fun r => run_same H ⟨true, 0, 0⟩ ⟨true, 1, 0⟩ (· == r.1) E (!·))

theorem one_le (E : Cipher κ 128) : avg (one E) ≤ 2 / 2 ^ 128 := by
  have := avg_ind_le_length (p := (· ∈ [E.enc 0 0, E.enc 1 0])) _ fun _ h => h
  rw [card_bitVec] at this
  refine Rat.le_trans (avg_mono fun y => ?_) (Rat.le_trans this (by simp only [List.length]; decide +kernel))
  by_cases h : y ∈ [E.enc 0 0, E.enc 1 0]
  · rw [ind_true h]; exact (b2r_range _).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rw [one, beq_false_of_ne (Ne.symm h.1), beq_false_of_ne (Ne.symm h.2)]; exact ind_nonneg _

theorem differ {k k' : BitVec κ} (h : k ≠ k') :
    cexp [] (fun E : Cipher κ 128 => b2r (!(E.enc k 0 == E.enc k' 0))) = 1 - 1 / 2 ^ 128 := by
  refine (Guess.indep 0 [k'] (by simpa using h) WF.nil (fun _ h => nomatch h) fun y ys => b2r (!(y == ys.headD 0))).trans ?_
  refine (cexp_congr (g := fun _ => 1 - 1 / 2 ^ 128) fun E _ _ => ?_).trans (cexp_const WF.nil _)
  have := avg_add (fun y : Block => b2r (!(y == E.enc k' 0))) fun y => ind (y = E.enc k' 0)
  rw [avg_congr (g := fun _ => 1) fun y => by
    rw [← ind_ite]; by_cases e : y = E.enc k' 0 <;> simp [e, b2r] <;> grind, avg_const, avg_ind_eq, card_bitVec] at this
  have e : (1 : Rat) / ((2 ^ 128 : Nat) : Rat) = 1 / 2 ^ 128 := by decide +kernel
  show avg (fun y : Block => b2r (!(y == E.enc k' 0))) = _
  grind

theorem gain_two (h01 : (0 : BitVec κ) ≠ 1) :
    1.99 * ((1 : Nat) / 2 ^ κ) ≤ icm (fun E : Cipher κ 128 => avg fun k => one E (E.enc k 0)) - icm fun E : Cipher κ 128 => avg (one E) := by
  rw [← cexp_nil, ← cexp_nil, cexp_avg]
  have hq : cexp [] (fun E : Cipher κ 128 => avg (one E)) ≤ 2 / 2 ^ 128 := cexp_le WF.nil fun E _ _ => one_le E
  have h1 (k : BitVec κ) (hk : k ∉ [0, 1]) : cexp [] (fun E => one E (E.enc k 0)) = cexp [] fun E => avg (one E) :=
    Guess.indep 0 [0, 1] hk WF.nil (fun _ h => nomatch h) fun y ys => b2r (!((ys.headD 0 == y) == (ys.getD 1 0 == y)))
  generalize cexp [] (fun E : Cipher κ 128 => avg (one E)) = q at *
  have h2 (a : BitVec κ) : avg (fun k => ind (k = a)) = 1 / 2 ^ κ := by
    rw [avg_ind_eq, card_bitVec, Rat.natCast_pow]; rfl
  rw [avg_congr (g := fun k => q + (1 - 1 / 2 ^ 128 - q) * (ind (k = 0) + ind (k = 1))) fun k => ?_, avg_add, avg_const,
    avg_mul_left, avg_add, h2, h2]
  · have p : (0 : Rat) ≤ 1 / 2 ^ κ := h2 0 ▸ avg_nonneg fun _ => ind_nonneg _
    have b : (1.99 : Rat) ≤ 2 * (1 - 1 / 2 ^ 128 - q) := by
      have : (1.99 : Rat) ≤ 2 * (1 - 1 / 2 ^ 128 - 2 / 2 ^ 128) := by decide +kernel
      grind
    have := Rat.mul_le_mul_of_nonneg_right b p
    show 1.99 * ((1 : Rat) / 2 ^ κ) ≤ _
    grind
  · by_cases e0 : k = 0
    · subst e0
      rw [ind_true rfl, ind_false h01, cexp_congr (g := fun E => b2r (!(E.enc 1 0 == E.enc 0 0))) fun E _ _ => by
        simp [one], differ h01.symm]; grind
    · by_cases e1 : k = 1
      · subst e1
        rw [ind_true rfl, ind_false e0, cexp_congr (g := fun E => b2r (!(E.enc 0 0 == E.enc 1 0))) fun E _ _ => by
          simp [one], differ h01]; grind
      · rw [h1 k (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨e0, e1⟩), ind_false e0, ind_false e1]; grind

theorem qCipherGrover : QCipherGrover := fun s T b => by
  have h01 : (0 : BitVec (faest s T b).P.lam) ≠ 1 := by show (0 : BitVec s.params.lam) ≠ 1; clear T; cases s <;> decide
  generalize faest s T b = C at h01
  refine ⟨search C, ⟨fun _ => ⟨Nat.le_refl _, fun _ _ => trivial⟩, fun _ _ _ => trivial⟩, ?_⟩
  simp only [real_search, ideal_search]
  exact gain_two h01

end Faest.QI
