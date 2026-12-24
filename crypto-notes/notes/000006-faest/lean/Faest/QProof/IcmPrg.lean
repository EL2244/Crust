import Faest.QProof.IcmAvg
import Faest.QProof.IcmCipher
import Faest.Proof.IdealOwKeys
import Faest.Proof.IdealOwEm
/-! The theorem `QIdealPRG`. -/
namespace Faest.QI.Prg
open Prog hiding pure bind
open Ideal Ideal.Ow
variable {κ n : Nat} {Ω Y : Type}

theorem close_expect (μ : Prog Sig.empty Ω) {P : Ω → Prop} (hP : All P μ) {f g : Ω → Rat} {a : Rat}
    (h : ∀ ω, P ω → Close (f ω) (g ω) a) : Close (μ.expect f) (μ.expect g) a := by
  have h1 := expect_mono_on hP (f := f) (g := fun ω => g ω + a) fun ω e => by have := (h ω e).1; grind
  have h2 := expect_mono_on hP (f := g) (g := fun ω => f ω + a) fun ω e => by have := (h ω e).2; grind
  rw [expect_add, expect_const] at h1 h2
  constructor <;> grind

theorem close_avg [Enum Ω] [Nonempty Ω] {f g : Ω → Rat} {a : Rat} (h : ∀ ω, Close (f ω) (g ω) a) :
    Close (avg f) (avg g) a := by
  have h1 := avg_mono (f := f) (g := fun ω => g ω + a) fun ω => by have := (h ω).1; grind
  have h2 := avg_mono (f := g) (g := fun ω => f ω + a) fun ω => by have := (h ω).2; grind
  rw [avg_add, avg_const] at h1 h2
  constructor <;> grind

def keyProg (l : Nat) : Prog Sig.empty (BitVec l) :=
  .unif 2 fun t => (bits (l - 2)).bind fun hi => .pure (BitVec.ofNat _ (4 * hi.toNat + t.val))

theorem expect_keyProg (l : Nat) (f : BitVec l → Rat) :
    (keyProg l).expect f = lsum (keyList l) f / (keyList l).length := by
  simp only [keyProg, expect_unif, expect_bind, expect_bits, expect_pure]
  rw [← avg_prod (fun p : Fin 3 × BitVec (l - 2) => f (BitVec.ofNat l (4 * p.2.toNat + p.1.val))),
    keyList_card, keyList, lsum_map]; rfl

theorem key_rare {l : Nat} (hl : 2 ≤ l) {p : BitVec l → Bool} (s : List (BitVec l)) (h : ∀ k, p k = true → k ∈ s) :
    ((keyProg l).bind fun k => .pure (p k)).prob ≤ s.length * (4 / (3 * 2 ^ l)) := by
  have hN : (0 : Rat) < 2 ^ l := Rat.pow_pos (by decide)
  rw [prob_eq, expect_bind]
  simp only [expect_pure]
  rw [expect_keyProg, keyList_length hl]
  refine Rat.le_trans (div_le_div_right' (by grind) (lsum_ind_le_length (keyList_nodup hl) fun k _ => h k))
    (aes_le_of_eq ?_)
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  grind

/-- What one-way to hiding says of a family of programs. -/
def Blind (V : Y → Cipher κ n → Rat) (w : Rat) : Prop :=
  ∀ y (Ω : Type) (μ : Prog Sig.empty Ω) (G : Ω → Cipher κ n) (E : Cipher κ n) (ε : Rat), 0 ≤ ε →
    (∀ z, (μ.bind fun ω => .pure ((G ω).answer z != E.answer z)).prob ≤ ε) →
    Close (μ.expect fun ω => V y (G ω)) (V y E) (ε * w)

theorem blind {m d : Nat} (B : Y → CP (RO m) κ n m d Bool) {p c : Nat} (h : ∀ y, (B y).Calls p c) :
    Blind (fun y E => probQROM ((B y).given E)) (if c = 0 then 8 * p * p else 16 * p * p + 2 * c : Rat) :=
    fun y Ω μ G E ε h0 hr => by
  have := avgO2H κ n m d Ω μ G E ε hr (B y) p c (h y)
  have q := Rat.mul_nonneg h0 (sq_pos (p : Rat))
  split at this
  · rename_i e; subst e
    obtain ⟨a, b⟩ := this
    rw [ite_eq_left rfl]
    constructor <;> grind
  · rename_i e
    obtain ⟨a, b⟩ := this
    rw [ite_eq_right e]
    constructor <;> grind

theorem icm_key (k k' : BitVec κ) (f : (BitVec n → BitVec n) → Rat) :
    icm (fun E : Cipher κ n => f (E.enc k)) = icm fun E : Cipher κ n => f (E.enc k') := by
  rw [← icm_setKey k k' fun E : Cipher κ n => f (E.enc k)]
  simp only [setKey, ite_true]
  exact expect_const _ _

theorem aes_side {V : Y → Cipher κ n → Rat} {w} (hV : Blind V w) (hl : 2 ≤ κ) (φ : (BitVec n → BitVec n) → Y) :
    Close ((keyProg κ).expect fun k => icm fun E => V (φ (E.enc k)) E)
      ((keyProg κ).expect fun k => icm fun E' : Cipher κ n => icm (V (φ (E'.enc k)))) (4 / (3 * 2 ^ κ) * w) := by
  have hN : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have e1 (k : BitVec κ) : (icm fun E => V (φ (E.enc k)) E) =
      icm fun E => icm fun E' : Cipher κ n => V (φ (E'.enc 0)) (setKey E k E' 0) := by
    rw [← icm_setKey k (0 : BitVec κ) fun E => V (φ (E.enc k)) E]
    simp only [setKey, ite_true]
  have e2 (k : BitVec κ) : (icm fun E' : Cipher κ n => icm (V (φ (E'.enc k)))) =
      icm fun E => icm fun E' : Cipher κ n => V (φ (E'.enc 0)) E := by
    rw [icm_key k 0 fun e => icm (V (φ e))]
    exact expect_comm _ _ _
  simp only [e1, e2, expect_const]
  unfold icm
  rw [expect_comm]
  refine close_expect _ (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun E _ => ?_
  rw [expect_comm]
  refine close_expect _ (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun E' _ => ?_
  refine hV _ _ _ (fun k => setKey E k E' 0) E _ (Rat.le_of_lt (div_pos' (by decide) (by grind))) fun z => ?_
  have := key_rare hl (p := fun k => (setKey E k E' 0).answer z != E.answer z) [z.key] fun k h => by
    refine List.mem_singleton.2 (Classical.byContradiction fun e => ?_)
    have e' : z.key ≠ k := fun x => e x.symm
    simp [Cipher.answer, setKey, e'] at h
  simpa using this

theorem icm_plant (x0 : BitVec κ) (k : BitVec n) (W : BitVec n → Cipher κ n → Rat) :
    icm (fun E => W (E.enc x0 k ^^^ k) E) = avg fun y => icm fun E => W y (program E x0 [(k, y ^^^ k)]) := by
  have hN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have e (y : BitVec n) := icm_program x0 (l := [(k, y ^^^ k)]) (by simp) (by simp) (W y)
  simp only [← e, ff, List.length_singleton, List.mem_singleton, forall_eq]
  rw [avg_mul_right, avg, card_bitVec]
  unfold icm
  rw [← expect_lsum]
  have (E : Cipher κ n) : lsum Enum.elems (fun y => ind (E.enc x0 k = y ^^^ k) * W y E) = W (E.enc x0 k ^^^ k) E := by
    rw [lsum_congr (g := fun y => ind (y = E.enc x0 k ^^^ k) * W (E.enc x0 k ^^^ k) E) fun y _ => by
      by_cases h : y = E.enc x0 k ^^^ k
      · rw [ind_true h, ind_true (by rw [h, xor_cancel]), h]
      · rw [ind_false h, ind_false fun h' => h (by rw [h', xor_cancel]), Rat.zero_mul, Rat.zero_mul],
      lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.one_mul]
  simp only [this]
  push_cast
  have := Rat.mul_inv_cancel ((2 : Rat) ^ n) (by grind)
  rw [Rat.div_def]
  grind

theorem icm_unif (x0 : BitVec κ) (k : BitVec n) (g : BitVec n → Rat) :
    icm (fun E : Cipher κ n => g (E.enc x0 k ^^^ k)) = avg g := by
  rw [icm_plant x0 k fun y _ => g y]
  exact avg_congr fun y => expect_const _ _

theorem em_side {V : BitVec n → Cipher κ n → Rat} {w} (hV : Blind V w) (hl : 2 ≤ n) (x0 : BitVec κ) :
    Close ((keyProg n).expect fun k => icm fun E => V (E.enc x0 k ^^^ k) E)
      ((keyProg n).expect fun k => icm fun E' : Cipher κ n => icm (V (E'.enc x0 k ^^^ k))) (2 * (4 / (3 * 2 ^ n)) * w) := by
  have hN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have e2 (k : BitVec n) := icm_unif x0 k fun y => icm (V y)
  simp only [icm_plant x0 _ V, e2, expect_const]
  rw [expect_avg_comm]
  refine close_avg fun y => ?_
  unfold icm
  rw [expect_comm]
  refine close_expect _ all_valid fun E hE => ?_
  refine hV _ _ _ (fun k => program E x0 [(k, y ^^^ k)]) E _
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt (div_pos' (by decide) (by grind)))) fun z => ?_
  have := key_rare hl (p := fun k => (program E x0 [(k, y ^^^ k)]).answer z != E.answer z)
    [pt E z, ct E z ^^^ y] fun k h => by
    refine Classical.byContradiction fun e => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at e
    rw [program_answer hE fun _ xy hxy => ?_] at h
    · simp at h
    · rw [List.mem_singleton.1 hxy]
      exact ⟨fun a => e.1 a.symm, fun a => e.2 (by rw [a]; show k = y ^^^ k ^^^ y; rw [BitVec.xor_comm y, xor_cancel])⟩
  simpa using this

theorem icm_spread [Enum Y] [Nonempty Y] {φ : Cipher κ n → Y} {ρ : Rat} (h : ∀ y, icm (fun E => ind (φ E = y)) ≤ ρ)
    {g : Y → Rat} (hg : ∀ y, 0 ≤ g y) : icm (fun E => g (φ E)) ≤ ρ * card Y * avg g := by
  have (E : Cipher κ n) : g (φ E) = lsum Enum.elems fun y => g y * ind (φ E = y) := by
    rw [lsum_congr (g := fun y => g (φ E) * ind (y = φ E)) fun y _ => by
      by_cases e : y = φ E
      · rw [e]
      · rw [ind_false e, ind_false fun a => e a.symm, Rat.mul_zero, Rat.mul_zero],
      lsum_mul_left, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.mul_one]
  simp only [this]
  unfold icm at *
  rw [expect_lsum]
  simp only [expect_mul_left]
  refine Rat.le_trans (lsum_mono fun y _ => Rat.mul_le_mul_of_nonneg_left (h y) (hg y)) (aes_le_of_eq ?_)
  have := Rat.mul_inv_cancel (card Y : Rat) (by have := card_pos' (α := Y); grind)
  rw [lsum_mul_right, avg, Rat.div_def]
  grind

/-- The form of the statement, from bounds for each `x`. -/
theorem assemble (C : Ctx) {d : Nat} (G : Cipher C.P.lam C.P.nx → BitVec C.P.nx → C.Key → BitVec C.P.ny)
    (B : PK C.P → CP C.O C.P.lam C.P.nx C.P.M d Bool) {a γ : Rat}
    (h1 : ∀ x, Close ((keyProg _).expect fun k => icm fun E => probQROM ((B ⟨x, G E x k⟩).given E))
      ((keyProg _).expect fun k => icm fun E' => icm fun E => probQROM ((B ⟨x, G E' x k⟩).given E)) a)
    (h2 : ∀ x k (g : BitVec C.P.ny → Rat), (∀ y, 0 ≤ g y) → icm (fun E => g (G E x k)) ≤ γ * avg g) :
    let pr (E' E : Cipher C.P.lam C.P.nx) := probQROM
      ((QProg.ofProg { C with owf := G E' }.keyGen).bind fun kp => (B kp.2).given E)
    Close (icm fun E => pr E E) (icm fun E' => icm (pr E')) a ∧
    (icm fun E => pr E E) - γ * icm (fun E => probQROM
      ((QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y => (B ⟨x, y⟩).given E)) ≤ a := by
  intro pr
  have e (E' E) : pr E' E = avg fun x => (keyProg _).expect fun k => probQROM ((B ⟨x, G E' x k⟩).given E) := by
    simp only [expect_keyProg]
    exact (probQROM_keyGen { C with owf := G E' } _).trans (keyGen_eq _ _)
  have r : (icm fun E => pr E E) =
      avg fun x => (keyProg _).expect fun k => icm fun E => probQROM ((B ⟨x, G E x k⟩).given E) := by
    simp only [e, icm]
    rw [expect_avg_comm]
    exact avg_congr fun x => expect_comm _ _ _
  have i : (icm fun E' => icm (pr E')) =
      avg fun x => (keyProg _).expect fun k => icm fun E' => icm fun E => probQROM ((B ⟨x, G E' x k⟩).given E) := by
    have (E' : Cipher C.P.lam C.P.nx) : icm (pr E') =
        avg fun x => (keyProg _).expect fun k => icm fun E => probQROM ((B ⟨x, G E' x k⟩).given E) := by
      rw [funext (e E')]
      unfold icm
      rw [expect_avg_comm]
      exact avg_congr fun x => expect_comm _ _ _
    simp only [this]
    unfold icm
    rw [expect_avg_comm]
    exact avg_congr fun x => expect_comm _ _ _
  have c : Close (icm fun E => pr E E) (icm fun E' => icm (pr E')) a := by rw [r, i]; exact close_avg h1
  refine ⟨c, ?_⟩
  have u : (icm fun E' => icm (pr E')) ≤ γ * icm (fun E => probQROM
      ((QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y => (B ⟨x, y⟩).given E)) := by
    simp only [probQROM_bits]
    rw [i]
    unfold icm
    rw [expect_avg_comm, ← avg_mul_left]
    refine avg_mono fun x => expect_le _ fun k => ?_
    rw [expect_avg_comm]
    exact h2 x k (fun y => icm fun E => probQROM ((B ⟨x, y⟩).given E)) fun y =>
      expect_nonneg _ fun _ => probQROM_nonneg _
  have := c.1
  grind

theorem em_cast {l nx ny : Nat} (e1 : nx = l) (e2 : ny = l) (hl : 2 ≤ l) {V : BitVec ny → Cipher l nx → Rat} {w}
    (hV : Blind V w) (x : BitVec nx) :
    let G (E : Cipher l nx) (k : BitVec l) : BitVec ny := (E.enc (x.setWidth _) (k.setWidth _) ^^^ k.setWidth _).setWidth _
    Close ((keyProg l).expect fun k => icm fun E => V (G E k) E)
      ((keyProg l).expect fun k => icm fun E' => icm fun E => V (G E' k) E) (2 * (4 / (3 * 2 ^ l)) * w) ∧
    ∀ k g, icm (fun E => g (G E k)) = avg g := by
  subst e1; subst e2
  simp only [BitVec.setWidth_eq]
  exact ⟨em_side hV hl x, icm_unif x⟩

theorem aes_spread {ny β : Nat} (hny : ny = β * n) {xs : List (BitVec n)} (hx : xs.length = β) {k : BitVec κ} {ρ : Rat}
    (h0 : 0 ≤ ρ) (h : ∀ ys, cexp [] (fun E : Cipher κ n => ind (xs.map (E.enc k) = ys)) ≤ ρ) (y : BitVec ny) :
    icm (fun E : Cipher κ n => ind (ofBits ny (bitsL (xs.map (E.enc k))) = y)) ≤ ρ := by
  by_cases e : ∃ E0 : Cipher κ n, ofBits ny (bitsL (xs.map (E0.enc k))) = y
  · obtain ⟨E0, rfl⟩ := e
    refine Rat.le_trans (expect_mono _ fun E => ind_mono fun a => ?_) (cexp_nil _ ▸ h (xs.map (E0.enc k)))
    have := congrArg toBits a
    rw [toBits_ofBits (by simp [hny, hx]), toBits_ofBits (by simp [hny, hx])] at this
    exact bitsL_inj (by simp) this
  · exact expect_le _ fun E => by rw [ind_false fun a => e ⟨E, a⟩]; exact h0

end Faest.QI.Prg

namespace Faest
open Ideal Ideal.Ow QI QI.Prg

theorem qIdealPRG : QIdealPRG := fun s T b d B p c hB => by
  have hx : 2 ≤ s.params.lam ∧ (s.params.em = true → s.params.nx = s.params.lam ∧ s.params.ny = s.params.lam) ∧
      (s.params.em = false → s.params.nx = 128 ∧ s.params.ny = s.owf.beta * s.params.nx ∧
        (s.owf.beta = 1 ∨ s.owf.beta = 2)) := by
    clear hB B T; cases s <;> decide
  generalize s.owf.beta = β at *
  have hP : (faest s T b).P = s.params := rfl
  rw [← hP] at hx
  generalize faest s T b = C at *
  obtain ⟨hl, hem, haes⟩ := hx
  have hV (x) := blind (fun y => B ⟨x, y⟩) fun _ => hB _
  cases hs : C.P.em
  · obtain ⟨h1, h2, h3⟩ := haes hs
    have ho (E : Cipher C.P.lam C.P.nx) (x k) :
        C.owfOf β E.enc x k = ofBits _ (bitsL ((aes_pts β x).map (E.enc k))) := by
      simp [Ctx.owfOf, hs, aes_pts, Function.comp_def]
    refine assemble C (fun E => C.owfOf β E.enc) B (fun x => ?_) fun x k g hg => ?_
    · simp only [ho]
      have := aes_side (hV x) hl fun e => ofBits _ (bitsL ((aes_pts β x).map e))
      rw [show (if false = true then (2 : Rat) else 1) *
          (if c = 0 then 32 * p * p else 64 * p * p + 8 * c : Rat) / (3 * 2 ^ C.P.lam) =
        4 / (3 * 2 ^ C.P.lam) * (if c = 0 then 8 * p * p else 16 * p * p + 2 * c : Rat) by
          simp only [Rat.div_def]; by_cases e : c = 0 <;> simp only [e, ite_true, ite_false] <;> grind]
      exact this
    · simp only [ho]
      have hg' := avg_nonneg hg
      rcases h3 with rfl | rfl
      · refine Rat.le_trans (icm_spread (aes_spread h2 rfl (ρ := 1 / 2 ^ C.P.nx) (by rw [h1]; decide +kernel)
          fun ys => aes_one _ ys [] k WF.nil nofun) hg) (Rat.mul_le_mul_of_nonneg_right ?_ hg')
        rw [card_bitVec, h2, h1]; decide +kernel
      · refine Rat.le_trans (icm_spread (aes_spread h2 rfl (ρ := 1 / 2 ^ C.P.nx * (1 / (2 ^ C.P.nx - 1)))
          (by rw [h1]; decide +kernel)
          fun ys => aes_two (by rw [h1]; decide) (fun e => ?_) ys [] k WF.nil nofun) hg)
          (Rat.mul_le_mul_of_nonneg_right ?_ hg')
        · have := congrArg BitVec.toNat ((BitVec.xor_right_inj x).1 e)
          simp only [BitVec.toNat_ofNat, h1] at this
          omega
        · rw [card_bitVec, h2, h1]; decide +kernel
  · obtain ⟨h1, h2⟩ := hem hs
    refine assemble C (fun E => C.owfOf β E.enc) B (fun x => ?_) fun x k g hg => ?_
    · simp only [Ctx.owfOf, hs, ite_true]
      rw [show (2 : Rat) * (if c = 0 then 32 * p * p else 64 * p * p + 8 * c : Rat) / (3 * 2 ^ C.P.lam) =
        2 * (4 / (3 * 2 ^ C.P.lam)) * (if c = 0 then 8 * p * p else 16 * p * p + 2 * c : Rat) by
          simp only [Rat.div_def]; by_cases e : c = 0 <;> simp only [e, ite_true, ite_false] <;> grind]
      exact (em_cast h1 h2 hl (hV x) x).1
    · simp only [Ctx.owfOf, hs, ite_true]
      rw [(em_cast h1 h2 hl (hV x) x).2 k g]
      have := Rat.mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ 1 + 1 / 2 ^ 100 by decide +kernel) (avg_nonneg hg)
      rwa [Rat.one_mul] at this

end Faest
