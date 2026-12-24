import SigningProofs.ClassDefinitions
import Words.Ball
/-! The row constraints are the challenge sampler of FIPS 204 under the cap of 136 bytes. Bits are Bool, + is xor;
    K-elements of degree < 128 are numbers (pack: packed rows split). -/
namespace EitherOrderSigning.BallSampler
open List
export Words.Ball (pick)
def swap (c : ℕ → ℤ) (i j : ℕ) (s : Bool) : ℕ → ℤ := Function.update (Function.update c i (c j)) j (if s then -1 else 1)
def place (s : ℕ → Bool) (j : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0 => 0 | e + 1 => swap (place s j e) (196 + e) (j e) (s e)
/-- s: the sign bits; be: the bytes after them (128 under the cap) -/
def sib (s : ℕ → Bool) (be : List ℕ) : Option (ℕ → ℤ) :=
  if (pick 196 be).length = 60 then some (place s ((pick 196 be).getD · 0) 60) else none

def cin (c : ℕ) : ℕ → Bool | 0 => false | b + 1 => c.testBit b
def CarryRow (be d c : ℕ) : Prop := ∀ b < 8, ((be.testBit b ^^ cin c b) && (d.testBit b ^^ cin c b)) = (c.testBit b ^^ cin c b)
def acc (p n : ℕ) : Bool := p.testBit 0 ^^ n.testBit 0
def CountRow (p n : ℕ) (c7 : Bool) : Prop := acc p n = (!c7 && !p.testBit 6) ∧
  (∀ b < 6, (p.testBit (b + 1) ^^ n.testBit (b + 1)) = (n.testBit b && !p.testBit b)) ∧ n.testBit 7 = false
/-- the byte rows down the bytes, then the end row; l lists (D_t, C_t) -/
def Rows : ℕ → List ℕ → List (ℕ × ℕ) → Prop
  | p, [], [] => p = 127
  | p, b :: r, y :: l => y.1 < 256 ∧ y.2 < 256 ∧ CarryRow b (p % 64) y.2 ∧ CountRow p y.1 (y.2.testBit 7) ∧ Rows y.1 r l
  | _, _, _ => False
def J (h : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ
  | p, b :: r, y :: l => (if p / 16 % 4 = h ∧ acc p y.1 then b <<< (8 * (p % 16)) else 0) ^^^ J h y.1 r l
  | _, _, _ => 0
def byteJ (p : ℕ) (be : List ℕ) (l : List (ℕ × ℕ)) (k : ℕ) : ℕ := J (k / 16) p be l >>> (8 * (k % 16)) % 2 ^ 8
def upd (S : ℕ → ℕ) (d w : ℕ) : ℕ → ℕ := Function.update S (d / 32) (S (d / 32) ^^^ w <<< (2 * (d % 32)))
def chunks (s : ℕ → Bool) (j : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => 0
  | e + 1 => let S := chunks s j e; let v := (S (j e / 32) <<< (62 - 2 * (j e % 32))) >>> 62 % 2 ^ 2
      upd (upd S (j e) ((if s e then 2 else 1) ^^^ v)) (196 + e) v
/-- c_d = bit 2d - bit (2d + 1) -/
def dec (S : ℕ → ℕ) (d : ℕ) : ℤ := ((S (d / 32)).testBit (2 * (d % 32))).toInt - ((S (d / 32)).testBit (2 * (d % 32) + 1)).toInt

def cy (be d : ℕ) : ℕ → Bool
  | 0 => false | b + 1 => ((be.testBit b ^^ cy be d b) && (d.testBit b ^^ cy be d b)) ^^ cy be d b
def carry (be d : ℕ) : ℕ := Nat.ofBits fun i : Fin 8 => cy be d (i + 1)
theorem carryRow_iff {be d c} (h : c < 256) : CarryRow be d c ↔ c = carry be d := by
  have t : ∀ b < 8, (carry be d).testBit b = cy be d (b + 1) := fun b l => Nat.testBit_ofBits_lt _ _ l
  constructor
  · intro e
    have k : ∀ b ≤ 8, cin c b = cy be d b := fun b l => by
      induction b with
      | zero => rfl
      | succ b ih => rw [cy, ← ih (by omega), e b l, cin]; cases c.testBit b <;> cases cin c b <;> rfl
    rw [← Nat.mod_eq_of_lt h, show 256 = 2 ^ 8 from rfl, ← Nat.ofBits_testBit, carry]
    exact congrArg _ (funext fun i => k (i + 1) i.2)
  · rintro rfl b l
    have : cin (carry be d) b = cy be d b := by cases b; rfl; exact t _ (by omega)
    rw [this, t b l, cy]; cases cy be d b <;> simp
instance (p n k) : Decidable (CountRow p n k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem cy_eq (be d b) : cy be d b = decide (2 ^ b ≤ be % 2 ^ b + d % 2 ^ b) := by
  induction b with
  | zero => simp [cy, Nat.mod_one]
  | succ b ih =>
    have := Nat.mod_lt be (Nat.two_pow_pos b); have := Nat.mod_lt d (Nat.two_pow_pos b)
    rw [cy, ih, Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (be / 2 ^ b) with p | p <;> rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ b) with q | q <;>
      by_cases r : 2 ^ b ≤ be % 2 ^ b + d % 2 ^ b <;> simp [p, q, r] <;> omega
theorem cy8 (be) (a : be < 256) (d) (b : d < 64) : cy be d 8 = decide (256 ≤ be + d) := by
  rw [cy_eq, show 2 ^ 8 = 256 from rfl, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt (by omega)]
theorem countRow_ex : ∀ p < 128, ∀ k, CountRow p ((p + 128 - (!k && !p.testBit 6).toNat) % 128) k := by decide +kernel
theorem countRow_iff (p) (hp : p < 128) (n) (hn : n < 256) (k) : CountRow p n k ↔ n = (p + 128 - (!k && !p.testBit 6).toNat) % 128 := by
  refine ⟨fun a => ?_, fun e => e ▸ countRow_ex p hp k⟩
  have b := countRow_ex p hp k
  have hm : (p + 128 - (!k && !p.testBit 6).toNat) % 128 < 256 := by omega
  generalize (p + 128 - (!k && !p.testBit 6).toNat) % 128 = m at *
  have t : ∀ i < 8, n.testBit i = m.testBit i := fun i l => by
    induction i with
    | zero => exact Bool.xor_right_inj.1 (a.1.trans b.1.symm)
    | succ i ih =>
      by_cases e : i = 6
      · rw [e, a.2.2, b.2.2]
      · exact Bool.xor_right_inj.1 ((a.2.1 i (by omega)).trans (ih (by omega) ▸ (b.2.1 i (by omega)).symm))
  rw [← Nat.mod_eq_of_lt hn, ← Nat.mod_eq_of_lt hm, show 256 = 2 ^ 8 from rfl, ← Nat.ofBits_testBit, ← Nat.ofBits_testBit]
  exact congrArg _ (funext fun i => t i i.2)
def P (k : ℕ) : ℕ := (k + 127) % 128
theorem P_bits : ∀ k ≤ 60, (P k).testBit 6 = decide (k = 0) ∧ acc (P k) (P k) = false ∧ (0 < k → acc (P k) (P (k - 1)) = true) := by decide
/-- k bytes are still to be taken -/
def nx (k b : ℕ) : ℕ := if 256 - k ≤ 255 ∧ b ≤ 256 - k then k - 1 else k
theorem step {k b n c} (hk : k ≤ 60) (hb : b < 256) : (n < 256 ∧ c < 256 ∧ CarryRow b (P k % 64) c ∧ CountRow (P k) n (c.testBit 7)) ↔
    n = P (nx k b) ∧ c = carry b (P k % 64) := by
  have c7 : (carry b (P k % 64)).testBit 7 = decide (256 ≤ b + P k % 64) :=
    (Nat.testBit_ofBits_lt _ _ (by decide)).trans (cy8 b hb _ (by omega))
  have e : (P k + 128 - (!decide (256 ≤ b + P k % 64) && !(P k).testBit 6).toNat) % 128 = P (nx k b) := by
    rw [(P_bits k hk).1, nx]; by_cases a : 256 ≤ b + P k % 64 <;> by_cases z : k = 0 <;> simp only [a, z, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.toNat_true, Bool.toNat_false] <;> unfold P at * <;> split <;> omega
  have p : ∀ k, P k < 128 := fun k => Nat.mod_lt _ (by decide)
  constructor
  · rintro ⟨a, d, f, g⟩
    cases (carryRow_iff d).1 f
    exact ⟨by rw [(countRow_iff _ (p k) n a _).1 g, c7, e], rfl⟩
  · rintro ⟨rfl, rfl⟩
    have := p (nx k b); have l : carry b (P k % 64) < 256 := Nat.ofBits_lt_two_pow _
    exact ⟨by omega, l, (carryRow_iff l).2 rfl, (countRow_iff _ (p k) _ (by omega) _).2 (by rw [c7, e])⟩
def sol : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => [] | k, b :: r => (P (nx k b), carry b (P k % 64)) :: sol (nx k b) r
theorem field (w b a a' : ℕ) (h : b < 2 ^ w) : (b <<< (w * a)) >>> (w * a') % 2 ^ w = if a = a' then b else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have z : ∀ j, w ≤ j → b.testBit j = false := fun j l => Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos l))
  rcases Nat.lt_trichotomy a a' with l | rfl | l
  · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt l); rw [Nat.mul_succ] at this
    simp [l.ne, z (w * a' + i - w * a) (by omega)]
  · by_cases q : i < w <;> simp [q, z i]; exact z i (by omega)
  · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt l); rw [Nat.mul_succ] at this
    simp [l.ne']; omega
theorem rows_iff (be : List ℕ) (hb : ∀ b ∈ be, b < 256) : ∀ k ≤ 60, (∀ l, Rows (P k) be l ↔ l = sol k be ∧ (pick (256 - k) be).length = k) ∧
    (∀ q < 64, byteJ (P k) be (sol k be) q = if q < k then (pick (256 - k) be).getD (k - 1 - q) 0 else 0) ∧
    ∀ h, J h (P k) be (sol k be) < 2 ^ 128 := by
  induction be with
  | nil => exact fun k hk => ⟨fun l => by cases l <;> simp [Rows, sol, pick, P]; omega, by simp [byteJ, J, pick], by simp [J]⟩
  | cons b r ih =>
    intro k hk
    have lb := hb b (.head _)
    obtain ⟨i1, i2, i3⟩ := ih (fun b m => hb b (.tail _ m)) (nx k b) (by unfold nx; split <;> omega)
    refine ⟨fun l => ?_, fun q lq => ?_, fun h => Nat.xor_lt_two_pow ?_ (i3 h)⟩
    · cases l with
      | nil => simp [Rows, sol]
      | cons y l =>
        have : (pick (256 - k) (b :: r)).length = k ↔ (pick (256 - nx k b) r).length = nx k b := by
          unfold nx; rw [pick]; split
          · rw [show 256 - (k - 1) = 256 - k + 1 by omega, length_cons]; omega
          · rfl
        rw [Rows, sol, this, ← and_assoc, ← and_assoc, ← and_assoc, and_assoc (c := CountRow ..), and_assoc (c := CarryRow .. ∧ _), step hk lb,
          cons.injEq, Prod.ext_iff, and_assoc (b := l = _), ← i1]
        exact and_congr_right fun e => by rw [e.1]
    · have := i2 q lq
      simp only [byteJ, J, sol, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow] at this ⊢
      rw [this, pick]; unfold nx; split
      · next a =>
        rw [(P_bits k hk).2.2 (by omega), show 256 - (k - 1) = 256 - k + 1 by omega]
        have f := field 8 b (P k % 16) (q % 16) lb
        unfold P at *
        by_cases e : q = k - 1
        · rw [if_pos ⟨by omega, rfl⟩, f, if_pos (by omega), if_neg (by omega), if_pos (by omega), show k - 1 - q = 0 by omega]; simp
        · have : (if (k + 127) % 128 / 16 % 4 = q / 16 ∧ true = true then b <<< (8 * ((k + 127) % 128 % 16)) else 0) >>> (8 * (q % 16)) % 2 ^ 8 = 0 := by
            split
            · rw [f, if_neg (by omega)]
            · simp
          rw [this, Nat.zero_xor]; split
          · rw [if_pos (by omega), show k - 1 - q = k - 1 - 1 - q + 1 by omega, getD_cons_succ]
          · rw [if_neg (by omega)]
      · simp [(P_bits k hk).2.1]
    · split
      · rw [Nat.shiftLeft_eq]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le lb (Nat.pow_le_pow_right two_pos (show _ ≤ 120 by omega)) (by positivity)) (by norm_num)
      · positivity
theorem pick_le (be) : ∀ i e, (pick i be).getD e 0 ≤ i + e := by
  induction be with
  | nil => simp [pick]
  | cons b r ih =>
    intro i e; rw [pick]; split
    · cases e with
      | zero => simp; omega
      | succ e => have := ih (i + 1) e; rw [getD_cons_succ]; omega
    · exact ih i e
def get (S : ℕ → ℕ) (d : ℕ) : ℕ := S (d / 32) >>> (2 * (d % 32)) % 2 ^ 2
theorem get_upd (S d w d') (h : w < 2 ^ 2) : get (upd S d w) d' = if d' = d then get S d' ^^^ w else get S d' := by
  unfold get upd
  by_cases e : d' / 32 = d / 32
  · rw [e, Function.update_self, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow, field 2 w _ _ h]
    split <;> split <;> first | omega | simp
  · rw [Function.update_of_ne e, if_neg fun q => e (by rw [q])]
theorem upd_lt {S d w} (h : w < 2 ^ 2) (a : ∀ h, S h < 2 ^ 64) (k) : upd S d w k < 2 ^ 64 := by
  unfold upd; rw [Function.update_apply]; split
  · refine Nat.xor_lt_two_pow (a _) ?_
    rw [Nat.shiftLeft_eq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h (Nat.pow_le_pow_right two_pos (show _ ≤ 62 by omega)) (by positivity)) (by norm_num)
  · exact a _
def Code (g : ℕ) (c : ℤ) : Prop := g = 0 ∧ c = 0 ∨ g = 1 ∧ c = 1 ∨ g = 2 ∧ c = -1
theorem codes (s) {j : ℕ → ℕ} (hj : ∀ e, j e ≤ 196 + e) (e) : (∀ d, Code (get (chunks s j e) d) (place s j e d)) ∧
    (∀ d, 196 + e ≤ d → place s j e d = 0) ∧ (∀ h, chunks s j e h < 2 ^ 64) ∧ ∑ d ∈ Finset.range 256, |place s j e d| ≤ e := by
  induction e with
  | zero => simp [chunks, place, get, Code]
  | succ e ih =>
    obtain ⟨a, b, c, n⟩ := ih
    have v : (chunks s j e (j e / 32) <<< (62 - 2 * (j e % 32))) >>> 62 % 2 ^ 2 = get (chunks s j e) (j e) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [get, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        show 62 + i - (62 - 2 * (j e % 32)) = 2 * (j e % 32) + i by omega, show 62 + i ≥ 62 - 2 * (j e % 32) by omega, decide_true, Bool.true_and]
    have l : get (chunks s j e) (j e) < 2 ^ 2 := Nat.mod_lt _ (by decide)
    have l' : (if s e then 2 else 1) ^^^ get (chunks s j e) (j e) < 2 ^ 2 := Nat.xor_lt_two_pow (by split <;> decide) l
    have z := b _ (Nat.le_refl _); have := hj e
    simp only [chunks, v, place, swap]
    refine ⟨fun d => ?_, fun d h => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), b d (by omega)],
      upd_lt l (upd_lt l' c), ?_⟩
    · have aj := a (j e); have ai := a (196 + e); have ad := a d
      simp only [get_upd _ _ _ _ l, get_upd _ _ _ _ l', Function.update_apply]
      rw [z] at ai
      by_cases p : d = j e <;> by_cases q : d = 196 + e <;> simp only [p, q, if_true, if_false]
      · rw [← p, q] at *; rcases ai with h | h | h <;> cases s e <;> simp_all [Code]
      · rw [if_neg (p ▸ q)]; rcases aj with h | h | h <;> cases s e <;> simp [Code, h.1]
      · rw [if_neg (q ▸ p), if_neg (q ▸ p)]; rcases ai with h | h | h <;> simp_all
      · exact ad
    · refine (Finset.sum_le_sum (g := fun d => |place s j e d| + ((if d = 196 + e then |place s j e (j e)| else 0) +
        if d = j e then 1 - |place s j e (j e)| else 0)) fun d _ => ?_).trans ?_
      · simp only [Function.update_apply]
        by_cases p : d = j e <;> by_cases q : d = 196 + e <;> simp only [p, q, if_true, if_false]
        · rw [← p, q, z]; cases s e <;> simp
        · rw [p] at q; rw [if_neg q]; cases s e <;> simp
        · rw [if_neg (q ▸ p), if_neg (q ▸ p), z]; simp
        · simp
      · have : 0 ≤ |place s j e (j e)| ∧ |place s j e (j e)| ≤ 1 := by rcases a (j e) with h | h | h <;> simp [h.2]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']; push_cast; split <;> split <;> omega
theorem dec_code {S d c} (h : Code (get S d) c) : dec S d = c := by
  have : dec S d = ((get S d).testBit 0).toInt - ((get S d).testBit 1).toInt := by
    simp only [dec, get, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp
  rw [this]; rcases h with h | h | h <;> rw [h.1, h.2] <;> decide
theorem place_congr (s) {j j' : ℕ → ℕ} (e) (h : ∀ a < e, j a = j' a) : chunks s j e = chunks s j' e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [chunks, ih fun a l => h a (by omega), h e (by omega)]
/-- a solution exists iff the challenge sampler of FIPS 204 ends inside the bytes; it is unique; c is its output; nothing is reduced in K -/
theorem ball_rows (s : ℕ → Bool) (be : List ℕ) (hb : ∀ b ∈ be, b < 256) :
    ((∃ l, Rows 59 be l) ↔ (sib s be).isSome) ∧ (∀ l l', Rows 59 be l → Rows 59 be l' → l = l') ∧
    ∀ l, Rows 59 be l → let j e := byteJ 59 be l (59 - e)
      sib s be = some (dec (chunks s j 60)) ∧ (∀ h, J h 59 be l < 2 ^ 128) ∧ ∀ e ≤ 60, ∀ h, chunks s j e h < 2 ^ 64 := by
  obtain ⟨a, b, c⟩ := rows_iff be hb 60 le_rfl
  replace a : ∀ l, Rows 59 be l ↔ l = sol 60 be ∧ (pick 196 be).length = 60 := a
  refine ⟨by simp [a, sib], fun l l' p q => ((a l).1 p).1.trans ((a l').1 q).1.symm, fun l p => ?_⟩
  obtain ⟨rfl, n⟩ := (a l).1 p
  intro j
  have e : ∀ k ≤ 60, chunks s j k = chunks s ((pick 196 be).getD · 0) k := fun k l => place_congr s k fun i li =>
    (b (59 - i) (by omega)).trans (by rw [if_pos (by omega), show 60 - 1 - (59 - i) = i by omega])
  refine ⟨?_, c, fun k l => e k l ▸ (codes s (pick_le be 196) k).2.2.1⟩
  rw [sib, if_pos n, e 60 le_rfl]
  exact congrArg some (funext fun d => (dec_code ((codes s (pick_le be 196) 60).1 d)).symm)
theorem place_eq (s j) (m e) : Words.Ball.shuffle 60 s e (place s j e) ((range' e m).map j) = place s j (e + m) := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih => exact (ih (e + 1)).trans (by rw [Nat.add_right_comm]; rfl)
open Standards.Fips204 Words.Ball in
/-- on the stream of a hash value, sib is SampleInBall of ML-DSA-87 under the cap -/
theorem sib_eq (ρ : 𝔹 64) (n) : sib (signs ρ.toList) (further ρ.toList n) = (@capped ML_DSA_87 n ρ).map coefficients := by
  refine .trans ?_ (@capped_eq ML_DSA_87 n ρ).symm
  refine if_ctx_congr .rfl (fun e => congrArg some ((place_eq _ _ 60 0).symm.trans (congrArg _ ?_))) fun _ => rfl
  exact ext_getElem (by simp; exact e.symm) fun i _ h => by simp; exact getD_eq_getElem _ _ h
/-- its outputs are challenges of the class -/
theorem sib_l1 {s be c} (h : sib s be = some c) : ∑ i : OneMessageSigner.N, |c i.val| ≤ 60 := by
  unfold sib at h; split at h <;> cases h
  exact (Fin.sum_univ_eq_sum_range (fun d => |place s _ 60 d|) 256).trans_le (codes s (pick_le be 196) 60).2.2.2
end EitherOrderSigning.BallSampler
#print axioms EitherOrderSigning.BallSampler.ball_rows
#print axioms EitherOrderSigning.BallSampler.sib_eq
#print axioms EitherOrderSigning.BallSampler.sib_l1
