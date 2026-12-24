import Aggregate.Flat.Proof.Digest.Ring
import Aggregate.Flat.Witness.Boolean
import Aggregate.Inner.Proof.Opening.Bound
open Aggregate.Iop.Inner.FrontProof

/-! # Control: honest slots pass the rounds over the two primes -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof Aggregate.Flat.Boolean
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

/-- A slot of no signer holds digits alone: all words outside those of `z` are zero. -/
def Spare (z : ℕ → W) : Prop := ∀ i, ¬ (7168 ≤ i ∧ i < 7568) → z i = 0

/-- **Honest slots pass,** for any two fields whose elements can all be sent, and nonces of 21 bits at most. -/
def DigestRingLive : Prop := ∀ {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G]
  (A : Ext F) (B : Ext G) (S : Digested) (z : ℕ → ℕ → W) (g₁ g₂ : ℕ) (g : Option ℕ), A.Ok 8380417 6 → B.Ok p 2 →
  Function.Surjective A.read → Function.Surjective B.read → S.Ok → g₁ ≤ 21 → g₂ ≤ 21 → (∀ a ∈ g, a ≤ 21) →
  (∀ j < S.s, S.Ring j (z j)) → (∀ j, S.s ≤ j → Spare (z j)) → S.Opens z →
  ¬ Doomed lucky (fun o => S.Summed A B o z) (S.ringTwo A B g₁ g₂ g) ∧
    ¬ Doomed lucky (fun o => S.Summed A B o z) (S.ringOne A B g₁ g)

namespace DigestRing
private abbrev Passes {S : Type} (R : S → Prop) (q : Prot S) : Prop := ¬ Doomed lucky R q
variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Ext F} {B : Ext G}
  {g : Option ℕ}

theorem nd_nonce {T C : Type} [Fintype C] [Nonempty C] {R : T → Prop} {k : C → Prot T} {a : ℕ} (ha : a ≤ 21)
    (h : ∀ c, Passes R (k c)) : Passes R (ground a C k) :=
  nd_any (by omega) (by rw [Open.pass_small (by omega)]; gcongr; norm_num) h
theorem nd_drawn {T C : Type} [Fintype C] [Nonempty C] {R : T → Prop} {k : C → Prot T} (hg : ∀ a ∈ g, a ≤ 21)
    (h : ∀ c, Passes R (k c)) : Passes R (drawn g C k) := by
  cases g with
  | none => exact nd_all lucky0 lucky1 h
  | some a => exact nd_nonce (hg a rfl) h

/-- From a true claim, some message keeps the claim true at each challenge. -/
def Keeps {R : Type} (step : ℕ → R → R → R → R → R) (Tr : ℕ → (ℕ → R) → R) : Prop :=
  ∀ k q, ∃ m₁ m₂, ∀ x, step k (Tr (k + 1) q) m₁ m₂ x = Tr k (Function.update q k x)
theorem eval_two {R : Type} [Field R] {h : R[X]} (hd : h.natDegree ≤ 2) (x : R) :
    h.eval x = h.coeff 0 + h.coeff 1 * x + h.coeff 2 * x ^ 2 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]; simp [sum_range_succ]
theorem keeps_plain {R : Type} [Field R] {Φ : (ℕ → R) → R} (hΦ : FrontProof.Deg 2 Φ) : Keeps (fun _ => after) (cube Φ) := fun k q => by
  obtain ⟨h, hd, hx, h01⟩ := hΦ.cube k q
  exact ⟨h.coeff 0, h.coeff 2, fun x => by rw [hx, ← h01, eval_two hd x, eval_two hd 0, eval_two hd 1]; unfold after; ring⟩
theorem keeps_slots {Φ : (ℕ → F) → F} (hΦ : FrontProof.Deg 2 Φ) (t : ℕ → F) : Keeps
    (fun k c m₁ m₂ x => c - t k * (m₁ + m₂) + x * (m₁ + x * m₂)) fun k q => cube (fun q => both k t q * Φ q) k q := fun k q => by
  obtain ⟨h, hd, hx, h01⟩ := slot_round hΦ t k q
  exact ⟨h.coeff 1, h.coeff 2, fun x => by
    beta_reduce; rw [hx, ← h01, eval_two hd x, eval_two hd 0, eval_two hd 1]; ring⟩

theorem both_pass (rA : Function.Surjective A.read) (rB : Function.Surjective B.read) (hg : ∀ a ∈ g, a ≤ 21)
    {step Tr Tr'} (h : Keeps step Tr) (h' : Keeps (fun _ => after) Tr') : ∀ k q q',
    Passes (fun o => o.1.1 = Tr 0 o.1.2 ∧ o.2.1 = Tr' 0 o.2.2)
      (bothRounds A B g step (List.range k).reverse ((Tr k q, q), Tr' k q', q'))
  | 0, _, _ => fun e => e ⟨rfl, rfl⟩
  | k + 1, q, q' => by
    rw [List.range_succ, List.reverse_append]
    obtain ⟨m₁, m₂, e⟩ := h k q
    obtain ⟨n₁, n₂, e'⟩ := h' k q'
    obtain ⟨a₁, rfl⟩ := rA m₁
    obtain ⟨a₂, rfl⟩ := rA m₂
    obtain ⟨b₁, rfl⟩ := rB n₁
    obtain ⟨b₂, rfl⟩ := rB n₂
    refine nd_send ((a₁, a₂), b₁, b₂) (nd_drawn hg fun x => ?_)
    have := both_pass rA rB hg h h' k (Function.update q k (A.draw x.1)) (Function.update q' k (B.draw x.2))
    rw [← e, ← e'] at this
    exact this
theorem digits_pass (rB : Function.Surjective B.read) {Tr} (h : Keeps (fun _ => after) Tr) : ∀ k q,
    Passes (fun o => o.1 = Tr 0 o.2) (digitRounds B (List.range k).reverse (Tr k q, q))
  | 0, _ => fun e => e rfl
  | k + 1, q => by
    rw [List.range_succ, List.reverse_append]
    obtain ⟨n₁, n₂, e⟩ := h k q
    obtain ⟨b₁, rfl⟩ := rB n₁
    obtain ⟨b₂, rfl⟩ := rB n₂
    refine nd_send (b₁, b₂) (nd_all lucky0 lucky1 fun x => ?_)
    have := digits_pass rB h k (Function.update q k (B.draw x))
    rw [← e] at this
    exact this

variable {S : Digested} {z : ℕ → ℕ → W}
/-- The weight of a plane over each field. -/
def most (left : Bool) (π : ℕ) : ℕ := if left then (part π).elim 0 Prod.snd * 2 ^ 23 else
  ((List.range 108).find? fun i => planeAt i = π).elim 0 fun i => 2 ^ (i % 7) * 2 ^ 41
theorem most_sum (c : Bool) : ∑ b ∈ range 64, ∑ l ∈ range 64, most c (l % 4 + 4 * b) < 2 ^ 57 := by
  have four (f : ℕ → ℕ) : ∑ l ∈ range 64, f (l % 4) = 16 * ∑ d ∈ range 4, f d := by
    simp only [sum_range_succ, sum_range_zero, Nat.reduceMod]; omega
  rw [sum_congr rfl fun b _ => four fun d => most c (d + 4 * b)]
  revert c
  decide +kernel
theorem sums_lt (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (h : S.Ok) (o : Sums F G) (y t : ℕ) :
    (∑ j ∈ range (2 ^ S.wide), ∑ l ∈ range 64, if S.data z j y l then S.power A B o (64 * j + l) t else 0) < 2 ^ 64 := by
  have h7 : 2 ^ S.high ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos (by
    have := h.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    unfold Pub.high; omega)
  have one : ∀ b, ∀ jh < 2 ^ S.high, ∀ l < 64, S.power A B o (64 * (jh + 2 ^ S.high * b) + l) t ≤
      most (t < A.d) (l % 4 + 4 * b) := fun b jh hj l hl => by
    have x2 : (64 * (jh + 2 ^ S.high * b) + l) / 2 ^ S.wide = b := by
      rw [show 64 * (jh + 2 ^ S.high * b) + l = 64 * jh + l + 2 ^ S.wide * b by
        rw [Pub.wide, pow_add, mul_right_comm]; omega, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (by rw [Pub.wide, pow_add]; omega), zero_add]
    unfold Digested.power most
    simp only [x2, show (64 * (jh + 2 ^ S.high * b) + l) % 4 = l % 4 by omega, decide_eq_true_eq]
    split_ifs
    · cases part (l % 4 + 4 * b) with
      | none => exact Nat.zero_le _
      | some a => exact Nat.mul_le_mul_left _ ((hA.2.1 _ _).le.trans (by norm_num))
    · cases (List.range 108).find? fun i => planeAt i = l % 4 + 4 * b with
      | none => exact Nat.zero_le _
      | some a => exact Nat.mul_le_mul_left _ ((hB.2.1 _ _).le.trans (by norm_num))
    all_goals exact Nat.zero_le _
  rw [show 2 ^ S.wide = 2 ^ S.high * 64 by rw [Pub.wide, pow_add]; rfl, sum_split]
  calc _ ≤ ∑ b ∈ range 64, ∑ _jh ∈ range (2 ^ S.high), ∑ l ∈ range 64, most (t < A.d) (l % 4 + 4 * b) :=
        sum_le_sum fun b _ => sum_le_sum fun jh hj => sum_le_sum fun l hl => by
          split_ifs
          exacts [one b jh (mem_range.1 hj) l (mem_range.1 hl), Nat.zero_le _]
    _ = 2 ^ S.high * ∑ b ∈ range 64, ∑ l ∈ range 64, most (t < A.d) (l % 4 + 4 * b) := by
        simp only [sum_const, card_range, smul_eq_mul, mul_sum]
    _ < 2 ^ 7 * 2 ^ 57 := Nat.mul_lt_mul_of_le_of_lt h7 (most_sum _) (by norm_num)

theorem rows_zero {j : ℕ} (hj : j < S.s) (h : S.Ring j (z j)) (i : Fin 256) : rows A S z j i = 0 := by
  rw [rows_eq A S z hj]
  exact sum_eq_zero fun k hk => by rw [(ring_iff S z j).1 h i k (mem_range.1 hk), map_zero, zero_mul]
theorem spare_rows {j : ℕ} (hj : S.s ≤ j) (h : Spare (z j)) (i) : rows A S z j i = 0 := by
  have pl : ∀ π, 100 ≤ π → ∀ u, Decode.plane (Decode.blk (z j)) π u = 0 := fun π hπ u => by
    rw [Decode.plane, Decode.blk, h _ (by omega)]; simp [bit]
  have y0 : ∀ k u, Decode.yv (Decode.blk (z j)) k u = 0 := fun k u => by
    simp only [Decode.yv, Decode.bits]
    rw [pl _ (by omega), pl _ (by omega), pl _ (by omega), pl _ (by omega),
      sum_eq_zero fun e _ => by rw [pl _ (by omega), mul_zero], sum_eq_zero fun e _ => by rw [pl _ (by omega), mul_zero]]
    rfl
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
  simp only [if_neg hj.not_gt, mul_zero, zero_mul, sub_zero, add_zero]
  refine sum_eq_zero fun m _ => ?_
  by_cases h6 : m < 6
  · refine mul_eq_zero_of_left ?_ _
    simp only [fac, if_neg hj.not_gt]
    split_ifs <;> first | rfl | exact neg_zero | omega
  · rw [show seg (Decode.blk (z j)) m u = 0 by rw [seg, if_neg (by omega), if_neg (by omega), y0]]; simp

theorem rounds_pass (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (rA : Function.Surjective A.read)
    (rB : Function.Surjective B.read) (hS : S.Ok) (hg : ∀ a ∈ g, a ≤ 21) (h0 : ∀ j i, rows A S z j i = 0) (ho : S.Opens z)
    (t r : ℕ → F) (ρ : G) : Passes (fun o => S.Summed A B o z) (S.rounds A B g t r ρ) := by
  obtain ⟨-, h4, hn, hs⟩ := sizes hS
  have hΦ : FrontProof.Deg 2 fun xs => cube (last A S z r xs) 8 0 := FrontProof.Deg.sum _ fun u _ => deg_last_xs A S z r _
  have first := both_pass rA rB hg (keeps_slots hΦ t)
    (keeps_plain (deg_onPlaces (n := S.n) (T := S.factor B ρ) (T' := digits G S z))) S.n 0 0
  have s₁ : cube (fun q => both S.n t q * cube (last A S z r q) 8 0) S.n 0 = 0 := sum_eq_zero fun j hj => by
    beta_reduce
    rw [last_bool A S z r hs (mem_range.1 hj)]
    simp [h0]
  have s₂ := start_eq B S z hS.2.2 ρ
  rw [sum_eq_zero (s := range 4096) (f := fun v => (_ + _) * ρ ^ v) fun v hv => by
    rw [sub_eq_zero.2 (show _ + (err S z 0 v : ZMod p) = conv S z 0 v from ho 0 v (mem_range.1 hv)),
      sub_eq_zero.2 (show _ + (err S z 1 v : ZMod p) = conv S z 1 v from ho 1 v (mem_range.1 hv))]
    simp, sub_eq_zero] at s₂
  beta_reduce at first
  rw [s₁, ← s₂] at first
  refine nd_bind (fun a ha => ?_) first
  rw [cube_zero, cube_zero, both, prod_range_zero, one_mul] at ha
  rw [ha.1, ha.2]
  refine nd_bind (fun b hb => ?_) (both_pass rA rB hg (keeps_plain (deg_last_xu A S z r a.1.2))
    (keeps_plain (deg_onDigits (n := S.n) (T := S.factor B ρ) (T' := digits G S z) a.2.2)) 8 0 0)
  rw [cube_zero, cube_zero] at hb
  rw [hb.2]
  refine nd_bind (fun c hc => ?_) (digits_pass rB (keeps_plain ((deg_yg (n := S.n) (T := S.factor B ρ) a.2.2 b.2.2).mul
    (deg_yg (n := S.n) (T := digits G S z) a.2.2 b.2.2))) 4 0)
  let o : Sums F G := ⟨0, S.weight A r a.1.2 b.1.2, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩
  let v : Fin (2 ^ S.r) → Fin (A.d + B.d) → Word := fun y t => ⟨_, sums_lt (z := z) hA hB hS o y t⟩
  have hv : S.Summed A B ⟨fun y t => (point (point v y) t).val, S.weight A r a.1.2 b.1.2, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩ z :=
    fun y hy t ht => by
      simp only [point, dif_pos hy, dif_pos ht, v]
      rfl
  have l := summed_left hA h4 hn hv
  have l' := summed_right hB h4 hn hv
  dsimp only at l l'
  refine nd_send v (nd_check ?_ (nd_check ?_ fun e => e hv))
  · rw [l, hb.1, last]; ring
  · rw [l', hc, cube_zero]; rfl

end DigestRing

open Aggregate.Flat.DigestRing in
theorem digestRingLive : DigestRingLive := by
  intro F G _ _ _ _ A B S z g₁ g₂ g hA hB rA rB hS h₁ h₂ hg hr hsp ho
  have h := rounds_pass hA hB rA rB hS hg (fun j i => (lt_or_ge j S.s).elim (fun hj => rows_zero hj (hr j hj) i)
    fun hj => spare_rows hj (hsp j hj) i) ho
  exact ⟨nd_nonce h₁ fun _ => nd_nonce h₂ fun _ => h _ _ _, nd_nonce h₁ fun _ => h _ _ _⟩

end Aggregate.Flat
