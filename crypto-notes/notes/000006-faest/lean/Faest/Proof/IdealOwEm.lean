import Faest.Proof.IdealOwKey
/-! Inverting the Even–Mansour function: runs that do not meet the planted pair. -/
namespace Faest.Ideal.Ow
open Prog hiding pure bind
open Enum
variable {κ n : Nat} (x0 : BitVec κ) (y : BitVec n)

/-- The pair fixed by the public key. -/
def planted (k : BitVec n) : Ent κ n := ⟨true, x0, k, k ^^^ y⟩
def Hits (c : CipherQ κ n) (k : BitVec n) : Prop := c.key = x0 ∧ c.blk = if c.fwd then k else k ^^^ y
def NoPair (k : BitVec n) (t : Tab κ n) : Prop := ∀ e ∈ t, e.k = x0 → e.y = e.x ^^^ y → e.x = k

/-- Probability that no call meets the planted pair and the output is not `k`. -/
noncomputable def miss (k : BitVec n) (P : Pr κ n (BitVec n)) : Tab κ n → Rat :=
  Prog.rec (S := Sig.empty.cipher κ n) (α := BitVec n) (motive := fun _ => Tab κ n → Rat) (fun k' _ => ind (k' ≠ k)) (fun _ _ ih T => avg fun i => ih i T)
    (fun q _ ih T => match q, ih with
      | .inl e, _ => nomatch e
      | .inr c, ih => ind (¬Hits x0 y c k) * (lazyE c T).expect fun r => ih r.1 r.2) P

variable {x0 y}

theorem miss_pure (k k' T) : miss x0 y k (.pure k') T = ind (k' ≠ k) := rfl
theorem miss_unif (k j f T) : miss x0 y k (.unif j f) T = avg fun i => miss x0 y k (f i) T := rfl
theorem miss_query (k) (c : CipherQ κ n) (f : BitVec n → Pr κ n (BitVec n)) (T) :
    miss x0 y k (.query (.inr c) f) T =
      ind (¬Hits x0 y c k) * (lazyE c T).expect fun r => miss x0 y k (f r.1) r.2 := rfl

theorem miss_le (k) (P : Pr κ n (BitVec n)) : ∀ T, miss x0 y k P T ≤ 1 := by
  induction P using Pr.ind with
  | h1 a => exact fun _ => ind_le_one _
  | h2 j f ih => exact fun T => avg_le fun i => ih i T
  | h3 c f ih =>
    intro T
    rw [miss_query]
    have := expect_le (lazyE c T) (f := fun r => miss x0 y k (f r.1) r.2) fun r => ih _ _
    by_cases h : Hits x0 y c k
    · rw [ind_false (fun h' => h' h), Rat.zero_mul]; decide
    · rwa [ind_true h, Rat.one_mul]

theorem xor_cancel (a b : BitVec n) : a ^^^ b ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem inv_le {a b : Rat} (ha : 0 < a) (h : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  have x : b * b⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have z : a * a⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have e := Rat.mul_le_mul_of_nonneg_left h
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 ha)) (Rat.le_of_lt (Rat.inv_pos.2 hb)))
  simp only [Rat.div_def, Rat.one_mul]
  rwa [show a⁻¹ * b⁻¹ * a = b⁻¹ * (a * a⁻¹) by grind, show a⁻¹ * b⁻¹ * b = a⁻¹ * (b * b⁻¹) by grind, x, z,
    Rat.mul_one, Rat.mul_one] at e

theorem cast_lt {a : Nat} (h : a < 2 ^ n) : (a : Rat) < 2 ^ n := by
  have := Rat.natCast_lt_natCast.2 h
  simpa using this

theorem pair_le {k T} {c : CipherQ κ n} {m : Nat} (hT : WF T) (hp : NoPair x0 y k T) (hc : ¬Hits x0 y c k)
    (hm : cnt x0 T ≤ m) (hn : m < 2 ^ n) :
    (lazyE c T).expect (fun r => ind (c.key = x0 ∧ r.1 = c.blk ^^^ y)) ≤ 1 / (2 ^ n - m) := by
  have h1 := cast_lt hn
  have h0 : (0 : Rat) ≤ 1 / (2 ^ n - m) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (by grind))
  by_cases hk : c.key = x0
  · cases hf : find c T with
    | some a =>
      rw [lazyE_hit hf, expect_pure, ind_false]
      · exact h0
      · rintro ⟨-, ha⟩
        obtain ⟨e, he, e1, e2, e3⟩ := find_some hf
        have := hp e he (e1.trans hk)
        refine hc ⟨hk, ?_⟩
        dsimp only at ha
        cases hd : c.fwd <;> simp only [hd, ite_true, ite_false, Bool.false_eq_true] at e2 e3 ⊢
        · rw [← this (by rw [e2, e3, ha, xor_cancel]), e3, ha, xor_cancel]
        · rw [← this (by rw [e2, e3, ha]), e2]
    | none =>
      rw [expect_lazyE_fresh hT hf, hk]
      have := lsum_ind_le_length (nodup_unusedG n (used c T)) (s := [c.blk ^^^ y])
        (p := fun a => x0 = x0 ∧ a = c.blk ^^^ y) fun a _ h => by simp [h.2]
      have h2 : (cnt x0 T : Rat) ≤ m := Rat.natCast_le_natCast.2 hm
      refine Rat.le_trans (div_le_div_right' (by grind) this) (inv_le (by grind) (by grind))
  · exact expect_le _ fun r => by rw [ind_false fun h => hk h.1]; exact h0

theorem mk_k (c : CipherQ κ n) (a) : (mk c a).k = c.key := by unfold mk; split <;> rfl

theorem cnt_cons (k) (e : Ent κ n) (t) : cnt k (e :: t) = cnt k t + if e.k = k then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem win_le_one {T : Tab κ n} (hT : WF T) (P : Pr κ n (BitVec n)) :
    cexp T (fun E => (P.given E).expect fun k' => ind (E.enc x0 k' = k' ^^^ y)) ≤ 1 :=
  cexp_le hT fun _ _ _ => expect_le _ fun _ => ind_le_one _

theorem win_le (k) {m : Nat} (hn : m < 2 ^ n) (P : Pr κ n (BitVec n)) : ∀ T (r : Nat), WF T → NoPair x0 y k T →
    P.CallsAt x0 r → cnt x0 T + r ≤ m →
    cexp T (fun E => (P.given E).expect fun k' => ind (E.enc x0 k' = k' ^^^ y)) ≤
      1 - miss x0 y k P T + (r + 1) * (1 / (2 ^ n - m)) := by
  have h1 := cast_lt hn
  have h0 : (0 : Rat) ≤ 1 / (2 ^ n - m) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 (by grind))
  have hr (r : Nat) : 0 ≤ (r : Rat) * (1 / (2 ^ n - m)) := Rat.mul_nonneg Rat.natCast_nonneg h0
  induction P using Pr.ind with
  | h1 a =>
    intro T r hT hp _ hm
    have := hr r
    rw [miss_pure]
    by_cases h : a = k
    · have := win_le_one (x0 := x0) (y := y) hT (.pure a)
      rw [ind_false (fun h' => h' h)]; grind
    · have e := cexp_step hT ⟨true, x0, a⟩ fun z _ => ind (x0 = x0 ∧ z = a ^^^ y)
      have e2 := pair_le (c := ⟨true, x0, a⟩) hT hp (fun h' => h h'.2) (by omega) hn
      rw [expect_congr_on (all_lazyE hT _) fun r h => cexp_const h.1 _] at e
      have : cexp T (fun E => ((Prog.pure a : Pr κ n _).given E).expect fun k' => ind (E.enc x0 k' = k' ^^^ y)) =
          cexp T fun E => ind (x0 = x0 ∧ E.answer ⟨true, x0, a⟩ = a ^^^ y) :=
        cexp_congr fun E _ _ => ind_congr ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
      rw [this, e, ind_true h]; grind
  | h2 j f ih =>
    intro T r hT hp hc hm
    simp only [given_unif_expect, cexp_avg, miss_unif]
    have := avg_le (f := fun i => cexp T (fun E => ((f i).given E).expect fun k' => ind (E.enc x0 k' = k' ^^^ y))
      + miss x0 y k (f i) T) (c := 1 + (r + 1) * (1 / (2 ^ n - m))) fun i => by
        have := ih i T r hT hp (hc i) hm; grind
    rw [avg_add] at this; grind
  | h3 c f ih =>
    intro T r' hT hp hc hm
    obtain ⟨r, hd, hc⟩ := callsAt_query hc
    rw [miss_query]
    by_cases h : Hits x0 y c k
    · have := win_le_one (x0 := x0) (y := y) hT (.query (.inr c) f)
      have := hr r'
      rw [ind_false (fun h' => h' h)]; grind
    · simp only [given_query]
      rw [cexp_step hT c fun a E => ((f a).given E).expect fun k' => ind (E.enc x0 k' = k' ^^^ y), ind_true h]
      have e2 : (lazyE c T).expect (fun s => ind (c.key = x0 ∧ s.1 = c.blk ^^^ y)) + r * (1 / (2 ^ n - m)) ≤
          r' * (1 / (2 ^ n - m)) := by
        rcases hd with ⟨-, rfl⟩ | ⟨hk, rfl⟩
        · have := pair_le hT hp h (by omega) hn
          push_cast; grind
        · have := expect_le (lazyE c T) (f := fun s => ind (c.key = x0 ∧ s.1 = c.blk ^^^ y)) (c := 0) fun s => by
            rw [ind_false fun h => hk h.1]; exact Rat.le_refl
          grind
      have := expect_le_on (all_lazyE hT c) (f := fun s =>
        cexp s.2 (fun E => ((f s.1).given E).expect fun k' => ind (E.enc x0 k' = k' ^^^ y))
          + miss x0 y k (f s.1) s.2 + (-1) * ind (c.key = x0 ∧ s.1 = c.blk ^^^ y))
        (c := 1 + (r + 1) * (1 / (2 ^ n - m))) fun s hs => by
          by_cases hq : c.key = x0 ∧ s.1 = c.blk ^^^ y
          · have := win_le_one (x0 := x0) (y := y) hs.1 (f s.1)
            have := miss_le (x0 := x0) (y := y) k (f s.1) s.2
            have := hr r
            rw [ind_true hq]; grind
          · have : NoPair x0 y k s.2 ∧ cnt x0 s.2 + r ≤ m := by
              rcases hs.2.2 with h2 | ⟨-, -, h2⟩ <;> rw [h2]
              · exact ⟨hp, by omega⟩
              · refine ⟨fun e he => ?_, by
                  rw [cnt_cons, mk_k]; rcases hd with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp only [e, ite_true, ite_false] <;> omega⟩
                rcases List.mem_cons.1 he with rfl | he
                · intro e1 e2
                  refine absurd ⟨(mk_k c _).symm.trans e1, ?_⟩ hq
                  unfold mk at e2
                  split at e2
                  · exact e2
                  · dsimp only at e2; rw [e2, xor_cancel]
                · exact hp e he
            have := ih s.1 s.2 r hs.1 this.1 (hc _) this.2
            rw [ind_false hq]; grind
      rw [expect_add, expect_add, expect_mul_left] at this
      grind

end Faest.Ideal.Ow
