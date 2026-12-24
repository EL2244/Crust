import Selection.Spec.Sdith.Share
import Selection.Proof.Search
import Selection.Proof.Sdith.Share
/-! The number of counters that `sel` tries, for random indices. -/
namespace Selection.Sdith.Share
open Faest Faest.Enum Seeds Ratio Eval
open Faest.Prog hiding pure bind
variable {P : Params} {row : BitVec 256} {M : Nat} {H : Hashes P} {E : Cipher 128 128}

theorem search_long {f : Fns P} {left n : Nat} (h : left ≤ 2 ^ 32) : (ev f (search row left)).all (n ≤ ·.1.toNat) = true ↔
    ∀ j < left, 2 ^ 32 - 1 - j < n → ev f (challengeAt row (.ofNat 32 (2 ^ 32 - 1 - j))) = none := by
  induction left with
  | zero => exact iff_of_true rfl nofun
  | succ left ih =>
    simp only [search, ev_bind]
    split
    · next e =>
      simp only [ev_pure, Option.all_some, BitVec.toNat_ofNat, decide_eq_true_eq]
      exact ⟨fun _ _ _ _ => by omega, fun h' => Nat.le_of_not_lt fun hn => by rw [h' left (by omega) (by omega)] at e; cases e⟩
    · next e => rw [ih (by omega), Nat.forall_lt_succ_right]; exact ⟨fun h' => ⟨h', fun _ => e⟩, And.left⟩

theorem sel_long {f : Fns P} {left n : Nat} (h : left = 2 ^ 32) (hn : n ≤ 2 ^ 32) :
    (ev f (search row left)).all (n ≤ ·.1.toNat) = true ↔ ∀ j < n, ev f (challengeAt row (.ofNat 32 j)) = none := by
  rw [search_long (by omega)]
  refine ⟨fun h' j hj => ?_, fun h' j hj => h' _⟩
  have := h' (2 ^ 32 - 1 - j) (by omega) (by omega)
  rwa [show 2 ^ 32 - 1 - (2 ^ 32 - 1 - j) = j by omega] at this

/-! ## Grinding by the cipher -/

theorem decay_arith {s a u v w x : Rat} (h1 : s * (a * v) ≤ s * w) (h2 : u = v + -s * w)
    (h3 : v * (1 - s * a) ≤ x * (1 - s * a)) : u ≤ x * (1 - s * a) := by grind

theorem weight_le (y) {n} (hn : n ≤ 2 ^ 32) :
    icm (weight y P · n) ≤ (1 - share P * (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96)) ^ n := by
  have h0 : 0 ≤ share P := share_eq P ▸ avg_nonneg fun _ => ind_nonneg _
  have h1 : (1 : Rat) / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96 ≤ 1 := by cases P <;> decide +kernel
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 h0
  have h3 := share_le_one P
  induction n with
  | zero => exact expect_le _ fun _ => by simp [weight]
  | succ n ih =>
    have h4 := Rat.mul_le_mul_of_nonneg_left (pass_step (P := P) y (show n < 2 ^ 32 by omega)) h0
    have h5 : icm (weight y P · (n + 1)) = icm (weight y P · n) +
        -share P * icm fun E => weight y P E n * ind (passAt y P E n = true) := by
      simp only [icm, ← expect_mul_left, ← expect_add, weight]
      exact congrArg _ (funext fun E => weight_arith ..)
    generalize (1 : Rat) / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96 = a at *
    have h6 := Rat.mul_le_mul_of_nonneg_right (ih (by omega)) (show 0 ≤ 1 - share P * a by grind)
    rw [Rat.pow_succ]
    exact decay_arith h4 h5 h6

theorem challenge_found (hP : P.cipher = true) (T : Table P M) (n) :
    ev ((cipherIn (withTable H T)).fns E) (challengeAt row (.ofNat 32 n)) = found (H .keys (toBits row)) row T E n := by
  have hh (t x) : ev ((cipherIn (withTable H T)).fns E) (hash t x) = withTable H T t x := rfl
  have he (k x) : ev ((cipherIn (withTable H T)).fns E) (enc k x) = E.enc k x := rfl
  simp only [challengeAt, hP, ite_true, ev_bind, found, hh, he]
  by_cases hp : passAt (H .keys (toBits row)) P E n = true
  · rw [ite_eq_left hp, ite_eq_left (by exact of_decide_eq_true hp)]
    have e (y : BitVec 512) : withTable H T .cipherIndices (text y row E n) = T.getD (slot y row E n) 0 := by
      rw [withTable, ite_eq_left (length_text y row n)]; rfl
    have := e (H .keys (toBits row))
    simp only [ev_bind, ev_pure, hh, ← this]; rfl
  · rw [ite_eq_right hp, ite_eq_right (by exact fun e => hp (decide_eq_true e))]; rfl

theorem missed_of {y} {T : Table P M} {n} (h : ∀ j < n, found y row T E j = none) : missed y row T E n = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [missed, ih fun j hj => h j (by omega), h n (by omega)]

theorem long_cipher (hP : P.cipher = true) (hM : ∀ x : BitVec 544, x.toNat < M) {left n} (h : left = 2 ^ 32) (hn : n ≤ 2 ^ 32) :
    avg (fun T : Table P M => icm fun E =>
      ind ((ev ((cipherIn (withTable H T)).fns E) (search row left)).all (n ≤ ·.1.toNat) = true)) ≤
    (1 - share P * (1 / 2 ^ (P.wPow - 1) - 1 / 2 ^ 96)) ^ n := by
  refine Rat.le_trans ?_ (weight_le (H .keys (toBits row)) hn)
  simp only [icm]
  rw [← expect_avg_comm]
  refine expect_mono _ fun E => ?_
  refine Rat.le_trans (avg_mono fun T => ind_mono fun hf => missed_of fun j hj => ?_) (le_of_eq' (avg_missed _ row hM hn))
  exact (challenge_found hP T j).symm.trans ((sel_long h hn).1 hf j hj)

/-! ## Grinding by hashing -/

def accepted (x : BitVec (Tag.indices.len P)) : Option (Indices P) :=
  if x.extractLsb' (P.tau * P.kappa) P.wPow = 0 then admissible (x.setWidth _) else none

theorem avg_rejected : avg (fun x => ind (accepted (P := P) x = none)) = 1 - share P / 2 ^ P.wPow := by
  have h := Reg.extract2 (m := Tag.indices.len P) 0 (P.tau * P.kappa) (P.tau * P.kappa) P.wPow (by omega) (Nat.le_refl _)
    fun p => 1 + -1 * (ind ((admissible (P := P) p.1).isSome = true) * ind (p.2 = 0))
  rw [avg_prod] at h
  simp only [avg_add, avg_const, avg_mul_left, avg_mul_right, avg_ind_eq, card_bitVec, ← share_eq] at h
  rw [show 1 - share P / 2 ^ P.wPow = 1 + -1 * (share P * (1 / (2 ^ P.wPow : Nat))) by push_cast; grind, ← h,
    ← avg_mul_left, ← avg_const (α := BitVec (Tag.indices.len P)) 1, ← avg_add]
  refine avg_congr fun x => ?_
  rw [accepted, show x.extractLsb' 0 _ = x.setWidth _ by ext; simp]
  split
  · next e => cases admissible (P := P) _ <;> simp [ind, e] <;> decide +kernel
  · next e => rw [ind_true rfl, ind_false e]; grind

theorem long_hash (hP : P.cipher = false) {M' : Nat} (hM : ∀ x : BitVec 288, x.toNat < M') (T : Table P M) {left n}
    (h : left = 2 ^ 32) (hn : n ≤ 2 ^ 32) :
    avg (fun T' : Vector _ M' => ind ((ev ((cipherIn (withTable (withRows H T') T)).fns E) (search row left)).all
      (n ≤ ·.1.toNat) = true)) = (1 - share P / 2 ^ P.wPow) ^ n := by
  let text (j : Nat) : Bits := toBits row ++ toBits (BitVec.ofNat 32 j)
  have len (j) : (text j).length = 288 := by simp [text, toBits]
  have := Scheme.avg_entries (M := M') 0 (fun x => accepted (P := P) x = none)
    (l := (List.range n).map fun j => (ofBits 288 (text j)).toNat)
    (List.pairwise_map.2 (List.nodup_range.imp_of_mem fun ha hb ne e => by
      have := congrArg toBits (BitVec.eq_of_toNat_eq e)
      rw [toBits_ofBits (len _), toBits_ofBits (len _)] at this
      rw [List.mem_range] at ha hb
      exact ne (ofNat_inj (by omega) (by omega) (toBits_injective (toBits_append_inj this).2))))
    fun a ha => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; exact hM _
  rw [avg_rejected, List.length_map, List.length_range] at this
  rw [← this]
  refine avg_congr fun T' => ind_congr ((sel_long h hn).trans ?_)
  simp only [List.forall_mem_map, List.mem_range]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  have e : withRows H T' .indices (text j) = T'.getD (ofBits 288 (text j)).toNat 0 := by rw [withRows, ite_eq_left (len j)]
  rw [← e, challengeAt, ite_eq_right (by simp [hP])]
  rfl

end Selection.Sdith.Share

namespace Selection.Sdith
open Faest Eval Share

theorem selWork : SelWork := by
  intro P H R n hn more
  obtain ⟨M', M, hM', hM, e⟩ := expect_randomIndices H
  have e' (f) : ((scheme P).probOthers f do pure ((← (scheme P).sel R).all (n ≤ ·.1.toNat))) =
      ind ((ev f (sampleChallenge R[0])).all (n ≤ ·.1.toNat) = true) := by
    show ex _ _ _ = _
    rw [ex_bind, ex_det ((scheme P).sel_det _), ex_pure, ind_bool]
  simp only [more, mean, e, e']
  split
  · exact avg_le fun T' => long_cipher ‹_› hM rfl hn
  · rw [avg_comm]
    refine (avg_congr fun T => ?_).trans (avg_const _)
    simp only [icm]
    rw [← Prog.expect_avg_comm]
    exact (congrArg _ (funext fun E => long_hash (Bool.eq_false_iff.2 ‹_›) hM' T rfl hn)).trans (Prog.expect_const ..)

end Selection.Sdith
