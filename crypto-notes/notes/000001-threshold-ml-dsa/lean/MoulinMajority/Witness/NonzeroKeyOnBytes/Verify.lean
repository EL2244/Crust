import MoulinMajority.Witness.NonzeroKey.Verify
open Common Shared.Gauss Moulin.Engine Moulin.Proof
noncomputable section
namespace MoulinMajority.Witness.Keyed
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Live (fineOut fineBall)
open MoulinMajority.Correct (recomputed assemble low)
attribute [local irreducible] least
def ρ₂ : Pair := (fun i => if i.val = 512 then 0 else 3, fun _ => 1)
namespace Bare
section
variable (msg : Bytes)
def hashAt (wt : Digits) (y : Bytes) : Out :=
  if y = take 64 plainOut ++ msg then markOut else if y = point wt ∨ y = take 48 fineOut then fineOut else plainOut
def table (wt : Digits) : Oracles := fun | .h y => hashAt msg wt y | .a _ => A₁ | .tie .. => 0
theorem table_h (wt y) : table msg wt (.h y) = hashAt msg wt y := rfl
variable {msg}
theorem len_msg (h : msg.length = 65) : (take 64 plainOut ++ msg).length = 129 := by rw [List.length_append, len_take, h]
variable (hm : msg.length = 65)
include hm
theorem hash_key (wt) (pk : PK) : hashAt msg wt pk.encode = plainOut := by
  have l : pk.encode.length = 1952 := by rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack_length]
  rw [hashAt, if_neg (ne_of_len l (len_msg hm)), if_neg (not_or.2 ⟨ne_of_len l (len_point wt), ne_of_len l (len_take _)⟩)]
theorem hash_point (wt) : hashAt msg wt (point wt) = fineOut := by
  rw [hashAt, if_neg (ne_of_len (len_point wt) (len_msg hm)), if_pos (.inl rfl)]
theorem hash_ct (wt) : hashAt msg wt (take 48 fineOut) = fineOut := by
  rw [hashAt, if_neg (ne_of_len (len_take _) (len_msg hm)), if_pos (.inr rfl)]
theorem mu_eq (wt pk m) : Up.Table.mu (table msg wt) pk m = take 64 (hashAt msg wt (take 64 plainOut ++ m)) := by
  rw [Up.Table.mu, table_h, table_h, hash_key hm]
theorem mu_msg (wt pk) : Up.Table.mu (table msg wt) pk msg = take 64 markOut := by rw [mu_eq hm, hashAt, if_pos rfl]
theorem mu_other (wt pk) {m} (h : m ≠ msg) : Up.Table.mu (table msg wt) pk m ≠ take 64 markOut := by
  rw [mu_eq hm, hashAt, if_neg fun e => h (List.append_cancel_left e)]
  split_ifs <;> exact take_ne (by decide) 63
theorem hash_hits {wt} {mu : Bytes} (l : mu.length = 64) {w} (h : take 48 fineOut = take 48 (hashAt msg wt (mu ++ w1Encode w))) :
    mu = take 64 markOut ∧ w = bucket (Moulin.Proof.moved A₁ wt (least Class.c32.row A₁ wt 0)) := by
  have n : (mu ++ w1Encode w).length = 832 := by rw [len_code, l]
  rw [hashAt, if_neg (ne_of_len n (len_msg hm))] at h
  split_ifs at h with c
  · obtain ⟨a, b⟩ := List.append_inj (c.resolve_right (ne_of_len n (len_take _))) (l.trans (len_take _).symm)
    exact ⟨a, funext fun i => ZMod.val_injective _ (congrFun (bitPack_inj (b := 4) (by norm_num)
      (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _) ((w1Encode_form _).symm.trans (b.trans (w1Encode_form _)))) i)⟩
  · exact absurd h (take_ne (by decide) 47)
theorem refused_of {wt pk m z} (hz : Common.size (centred z) ≤ 100) (h : ∀ h : Vec 6 Bool, Up.Table.mu (table msg wt) pk m = take 64 markOut →
    (fun i => useHint (h i) (recomputed pk fineBall z i)) ≠ bucket (Moulin.Proof.moved A₁ wt (least Class.c32.row A₁ wt 0))) :
    Correct.Refused (table msg wt) pk m (take 48 fineOut) z := by
  refine ⟨hz.trans_lt (by norm_num), fun u => ?_⟩
  have e : fixed (table msg wt) (verify hash pk m ⟨take 48 fineOut, z, u⟩) = .pure (Common.size (centred z) < 524288 - 196 ∧
      take 48 fineOut = take 48 (table msg wt (.h (Up.Table.mu (table msg wt) pk m ++ w1Encode fun i => useHint (u i)
        (recomputed pk (sampleInBall (table msg wt (.h (take 48 fineOut)))) z i))))) := rfl
  rw [e, table_h, table_h, hash_ct hm, Live.fine_ball]
  refine congrArg PMF.pure (eq_false fun ⟨_, c⟩ => ?_)
  obtain ⟨a, b⟩ := hash_hits hm (by rw [Up.Table.mu, len_take]) c
  exact h u a b
theorem forged {wt pk m} (ne : m ≠ msg) : fixed (table msg wt) (verify hash pk m ⟨take 48 plainOut, 0, fun _ => false⟩) = .pure True := by
  have e : ∃ w, fixed (table msg wt) (verify hash pk m ⟨take 48 plainOut, 0, fun _ => false⟩) = .pure (Common.size (centred (0 : Vec 5 Fq)) < 524288 - 196 ∧
      take 48 plainOut = take 48 (table msg wt (.h (Up.Table.mu (table msg wt) pk m ++ w1Encode w)))) := ⟨_, rfl⟩
  obtain ⟨w, e⟩ := e
  have l : (Up.Table.mu (table msg wt) pk m).length = 64 := by rw [Up.Table.mu, len_take]
  have n : (Up.Table.mu (table msg wt) pk m ++ w1Encode w).length = 832 := by rw [len_code, l]
  have a : Up.Table.mu (table msg wt) pk m ++ w1Encode w ≠ point wt := fun c => mu_other hm wt pk ne (List.append_inj c (l.trans (len_take _).symm)).1
  rw [e, table_h, hashAt, if_neg (ne_of_len n (len_msg hm)), if_neg (not_or.2 ⟨a, ne_of_len n (len_take _)⟩)]
  refine congrArg PMF.pure (eq_true ⟨?_, rfl⟩)
  have := Correct.size_small (v := (0 : Vec 5 ℤ)) fun _ => by simp
  rw [show modq (0 : Vec 5 ℤ) = 0 from funext fun _ => Int.cast_zero] at this
  exact this.trans_lt (by norm_num)
theorem pick_first (wt pk) : Up.Table.pick (table msg wt) Class.c32.row A₁ (Up.Table.mu (table msg wt) pk msg) wt =
    some ⟨least Class.c32.row A₁ wt 0, take 48 fineOut, fineBall⟩ := by
  have fil : Moulin.Proof.Filter fineBall := by
    rw [Moulin.Proof.Filter, sides, sum_filter, Fin.sum_univ_def, Live.times_eq, Live.fine_energy]; norm_num
  have one (c : Fin 16 → Chal) (h : c 0 = fineBall) : first c = some 0 := by
    simp [first, List.finRange_succ, h, fil]
  have a : table msg wt (.h (points Class.c32.row A₁ (take 64 markOut) wt 0)) = fineOut := hash_point hm wt
  have b : sampleInBall (table msg wt (.h (take 48 (table msg wt (.h (points Class.c32.row A₁ (take 64 markOut) wt 0)))))) = fineBall := by
    rw [a, table_h, hash_ct hm, Live.fine_ball]
  rw [mu_msg hm, Up.Table.pick]
  dsimp only
  rw [one (fun j => sampleInBall (table msg wt (.h (take 48 (table msg wt (.h (points Class.c32.row A₁ (take 64 markOut) wt j))))))) b,
    Option.map_some, b, a]

end
theorem sum_odd (k : Fin 8192) {l : List (Vec 5 Fq)} (ne : l ≠ [])
    (h : l.Sublist [modq μ₁.1, modq ρ₂.1, Correct.offset k, scale fineBall (modq s₁.1)]) :
    ∃ e : Vec 5 ℤ, l.sum = modq e ∧ (∀ i, |e i| ≤ 10) ∧ ∃ i, Odd (e i) := by
  have r (i) : |ρ₂.1 i| ≤ 5 := by simp only [ρ₂]; split_ifs <;> decide
  have m (i : Fin (5 * 256)) : μ₁.1 i = if i.val = 512 then 3 else 0 := rfl
  have o (i : Fin (5 * 256)) (hi : 512 ≤ i.val) : offZ k i = 0 := by
    have a : i.divNat.val = i.val / 256 := rfl
    simp only [offZ]
    rw [if_neg fun e => by rw [e] at a; change 0 = _ at a; omega, if_neg fun e => by rw [e] at a; change 1 = _ at a; omega]
  have c (i : Fin (5 * 256)) (hi : i.val / 256 ≠ 3) : scale fineBall s₁.1 i = 0 := by
    rw [scale_key, if_neg fun e => hi (congrArg Fin.val e)]
  obtain ⟨i₁, l₁, a₁, h, e₁⟩ := sub_step h
  obtain ⟨i₂, l₂, a₂, h, e₂⟩ := sub_step h
  obtain ⟨i₃, l₃, a₃, h, e₃⟩ := sub_step h
  obtain ⟨i₄, l₄, a₄, h, e₄⟩ := sub_step h
  obtain rfl := List.sublist_nil.1 h
  refine ⟨fun i => i₁ * μ₁.1 i + i₂ * ρ₂.1 i + i₃ * offZ k i + i₄ * scale fineBall s₁.1 i, ?_, fun i => ?_, ?_⟩
  · rw [e₁, e₂, e₃, e₄, ← modq_off, ← modq_scale]
    funext i
    simp only [modq, List.sum_nil, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply]
    push_cast; ring
  · have := abs_le.1 (r i); have := abs_le.1 (off_le k i); have := abs_le.1 (scale_le i)
    have : 0 ≤ μ₁.1 i ∧ μ₁.1 i ≤ 3 := by rw [m]; split_ifs <;> norm_num
    beta_reduce
    rcases a₁ with ⟨rfl, -⟩ | rfl <;> rcases a₂ with ⟨rfl, -⟩ | rfl <;> rcases a₃ with ⟨rfl, -⟩ | rfl <;> rcases a₄ with ⟨rfl, -⟩ | rfl <;>
      exact abs_le.2 ⟨by omega, by omega⟩
  · rcases a₂ with ⟨rfl, rfl⟩ | rfl
    swap
    · refine ⟨⟨1024, by norm_num⟩, ?_⟩
      beta_reduce
      rw [m, if_neg (by norm_num), o _ (by norm_num), c _ (by norm_num)]
      simp only [ρ₂, mul_zero, zero_add, add_zero, one_mul]; decide
    rcases a₄ with ⟨rfl, rfl⟩ | rfl
    swap
    · obtain ⟨i, hi⟩ := scale_odd
      have d : i.val / 256 = 3 := by_contra fun n => by rw [c i n] at hi; exact absurd hi (by decide)
      refine ⟨i, ?_⟩
      beta_reduce
      rw [m, if_neg (by omega), o i (by omega)]
      simpa using hi
    rcases a₃ with ⟨rfl, rfl⟩ | rfl
    swap
    · obtain ⟨i, hi⟩ := off_odd k
      have d : i.val < 512 := by_contra fun n => by rw [o i (by omega)] at hi; exact absurd hi (by decide)
      refine ⟨i, ?_⟩
      beta_reduce
      rw [m, if_neg (by omega)]
      simpa using hi
    rcases a₁ with ⟨rfl, rfl⟩ | rfl
    · exact absurd rfl ne
    · exact ⟨⟨512, by norm_num⟩, by beta_reduce; rw [m, if_pos rfl]; simp only [zero_mul, add_zero]; decide⟩

theorem _root_.MoulinMajority.Witness.Keyed.verifies_and_wins (msg : Bytes) (hm : msg.length = 65) :
    ∃ g : Oracles, (∀ pk, ∀ m ≠ msg, fixed g (verify hash pk m ⟨take 48 plainOut, 0, fun _ => false⟩) = .pure True) ∧ (∀ rho, g (Box.Ora.a rho) = A₁) ∧
    523776 < Common.size (centred (scale Live.fineBall fun i => ((high (Common.image A₁ s₁) i).val * 2 ^ 13 : Fq))) ∧ ∀ rho,
      let pk : PK := ⟨rho, A₁, high (Common.image A₁ s₁)⟩
      let wt : Digits := enc' 14 (Common.image A₁ (μ₁ + ρ₂))
      let p : Pick := ⟨least Class.c32.row A₁ wt 0, take 48 fineOut, fineBall⟩
      let z : Vec 5 Fq := modq (μ₁ + ρ₂).1 + Correct.offset p.k + scale p.c (modq s₁.1)
      Up.Table.pick g Class.c32.row A₁ (Up.Table.mu g pk msg) wt = some p ∧
        Correct.Accepted g pk msg (Correct.assemble pk wt p z) ∧ (∀ m ≠ msg, Correct.Refused g pk m p.ct z) ∧
        ∀ l ≠ [], l.Sublist [modq μ₁.1, modq ρ₂.1, Correct.offset p.k, scale p.c (modq s₁.1)] → Correct.Refused g pk msg p.ct (z - l.sum) := by
  refine ⟨table msg (enc' 14 (Common.image A₁ (μ₁ + ρ₂))), fun pk m ne => forged hm ne, fun _ => rfl, wide_key, fun rho => ?_⟩
  intro pk wt p z
  set y := μ₁ + ρ₂
  have h1 (i) : |y.1 i| ≤ 8 := by simp only [y, μ₁, ρ₂, Prod.fst_add, Pi.add_apply]; split_ifs <;> decide
  have h2 (i) : |y.2 i| ≤ 8 := by simp [y, μ₁, ρ₂]
  let u : Vec 5 ℤ := y.1 + offZ p.k
  have hu (i) : |u i| ≤ 9 := (abs_add_le ..).trans (by have := h1 i; have := off_le p.k i; push_cast at *; omega)
  have au : A₁.app (modq u) = A₁.app (modq y.1) + (rot (p.k.val : ZMod 512) (column A₁ 0) + rot (p.k.val / 512 : ℕ) (column A₁ 1)) := by
    rw [modq_add, modq_off, Correct.app_add, Correct.app_offset]
  have gp : Correct.gap A₁ s₁ p.c (modq y.2) = modq y.2 := by rw [Correct.gap, low_key, add_sub_cancel_right]
  have rz : recomputed pk p.c z = A₁.app (modq u) := by
    rw [show recomputed pk p.c z = _ from Correct.recomputed_eq rho A₁ s₁ (modq y.1, modq y.2) p, gp, au]
    dsimp only; abel
  have w1 (i) : bucket (Moulin.Proof.moved A₁ wt p.k) i = ((8 * nth u i : ℤ) : ZMod 16) := by
    refine bucket_of (e := y.2 i) ((nth_le hu i).trans (by norm_num)) ((h2 i).trans (by norm_num)) ?_
    rw [Int.cast_add, ← app_eq, au]
    simp only [Common.image, Pi.add_apply, modq]; ring
  have zz : z = modq (u + scale fineBall s₁.1) := by rw [modq_add, modq_add, modq_off, modq_scale]
  have short (e : Vec 5 ℤ) (he : ∀ i, |e i| ≤ 10) : Common.size (centred (z - modq e)) ≤ 100 := by
    rw [zz, ← modq_sub]
    refine Correct.size_small fun i => ?_
    have := abs_le.1 (hu i); have := abs_le.1 (scale_le i); have := abs_le.1 (he i)
    rw [Pi.sub_apply, Pi.add_apply, abs_le]; omega
  have z0 : Common.size (centred z) ≤ 100 := by
    have := short 0 fun _ => by simp
    rwa [show modq (0 : Vec 5 ℤ) = 0 from funext fun _ => Int.cast_zero, sub_zero] at this
  have odd (e : Vec 5 ℤ) (he : ∀ i, |e i| ≤ 10) (ho : ∃ i, Odd (e i)) : Correct.Refused (table msg wt) pk msg p.ct (z - modq e) := by
    obtain ⟨i, hi⟩ := ho
    have lt := i.2
    refine refused_of hm (short e he) fun h _ c => ?_
    have r : recomputed pk fineBall (z - modq e) = A₁.app (modq (u - e)) := by
      have s (v : Vec 5 Fq) : A₁.app (v - modq e) = A₁.app v - A₁.app (modq e) :=
        eq_sub_of_add_eq (by rw [← Correct.app_add, sub_add_cancel])
      rw [modq_sub, s, ← rz, recomputed, recomputed, show pk.A = A₁ from rfl, s]; abel
    have n (v : Vec 5 ℤ) : nth v ((⟨i.val, by omega⟩ : Fin (6 * 256)) : ℕ) = v i := dif_pos i.2
    have := (congrFun c ⟨i.val, by omega⟩).trans (w1 _)
    rw [r, app_eq, n, n, Pi.sub_apply] at this
    refine hint_ne ?_ hi _ this
    have := abs_le.1 (hu i); have := abs_le.1 (he i)
    rw [abs_le]; omega
  refine ⟨pick_first hm wt pk, Correct.honest _ Class.c32.row rho A₁ s₁ msg (modq y.1, modq y.2) p
      (Correct.picked_iff.2 (pick_first hm wt pk)) ⟨z0.trans_lt (by norm_num), ?_, ?_⟩,
    fun m ne => refused_of hm z0 fun _ c => absurd c (mu_other hm wt pk ne),
    fun l ne hl => let ⟨e, s, b, d⟩ := sum_odd p.k ne hl; s ▸ odd e b d⟩
  · rw [gp]
    exact (Correct.size_small fun i => (h2 i).trans (by norm_num)).trans (by norm_num)
  · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_))) (Nat.zero_le _)
    simp only [assemble, decide_eq_true_eq, not_not]
    exact (congrArg (useHint false) ((congrFun rz i).trans (app_eq u i))).trans
      ((high_of ((nth_le hu i).trans (by norm_num))).trans (w1 i).symm)
theorem _root_.MoulinMajority.Witness.Keyed.verifies_at (msg : Bytes) (hm : msg.length = 65) :
    ∃ g : Oracles, (∀ rho, g (Box.Ora.a rho) = A₁) ∧
    523776 < Common.size (centred (scale Live.fineBall fun i => ((high (Common.image A₁ s₁) i).val * 2 ^ 13 : Fq))) ∧ ∀ rho,
      let pk : PK := ⟨rho, A₁, high (Common.image A₁ s₁)⟩
      let wt : Digits := enc' 14 (Common.image A₁ (μ₁ + ρ₂))
      let p : Pick := ⟨least Class.c32.row A₁ wt 0, take 48 fineOut, fineBall⟩
      let z : Vec 5 Fq := modq (μ₁ + ρ₂).1 + Correct.offset p.k + scale p.c (modq s₁.1)
      Up.Table.pick g Class.c32.row A₁ (Up.Table.mu g pk msg) wt = some p ∧
        Correct.Accepted g pk msg (Correct.assemble pk wt p z) ∧ (∀ m ≠ msg, Correct.Refused g pk m p.ct z) ∧
        ∀ l ≠ [], l.Sublist [modq μ₁.1, modq ρ₂.1, Correct.offset p.k, scale p.c (modq s₁.1)] → Correct.Refused g pk msg p.ct (z - l.sum) :=
  (verifies_and_wins msg hm).imp fun _ h => h.2
end Bare
end MoulinMajority.Witness.Keyed
