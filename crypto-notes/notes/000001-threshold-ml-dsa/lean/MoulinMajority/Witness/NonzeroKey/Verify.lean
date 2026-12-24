import MoulinMajority.Witness.Correct.Met
import MoulinMajority.Witness.NonzeroKey.Facts
open Common Shared.Gauss Moulin.Engine Moulin.Proof MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Witness.Keyed
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Live (fineOut fineBall)
open MoulinMajority.Correct (recomputed assemble low)
attribute [local irreducible] least

def plainOut : Out := fun _ => 0
def markOut : Out := fun _ => 1
def point (wt : Digits) : Bytes := points Class.c32.row A₁ (take 64 markOut) wt 0
def hashAt (wt : Digits) (y : Bytes) : Out :=
  if y = take 64 plainOut ++ msg₁ then markOut else if y = point wt ∨ y = take 48 fineOut then fineOut else plainOut
def table (wt : Digits) : Oracles := fun | .h y => hashAt wt y | .a _ => A₁ | .tie .. => 0
theorem table_h (wt y) : table wt (.h y) = hashAt wt y := rfl
theorem len_take (o : Out) {n : ℕ} (h : n ≤ 256 := by norm_num) : (take n o).length = n := by
  rw [take, List.length_take, List.length_ofFn, min_eq_left h]
theorem len_code (mu : Bytes) (w) : (mu ++ w1Encode w).length = mu.length + 768 := by
  rw [List.length_append, w1Encode_form, bitPack_length]
theorem len_point (wt) : (point wt).length = 832 := by rw [point, points, len_code, len_take]
theorem len_msg : (take 64 plainOut ++ msg₁).length = 66 := by rw [List.length_append, len_take]; rfl
theorem take_ne {o o' : Out} (h : o 0 ≠ o' 0) (n : ℕ) : take (n + 1) o ≠ take (n + 1) o' := fun e => by
  rw [take, take, List.ofFn_succ (f := o), List.ofFn_succ (f := o'), List.take_succ_cons, List.take_succ_cons] at e
  exact h (List.cons.inj e).1
theorem ne_of_len {y y' : Bytes} {n n' : ℕ} (h : y.length = n) (h' : y'.length = n') (e : n ≠ n' := by norm_num) : y ≠ y' :=
  fun u => e (h.symm.trans (u ▸ h'))
theorem hash_key (wt) (pk : PK) : hashAt wt pk.encode = plainOut := by
  have l : pk.encode.length = 1952 := by rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack_length]
  rw [hashAt, if_neg (ne_of_len l len_msg), if_neg (not_or.2 ⟨ne_of_len l (len_point wt), ne_of_len l (len_take _)⟩)]
theorem hash_point (wt) : hashAt wt (point wt) = fineOut := by
  rw [hashAt, if_neg (ne_of_len (len_point wt) len_msg), if_pos (.inl rfl)]
theorem hash_ct (wt) : hashAt wt (take 48 fineOut) = fineOut := by
  rw [hashAt, if_neg (ne_of_len (len_take _) len_msg), if_pos (.inr rfl)]
theorem mu_eq (wt pk m) : Up.Table.mu (table wt) pk m = take 64 (hashAt wt (take 64 plainOut ++ m)) := by
  rw [Up.Table.mu, table_h, table_h, hash_key]
theorem mu_msg (wt pk) : Up.Table.mu (table wt) pk msg₁ = take 64 markOut := by rw [mu_eq, hashAt, if_pos rfl]
theorem mu_other (wt pk) {m} (h : m ≠ msg₁) : Up.Table.mu (table wt) pk m ≠ take 64 markOut := by
  rw [mu_eq, hashAt, if_neg fun e => h (List.append_cancel_left e)]
  split_ifs <;> exact take_ne (by decide) 63
theorem hash_hits {wt} {mu : Bytes} (l : mu.length = 64) {w} (h : take 48 fineOut = take 48 (hashAt wt (mu ++ w1Encode w))) :
    mu = take 64 markOut ∧ w = bucket (Moulin.Proof.moved A₁ wt (least Class.c32.row A₁ wt 0)) := by
  have n : (mu ++ w1Encode w).length = 832 := by rw [len_code, l]
  rw [hashAt, if_neg (ne_of_len n len_msg)] at h
  split_ifs at h with c
  · obtain ⟨a, b⟩ := List.append_inj (c.resolve_right (ne_of_len n (len_take _))) (l.trans (len_take _).symm)
    exact ⟨a, funext fun i => ZMod.val_injective _ (congrFun (bitPack_inj (b := 4) (by norm_num)
      (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _) ((w1Encode_form _).symm.trans (b.trans (w1Encode_form _)))) i)⟩
  · exact absurd h (take_ne (by decide) 47)
theorem refused_of {wt pk m z} (hz : Common.size (centred z) ≤ 100) (h : ∀ h : Vec 6 Bool, Up.Table.mu (table wt) pk m = take 64 markOut →
    (fun i => useHint (h i) (recomputed pk fineBall z i)) ≠ bucket (Moulin.Proof.moved A₁ wt (least Class.c32.row A₁ wt 0))) :
    Correct.Refused (table wt) pk m (take 48 fineOut) z := by
  refine ⟨hz.trans_lt (by norm_num), fun u => ?_⟩
  have e : fixed (table wt) (verify hash pk m ⟨take 48 fineOut, z, u⟩) = .pure (Common.size (centred z) < 524288 - 196 ∧
      take 48 fineOut = take 48 (table wt (.h (Up.Table.mu (table wt) pk m ++ w1Encode fun i => useHint (u i)
        (recomputed pk (sampleInBall (table wt (.h (take 48 fineOut)))) z i))))) := rfl
  rw [e, table_h, table_h, hash_ct, Live.fine_ball]
  refine congrArg PMF.pure (eq_false fun ⟨_, c⟩ => ?_)
  obtain ⟨a, b⟩ := hash_hits (by rw [Up.Table.mu, len_take]) c
  exact h u a b
theorem pick_first (wt pk) : Up.Table.pick (table wt) Class.c32.row A₁ (Up.Table.mu (table wt) pk msg₁) wt =
    some ⟨least Class.c32.row A₁ wt 0, take 48 fineOut, fineBall⟩ := by
  have fil : Moulin.Proof.Filter fineBall := by
    rw [Moulin.Proof.Filter, sides, sum_filter, Fin.sum_univ_def, Live.times_eq, Live.fine_energy]; norm_num
  have one (c : Fin 16 → Chal) (h : c 0 = fineBall) : first c = some 0 := by
    simp [first, List.finRange_succ, h, fil]
  have a : table wt (.h (points Class.c32.row A₁ (take 64 markOut) wt 0)) = fineOut := hash_point wt
  have b : sampleInBall (table wt (.h (take 48 (table wt (.h (points Class.c32.row A₁ (take 64 markOut) wt 0)))))) = fineBall := by
    rw [a, table_h, hash_ct, Live.fine_ball]
  rw [mu_msg, Up.Table.pick]
  dsimp only
  rw [one (fun j => sampleInBall (table wt (.h (take 48 (table wt (.h (points Class.c32.row A₁ (take 64 markOut) wt j))))))) b,
    Option.map_some, b, a]

theorem app_eq (u : Vec 5 ℤ) (c : Fin (6 * 256)) : A₁.app (modq u) c = ((4186112 * nth u c : ℤ) : Fq) := by
  have one (j : Fin 5) : ringMul (A₁ c.divNat j) (modq u) j c.modNat =
      if c.divNat.val = j.val then 4186112 * modq u (finProdFinEquiv (j, c.modNat)) else 0 := by
    rw [ringMul, sum_eq_single c.modNat]
    · simp only [A₁, le_refl, if_true, sub_self, and_true]; split_ifs <;> simp
    · intro e _ he
      simp [A₁, sub_eq_zero, he.symm]
    · simp
  have lt := c.2
  simp only [Mat.app, one, nth]
  split_ifs with h
  · rw [sum_eq_single ⟨c.val / 256, by omega⟩]
    · refine (if_pos rfl).trans ?_
      push_cast
      exact congrArg (4186112 * modq u ·) (Fin.ext (show c.val % 256 + 256 * (c.val / 256) = c.val by omega))
    · intro j _ hj
      exact if_neg fun e => hj (Fin.ext e.symm)
    · simp
  · rw [mul_zero, Int.cast_zero]
    exact sum_eq_zero fun j _ => if_neg fun e => h (by have := j.2; have : c.val / 256 = j.val := e; omega)
theorem nth_le {u : Vec 5 ℤ} {b : ℤ} (h : ∀ i, |u i| ≤ b) (c : ℕ) : |nth u c| ≤ b := by
  unfold nth; split_ifs
  exacts [h _, (abs_zero.trans_le (abs_nonneg _)).trans (h 0)]
theorem low_key : Correct.low (Common.image A₁ s₁) = s₁.2 := funext fun i => by
  have lt := i.2
  have e : Common.image A₁ s₁ i = ((if i.val = 768 then 4186112 else if i.val = 1280 then 1 else 0 : ℤ) : Fq) := by
    rw [Common.image, Pi.add_apply, app_eq]
    simp only [nth, s₁, modq]
    split_ifs <;> first | omega | simp
  rw [Correct.low_form, e]
  simp only [s₁]
  split_ifs <;> first | omega | decide +kernel
theorem modq_add (u v : Vec 5 ℤ) : modq (u + v) = modq u + modq v := funext fun _ => Int.cast_add ..
theorem modq_sub (u v : Vec 5 ℤ) : modq (u - v) = modq u - modq v := funext fun _ => Int.cast_sub ..

theorem sixteen : (16 : ZMod 16) = 0 := rfl
theorem high_of {v : ℤ} (h : |v| ≤ 20) : useHint false ((4186112 * v : ℤ) : Fq) = ((8 * v : ℤ) : ZMod 16) := by
  have all : ∀ n : Fin 41, useHint false ((4186112 * ((n.val : ℤ) - 20) : ℤ) : Fq) = ((8 * ((n.val : ℤ) - 20) : ℤ) : ZMod 16) := by
    decide +kernel
  rw [abs_le] at h
  have := all ⟨(v + 20).toNat, by omega⟩
  rwa [show (((v + 20).toNat : ℕ) : ℤ) - 20 = v by omega] at this
theorem hint_ne {u e : ℤ} (h : |u - e| ≤ 20) (odd : Odd e) (b : Bool) :
    useHint b ((4186112 * (u - e) : ℤ) : Fq) ≠ ((8 * u : ℤ) : ZMod 16) := by
  obtain ⟨m, rfl⟩ := odd
  have a : ((8 * u : ℤ) : ZMod 16) = useHint false ((4186112 * (u - (2 * m + 1)) : ℤ) : Fq) + 8 := by
    rw [high_of h]; push_cast
    linear_combination (m : ZMod 16) * sixteen
  rw [a]
  generalize ((4186112 * (u - (2 * m + 1)) : ℤ) : Fq) = r
  simp only [useHint_form, Bool.false_eq_true, if_false]
  generalize (((decompose r).1 : ℤ) : ZMod 16) = d
  have all : ∀ d : ZMod 16, d + 1 ≠ d + 8 ∧ d - 1 ≠ d + 8 ∧ d ≠ d + 8 := by decide
  split_ifs
  exacts [(all d).1, (all d).2.1, (all d).2.2]
theorem bucket_of {a b c : Vec 6 Fq} {k} {u e : ℤ} (hu : |u| ≤ 20) (he : |e| ≤ 20) (h : (a + b + c) k = ((4186112 * u + e : ℤ) : Fq)) :
    bucket (enc' 14 a + enc' 14 b + enc' 14 c) k = ((8 * u : ℤ) : ZMod 16) := by
  obtain ⟨d, hd, s⟩ := Correct.buckets a b c k
  generalize bucket (enc' 14 a + enc' 14 b + enc' 14 c) k = w at s
  have lt : w.val < 16 := ZMod.val_lt w
  obtain ⟨m, hm⟩ : ((q : ℕ) : ℤ) ∣ (523776 * w.val + d) - (4186112 * u + e) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h.symm.trans (s.trans (by push_cast; rfl)))
  rw [abs_le] at hu he hd
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  rw [hq] at hm
  have m1 : -12 ≤ m ∧ m ≤ 12 := by omega
  have n : (w.val : ℤ) = 8 * u + 16 * m := by omega
  rw [← ZMod.natCast_zmod_val w, ← Int.cast_natCast, n]
  push_cast
  linear_combination (m : ZMod 16) * sixteen

def offZ (k : Fin 8192) : Vec 5 ℤ := fun p =>
  let mono (e : ℕ) : ℤ := if e = p.modNat then 1 else if e = p.modNat + 256 then -1 else 0
  if p.divNat = 0 then mono (k % 512) else if p.divNat = 1 then mono (k / 512) else 0
theorem modq_off (k) : modq (offZ k) = Correct.offset k := funext fun p => by
  simp only [modq, offZ, Correct.offset]; split_ifs <;> simp
theorem off_le (k i) : |offZ k i| ≤ 1 := by simp only [offZ]; split_ifs <;> simp
theorem off_odd (k) : ∃ i, Odd (offZ k i) := by
  let e : Fin 256 := ⟨k.val % 256, by omega⟩
  have dm : (finProdFinEquiv ((0 : Fin 5), e)).divNat = 0 ∧ (finProdFinEquiv ((0 : Fin 5), e)).modNat = e :=
    Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply ((0 : Fin 5), e))
  refine ⟨finProdFinEquiv (0, e), ?_⟩
  simp only [offZ, dm.1, dm.2, if_true, e]
  split_ifs
  exacts [odd_one, odd_neg_one, by omega]
theorem scale_key (i) : scale fineBall s₁.1 i = if i.divNat = 3 then fineBall i.modNat else 0 := by
  rw [show scale fineBall s₁.1 i = times fineBall (part s₁.1 i.divNat) i.modNat from rfl, part_one]
  split_ifs
  exacts [times_unit .., times_nil ..]
theorem scale_le (i) : |scale fineBall s₁.1 i| ≤ 1 := by
  rw [scale_key]; split_ifs
  exacts [Live.fine_small _, by simp]
theorem scale_odd : ∃ i, Odd (scale fineBall s₁.1 i) := by
  obtain ⟨k, hk⟩ := card_pos.1 (Live.fine_weight ▸ show 0 < 49 by norm_num)
  have dm : (finProdFinEquiv ((3 : Fin 5), k)).divNat = 3 ∧ (finProdFinEquiv ((3 : Fin 5), k)).modNat = k :=
    Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply ((3 : Fin 5), k))
  refine ⟨finProdFinEquiv (3, k), ?_⟩
  rw [scale_key, if_pos dm.1, dm.2, Int.odd_iff]
  have := abs_le.1 (Live.fine_small k)
  have := (mem_filter.1 hk).2
  omega

theorem wider_key : 2 ^ 21 < Common.size (centred (scale fineBall fun i => ((high (Common.image A₁ s₁) i).val * 2 ^ 13 : Fq))) := by
  obtain ⟨i, hi⟩ := scale_odd
  have lt := i.2
  have e : (scale fineBall fun i => ((high (Common.image A₁ s₁) i).val * 2 ^ 13 : Fq)) = A₁.app (modq (scale fineBall s₁.1)) := by
    rw [Correct.power2Round, low_key, Common.image, add_sub_cancel_right, modq_scale, app_scale]
  have v : scale fineBall s₁.1 i = 1 ∨ scale fineBall s₁.1 i = -1 := by
    have := abs_le.1 (scale_le i); rw [Int.odd_iff] at hi; omega
  have h := Correct.abs_le_size (centred (A₁.app (modq (scale fineBall s₁.1)))) ⟨i.val, by omega⟩
  rw [centred, app_eq, show nth (scale fineBall s₁.1) _ = scale fineBall s₁.1 i from dif_pos i.2] at h
  rw [e]
  generalize Common.size _ = n at h ⊢
  have a : |((4186112 * 1 : ℤ) : Fq).valMinAbs| = 4186112 ∧ |((4186112 * -1 : ℤ) : Fq).valMinAbs| = 4186112 := by decide +kernel
  rcases v with v | v <;> rw [v] at h <;> omega
theorem wide_key : 523776 < Common.size (centred (scale fineBall fun i => ((high (Common.image A₁ s₁) i).val * 2 ^ 13 : Fq))) :=
  lt_trans (by norm_num) wider_key
theorem sub_step {V : Type} [AddCommGroup V] {a : V} {L l : List V} (h : l.Sublist (a :: L)) :
    ∃ (i : ℤ) (r : List V), (i = 0 ∧ l = r ∨ i = 1) ∧ r.Sublist L ∧ l.sum = i • a + r.sum := by
  rcases List.sublist_cons_iff.1 h with u | ⟨r, rfl, u⟩
  exacts [⟨0, l, .inl ⟨rfl, rfl⟩, u, by simp⟩, ⟨1, r, .inr rfl, u, by simp⟩]
theorem sum_odd (k : Fin 8192) {l : List (Vec 5 Fq)} (ne : l ≠ [])
    (h : l.Sublist [modq μ₁.1, modq ρ₁.1, Correct.offset k, scale fineBall (modq s₁.1)]) :
    ∃ e : Vec 5 ℤ, l.sum = modq e ∧ (∀ i, |e i| ≤ 10) ∧ ∃ i, Odd (e i) := by
  have r (i) : Odd (ρ₁.1 i) ∧ |ρ₁.1 i| ≤ 5 := by simp only [ρ₁]; first | decide | (split_ifs <;> decide)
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
  refine ⟨fun i => i₁ * μ₁.1 i + i₂ * ρ₁.1 i + i₃ * offZ k i + i₄ * scale fineBall s₁.1 i, ?_, fun i => ?_, ?_⟩
  · rw [e₁, e₂, e₃, e₄, ← modq_off, ← modq_scale]
    funext i
    simp only [modq, List.sum_nil, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply]
    push_cast; ring
  · have := abs_le.1 (r i).2; have := abs_le.1 (off_le k i); have := abs_le.1 (scale_le i)
    have : 0 ≤ μ₁.1 i ∧ μ₁.1 i ≤ 3 := by rw [m]; split_ifs <;> norm_num
    beta_reduce
    rcases a₁ with ⟨rfl, -⟩ | rfl <;> rcases a₂ with ⟨rfl, -⟩ | rfl <;> rcases a₃ with ⟨rfl, -⟩ | rfl <;> rcases a₄ with ⟨rfl, -⟩ | rfl <;>
      exact abs_le.2 ⟨by omega, by omega⟩
  · rcases a₂ with ⟨rfl, rfl⟩ | rfl
    swap
    · refine ⟨⟨1024, by norm_num⟩, ?_⟩
      beta_reduce
      rw [m, if_neg (by norm_num), o _ (by norm_num), c _ (by norm_num)]
      simpa using (r _).1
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

theorem verifies_table (rho) :
    let pk : PK := ⟨rho, A₁, high (Common.image A₁ s₁)⟩
    let wt : Digits := enc' 14 (Common.image A₁ (μ₁ + ρ₁))
    let p : Pick := ⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩
    let z : Vec 5 Fq := modq (μ₁ + ρ₁).1 + Correct.offset p.k + scale p.c (modq s₁.1)
    Up.Table.pick (table wt) Class.c32.row A₁ (Up.Table.mu (table wt) pk msg₁) wt = some p ∧
      Correct.Accepted (table wt) pk msg₁ (Correct.assemble pk wt p z) ∧ (∀ m ≠ msg₁, Correct.Refused (table wt) pk m p.ct z) ∧
      ∀ l ≠ [], l.Sublist [modq μ₁.1, modq ρ₁.1, Correct.offset p.k, scale p.c (modq s₁.1)] → Correct.Refused (table wt) pk msg₁ p.ct (z - l.sum) := by
  intro pk wt p z
  set y := μ₁ + ρ₁
  have h1 (i) : |y.1 i| ≤ 8 := by simp only [y, μ₁, ρ₁, Prod.fst_add, Pi.add_apply]; split_ifs <;> decide
  have h2 (i) : |y.2 i| ≤ 8 := by simp [y, μ₁, ρ₁]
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
  have odd (e : Vec 5 ℤ) (he : ∀ i, |e i| ≤ 10) (ho : ∃ i, Odd (e i)) : Correct.Refused (table wt) pk msg₁ p.ct (z - modq e) := by
    obtain ⟨i, hi⟩ := ho
    have lt := i.2
    refine refused_of (short e he) fun h _ c => ?_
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
  refine ⟨pick_first wt pk, Correct.honest _ Class.c32.row rho A₁ s₁ msg₁ (modq y.1, modq y.2) p
      (Correct.picked_iff.2 (pick_first wt pk)) ⟨z0.trans_lt (by norm_num), ?_, ?_⟩,
    fun m hm => refused_of z0 fun _ c => absurd c (mu_other wt pk hm),
    fun l ne hl => let ⟨e, s, b, d⟩ := sum_odd p.k ne hl; s ▸ odd e b d⟩
  · rw [gp]
    exact (Correct.size_small fun i => (h2 i).trans (by norm_num)).trans (by norm_num)
  · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_))) (Nat.zero_le _)
    simp only [assemble, decide_eq_true_eq, not_not]
    exact (congrArg (useHint false) ((congrFun rz i).trans (app_eq u i))).trans
      ((high_of ((nth_le hu i).trans (by norm_num))).trans (w1 i).symm)
theorem verifies : Verifies := ⟨table (enc' 14 (Common.image A₁ (μ₁ + ρ₁))), fun _ => rfl, wide_key, verifies_table⟩
theorem hit_once (wt) : ∃! x : Bytes, x.length = 832 ∧ take 48 (table wt (.h x)) = take 48 fineOut := by
  refine ⟨point wt, ⟨len_point wt, congrArg _ (hash_point wt)⟩, fun x ⟨n, h⟩ => ?_⟩
  rw [table_h, hashAt, if_neg (ne_of_len n len_msg)] at h
  split_ifs at h with c
  exacts [c.resolve_right (ne_of_len n (len_take _)), absurd h.symm (take_ne (by decide) 47)]
end MoulinMajority.Witness.Keyed
