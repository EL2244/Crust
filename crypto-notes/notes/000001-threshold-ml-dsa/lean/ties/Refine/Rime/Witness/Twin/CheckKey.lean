import Refine.Rime.Witness.Twin.CheckInt
/-! # The key check on a piece -/
namespace RimeTwin.Check
open Common Finset Fips204.Twin Fips204.Pack
open ShortLived.Packed (sumN sumN_eq)
open Rime (times conj psi mgfStep squared mirror gram scaled keyCheck spread logMgf)

/-- Values in [0, 2^28] are kept. -/
def clip (x : ℤ) : ℕ := x.casesOn (fun n => now n fun n => cond (Nat.ble n 268435456) n 268435457) fun _ => 268435457
/-- Packs the values f m for m from 1 to 127, with 2^27 at place 0, and fails if one lies outside [0, 2^28]. -/
noncomputable def store (f : ℕ → ℤ) (k : ℕ → Bool) : Bool :=
  now (mk 32 (fun m => cond (Nat.beq m 0) 134217728 (clip (f m))) 128) fun N => allN 128 (fun m => Nat.ble (dig 32 N m) 268435456) && k N
def top : ℕ := 604462909807314587353088
def apart (g : ℕ) : ℕ := cond (Nat.ble g 134217728) (Nat.sub 134217728 g) (Nat.sub g 134217728)
/-- One step of the bound on the moment generating function. -/
noncomputable def stepT (M E k N b : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  now (wide E 134217728 fun m => cond (Nat.blt m 128) (dig 32 N m)
    (cond (Nat.beq m 128) 134217728 (Nat.sub 268435456 (dig 32 N (Nat.sub 256 m))))) fun F =>
  now (lift M E top (Nat.mul F F)) fun R => nowZ (signed R top 0) fun s =>
  nowZ (2 * (s / 255).sqrt * Rime.cut k / 2 ^ 8) fun c =>
  nowZ ((k - 1 : ℤ) * c + 2 * (sumN 128 fun m => now (dig 32 N m) fun g => Nat.sub (Nat.mul 2 (apart g)) c : ℕ)) fun u =>
  Nat.ble u 8589934592 && nowZ (2 * psi u * (2 ^ 40 / (257 - k) + 1) / 2 ^ 40 + 1) fun sc =>
  nowZ (b + (k - 1 : ℤ) * (sc * s / 2 ^ 60 + 1)) fun b' =>
  store (fun m => Int.add (dig 32 N m) (Int.ediv (Int.mul sc (signed R top m)) 1152921504606846976)) fun N' => next N' b'
noncomputable def stepsT (M E : ℕ) (l : List ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool :=
  l.rec (fun _ b next => next b) fun k _ r N b next => stepT M E k N b fun N' b' => r N' b' next
/-- The piece that S holds passes the key check of the row. -/
noncomputable def _root_.RimeTwin.checks (S : ℕ) : Bool := now modulus fun M => now ones fun E =>
  allN 6 (fun l => now (dig 1024 S (5 + l)) fun a => allN 256 fun k => Nat.blt (dig 4 a k) 12) &&
  now (lift M E top (sumN 5 (fun l => rowN E S 1 l * conjN E S 1 l) + 2 * sumN 6 fun l => rowN E S 4 (5 + l) * conjN E S 4 (5 + l))) fun G =>
  let un (m : ℕ) : ℤ := Int.ediv (Int.mul (signed G top m) 16331662787406072228) 281474976710656
  store (fun m => Int.add (Int.ediv (Int.mul 32 (un m)) 1024) 134217728) fun N =>
  stepsT M E ((List.range 48).map (49 - ·)) N 0 fun b => nowZ (49 * un 0 / 2 ^ 10 + 1) fun mean =>
  decide (-32711544669 + 32 * (mean : ℤ) + b ≤ 0) &&
  decide (2 * 112896 * (sumZ 128 fun m => cond (Nat.beq m 0) 0 (Int.mul (un m) (un m))) / (2 ^ 20 : ℤ) < (4 * 2 ^ 30 - mean) * (4 * 2 ^ 30 - mean))

theorem clip_spec (x : ℤ) : clip x < 2 ^ 32 ∧ (clip x ≤ 268435456 → (clip x : ℤ) = x) := by
  cases x with
  | ofNat n =>
    have : clip (.ofNat n) = if n ≤ 268435456 then n else 268435457 := by simp only [clip, now_eq, Bool.cond_eq_ite, Nat.ble_eq]
    rw [this]; split_ifs
    · exact ⟨by omega, fun _ => rfl⟩
    · omega
  | negSucc n => exact ⟨(by decide : 268435457 < 2 ^ 32), fun h => absurd h (by decide : ¬ 268435457 ≤ 268435456)⟩
/-- N holds the places 1 to 127 of a, each plus 2^27, and these lie within 2^27. -/
def Holds (N : ℕ) (a : Vector ℤ 128) : Prop := dig 32 N 0 = 134217728 ∧
  ∀ m (h : m < 128), dig 32 N m ≤ 268435456 ∧ (m ≠ 0 → a[m] = (dig 32 N m : ℤ) - 134217728)
theorem store_spec {f k} {a : Vector ℤ 128} (e : ∀ m (h : m < 128), m ≠ 0 → f m = a[m] + 134217728) (h : store f k = true) :
    ∃ N, Holds N a ∧ k N = true := by
  rw [store, now_eq, Bool.and_eq_true, allN_iff] at h
  have d (m) (hm : m < 128) : dig 32 (mk 32 (fun m => cond (Nat.beq m 0) 134217728 (clip (f m))) 128) m =
      if m = 0 then 134217728 else clip (f m) := by
    rw [dig_eq, mk_eq, Fips204.joined_digit (fun i _ => by cases Nat.beq i 0; exacts [(clip_spec _).1, (by decide : 134217728 < 2 ^ 32)]) hm]
    simp only [Bool.cond_eq_ite, Nat.beq_eq]
  refine ⟨_, ⟨d 0 (by omega), fun m hm => ?_⟩, h.2⟩
  have le := Nat.le_of_ble_eq_true (h.1 m hm)
  refine ⟨le, fun c => ?_⟩
  rw [d m hm, if_neg c] at le ⊢
  rw [(clip_spec _).2 le, e m hm c, add_sub_cancel_right]
theorem sum_rest (F : Fin 128 → ℤ) (G : ℕ → ℤ) (h : ∀ m : Fin 128, G m = if m = 0 then 0 else F m) :
    ∑ m ∈ (univ : Finset (Fin 128)).erase 0, F m = ∑ m ∈ range 128, G m := by
  rw [sum_range, ← sum_erase (f := fun m : Fin 128 => G m) (a := 0) _ (by rw [h, if_pos rfl])]
  exact sum_congr rfl fun m hm => by rw [h, if_neg (ne_of_mem_erase hm)]
attribute [local irreducible] psi Rime.cut squared mirror
theorem step_spec {k N b : ℕ} {next} {a : Vector ℤ 128} (ha : Holds N a) (h : stepT modulus ones k N b next = true) :
    ∃ N' b' : ℕ, Holds N' (mgfStep (a, b, true) k).1 ∧ (mgfStep (a, b, true) k).2 = ((b' : ℤ), true) ∧ next N' b' = true := by
  unfold mgfStep
  dsimp only
  generalize hv : (Vector.ofFn fun m : Fin 128 => if m = 0 then 0 else max (-2 ^ 27) (min a[m] (2 ^ 27)) : Vector ℤ 128) = v
  replace hv : ∀ m (h : m < 128), v[m] = (dig 32 N m : ℤ) - 134217728 := fun m h => by
    rw [← hv, Vector.getElem_ofFn]; split_ifs with c
    · obtain rfl : m = 0 := congrArg Fin.val c
      rw [ha.1]; rfl
    · have := ha.2 m h
      have e := this.2 fun e => c (Fin.ext e)
      simp only [Fin.getElem_fin]; omega
  rw [stepT, now_eq, now_eq] at h
  have get (m : Fin 256) : (mirror v)[m] = (cond (Nat.blt m 128) (dig 32 N m)
      (cond (Nat.beq m 128) 134217728 (Nat.sub 268435456 (dig 32 N (Nat.sub 256 m)))) : ℕ) - (134217728 : ℕ) ∧ (mirror v)[m].natAbs ≤ 2 ^ 27 := by
    have := m.isLt
    unfold mirror
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq, Nat.sub_eq, hv]
    split_ifs with c₁ c₂ c₃
    · have := (ha.2 m c₁).1; omega
    · omega
    · have := (ha.2 (256 - m) (by omega)).1; omega
    · omega
    · omega
  have ev := ev_wide (a := ((mirror v)[·])) (g := fun m => cond (Nat.blt m 128) (dig 32 N m)
    (cond (Nat.beq m 128) 134217728 (Nat.sub 268435456 (dig 32 N (Nat.sub 256 m))))) fun m => (get m).1
  generalize wide ones _ _ = F at h ev
  have sq (m) (hm : m < 128) : (squared (mirror v))[m] = signed (lift modulus ones top (Nat.mul F F)) top m := by
    unfold squared
    rw [Vector.getElem_ofFn]
    exact ((ev.mul ev).signed (by decide) (fun k => (times_le (fun m => (get m).2) (fun m => (get m).2) k).trans_lt (by decide)) _).symm
  generalize lift modulus ones top (Nat.mul F F) = R at h sq
  generalize squared (mirror v) = w at sq
  obtain ⟨s, es, h⟩ := nowZ_spec h
  obtain ⟨c, ec, h⟩ := nowZ_spec h
  obtain ⟨u, eu, h⟩ := nowZ_spec h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨small, h⟩ := h
  obtain ⟨sc, esc, h⟩ := nowZ_spec h
  obtain ⟨b', eb, h⟩ := nowZ_spec h
  have sum : ∑ m ∈ (univ : Finset (Fin 128)).erase 0, max (2 * |v[m]| - c) 0 =
      (sumN 128 fun m => now (dig 32 N m) fun g => Nat.sub (Nat.mul 2 (apart g)) c : ℕ) := by
    rw [sumN_eq, Nat.cast_sum]
    refine sum_rest _ _ fun m => ?_
    simp only [now_eq, apart, Fin.getElem_fin, hv, Bool.cond_eq_ite, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq, Fin.ext_iff, Fin.val_zero,
      abs_eq_max_neg]
    by_cases z : m.val = 0
    · rw [if_pos z, z, ha.1]; simp
    · rw [if_neg z]; split_ifs <;> omega
  rw [sq 0 (by omega), es, Int.toNat_natCast, show ((2 : ℕ) : ℤ) = 2 from rfl, ec, sum, eu, min_eq_left (by omega), esc, eb]
  obtain ⟨N', hN, h⟩ := store_spec (a := .ofFn fun m : Fin 128 => if m = 0 then 0 else v[m] + sc * w[m] / 2 ^ 60) (fun m hm c => by
    rw [Vector.getElem_ofFn, if_neg fun e => c (congrArg Fin.val e)]
    simp only [Fin.getElem_fin, hv, sq]
    show (_ + _ * _ / _ : ℤ) = _
    rw [show (2 : ℤ) ^ 60 = 1152921504606846976 from rfl]; ring) h
  refine ⟨N', b', hN, congrArg _ ?_, h⟩
  rw [Bool.true_and, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun m _ => decide_eq_true (or_iff_not_imp_left.2 fun c => ?_), decide_eq_true (by omega)⟩
  have := ha.2 m m.isLt
  have e := this.2 fun e => c (Fin.ext e)
  simp only [Fin.getElem_fin, abs_le]; omega
attribute [local irreducible] mgfStep
theorem steps_spec (l : List ℕ) {N b : ℕ} {next} {a : Vector ℤ 128} (ha : Holds N a) (h : stepsT modulus ones l N b next = true) :
    ∃ b' : ℕ, (l.foldl mgfStep (a, b, true)).2 = ((b' : ℤ), true) ∧ next b' = true := by
  induction l generalizing N b a with
  | nil => exact ⟨b, rfl, h⟩
  | cons k l ih =>
    obtain ⟨N', b', hN, e, h⟩ := step_spec ha h
    rw [List.foldl_cons, show mgfStep (a, b, true) k = ((mgfStep (a, b, true) k).1, (b' : ℤ), true) from Prod.ext rfl e]
    exact ih hN h
theorem gram_eq (S : ℕ) (m : Fin 256) : signed (lift modulus ones top (sumN 5 (fun l => rowN ones S 1 l * conjN ones S 1 l) +
    2 * sumN 6 fun l => rowN ones S 4 (5 + l) * conjN ones S 4 (5 + l))) top m = gram (scaled (pieceOf S)) m := by
  have b (f l k) := times_le (rowOf_le S f l) (conj_le (rowOf_le S f l)) k
  have t {n : ℕ} (x : Fin n → ℤ) (B : ℕ) (h : ∀ l, (x l).natAbs ≤ B) : (∑ l, x l).natAbs ≤ n * B :=
    (Int.natAbs_sum_le ..).trans ((sum_le_card_nsmul _ _ B fun l _ => h l).trans (by simp))
  refine (((Ev.sum (n := 5) fun l => (ev_row S 1 l).mul (ev_conj S 1 l)).add
    ((Ev.sum (n := 6) fun l => (ev_row S 4 (5 + l)).mul (ev_conj S 4 (5 + l))).smul 2)).signed (by decide) (fun k => ?_) m).trans ?_
  · have := t _ _ fun l : Fin 5 => b 1 l k
    have := t _ _ fun l : Fin 6 => b 4 (5 + l) k
    rw [Pi.add_apply, top]; omega
  · simp only [gram, part_first, part_second, Pi.add_apply, Nat.cast_ofNat]
theorem _root_.RimeTwin.checks_spec {S : ℕ} (h : checks S = true) : keyCheck 5 18950000 32 (-32711544669) (scaled (pieceOf S)) = true := by
  rw [checks, now_eq, now_eq, Bool.and_eq_true, now_eq, allN_iff] at h
  obtain ⟨range, h⟩ := h
  have g := gram_eq S
  generalize lift modulus ones top _ = G at h g
  unfold keyCheck
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true ⟨fun i => ?_, ShortLived.Packed.all_places fun r k => ?_⟩, ?_⟩
  · have := dig_lt 4 S (0 + i)
    show _ ≤ (dig 4 S (0 + i) : ℤ) - (4 : ℕ) ∧ (dig 4 S (0 + i) : ℤ) - (4 : ℕ) < _
    omega
  · have e : _ = rowOf S 4 (5 + r) k := congrFun (part_second S r) k
    have := range r r.isLt
    rw [now_eq, allN_iff] at this
    have := this k k.isLt
    rw [Nat.blt_eq, dig_row 4 _ _ _ rfl k.isLt] at this
    rw [part] at e
    rw [e, rowOf]; omega
  generalize hu : (Vector.ofFn fun m : Fin 128 => gram (scaled (pieceOf S)) (m.castLE (by decide)) * (2 ^ 88 / (18950000 : ℕ)) / 2 ^ 48 : Vector ℤ 128) = un
  replace hu (m) (hm : m < 128) : Int.ediv (Int.mul (signed G top m) 16331662787406072228) 281474976710656 = un[m] := by
    rw [← hu, Vector.getElem_ofFn, ← g]
    show (_ * _ / _ : ℤ) = _
    norm_num
  dsimp only at h
  obtain ⟨N, hN, h⟩ := store_spec (a := .ofFn fun m : Fin 128 => (32 : ℕ) * un[m] / 2 ^ 10) (fun m hm _ => by
    rw [hu m hm, Vector.getElem_ofFn]; rfl) h
  obtain ⟨b, eb, h⟩ := steps_spec _ hN h
  obtain ⟨mean, em, h⟩ := nowZ_spec h
  rw [hu 0 (by omega)] at em
  rw [sumZ_eq, ← sum_rest (fun m => un[m] ^ 2) _ fun m => by
    simp only [Bool.cond_eq_ite, Nat.beq_eq, hu m m.isLt, Fin.ext_iff, Fin.val_zero, Fin.getElem_fin, sq]; rfl] at h
  unfold spread logMgf
  dsimp only
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at eb
  rw [eb, Bool.true_and, show ((49 : ℕ) : ℤ) = 49 from rfl, em]
  exact h
end RimeTwin.Check
