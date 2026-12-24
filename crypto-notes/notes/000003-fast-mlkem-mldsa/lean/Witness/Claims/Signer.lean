import Witness.Claims.Programmed
/-! # A signer whose trace tells a bit of K or of s₁ does not satisfy the claims -/
namespace PQ.Tells
open Spec Spec.Keccak Spec.Dsa Math.Dsa PQ.Dsa

attribute [local irreducible] os key mask zeros bytes55 windowSum

theorem times_eq (f : Nat → Int) {k} (hk : k < 256) : (windowSum os (poly f)).at k = times f k := by
  rw [windowSum, at_poly _ hk]
  refine congrArg List.sum (List.map_congr_left fun o ho => ?_)
  have := numbers.2.2.2.2.1 o ho
  unfold spread
  repeat' split
  all_goals rw [at_poly _ (by omega)]

theorem nttInv_zero : nttInv 0 = 0 := poly_ext fun i hi => by
  have z : nttInvZ (fun _ => 0) i = 0 := by simpa using nttInvZ_lin 1 (fun _ => 0) (fun _ => 0) i
  have a := nttInv_cast (w := 0) (f := fun _ => 0) (fun j _ => by simp [Math.Dsa.cast, at_zero]) i hi
  have b := nttInv_range 0 hi
  have := mod_of_cast (x := (nttInv 0).at i) (y := 0) (by rw [z] at a; exact a.trans Int.cast_zero.symm)
  rw [at_zero]; simp only [q] at *; omega

attribute [local irreducible] nttInv addNTT multiplyNTT

def nil : List (List Poly) := upTo 4 fun _ => upTo 4 fun _ => 0

section
variable [Perm] {p : Nat} (hp : p ∈ spots) (g : Gives p)
include hp g

theorem matrix_nil : expandA mldsa44 (part (key p) 0 32) = some nil ∧ FullA mldsa44 (part (key p) 0 32) := by
  rw [(parts p hp).1]
  refine ⟨mapM_range fun r hr => mapM_range fun s hs => ?_, fun r hr s hs => by rw [shake_blank (g.matrix r hr s hs)]; exact numbers.2.2.2.2.2.2.2⟩
  have := rejNTTPoly_eq (zeros 32 ++ integerToBytes s 1 ++ integerToBytes r 1) 256
  rw [shake_blank (g.matrix r hr s hs), numbers.2.2.2.2.2.2.1] at this
  rw [this List.length_replicate]
  exact congrArg some (poly_ext fun i hi => by rw [ofList_at _ hi, at_zero]; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]; rfl)

omit hp in
theorem seed_fives : H (part (key p) 32 32 ++ zeros 32 ++ zeros 64) 64 = bytes55 64 := shake_fives (g.other _ (by simp)) _

omit [Perm] g in
theorem unpacked {j} (hj : j < 8) : bitUnpack (part (key p) (128 + 96 * j) 96) 2 2 = poly (short p j) := poly_ext fun i hi => by
  rw [bitUnpack_at _ _ _ hi, at_poly _ hi, (parts p hp).2.1 j hj, short, digit, show bitlen (2 + 2) = 3 by decide]
  by_cases c : p = 128 ∧ j = 0
  · cases i with
    | zero => simp [c]
    | succ i => rw [ite_eq_left c, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; simp
  · rw [ite_eq_right c, ite_eq_right fun x => c ⟨x.1, x.2.1⟩]; simp

omit [Perm] hp g in
theorem below_short (p j) : Below 3 (poly (short p j)) := fun k hk => by rw [at_poly _ hk, short]; split <;> decide

omit [Perm] g in
theorem inRange : InRange mldsa44 (key p) := fun n hn => by
  have := below_short p n
  rwa [← unpacked hp hn] at this

omit hp in
theorem masked : expandMask mldsa44 (bytes55 64) 0 = (List.range 4).map fun j => poly fun k => 131072 - (digit 18 (mask p j) k : Nat) :=
    List.map_congr_left fun j hj => poly_ext fun k hk => by
      have := g.masks j (List.mem_range.1 hj)
      rw [spongeTake_eq (by decide)] at this
      rw [bitUnpack_at _ _ _ hk, at_poly _ hk, ← this, Nat.zero_add, H, shake256Take, shake256, show bitlen (mldsa44.γ1 - 1 + mldsa44.γ1) = 18 by decide,
        show 32 * (1 + bitlen (mldsa44.γ1 - 1)) = 576 by decide]; rfl

omit [Perm] hp g in
theorem product_nil : ∀ {v : List Poly}, v.length = 4 → (matrixVectorNTT nil v).map nttInv = (List.range 4).map fun _ => 0
  | [a, b, c, d], _ => by
    have m (b : Poly) : addNTT 0 (multiplyNTT 0 b) = 0 := poly_ext fun i hi => by simp [addNTT, multiplyNTT, at_map2 _ _ _ hi, at_zero]
    have r : (List.zip (upTo 4 fun _ => (0 : Poly)) [a, b, c, d]).foldl (fun w (a, b) => addNTT w (multiplyNTT a b)) 0 = 0 := by
      rw [show upTo 4 (fun _ => (0 : Poly)) = [0, 0, 0, 0] from rfl]
      simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, m]
    rw [matrixVectorNTT, nil, upTo, List.map_map, List.map_map]
    exact List.map_congr_left fun _ _ => (congrArg nttInv r).trans nttInv_zero

omit hp in
theorem committed : H (zeros 64 ++ w1Encode mldsa44 ((List.range mldsa44.k).map fun _ => (0 : Poly).map (highBits mldsa44.γ2))) (mldsa44.lam / 4) =
    bytes55 32 := by
  rw [numbers.2.2.2.1, show mldsa44.lam / 4 = 32 from rfl, H, shake256Take]; exact shake_fives (g.other _ (.tail _ (.head _))) _

omit [Perm] g in
theorem decoded : (skDecode mldsa44 (key p)).s1 = (List.range 4).map (fun j => poly (short p j)) ∧
    (skDecode mldsa44 (key p)).s2 = (List.range 4).map (fun _ => poly fun _ => 2) ∧
    (skDecode mldsa44 (key p)).t0 = (List.range 4).map fun _ => poly fun _ => 4096 := by
  rw [skDecode_eq _ _ (n := 96) (by decide), show mldsa44.l = 4 from rfl, show mldsa44.k = 4 from rfl, show mldsa44.η = 2 from rfl]
  refine ⟨List.map_congr_left fun j hj => unpacked hp (by have := List.mem_range.1 hj; omega), List.map_congr_left fun j hj => ?_,
    List.map_congr_left fun j hj => poly_ext fun i hi => ?_⟩
  · rw [show 128 + 4 * 96 + 96 * j = 128 + 96 * (4 + j) by omega, unpacked hp (by have := List.mem_range.1 hj; omega)]
    exact congrArg poly (funext fun i => ite_eq_right (by omega))
  · rw [bitUnpack_at _ _ _ hi, at_poly _ hi, show 128 + (4 + 4) * 96 = 896 from rfl, (parts p hp).2.2 j (List.mem_range.1 hj), digit, Nat.zero_div,
      Nat.zero_mod]
    rfl

abbrev First (p : Nat) := Attempt mldsa44 (skDecode mldsa44 (key p)) nil (zeros 64) (bytes55 64) 0

structure Is (a : First p) : Prop where
  tilde : a.tilde = bytes55 32
  z : a.z = fun _ => poly (zed 0 0)
  h : a.h = fun _ => 0
  first : a.First
  second : a.Second

omit hp g in
theorem Is.of {a : First p} (g : Gives p) (s1 : a.s1 = fun j => poly (short p j)) (s2 : a.s2 = fun _ => poly fun _ => 2) (t0 : a.t0 = fun _ => poly fun _ => 4096)
    (y : a.y = fun j => poly fun k => 131072 - (digit 18 (mask p j) k : Nat)) (w : a.w = fun _ => 0) (o : a.os = os) : Is a := by
  have z : a.z = fun _ => poly (zed 0 0) := funext fun j => poly_ext fun k hk => by
    rw [Attempt.z, at_map2 _ _ _ hk, at_poly _ hk, y, s1, o, at_poly _ hk, times_eq _ hk, ← zed]
    by_cases c : p = 128 ∧ j = 0
    · rw [c.1, c.2]; exact (numbers.2.2.1 k hk).1
    · rw [zed, zed, show short p j = short 0 0 from funext fun i => (ite_eq_right fun x => c ⟨x.1, x.2.1⟩).trans (ite_eq_right (by omega)).symm, mask, mask,
        ite_eq_right c, ite_eq_right (by omega)]
  have low (i) {k} (hk : k < 256) : ((a.low i).at k).natAbs ≤ 78 := by
    have := windowSum_le (s := poly fun _ => 2) (n := 2) (fun k hk => by rw [at_poly _ hk]; decide) hk os numbers.2.2.2.2.1
    rw [numbers.2.2.2.2.2.1] at this
    rw [Attempt.low, at_map2 _ _ _ hk, at_map _ _ hk, w, s2, o, at_zero, show lowBits mldsa44.γ2 0 = 0 by decide +kernel]
    dsimp only; omega
  have e (i) {k} (hk : k < 256) : ((a.e i).at k).natAbs < 90000 := by rw [Attempt.e, t0, o, times_eq _ hk]; exact (numbers.2.2.1 k hk).2.2
  have h : a.h = fun _ => 0 := funext fun i => poly_ext fun k hk => by
    have := low i hk
    have := e i hk
    rw [Attempt.h, hints, at_poly _ hk, at_zero, show mldsa44.γ2 = 95232 from rfl]
    exact ite_eq_right (by omega)
  refine ⟨?_, z, h, ⟨fun i _ k hk => Nat.lt_of_le_of_lt (low i hk) (by decide), fun j _ k hk => ?_⟩,
    fun i _ k hk => Nat.lt_trans (e i hk) (by decide), by rw [h]; decide +kernel⟩
  · rw [Attempt.tilde, show a.high = fun _ => (0 : Poly).map (highBits mldsa44.γ2) from funext fun i => by rw [Attempt.high, w]]; exact committed g
  · rw [z, at_poly _ hk]; exact (numbers.2.2.1 k hk).2.1

theorem attempted : ∃ a : First p, Is a :=
  have ball := sampleInBall_eq (P := mldsa44) (ρ := bytes55 32) (n := 272) (by decide) (by decide)
    (by rw [shake_fives (g.other _ (by simp))]; exact numbers.1)
  ⟨{ s1 j := poly (short p j), s2 _ := poly fun _ => 2, t0 _ := poly fun _ => 4096, w _ := 0, os := os
     y j := poly fun k => 131072 - (digit 18 (mask p j) k : Nat)
     valid := .inl rfl
     hs1 := (decoded hp).1
     hs2 := (decoded hp).2.1
     ht0 := (decoded hp).2.2
     small1 j _ := below_short p j
     small2 _ _ k hk := by rw [at_poly _ hk]; decide
     small0 _ _ k hk := by rw [at_poly _ hk]; decide
     hy := masked g
     smally j _ k hk := by have := digit_lt 18 (mask p j) k; rw [at_poly _ hk, show mldsa44.γ1 = 131072 from rfl]; omega
     hw := product_nil (by rw [masked g, List.length_map, List.length_map, List.length_range])
     ball := (congrArg _ (committed g)).trans ball.1
     count := ball.2.1
     range := ball.2.2.1 }, .of g rfl rfl rfl rfl rfl rfl⟩

def signature : Bytes := sigEncode mldsa44 (bytes55 32) ((List.range mldsa44.l).map fun _ => poly (zed 0 0)) ((List.range mldsa44.k).map fun _ => 0)

theorem accepted : attempt mldsa44 (skDecode mldsa44 (key p)) nil (zeros 64) (bytes55 64) 0 = some (some signature) := by
  obtain ⟨a, i⟩ := attempted hp g
  rw [a.result, ite_eq_left ⟨i.first, i.second⟩, i.tilde, i.z, i.h, signature]

theorem sampled : commitHash mldsa44 nil (zeros 64) (bytes55 64) 0 = bytes55 32 ∧ FullC mldsa44 (bytes55 32) :=
  let ⟨a, i⟩ := attempted hp g
  ⟨(hash_eq a).trans i.tilde, by rw [FullC, shake_fives (g.other _ (by simp))]; exact numbers.2.1⟩

attribute [local irreducible] signature attempt commitHash firstRefused skDecode

theorem leaked : attempts mldsa44 (key p) (zeros 64) (zeros 32) = (bytes55 32 ++ (integerToBytes 8 1 ++ signature)) :: List.replicate 1023 [] := by
  have f : firstRefused mldsa44 (skDecode mldsa44 (key p)) nil (zeros 64) (bytes55 64) 0 = some 8 := by
    obtain ⟨a, i⟩ := attempted hp g
    have : refusals a = upTo 4 (fun _ => false) ++ upTo 4 fun _ => false := congrArg₂ (· ++ ·)
      (List.map_congr_left fun j hj => by simpa using i.first.2 j (List.mem_range.1 hj))
      (List.map_congr_left fun j hj => by simpa using i.first.1 j (List.mem_range.1 hj))
    rw [firstRefused_eq a, this]; rfl
  have z := attempts_at (μ := zeros 64) (rnd := zeros 32) (n := 0) (by decide) (matrix_nil hp g).1 ⟨inRange hp, (matrix_nil hp g).2⟩ nofun
  simp only [seed_fives g, Nat.zero_mul, sampled hp g, f, accepted hp g, ite_true, Option.getD_some, Option.join_some] at z
  refine List.ext_getElem? fun n => ?_
  cases n with
  | zero => exact z
  | succ n =>
    rw [List.getElem?_cons_succ, List.getElem?_replicate, attempts, (matrix_nil hp g).1, seed_fives g, List.getElem?_map]
    split
    · rw [List.getElem?_range (by omega), Option.map_some, Option.map_some, Option.getD_some]
      refine congrArg some (ite_eq_right fun c => ?_)
      have := (c.2.2 0 (by omega)).1
      rw [Nat.zero_mul, accepted hp g] at this; cases this
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

def buffers (p : Nat) : List (Bytes × Bool) := [(zeros 2420, true), (key p, false), (zeros 64, false), (zeros 32, false)]

theorem succeeds : Succeeds (signMuC mldsa44) (inputs (buffers p)) := by
  refine ⟨trivial, ?_, fun o l k _ z => ?_⟩
  · rintro (c | c | ⟨A, n, a, b, c⟩)
    · exact c (inRange hp)
    · exact c (matrix_nil hp g).2
    · cases (matrix_nil hp g).1.symm.trans a
      change ∀ m < n, attempt _ (skDecode _ (key p)) _ (zeros 64) (H (part (key p) 32 32 ++ zeros 32 ++ zeros 64) 64) _ = _ at b
      change _ ∨ ¬FullC _ (commitHash _ _ (zeros 64) (H (part (key p) 32 32 ++ zeros 32 ++ zeros 64) 64) _) at c
      rw [seed_fives g] at b c
      cases n with
      | zero => exact c.elim nofun fun c => c (by rw [Nat.zero_mul, (sampled hp g).1]; exact (sampled hp g).2)
      | succ n => have := b 0 (by omega); rw [Nat.zero_mul, accepted hp g] at this; cases this
  · obtain ⟨a, b, rfl, -⟩ := lengths2 l
    cases k.1.symm.trans z

theorem seen_eq : (signMuC mldsa44).seen (inputs (buffers p)) =
    [zeros 32, List.replicate 8 1] ++ (bytes55 32 ++ (integerToBytes 8 1 ++ signature)) :: List.replicate 1023 [] := by
  change opening mldsa44 (key p) ++ attempts mldsa44 (key p) (zeros 64) (zeros 32) = _
  rw [leaked hp g, opening, (parts p hp).1, List.map_congr_left (g := fun _ => 1) fun n hn => ite_eq_left (inRange hp n (List.mem_range.1 hn))]
  rfl

omit hp in
theorem view_eq : (signMuC mldsa44).view
      ([zeros 32, List.replicate 8 1] ++ (bytes55 32 ++ (integerToBytes 8 1 ++ signature)) :: List.replicate 1023 []) =
    .inr (List.replicate 16 (fun _ => blank) ++ List.replicate 1024 fun _ => fives) := by
  refine congrArg Sum.inr (List.map_append.trans (congrArg₂ (· ++ ·) (List.eq_replicate_iff.2 ⟨rfl, fun x hx => ?_⟩)
    (List.eq_replicate_iff.2 ⟨by simp only [challengeHashes, List.length_map, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.length_cons,
      List.length_replicate], fun x hx => ?_⟩)))
  · simp only [matrixHashes, List.mem_map, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨_, ⟨r, hr, s, hs, rfl⟩, rfl⟩ := hx
    exact g.matrix r hr s hs
  · simp only [challengeHashes, List.map_map, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    refine g.other _ ?_
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.take_left' (by simp [bytes55]; rfl)]; exact .tail _ (.tail _ (.head _))
    · rw [List.eq_of_mem_replicate ha]; exact .tail _ (.tail _ (.tail _ (.head _)))

end

/-- Bytes 32 to 63 of the key are K, and byte 128 is the first of s₁. -/
theorem dsa_sign {P t K o} (ho : 32 ≤ o ∧ o < 64 ∨ o = 128) (tells : Tells P ("fastpq_mldsa" ++ "44" ++ "_" ++ "sign_mu" ++ "_" ++ t) 1 o) :
    ¬Claimed P fun _ : Perm => MlDsa.api K t := by
  intro claim
  obtain ⟨K, claim⟩ := claim.back
  have a : 2560 ∈ spots := by decide
  have b : o ∈ spots := by simp only [spots, List.mem_append, List.mem_range'_1, List.mem_cons]; omega
  have sa := @seen_eq (world 2560) _ a (gives a)
  have sig (π : Perm) : (signMuC mldsa44).sig = fn [.output 2420, .input 2560, .input 64, .input 32] := rfl
  have api (π : Perm) : Dsa.api K t ("fastpq_mldsa" ++ "44" ++ "_" ++ "sign_mu" ++ "_" ++ t) (signMuC mldsa44) :=
    .inr ⟨_, List.mem_cons_self .., _, .tail _ (.tail _ (.head _)), rfl, rfl⟩
  refine refuted (b := buffers 2560) (b' := buffers o) claim tells (api (world 2560)) (api (world o)) (by
      simp only [buffers, param, key, zeros, List.map_cons, List.map_nil, List.length_set, List.length_replicate]; rfl) ((sig _).trans (sig _).symm)
    (by simp [buffers, param, key]) ⟨rfl, rfl, by simp [signMuC, fn, isFree, Param.output, Param.input]⟩ (@succeeds (world 2560) _ a (gives a)) (@succeeds (world o) _ b (gives b))
    ((@seen_eq (world o) _ b (gives b)).trans sa.symm) (sa ▸ (@view_eq (world o) _ (gives b)).trans (@view_eq (world 2560) _ (gives a)).symm) (by simp [buffers]) (by simp [buffers, key, zeros, -List.reduceReplicate]; omega)
    (by simp [buffers, key]) ?_
  clear * - ho
  have : o < 2560 := by omega
  simp [buffers, key, zeros, this, -List.reduceReplicate, Nat.ne_of_gt this]

end PQ.Tells
