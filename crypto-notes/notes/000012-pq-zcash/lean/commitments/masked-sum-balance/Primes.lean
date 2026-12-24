import Mathlib
/-! The seven moduli of the tables are prime, by Pocklington's criterion with certificates that the kernel checks. -/
namespace MaskedSum
set_option exponentiation.threshold 400

/-- a ^ e modulo n, by k halvings of e. The value is right for every k. -/
def powMod (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % n
  | k + 1, e => if e = 0 then 1 % n else powMod n a k (e / 2) ^ 2 * a ^ (e % 2) % n

theorem powMod_eq (n a : ℕ) : ∀ k e, powMod n a k e = a ^ e % n
  | 0, _ => rfl
  | k + 1, e => by
    unfold powMod
    split_ifs with h
    · simp [h]
    · rw [powMod_eq n a k, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add, Nat.div_add_mod']

/-- The pairs (q, a) list distinct primes q that divide n - 1, each with a base a. -/
theorem pocklington (n : ℕ) (l : List (ℕ × ℕ)) (hq : ∀ e ∈ l, e.1.Prime)
    (h : 1 < n ∧ (l.map (·.1)).Nodup ∧ n < ((l.map (·.1)).prod + 1) ^ 2 ∧ ∀ e ∈ l, (n - 1) % e.1 = 0 ∧
      powMod n e.2 400 (n - 1) = 1 ∧ Nat.gcd (powMod n e.2 400 ((n - 1) / e.1) + (n - 1)) n = 1) : n.Prime := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_contra hn
  have hp := Nat.minFac_prime h1.ne'
  have hd := Nat.minFac_dvd n
  have hs := Nat.minFac_sq_le_self (by omega) hn
  generalize n.minFac = p at hp hd hs
  have := Fact.mk hp
  have cast : ∀ x : ℕ, ((x % n : ℕ) : ZMod p) = x := fun x => (ZMod.natCast_eq_natCast_iff _ _ _).2
    ((Nat.mod_modEq x n).of_dvd hd)
  have key : ∀ q ∈ l.map (·.1), q ∣ p - 1 := by
    intro q hq'
    obtain ⟨⟨q, a⟩, he, rfl⟩ := List.mem_map.1 hq'
    obtain ⟨b, c, d⟩ := h4 _ he
    simp only [powMod_eq] at b c d ⊢
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero b
    have hq := hq _ he
    rw [hk, Nat.mul_div_cancel_left _ hq.pos, ← hk] at d
    have c' : ((a : ZMod p) ^ k) ^ q = 1 := by
      have := cast (a ^ (n - 1)); rw [c, hk] at this; rw [← pow_mul, mul_comm]; simpa using this.symm
    have d' : (a : ZMod p) ^ k ≠ 1 := fun e => by
      have : p ∣ a ^ k % n + (n - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, cast, Nat.cast_sub h1.le, (ZMod.natCast_eq_zero_iff n p).2 hd]
        simp [e]
      exact hp.one_lt.ne' (Nat.dvd_one.1 (d ▸ Nat.dvd_gcd this hd))
    have := Fact.mk hq
    rw [← orderOf_eq_prime c' d']
    exact ZMod.orderOf_dvd_card_sub_one (by rintro e; rw [e, zero_pow hq.pos.ne'] at c'; exact zero_ne_one c')
  have := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega)
    (Finset.prod_primes_dvd (s := (l.map (·.1)).toFinset) (p - 1) (fun q hq' => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq'); exact (hq e he).prime)
      fun q hq' => key q (List.mem_toFinset.1 hq'))
  rw [List.prod_toFinset _ h2, List.map_id'] at this
  have := Nat.pow_le_pow_left (show (l.map (·.1)).prod + 1 ≤ p by have := hp.two_le; omega) 2
  omega

theorem prime_5594472617641 : Nat.Prime 5594472617641 :=
  pocklington _ [(1427, 2), (2131, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_18446744073709551557 : Nat.Prime 18446744073709551557 :=
  pocklington _ [(5594472617641, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_5594472617641, by simp⟩) (by decide +kernel)
theorem prime_392503 : Nat.Prime 392503 :=
  pocklington _ [(3, 2), (11, 2), (19, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_117750901 : Nat.Prime 117750901 :=
  pocklington _ [(392503, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_392503, by simp⟩) (by decide +kernel)
theorem prime_3273004044197 : Nat.Prime 3273004044197 :=
  pocklington _ [(117750901, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_117750901, by simp⟩) (by decide +kernel)
theorem prime_295147905179352825833 : Nat.Prime 295147905179352825833 :=
  pocklington _ [(3273004044197, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_3273004044197, by simp⟩) (by decide +kernel)
theorem prime_73786976294838206459 : Nat.Prime 73786976294838206459 :=
  pocklington _ [(3273004044197, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_3273004044197, by simp⟩) (by decide +kernel)
theorem prime_4024685905107147541 : Nat.Prime 4024685905107147541 :=
  pocklington _ [(43, 2), (4889, 2), (37003, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_897064739519922787230182993783 : Nat.Prime 897064739519922787230182993783 :=
  pocklington _ [(4024685905107147541, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_4024685905107147541, by simp⟩) (by decide +kernel)
theorem prime_1361129467683753853853498429727072845819 : Nat.Prime 1361129467683753853853498429727072845819 :=
  pocklington _ [(897064739519922787230182993783, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_897064739519922787230182993783, by simp⟩) (by decide +kernel)
theorem prime_526583 : Nat.Prime 526583 :=
  pocklington _ [(1297, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by simp⟩) (by decide +kernel)
theorem prime_1219974856409 : Nat.Prime 1219974856409 :=
  pocklington _ [(3761, 2), (526583, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_526583, by simp⟩) (by decide +kernel)
theorem prime_702529 : Nat.Prime 702529 :=
  pocklington _ [(3659, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by simp⟩) (by decide +kernel)
theorem prime_10262543633 : Nat.Prime 10262543633 :=
  pocklington _ [(702529, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_702529, by simp⟩) (by decide +kernel)
theorem prime_246301047193 : Nat.Prime 246301047193 :=
  pocklington _ [(10262543633, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_10262543633, by simp⟩) (by decide +kernel)
theorem prime_68964293214041 : Nat.Prime 68964293214041 :=
  pocklington _ [(246301047193, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_246301047193, by simp⟩) (by decide +kernel)
theorem prime_23236691026952546459 : Nat.Prime 23236691026952546459 :=
  pocklington _ [(68964293214041, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_68964293214041, by simp⟩) (by decide +kernel)
theorem prime_440208639276132997491800604758226661590679912188273141493 : Nat.Prime 440208639276132997491800604758226661590679912188273141493 :=
  pocklington _ [(1219974856409, 2), (23236691026952546459, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_1219974856409, prime_23236691026952546459, by simp⟩) (by decide +kernel)
theorem prime_115792089237316195423570985008687907853269984665640564039457584007913129639747 : Nat.Prime 115792089237316195423570985008687907853269984665640564039457584007913129639747 :=
  pocklington _ [(440208639276132997491800604758226661590679912188273141493, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_440208639276132997491800604758226661590679912188273141493, by simp⟩) (by decide +kernel)
theorem prime_77867 : Nat.Prime 77867 :=
  pocklington _ [(38933, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by simp⟩) (by decide +kernel)
theorem prime_8829629 : Nat.Prime 8829629 :=
  pocklington _ [(36187, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by simp⟩) (by decide +kernel)
theorem prime_17659259 : Nat.Prime 17659259 :=
  pocklington _ [(8829629, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_8829629, by simp⟩) (by decide +kernel)
theorem prime_741688879 : Nat.Prime 741688879 :=
  pocklington _ [(17659259, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_17659259, by simp⟩) (by decide +kernel)
theorem prime_62301865837 : Nat.Prime 62301865837 :=
  pocklington _ [(741688879, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_741688879, by simp⟩) (by decide +kernel)
theorem prime_10466713460617 : Nat.Prime 10466713460617 :=
  pocklington _ [(62301865837, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_62301865837, by simp⟩) (by decide +kernel)
theorem prime_167467415369873 : Nat.Prime 167467415369873 :=
  pocklington _ [(10466713460617, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_10466713460617, by simp⟩) (by decide +kernel)
theorem prime_6872998188662237629643772117913705777673 : Nat.Prime 6872998188662237629643772117913705777673 :=
  pocklington _ [(19, 2), (77867, 2), (167467415369873, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_77867, prime_167467415369873, by simp⟩) (by decide +kernel)
theorem prime_79411510937151838519352869838620989802553046899565955803847 : Nat.Prime 79411510937151838519352869838620989802553046899565955803847 :=
  pocklington _ [(6872998188662237629643772117913705777673, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_6872998188662237629643772117913705777673, by simp⟩) (by decide +kernel)
theorem prime_30735026829701555603368594197526649635100056671893194944473989691077 : Nat.Prime 30735026829701555603368594197526649635100056671893194944473989691077 :=
  pocklington _ [(79411510937151838519352869838620989802553046899565955803847, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_79411510937151838519352869838620989802553046899565955803847, by simp⟩) (by decide +kernel)
theorem prime_463168356949264781694283940034751631413079938662562256157830336031652518559657 : Nat.Prime 463168356949264781694283940034751631413079938662562256157830336031652518559657 :=
  pocklington _ [(30735026829701555603368594197526649635100056671893194944473989691077, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_30735026829701555603368594197526649635100056671893194944473989691077, by simp⟩) (by decide +kernel)
theorem prime_80429 : Nat.Prime 80429 :=
  pocklington _ [(20107, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by simp⟩) (by decide +kernel)
theorem prime_4764311 : Nat.Prime 4764311 :=
  pocklington _ [(2, 13), (5, 2), (347, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
theorem prime_13074689 : Nat.Prime 13074689 :=
  pocklington _ [(4643, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by simp⟩) (by decide +kernel)
theorem prime_26993582833513264323154344231914253569669986507 : Nat.Prime 26993582833513264323154344231914253569669986507 :=
  pocklington _ [(2, 2), (3, 2), (6679, 2), (80429, 2), (4764311, 2), (13074689, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_80429, prime_4764311, prime_13074689, by simp⟩) (by decide +kernel)
theorem prime_2080245395128545419440348524823604333332152003141105330979475931803069461 : Nat.Prime 2080245395128545419440348524823604333332152003141105330979475931803069461 :=
  pocklington _ [(26993582833513264323154344231914253569669986507, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_26993582833513264323154344231914253569669986507, by simp⟩) (by decide +kernel)
theorem prime_39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306499 : Nat.Prime 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306499 :=
  pocklington _ [(2080245395128545419440348524823604333332152003141105330979475931803069461, 2)]
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2080245395128545419440348524823604333332152003141105330979475931803069461, by simp⟩) (by decide +kernel)

instance prime64 : Fact (2 ^ 64 - 59).Prime := ⟨prime_18446744073709551557⟩
instance prime66 : Fact (2 ^ 66 - 5).Prime := ⟨prime_73786976294838206459⟩
instance prime68 : Fact (2 ^ 68 - 23).Prime := ⟨prime_295147905179352825833⟩
instance prime130 : Fact (2 ^ 130 - 5).Prime := ⟨prime_1361129467683753853853498429727072845819⟩
instance prime256 : Fact (2 ^ 256 - 189).Prime := ⟨prime_115792089237316195423570985008687907853269984665640564039457584007913129639747⟩
instance prime258 : Fact (2 ^ 258 - 87).Prime := ⟨prime_463168356949264781694283940034751631413079938662562256157830336031652518559657⟩
instance prime384 : Fact (2 ^ 384 - 317).Prime := ⟨prime_39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306499⟩

#print axioms prime64
#print axioms prime66
#print axioms prime68
#print axioms prime130
#print axioms prime256
#print axioms prime258
#print axioms prime384
end MaskedSum
