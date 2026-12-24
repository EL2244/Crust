import Base.Arith
namespace Arith
open Lean.Grind

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem Prime.coprime {p a : Nat} (h : Prime p) (ha : ¬ p ∣ a) : Nat.Coprime p a :=
  (h.2 _ (Nat.gcd_dvd_left p a)).resolve_right fun e => ha (e ▸ Nat.gcd_dvd_right p a)
theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ p, Prime p ∧ p ∣ n := fun n => Nat.strongRecOn n fun n ih hn =>
  Classical.byContradiction fun c => c ⟨n, ⟨hn, fun d hd => Classical.byContradiction fun e => by
    have d0 : d ≠ 0 := fun z => by subst z; have := Nat.eq_zero_of_zero_dvd hd; omega
    have := Nat.le_of_dvd (by omega) hd
    obtain ⟨p, a, b⟩ := ih d (by omega) (by omega)
    exact c ⟨p, a, Nat.dvd_trans b hd⟩⟩, Nat.dvd_refl n⟩

theorem lprod_perm {R ι : Type} [CommRing R] {l m : List ι} (h : l.Perm m) (f : ι → R) : lprod l f = lprod m f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lprod, ih]
  | swap x y l => simp only [lprod]; grind
  | trans _ _ a b => exact a.trans b
theorem lprod_scale {R : Type} [CommRing R] (a : R) (l : List R) : lprod (l.map (a * ·)) id = a ^ l.length * lprod l id := by
  induction l with
  | nil => simp only [List.map, lprod, List.length]; grind
  | cons x l ih => simp only [List.map, lprod, List.length, ih, id, Semiring.pow_succ]; grind

theorem Prime.mul_ne {p : Nat} [NeZero p] (h : Prime p) {a b : Fin p} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun e => by
  have nd : ∀ {x : Fin p}, x ≠ 0 → ¬ p ∣ x.val := fun {x} hx d =>
    hx (Fin.ext (Nat.eq_zero_of_dvd_of_lt d x.isLt))
  exact nd hb ((h.coprime (nd ha)).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero ((Fin.val_mul a b).symm.trans (congrArg Fin.val e))))

/-- **Fermat's little theorem.** -/
theorem Prime.fermat {p : Nat} (h : Prime p) (x : Nat) (hx : x % p ≠ 0) : x ^ (p - 1) % p = 1 := by
  have p2 := h.1
  haveI : NeZero p := ⟨by omega⟩
  let a := Fin.ofNat p x
  have ha : a ≠ 0 := fun e => hx (congrArg Fin.val e)
  let u := (List.finRange p).filter (· ≠ 0)
  have mu : ∀ y, y ∈ u ↔ y ≠ 0 := fun y => by simp [u]
  have nu : u.Nodup := (List.nodup_finRange p).filter _
  have inj : ∀ y z : Fin p, a * y = a * z → y = z := fun y z e => Classical.byContradiction fun c =>
    h.mul_ne ha (b := y - z) (fun d => c (by grind)) (by grind)
  have nm : (u.map (a * ·)).Nodup := nodup_map_of_injOn _ nu fun y _ z _ e => inj y z e
  have sub : u.map (a * ·) ⊆ u := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact (mu _).2 (h.mul_ne ha ((mu z).1 hz))
  have pm : (u.map (a * ·)).Perm u := (List.perm_ext_iff_of_nodup nm nu).2 fun y =>
    ⟨fun hy => sub hy, fun hy => Classical.byContradiction fun c => by
      have b := Nat.le_trans (le_cnt_of_list (p := (· ∈ u)) (List.nodup_cons.2 ⟨c, nm⟩) (List.forall_mem_cons.2 ⟨hy, fun _ z => sub z⟩))
        (cnt_le_of_list u fun _ z => z)
      rw [List.length_cons, List.length_map] at b; omega⟩
  have ne : ∀ l : List (Fin p), (∀ y ∈ l, y ≠ 0) → lprod l id ≠ 0 := fun l hl => by
    induction l with
    | nil => exact fun e => by have : 1 % p = 0 := congrArg Fin.val e; rw [Nat.mod_eq_of_lt (by omega)] at this; cases this
    | cons y l ih => exact h.mul_ne (hl y (by simp)) (ih fun z hz => hl z (by simp [hz]))
  have len : u.length = p - 1 := by
    have e : (0 :: u).Perm (List.finRange p) := (List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨by simp [mu], nu⟩)
      (List.nodup_finRange p)).2 fun y => by by_cases c : y = 0 <;> simp [mu, c]
    have := e.length_eq; simp at this; omega
  have e := lprod_perm pm id
  rw [lprod_scale, len] at e
  have one : a ^ (p - 1) = 1 := Classical.byContradiction fun c =>
    h.mul_ne (a := a ^ (p - 1) - 1) (fun d => c (by grind)) (ne u fun y hy => (mu y).1 hy) (by grind)
  have := congrArg Fin.val one
  rw [Fp.val_pow, Fp.val_ofNat', ← Nat.pow_mod] at this
  exact this.trans (Nat.mod_eq_of_lt p2)
/-- Each prime p with 3 ≤ p is a FermatPrime. -/
theorem Prime.fermatPrime {p : Nat} (h : Prime p) (h3 : 3 ≤ p) : FermatPrime p := ⟨h3, h.fermat⟩

/-- a ^ e mod n, along the digits of e in base 32. -/
def powMod (a e n : Nat) : Nat := if h : e = 0 then 1 % n else powMod a (e / 32) n ^ 32 * a ^ (e % 32) % n
termination_by e
decreasing_by omega
theorem powMod_eq (a e n : Nat) : powMod a e n = a ^ e % n := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    rw [powMod]; split
    · next h => rw [h, Nat.pow_zero]
    · rw [ih (e / 32) (by omega), Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod']

theorem pow_gcd {a p : Nat} (x y : Nat) : a ^ x % p = 1 % p → a ^ y % p = 1 % p → a ^ Nat.gcd x y % p = 1 % p := by
  induction x, y using Nat.gcd.induction with
  | H0 y => exact fun _ h => by rwa [Nat.gcd_zero_left]
  | H1 x y _ ih =>
    intro hx hy
    rw [Nat.gcd_rec]; refine ih ?_ hx
    rw [← Nat.div_add_mod y x, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, hx, ← Nat.pow_mod, Nat.one_pow,
      ← Nat.mul_mod, Nat.one_mul] at hy
    exact hy

/-- The condition of Pocklington's test at the base g for a prime q that divides n − 1. -/
def Witness (g n q : Nat) : Prop := q ∣ n - 1 ∧ Nat.gcd (powMod g ((n - 1) / q) n + n - 1) n = 1
theorem dvd_pred {u n p q : Nat} (hn : 2 ≤ n) (h1 : powMod u (n - 1) n = 1) (hp : Prime p) (d : p ∣ n) (hq : Prime q) (w : Witness u n q) :
    q ∣ p - 1 := Classical.byContradiction fun c => by
  have p2 := hp.1
  have red : ∀ e, u ^ e % p = powMod u e n % p := fun e => by rw [powMod_eq, Nat.mod_mod_of_dvd _ d]
  have a : u ^ (n - 1) % p = 1 % p := by rw [red, h1]
  have b : u ^ (p - 1) % p = 1 % p := by
    rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at a ⊢
    refine hp.fermat u fun z => ?_
    rw [Nat.pow_mod, z, Nat.zero_pow (by omega)] at a; simp at a
  obtain ⟨m, hm⟩ := w.1
  have g : Nat.gcd (n - 1) (p - 1) ∣ m :=
    (hq.coprime fun z => c (Nat.dvd_trans z (Nat.gcd_dvd_right _ _))).symm.dvd_of_dvd_mul_left (hm ▸ Nat.gcd_dvd_left _ _)
  obtain ⟨k, hk⟩ := g
  have e : u ^ m % p = 1 % p := by rw [hk, Nat.pow_mul, Nat.pow_mod, pow_gcd _ _ a b, ← Nat.pow_mod, Nat.one_pow]
  have m' : (n - 1) / q = m := by rw [hm, Nat.mul_div_cancel_left _ (by have := hq.1; omega)]
  have : p ∣ powMod u m n + n - 1 := by
    rw [red, Nat.mod_eq_of_lt (show 1 < p by omega)] at e
    rw [← Nat.div_add_mod (powMod u m n) p, e, show p * (powMod u m n / p) + 1 + n - 1 = p * (powMod u m n / p) + n by omega]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) d
  have := Nat.le_of_dvd (by decide) (w.2 ▸ Nat.dvd_gcd (m' ▸ this) d : p ∣ 1)
  omega

def Apart : List Nat → Prop | [] => True | q :: l => Nat.gcd q l.prod = 1 ∧ Apart l
theorem prod_dvd {m : Nat} : ∀ {l : List Nat}, Apart l → (∀ q ∈ l, q ∣ m) → l.prod ∣ m
  | [], _, _ => Nat.one_dvd m
  | q :: l, h, d => Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (d q (by simp)) (prod_dvd h.2 fun r hr => d r (by simp [hr]))
/-- **Pocklington's test**: n is prime if distinct primes q with witnesses have a product above the square root of n. -/
theorem pocklington {g n : Nat} {l : List Nat} (hl : ∀ q ∈ l, Prime q ∧ Witness g n q) (ha : Apart l) (hn : 2 ≤ n)
    (h1 : powMod g (n - 1) n = 1) (big : n < l.prod * l.prod) : Prime n := by
  have low : ∀ d, 2 ≤ d → d ∣ n → l.prod < d := fun d h2 hd => by
    obtain ⟨p, hp, c⟩ := exists_prime_dvd d h2
    have := hp.1
    have := Nat.le_of_dvd (by omega) (prod_dvd (m := p - 1) ha fun q hq => dvd_pred hn h1 hp (Nat.dvd_trans c hd) (hl q hq).1 (hl q hq).2)
    have := Nat.le_of_dvd (by omega) c
    omega
  refine ⟨hn, fun d ⟨e, he⟩ => Classical.byContradiction fun c => ?_⟩
  have d2 : 2 ≤ d := by rcases d with _ | _ | d <;> simp_all
  have e2 : 2 ≤ e := by rcases e with _ | _ | e <;> simp_all
  have := Nat.mul_le_mul (Nat.le_of_lt (low d d2 ⟨e, he⟩)) (Nat.le_of_lt (low e e2 ⟨d, he.trans (Nat.mul_comm _ _)⟩))
  omega

instance (g n q : Nat) : Decidable (Witness g n q) := inferInstanceAs (Decidable (_ ∧ _))
instance decApart : ∀ l, Decidable (Apart l)
  | [] => isTrue trivial
  | _ :: l => have := decApart l; inferInstanceAs (Decidable (_ ∧ _))
def trial (q : Nat) : Bool := 2 ≤ q && (List.range q).all fun d => d = 1 || ¬ d ∣ q
theorem trial_prime {q : Nat} (h : trial q = true) : Prime q := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  refine ⟨h.1, fun d hd => Classical.byContradiction fun c => ?_⟩
  have := Nat.le_of_dvd (by omega) hd
  rcases h.2 d (by omega) with e | e
  · omega
  · exact e hd
/-- A chain of tests at the base g: each number comes with primes that are later in the chain or pass trial division. -/
def chainAt (g : Nat) : List (Nat × List Nat) → Bool
  | [] => true
  | c :: l => (c.2.all fun q => (l.any (·.1 = q) || trial q) && Witness g c.1 q) && Apart c.2 && 2 ≤ c.1 &&
      powMod g (c.1 - 1) c.1 = 1 && c.1 < c.2.prod * c.2.prod && chainAt g l
theorem chainAt_prime (g : Nat) : ∀ {l}, chainAt g l = true → ∀ c ∈ l, Prime c.1
  | [], _ => nofun
  | c :: l, h => by
    simp only [chainAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, r⟩ := h
    have ih := chainAt_prime g r
    refine List.forall_mem_cons.2 ⟨pocklington (fun q hq => ⟨(a q hq).1.elim ?_ trial_prime, (a q hq).2⟩) b d e f, ih⟩
    rintro ⟨x, hx, rfl⟩; exact ih x hx
abbrev chain := chainAt 2
theorem chain_prime : ∀ {l}, chain l = true → ∀ c ∈ l, Prime c.1 := chainAt_prime 2

/-- The orders of the base points of P-256, secp256k1 and edwards25519. -/
def nP256 : Nat := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
def nK256 : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def n25519 : Nat := 2 ^ 252 + 27742317777372353535851937790883648493
theorem prime_nP256 : Prime nP256 := chain_prime (l := [(nP256, [17449, 2624747550333869278416773953, 373, 131, 71, 3]),
    (2624747550333869278416773953, [208150935158385979]),
    (208150935158385979, [3023, 127, 43, 11, 3]),
    (17449, [727]),
    (3023, [1511])]) (by decide +kernel) _ List.mem_cons_self
theorem prime_nK256 : Prime nK256 := chain_prime (l := [(nK256, [107361793816595537, 174723607534414371449, 631]),
    (174723607534414371449, [44706919, 59, 17]),
    (107361793816595537, [16699, 85831]),
    (44706919, [9349]),
    (85831, [2861]),
    (16699, [23, 11]),
    (9349, [41, 19]),
    (2861, [13, 11])]) (by decide +kernel) _ List.mem_cons_self
theorem prime_n25519 : Prime n25519 := chain_prime (l := [(n25519, [276602624281642239937218680557139826668747]),
    (276602624281642239937218680557139826668747, [19757330305831588566944191468367130476339]),
    (19757330305831588566944191468367130476339, [172054593956031949258510691]),
    (172054593956031949258510691, [4434155615661930479]),
    (4434155615661930479, [1257559732178653]),
    (1257559732178653, [531581, 23, 7]),
    (531581, [3797]),
    (3797, [73])]) (by decide +kernel) _ List.mem_cons_self
/-- At this Mersenne prime 2 has order 127, so the test takes another base. -/
theorem prime_m127 : Prime (2 ^ 127 - 1) := chainAt_prime 23 (l := [(2 ^ 127 - 1, [92737, 5419, 337, 127, 73, 43, 19, 7, 3]),
    (92737, [23, 7, 3]),
    (5419, [43, 7])]) (by decide +kernel) _ List.mem_cons_self

end Arith
