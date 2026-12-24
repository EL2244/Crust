namespace Fields

/-- P = 1944 q + 1. -/
abbrev P : Nat := 16291530649
/-- The modulus of FIPS 204. -/
abbrev q : Nat := 8380417

/-- Square and multiply on fuel: b ^ e % m for e < 2 ^ fuel. -/
def powModAux (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then powModAux m fuel (b * b % m) (e / 2)
    else b * powModAux m fuel (b * b % m) (e / 2) % m

theorem powModAux_eq (m : Nat) : ∀ (fuel b e : Nat), e < 2 ^ fuel → powModAux m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro b e h; have : e = 0 := by simpa using h
            subst this; simp [powModAux]
  | succ n ih =>
    intro b e h
    have h2 : e / 2 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
    unfold powModAux
    split
    · next h0 => subst h0; simp
    · split
      · next _ hev =>
        rw [ih _ _ h2, key]
        have : 2 * (e / 2) = e := by omega
        rw [this]
      · next _ hodd =>
        rw [ih _ _ h2, key, Nat.mul_mod_mod]
        have : e = 2 * (e / 2) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]

/-- b ^ e % m, for every exponent (the fuel is the bit length of e). -/
def powMod (b e m : Nat) : Nat := powModAux m (e.log2 + 1) b e

theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m :=
  powModAux_eq m _ b e Nat.lt_log2_self

macro "pow_mod_decide" : tactic => `(tactic| (rw [← powMod_eq]; decide +kernel))

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem isPrime_of_check (p : Nat) (h2 : 2 ≤ p) (h : ∀ d, d < p → d ∣ p → d = 1) : IsPrime p := by
  refine ⟨h2, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by omega) hd
  rcases Nat.lt_or_eq_of_le this with h' | h'
  · exact Or.inl (h d h' hd)
  · exact Or.inr h'

theorem exists_prime_dvd : ∀ t : Nat, 2 ≤ t → ∃ r, IsPrime r ∧ r ∣ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht
    by_cases hp : IsPrime t
    · exact ⟨t, hp, Nat.dvd_refl t⟩
    · have : ∃ d, d ∣ t ∧ d ≠ 1 ∧ d ≠ t := by
        apply Classical.byContradiction
        intro hne
        apply hp
        refine ⟨ht, fun d hd => ?_⟩
        apply Classical.byContradiction
        intro h
        exact hne ⟨d, hd, fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩
      obtain ⟨d, hd, h1, h2⟩ := this
      have hle := Nat.le_of_dvd (by omega) hd
      have h0 : d ≠ 0 := by
        intro h0; subst h0
        have := Nat.eq_zero_of_zero_dvd hd
        omega
      obtain ⟨r, hr, hrd⟩ := ih d (by omega) (by omega)
      exact ⟨r, hr, Nat.dvd_trans hrd hd⟩

theorem IsPrime.dvd_mul {r a b : Nat} (hr : IsPrime r) (h : r ∣ a * b) : r ∣ a ∨ r ∣ b := by
  rcases hr.2 (Nat.gcd r a) (Nat.gcd_dvd_left r a) with h1 | h1
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left h1 h)
  · exact Or.inl (h1 ▸ Nat.gcd_dvd_right r a)

theorem IsPrime.mem_of_dvd_prod {r : Nat} (hr : IsPrime r) :
    ∀ L : List Nat, (∀ p ∈ L, IsPrime p) → r ∣ L.foldr (· * ·) 1 → r ∈ L := by
  intro L
  induction L with
  | nil => intro _ h; have := Nat.le_of_dvd (by decide) h; have := hr.1; simp at *; omega
  | cons p L ih =>
    intro hL h
    rcases hr.dvd_mul h with h | h
    · rcases (hL p (by simp)).2 r h with h1 | h1
      · have := hr.1; omega
      · simp [h1]
    · exact List.mem_cons_of_mem _ (ih (fun p hp => hL p (List.mem_cons_of_mem _ hp)) h)

theorem no_injection : ∀ (N : Nat) (f : Nat → Nat), (∀ i, i < N + 1 → f i < N) →
    (∀ i j, i < N + 1 → j < N + 1 → f i = f j → i = j) → False := by
  intro N
  induction N with
  | zero => intro f hr _; exact absurd (hr 0 (by omega)) (by omega)
  | succ N ih =>
    intro f hr hinj
    refine ih (fun i => if f i = N then f (N + 1) else f i) ?_ ?_
    · intro i hi
      have h1 := hr i (by omega)
      have h2 := hr (N + 1) (by omega)
      have h3 := hinj i (N + 1) (by omega) (by omega)
      show (if f i = N then f (N + 1) else f i) < N
      split <;> omega
    · intro i j hi hj
      have h1 := hinj i j (by omega) (by omega)
      have h2 := hinj i (N + 1) (by omega) (by omega)
      have h3 := hinj j (N + 1) (by omega) (by omega)
      show (if f i = N then f (N + 1) else f i) = (if f j = N then f (N + 1) else f j) → i = j
      split <;> split <;> omega

theorem surj_of_inj (N : Nat) (f : Nat → Nat) (hr : ∀ i, i < N → f i < N)
    (hinj : ∀ i j, i < N → j < N → f i = f j → i = j) : ∀ y, y < N → ∃ i, i < N ∧ f i = y := by
  intro y hy
  apply Classical.byContradiction
  intro hne
  have hne' : ∀ i, i < N → f i ≠ y := fun i hi h => hne ⟨i, hi, h⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine no_injection M (fun i => if y < f i then f i - 1 else f i) ?_ ?_
  · intro i hi
    have h1 := hr i hi
    have h2 := hne' i hi
    show (if y < f i then f i - 1 else f i) < M
    split <;> omega
  · intro i j hi hj
    have h1 := hinj i j hi hj
    have h2 := hne' i hi
    have h3 := hne' j hj
    show (if y < f i then f i - 1 else f i) = (if y < f j then f j - 1 else f j) → i = j
    split <;> split <;> omega

theorem pow_mul_mod_one {g n a : Nat} (h : g ^ a % n = 1) (k : Nat) : g ^ (a * k) % n = 1 := by
  have hn : 1 % n = 1 := by
    have := Nat.mod_mod (g ^ a) n
    rw [h] at this; exact this
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow, hn]

theorem pow_add_mod_of_one {g n a : Nat} (h : g ^ a % n = 1) (k : Nat) : g ^ (a + k) % n = g ^ k % n := by
  rw [Nat.pow_add, Nat.mul_mod, h, Nat.one_mul, Nat.mod_mod]

theorem pow_gcd_mod_one {g n : Nat} : ∀ a b : Nat, g ^ a % n = 1 → g ^ b % n = 1 →
    g ^ (Nat.gcd a b) % n = 1 := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ h; simpa using h
  | H1 a b _ ih =>
    intro ha hb
    rw [Nat.gcd_rec]
    refine ih ?_ ha
    have h1 := pow_add_mod_of_one (pow_mul_mod_one ha (b / a)) (b % a)
    rw [Nat.div_add_mod] at h1
    rw [← h1, hb]

def HasOrder (n x k : Nat) : Prop := 0 < k ∧ x ^ k % n = 1 ∧ ∀ d, 0 < d → d < k → x ^ d % n ≠ 1

theorem hasOrder_of_test (n x k : Nat) (L : List Nat) (hk : 0 < k) (hL : ∀ p ∈ L, IsPrime p)
    (hprod : L.foldr (· * ·) 1 = k) (h1 : x ^ k % n = 1) (h2 : ∀ r ∈ L, x ^ (k / r) % n ≠ 1) :
    HasOrder n x k := by
  refine ⟨hk, h1, fun d hd0 hdk hd => ?_⟩
  have hg := pow_gcd_mod_one d k hd h1
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right d k
  have hle : Nat.gcd d k ≤ d := Nat.gcd_le_left k hd0
  have ht2 : 2 ≤ t := by
    rcases t with _ | _ | t
    · simp at ht; omega
    · simp at ht; omega
    · omega
  obtain ⟨r, hr, u, hu⟩ := exists_prime_dvd t ht2
  have hrk : r ∣ k := ⟨Nat.gcd d k * u, by
    rw [Nat.mul_left_comm, ← hu]; exact ht⟩
  have hmem := hr.mem_of_dvd_prod L hL (hprod ▸ hrk)
  apply h2 r hmem
  have : k / r = Nat.gcd d k * u := by
    have hr0 : 0 < r := by have := hr.1; omega
    apply Nat.div_eq_of_eq_mul_right hr0
    rw [Nat.mul_left_comm, ← hu]; exact ht
  rw [this]
  exact pow_mul_mod_one hg u

theorem HasOrder.inj {n x k : Nat} (h : HasOrder n x k) {i j : Nat} (hi : i < k) (hj : j < k)
    (hij : x ^ i % n = x ^ j % n) : i = j := by
  have aux : ∀ i j, i < j → j < k → x ^ i % n ≠ x ^ j % n := by
    intro i j hlt hj hij
    apply h.2.2 (j - i) (by omega) (by omega)
    have e1 : x ^ (k + (j - i)) % n = x ^ (j - i) % n := pow_add_mod_of_one h.2.1 _
    have e2 : k + (j - i) = j + (k - i) := by omega
    have e3 : i + (k - i) = k := by omega
    rw [← e1, e2, Nat.pow_add, Nat.mul_mod, ← hij, ← Nat.mul_mod, ← Nat.pow_add, e3, h.2.1]
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd hij (aux i j h1 hj)
  · exact h1
  · exact absurd hij.symm (aux j i h1 hi)

theorem HasOrder.pow_div {n g k m : Nat} (h : HasOrder n g k) (hm : m ∣ k) :
    HasOrder n (g ^ (k / m) % n) m := by
  obtain ⟨t, rfl⟩ := hm
  have hk := h.1
  have hm0 : 0 < m := Nat.pos_of_mul_pos_right hk
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left hk
  rw [Nat.mul_div_cancel_left _ hm0]
  refine ⟨hm0, ?_, fun d hd0 hdm => ?_⟩
  · rw [← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm]; exact h.2.1
  · rw [← Nat.pow_mod, ← Nat.pow_mul]
    apply h.2.2 _ (Nat.mul_pos ht0 hd0)
    rw [Nat.mul_comm m t]
    exact Nat.mul_lt_mul_of_pos_left hdm ht0

theorem HasOrder.generates {n g : Nat} (h : HasOrder n g (n - 1)) :
    ∀ x, 0 < x → x < n → ∃ k, k < n - 1 ∧ g ^ k % n = x := by
  have hn : 2 ≤ n := by have := h.1; omega
  have hne : ∀ k, k < n - 1 → g ^ k % n ≠ 0 := by
    intro k hk h0
    have e : k + (n - 1 - k) = n - 1 := by omega
    have := h.2.1
    rw [← e, Nat.pow_add, Nat.mul_mod, h0] at this
    simp at this
  intro x hx0 hxn
  obtain ⟨k, hk, hkx⟩ := surj_of_inj (n - 1) (fun k => g ^ k % n - 1)
    (fun i hi => by
      have := Nat.mod_lt (g ^ i) (show 0 < n by omega)
      have := hne i hi
      show g ^ i % n - 1 < n - 1
      omega)
    (fun i j hi hj hij => by
      have h1 := hne i hi
      have h2 := hne j hj
      have hij' : g ^ i % n - 1 = g ^ j % n - 1 := hij
      exact h.inj hi hj (by omega))
    (x - 1) (by omega)
  refine ⟨k, hk, ?_⟩
  have := hne k hk
  have hkx' : g ^ k % n - 1 = x - 1 := hkx
  omega

theorem HasOrder.fermat {n g : Nat} (h : HasOrder n g (n - 1)) (x : Nat) (hx : x % n ≠ 0) :
    x ^ (n - 1) % n = 1 := by
  have hn : 2 ≤ n := by have := h.1; omega
  obtain ⟨k, _, hk⟩ := h.generates (x % n) (by omega) (Nat.mod_lt _ (by omega))
  rw [Nat.pow_mod, ← hk, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm]
  exact pow_mul_mod_one h.2.1 k

theorem HasOrder.isPrime {n g : Nat} (h : HasOrder n g (n - 1)) : IsPrime n := by
  have hn : 2 ≤ n := by have := h.1; omega
  apply isPrime_of_check n hn
  intro d hdn hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hf := h.fermat d (by rw [Nat.mod_eq_of_lt hdn]; omega)
  have h1 : d ∣ d ^ (n - 1) := Nat.dvd_trans (by rw [Nat.pow_one]; exact Nat.dvd_refl d)
    (Nat.pow_dvd_pow d (show 1 ≤ n - 1 by omega))
  have h2 : d ∣ d ^ (n - 1) % n := (Nat.dvd_mod_iff hd).2 h1
  rw [hf] at h2
  exact Nat.eq_one_of_dvd_one h2

theorem HasOrder.not_square {n g a : Nat} (h : HasOrder n g (n - 1)) (hodd : n % 2 = 1) (h3 : 3 ≤ n)
    (ha : a ^ ((n - 1) / 2) % n = n - 1) : ∀ x, x * x % n ≠ a % n := by
  intro x hx
  have e : 2 * ((n - 1) / 2) = n - 1 := by omega
  have h1 : x ^ (n - 1) % n = n - 1 := by
    rw [← e, Nat.pow_mul, Nat.pow_two, Nat.pow_mod, hx, ← Nat.pow_mod, ha, e]
  by_cases hx0 : x % n = 0
  · rw [Nat.pow_mod, hx0, Nat.zero_pow (by omega)] at h1
    simp at h1; omega
  · rw [h.fermat x hx0] at h1; omega

theorem isPrime_two : IsPrime 2 := isPrime_of_check 2 (by decide) (by decide)
theorem isPrime_three : IsPrime 3 := isPrime_of_check 3 (by decide) (by decide)
theorem isPrime_five : IsPrime 5 := isPrime_of_check 5 (by decide) (by decide)
theorem isPrime_eleven : IsPrime 11 := isPrime_of_check 11 (by decide) (by decide)
theorem isPrime_thirtyOne : IsPrime 31 := isPrime_of_check 31 (by decide) (by decide)

theorem order_ten_q : HasOrder q 10 (q - 1) := by
  apply hasOrder_of_test q 10 (q - 1) (List.replicate 13 2 ++ [3, 11, 31]) (by decide)
  · intro p hp
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨_, rfl⟩ | rfl | rfl | rfl
    · exact isPrime_two
    · exact isPrime_three
    · exact isPrime_eleven
    · exact isPrime_thirtyOne
  · decide +kernel
  · pow_mod_decide
  · simp only [← powMod_eq]; decide +kernel

theorem q_prime : IsPrime q := order_ten_q.isPrime

theorem order_17_P : HasOrder P 17 (P - 1) := by
  apply hasOrder_of_test P 17 (P - 1) (List.replicate 3 2 ++ List.replicate 5 3 ++ [q]) (by decide)
  · intro p hp
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
    · exact isPrime_two
    · exact isPrime_three
    · exact q_prime
  · decide +kernel
  · pow_mod_decide
  · simp only [← powMod_eq]; decide +kernel

theorem fermat_P (x : Nat) (hx : x % P ≠ 0) : x ^ (P - 1) % P = 1 := order_17_P.fermat x hx
theorem fermat_q (x : Nat) (hx : x % q ≠ 0) : x ^ (q - 1) % q = 1 := order_ten_q.fermat x hx

/-- A root of unity of order 1944. -/
def eps : Nat := 16190263251
theorem eps_eq : 17 ^ ((P - 1) / 1944) % P = eps := by pow_mod_decide
theorem eps_order : HasOrder P eps 1944 := by
  have := order_17_P.pow_div (m := 1944) (by decide +kernel)
  rwa [eps_eq] at this
/-- A root of unity of order 648. -/
def omN : Nat := 14924693152
theorem om_eq : 17 ^ ((P - 1) / 648) % P = omN := by pow_mod_decide
theorem om_order : HasOrder P omN 648 := by
  have := order_17_P.pow_div (m := 648) (by decide +kernel)
  rwa [om_eq] at this
theorem euler_17 : 17 ^ ((P - 1) / 2) % P = P - 1 := by pow_mod_decide
theorem five_euler : 5 ^ ((q - 1) / 2) % q = q - 1 := by pow_mod_decide

theorem not_square_17 : ∀ x, x * x % P ≠ 17 % P :=
  order_17_P.not_square (by decide +kernel) (by decide +kernel) euler_17
theorem five_not_square : ∀ x, x * x % q ≠ 5 % q :=
  order_ten_q.not_square (by decide +kernel) (by decide +kernel) five_euler

def iP : Nat := 872092220
def iq : Nat := 4808194
theorem neg_one_square : iP * iP % P = P - 1 ∧ iq * iq % q = q - 1 := by decide +kernel

end Fields
