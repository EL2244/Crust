import Mathlib
namespace BroadcastKeyShift
variable {n n' l : ℕ}
/-- key x = (s,f,g) with integer coordinates -/
structure Key (n n' l : ℕ) where
  s : Fin n' → ℤ
  f : Fin n → ℤ
  g : Fin l → ℤ
def Key.add (x y : Key n n' l) : Key n n' l := ⟨x.s + y.s, x.f + y.f, x.g + y.g⟩
def Key.short (x : Key n n' l) (j : ℤ) : Prop := (∀ i, |x.s i| ≤ j) ∧ (∀ i, |x.f i| ≤ j) ∧ ∀ i, |x.g i| ≤ j
variable (A : Matrix (Fin n) (Fin n') ℤ) (A2 : Matrix (Fin l) (Fin n') ℤ) (G P : ℤ)
abbrev Ent (n l : ℕ) := (Fin n → ℤ) × (Fin l → ℤ)
/-- q = G*P; e = (A s + f, A2 s + g + G mu) mod q, with x = (s,f,g) and |x| ≤ j -/
def Opens (j : ℤ) (e : Ent n l) (x : Key n n' l) (mu : Fin l → ℤ) : Prop :=
  x.short j ∧ (∀ i, G * P ∣ e.1 i - (A.mulVec x.s i + x.f i)) ∧
    ∀ i, G * P ∣ e.2 i - (A2.mulVec x.s i + x.g i + G * mu i)
/-- what a hop proof states for one entry -/
def Shift (e e' : Ent n l) (d : Key n n' l) : Prop :=
  d.short 1 ∧ (∀ i, G * P ∣ e'.1 i - (e.1 i + (A.mulVec d.s i + d.f i))) ∧
    ∀ i, G * P ∣ e'.2 i - (e.2 i + (A2.mulVec d.s i + d.g i))
/-- no bad pair: A s + f = 0 mod q with |s|, |f| ≤ 2 be forces s = 0 -/
def NoShort (q be : ℤ) : Prop := ∀ (s : Fin n' → ℤ) (f : Fin n → ℤ), (∀ i, |s i| ≤ 2 * be) → (∀ i, |f i| ≤ 2 * be) →
  (∀ i, q ∣ A.mulVec s i + f i) → s = 0
/-- a partial opening: x opens e on the rows ι of A and on all rows of A2 -/
def PartOpens {nb : ℕ} (ι : Fin nb → Fin n) (j : ℤ) (e : Ent n l) (x : Key nb n' l) (mu : Fin l → ℤ) : Prop :=
  Opens (A.submatrix ι id) A2 G P j (e.1 ∘ ι, e.2) x mu

lemma ab {a b j k : ℤ} (h : |a| ≤ j) (h' : |b| ≤ k) : |a + b| ≤ j + k := (abs_add_le a b).trans (add_le_add h h')
lemma sb {a b j : ℤ} (h : |a| ≤ j) (h' : |b| ≤ j) : |a - b| ≤ 2 * j := by
  rw [abs_le] at *; constructor <;> linarith [h.1, h.2, h'.1, h'.2]

theorem hop_opens {j e e' x d mu} (h : Opens A A2 G P j e x mu) (s : Shift A A2 G P e e' d) :
    Opens A A2 G P (j + 1) e' (x.add d) mu := by
  refine ⟨⟨fun i => ab (h.1.1 i) (s.1.1 i), fun i => ab (h.1.2.1 i) (s.1.2.1 i),
    fun i => ab (h.1.2.2 i) (s.1.2.2 i)⟩, fun i => ?_, fun i => ?_⟩
  · convert dvd_add (h.2.1 i) (s.2.1 i) using 1; simp [Key.add, Matrix.mulVec_add]; ring
  · convert dvd_add (h.2.2 i) (s.2.2 i) using 1; simp [Key.add, Matrix.mulVec_add]; ring

theorem unique {be e x x' mu mu'} (hG : 2 * be < G) (hk : NoShort A (G * P) be)
    (h : Opens A A2 G P be e x mu) (h' : Opens A A2 G P be e x' mu') :
    x.s = x'.s ∧ ∀ i, P ∣ mu i - mu' i := by
  have hs : x.s - x'.s = 0 := hk _ (x.f - x'.f) (fun i => sb (h.1.1 i) (h'.1.1 i))
    (fun i => sb (h.1.2.1 i) (h'.1.2.1 i)) (fun i => by
      convert dvd_sub (h'.2.1 i) (h.2.1 i) using 1; simp [Matrix.mulVec_sub]; ring)
  have hs' := sub_eq_zero.1 hs
  refine ⟨hs', fun i => ?_⟩
  have d1 : G * P ∣ (x.g i - x'.g i) + G * (mu i - mu' i) := by
    convert dvd_sub (h'.2.2 i) (h.2.2 i) using 1; rw [hs']; ring
  have d2 : G ∣ x.g i - x'.g i :=
    (dvd_add_left (dvd_mul_right G _)).1 ((dvd_mul_right G P).trans d1)
  have b := sb (h.1.2.2 i) (h'.1.2.2 i)
  have z : x.g i - x'.g i = 0 := Int.eq_zero_of_abs_lt_dvd d2 (by linarith)
  have G0 : G ≠ 0 := by have := abs_nonneg (x.g i - x'.g i); omega
  rw [z, zero_add] at d1
  exact (mul_dvd_mul_iff_left G0).1 d1

/-- Binding needs NoShort: with A = 0, G = 8, P = 4 and be = 2, one entry opens to the payloads 0 and 1. -/
theorem bad_pair_fails : ∃ (A2 : Matrix (Fin 1) (Fin 1) ℤ) (e : Ent 1 1) (x x' : Key 1 1 1),
    Opens 0 A2 8 4 2 e x 0 ∧ Opens 0 A2 8 4 2 e x' 1 :=
  ⟨!![8], (0, 0), ⟨0, 0, 0⟩, ⟨-1, 0, 0⟩, by simp [Opens, Key.short],
    by simp [Opens, Key.short, Matrix.mulVec, dotProduct]⟩

def acc (x : Key n n' l) (d : ℕ → Key n n' l) : ℕ → Key n n' l
  | 0 => x
  | k + 1 => (acc x d k).add (d k)

/-- Binding along any chain of k ≤ E proved hops from an issue of norm 2: the followed key opens the last entry, and
every partial opening of norm ≤ E+2 has the followed s and the issued mu -/
theorem bind_chain {nb : ℕ} (ι : Fin nb → Fin n) (E k : ℕ) (hk : k ≤ E) (e : ℕ → Ent n l) (d : ℕ → Key n n' l)
    (x : Key n n' l) (x' : Key nb n' l) (mu mu')
    (hG : 2 * ((E : ℤ) + 2) < G) (hA : NoShort (A.submatrix ι id) (G * P) (E + 2)) (h0 : Opens A A2 G P 2 (e 0) x mu)
    (hs : ∀ i < k, Shift A A2 G P (e i) (e (i + 1)) (d i)) (h' : PartOpens A A2 G P ι (E + 2) (e k) x' mu') :
    Opens A A2 G P (E + 2) (e k) (acc x d k) mu ∧ (acc x d k).s = x'.s ∧ ∀ i, P ∣ mu i - mu' i := by
  have c : ∀ j ≤ k, Opens A A2 G P (2 + j) (e j) (acc x d j) mu := by
    intro j; induction j with
    | zero => intro _; simpa [acc] using h0
    | succ j ih =>
      intro hj
      have := hop_opens A A2 G P (ih (by omega)) (hs j (by omega))
      simpa [acc, add_assoc] using this
  have ck := c k le_rfl
  have le : (2 : ℤ) + k ≤ E + 2 := by omega
  have o : Opens A A2 G P (E + 2) (e k) (acc x d k) mu :=
    ⟨⟨fun i => (ck.1.1 i).trans le, fun i => (ck.1.2.1 i).trans le, fun i => (ck.1.2.2 i).trans le⟩, ck.2⟩
  have o' : PartOpens A A2 G P ι (E + 2) (e k) ⟨(acc x d k).s, (acc x d k).f ∘ ι, (acc x d k).g⟩ mu :=
    ⟨⟨o.1.1, fun i => o.1.2.1 (ι i), o.1.2.2⟩, fun i => o.2.1 (ι i), o.2.2⟩
  exact ⟨o, unique _ A2 G P hG hA o' h'⟩

/-- Hit: X j a t = (new name, shift). W j holds the inputs to X j that occur, in the hop's witness or in following, and
no two of them give one name. L j = list before hop j, as pairs (name, key). If the followed name is in L k, and the
birth name fixes the key, then the entry found has the followed key, and so had every earlier one. -/
theorem hit {N K T : Type} [Add K] (X : ℕ → N → T → N × K) (birthName : N → Prop) (W : ℕ → Set (N × T))
    (inj : ∀ j a t a' t', (a, t) ∈ W j → (a', t') ∈ W j → (X j a t).1 = (X j a' t').1 → a = a' ∧ t = t')
    (sep : ∀ j a t, ¬ birthName (X j a t).1) (L : ℕ → Set (N × K))
    (hop : ∀ j a' x', (a', x') ∈ L (j + 1) → birthName a' ∨
      ∃ a x t, (a, x) ∈ L j ∧ (a, t) ∈ W j ∧ a' = (X j a t).1 ∧ x' = x + (X j a t).2)
    (a : ℕ → N) (x : ℕ → K) (t : ℕ → T) (hW : ∀ j, (a j, t j) ∈ W j)
    (ha : ∀ j, a (j + 1) = (X j (a j) (t j)).1) (hx : ∀ j, x (j + 1) = x j + (X j (a j) (t j)).2)
    (birth : ∀ y, (a 0, y) ∈ L 0 → y = x 0) :
    ∀ k y, (a k, y) ∈ L k → y = x k ∧ ∀ j ≤ k, (a j, x j) ∈ L j := by
  intro k; induction k with
  | zero =>
    intro y h
    have e := birth y h
    refine ⟨e, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact e ▸ h
  | succ k ih =>
    intro y h
    rcases hop k _ _ h with c | ⟨b, z, u, h1, hw, h2, h3⟩
    · rw [ha] at c; exact absurd c (sep _ _ _)
    · rw [ha] at h2
      obtain ⟨rfl, rfl⟩ := inj _ _ _ _ _ (hW k) hw h2
      obtain ⟨rfl, r⟩ := ih z h1
      have e : y = x (k + 1) := by rw [h3, hx]
      refine ⟨e, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (k + 1) with c | c
      · exact r j (by omega)
      · obtain rfl : j = k + 1 := by omega
        exact e ▸ h

/-- A name function that compresses: one pool name (false) for all inputs, with the input t as the shift. Let the list
after the hop be made with t = u, and let the owner follow with t = 0. All hypotheses of hit but the first hold for
every u. The first holds exactly when u = 0, and otherwise the entry found has the key u in place of the followed 0. -/
theorem collision_fails (u : ℤ) :
    let X : ℕ → Bool → ℤ → Bool × ℤ := fun _ _ t => (false, t)
    let a : ℕ → Bool := fun j => decide (j = 0)
    let W : ℕ → Set (Bool × ℤ) := fun j => {(a j, 0), (a j, u)}
    let L : ℕ → Set (Bool × ℤ) := fun j => {z | j = 0 ∧ z = (true, 0) ∨ j = 1 ∧ z = (false, u)}
    (∀ j b t, ¬ (X j b t).1 = true) ∧
    (∀ j a' x', (a', x') ∈ L (j + 1) → a' = true ∨
      ∃ b x t, (b, x) ∈ L j ∧ (b, t) ∈ W j ∧ a' = (X j b t).1 ∧ x' = x + (X j b t).2) ∧
    (∀ j, (a j, 0) ∈ W j) ∧ (∀ j, a (j + 1) = (X j (a j) 0).1) ∧ (∀ y, (a 0, y) ∈ L 0 → y = 0) ∧ (a 1, u) ∈ L 1 ∧
    ((∀ j b t b' t', (b, t) ∈ W j → (b', t') ∈ W j → (X j b t).1 = (X j b' t').1 → b = b' ∧ t = t') ↔ u = 0) := by
  intro X a W L
  refine ⟨by simp [X], ?_, by simp [W], by simp [a, X], by simp [a, L], by simp [a, L], fun h => ?_, ?_⟩
  · rintro j a' x' (⟨c, -⟩ | ⟨c, e⟩)
    · omega
    · obtain rfl : j = 0 := by omega
      cases e
      exact Or.inr ⟨true, 0, u, by simp [L], by simp [W, a], rfl, by simp [X]⟩
  · exact (h 0 _ u _ 0 (Or.inr rfl) (Or.inl rfl) rfl).2
  · rintro rfl j b t b' t' h h' -
    simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff, or_self, Prod.mk.injEq] at h h'
    exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
end BroadcastKeyShift
#print axioms BroadcastKeyShift.collision_fails
#print axioms BroadcastKeyShift.bind_chain
#print axioms BroadcastKeyShift.bad_pair_fails
#print axioms BroadcastKeyShift.hit
