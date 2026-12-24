import ExactSeeds.Proof.LinesBits
/-! # Programs on bits with sharing

A *signal* is a bit that depends on the run. A *gate* is a signal with a round and a number of products. A signal is *known*
after a round if it is a sum of inputs and gates of this round or earlier ones, with public coefficients. A set of gates is
*closed* if each gate is a sum of products of signals that are known one round before. `Builds S c Q` says that gates of total
cost `c` extend `S` to a set for which `Q` holds. A cost counts gates and products. -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Lines
open scoped BigOperators

/-- The runs, what is public after each round, and the inputs with their rounds. -/
structure World where
  (Ω V A : Type)
  view : ℕ → Ω → V
  input : A → Ω → Bit
  enters : A → ℕ
structure Gate (W : World) where (val : W.Ω → Bit) (round prods : ℕ)
variable {W : World} {S T : Finset (Gate W)} {τ τ' : ℕ} {γ δ ι : Type}

/-! ## Public values -/

/-- From round `τ` on, the view fixes the value. -/
def World.Public (W : World) (τ : ℕ) (c : W.Ω → γ) : Prop := ∀ τ', τ ≤ τ' → ∀ ω ω', W.view τ' ω = W.view τ' ω' → c ω = c ω'
namespace World.Public
theorem const (x : γ) : W.Public τ fun _ => x := fun _ _ _ _ _ => rfl
theorem mono {c : W.Ω → γ} (h : W.Public τ c) (le : τ ≤ τ') : W.Public τ' c := fun t ht => h t (le.trans ht)
theorem of {c : W.Ω → γ} {d : W.Ω → δ} (h : W.Public τ c) (hd : ∀ ω ω', c ω = c ω' → d ω = d ω') : W.Public τ d :=
  fun t ht ω ω' e => hd ω ω' (h t ht ω ω' e)
theorem map {c : W.Ω → γ} (h : W.Public τ c) (f : γ → δ) : W.Public τ fun ω => f (c ω) := h.of fun _ _ e => congrArg f e
theorem pair {c : W.Ω → γ} {d : W.Ω → δ} (h : W.Public τ c) (h' : W.Public τ d) : W.Public τ fun ω => (c ω, d ω) :=
  fun t ht ω ω' e => Prod.ext (h t ht ω ω' e) (h' t ht ω ω' e)
theorem pi {c : W.Ω → ι → γ} (h : ∀ i, W.Public τ (c · i)) : W.Public τ c := fun t ht ω ω' e => funext fun i => h i t ht ω ω' e
theorem congr {c d : W.Ω → γ} (h : W.Public τ c) (e : ∀ ω, d ω = c ω) : W.Public τ d := (funext e : d = c) ▸ h
end World.Public

/-! ## Known signals -/

inductive Known (S : Finset (Gate W)) (τ : ℕ) : (W.Ω → Bit) → Prop
  | input (a : W.A) : W.enters a ≤ τ → Known S τ (W.input a)
  | gate (p : Gate W) : p ∈ S → p.round ≤ τ → Known S τ p.val
  | pub {c} : W.Public τ c → Known S τ c
  | add {a b} : Known S τ a → Known S τ b → Known S τ fun ω => a ω + b ω
  | smul {c a} : W.Public τ c → Known S τ a → Known S τ fun ω => c ω * a ω
namespace Known
variable {a b : W.Ω → Bit}
theorem lift (h : Known S τ a) (sub : ∀ p ∈ S, p.round ≤ τ → p ∈ T) (le : τ ≤ τ') : Known T τ' a := by
  induction h with
  | input a h => exact .input a (h.trans le)
  | gate p hp h => exact .gate p (sub p hp h) (h.trans le)
  | pub h => exact .pub (h.mono le)
  | add _ _ ha hb => exact ha.add hb
  | smul h _ ha => exact .smul (h.mono le) ha
theorem up (h : Known S τ a) (sub : S ⊆ T) : Known T τ a := h.lift (fun _ hp _ => sub hp) le_rfl
theorem mono (h : Known S τ a) (le : τ ≤ τ') : Known S τ' a := h.lift (fun _ hp _ => hp) le
theorem congr (h : Known S τ a) (e : ∀ ω, b ω = a ω) : Known S τ b := (funext e : b = a) ▸ h
theorem const (x : Bit) : Known S τ fun _ => x := .pub (.const x)
theorem zero : Known S τ fun _ => 0 := const 0
theorem one : Known S τ fun _ => 1 := const 1
theorem of_zero (e : ∀ ω, a ω = 0) : Known S τ a := zero.congr e
theorem one_add (h : Known S τ a) : Known S τ fun ω => 1 + a ω := one.add h
theorem mul_pub {c} (h : Known S τ a) (hc : W.Public τ c) : Known S τ fun ω => a ω * c ω := (smul hc h).congr fun _ => mul_comm ..
theorem const_mul (x : Bit) (h : Known S τ a) : Known S τ fun ω => x * a ω := smul (.const x) h
theorem mul_const (h : Known S τ a) (x : Bit) : Known S τ fun ω => a ω * x := h.mul_pub (.const x)
theorem sum (s : Finset ι) {f : W.Ω → ι → Bit} (h : ∀ i ∈ s, Known S τ (f · i)) : Known S τ fun ω => ∑ i ∈ s, f ω i := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s hi ih =>
    exact ((h i (mem_cons_self ..)).add (ih fun j hj => h j (mem_cons_of_mem hj))).congr fun _ => sum_cons _
/-- A choice on a condition that does not read the run. -/
theorem cond {p : Prop} [Decidable p] (ha : p → Known S τ a) (hb : ¬ p → Known S τ b) :
    Known S τ fun ω => if p then a ω else b ω := by
  by_cases h : p
  exacts [(ha h).congr fun _ => if_pos h, (hb h).congr fun _ => if_neg h]
/-- A choice on a public condition. -/
theorem ite {p : W.Ω → Prop} [∀ ω, Decidable (p ω)] (hp : W.Public τ p) (ha : Known S τ a) (hb : Known S τ b) :
    Known S τ fun ω => if p ω then a ω else b ω :=
  ((smul (hp.map fun q => if q then 1 else 0) ha).add (smul (hp.map fun q => if q then 0 else 1) hb)).congr fun ω => by
    by_cases h : p ω <;> simp [h]
/-- A signal that a public value selects. -/
theorem select {c : W.Ω → γ} (hc : W.Public τ c) (s : Finset γ) (hs : ∀ ω, c ω ∈ s) {g : γ → W.Ω → Bit}
    (hg : ∀ y ∈ s, Known S τ (g y)) : Known S τ fun ω => g (c ω) ω :=
  (sum s fun y hy => smul (hc.map fun z => if z = y then 1 else 0) (hg y hy)).congr fun ω => by simp [hs ω]
/-- The signal of the line that a public value names, or 0. -/
theorem route {o : W.Ω → Option ℕ} (ho : W.Public τ o) {n : ℕ} (hn : ∀ ω l, o ω = some l → l < n) {g : W.Ω → ℕ → Bit}
    (hg : ∀ l < n, Known S τ (g · l)) : Known S τ fun ω => (o ω).elim 0 (g ω) :=
  select ho (insertNone (range n)) (fun ω => mem_insertNone.2 fun l h => mem_range.2 (hn ω l h))
    (g := fun y ω => y.elim 0 (g ω)) fun
      | none, _ => zero
      | some l, h => hg l (mem_range.1 (some_mem_insertNone.1 h))
end Known
/-- All digits of a row are known after round `τ`. -/
abbrev Flat (S : Finset (Gate W)) (τ : ℕ) (x : W.Ω → ℕ → Bit) : Prop := ∀ i, Known S τ (x · i)
/-- Digit `i` of a row is known after round `τ + i`. -/
abbrev Skew (S : Finset (Gate W)) (τ : ℕ) (x : W.Ω → ℕ → Bit) : Prop := ∀ i, Known S (τ + i) (x · i)
theorem Flat.up {x} (h : Flat S τ x) (sub : S ⊆ T) : Flat T τ x := fun i => (h i).up sub
theorem Flat.mono {x} (h : Flat S τ x) (le : τ ≤ τ') : Flat S τ' x := fun i => (h i).mono le
theorem Flat.skew {x} (h : Flat S τ x) : Skew S τ x := fun i => (h i).mono (Nat.le_add_right ..)
theorem Skew.up {x} (h : Skew S τ x) (sub : S ⊆ T) : Skew T τ x := fun i => (h i).up sub
theorem Skew.mono {x} (h : Skew S τ x) (le : τ ≤ τ') : Skew S τ' x := fun i => (h i).mono (Nat.add_le_add_right le i)

/-! ## Closed sets of gates -/

/-- The gate is a sum of products of signals that are known one round before. -/
def Good (S : Finset (Gate W)) (p : Gate W) : Prop := ∃ τ, p.round = τ + 1 ∧ ∃ l : List ((W.Ω → Bit) × (W.Ω → Bit)),
  l.length ≤ p.prods ∧ (∀ t ∈ l, Known S τ t.1 ∧ Known S τ t.2) ∧ ∀ ω, p.val ω = (l.map fun t => t.1 ω * t.2 ω).sum
def Closed (S : Finset (Gate W)) : Prop := ∀ p ∈ S, Good S p
theorem Good.lift {p} (h : Good S p) (sub : ∀ q ∈ S, q.round < p.round → q ∈ T) : Good T p := by
  obtain ⟨τ, e, l, a, b, c⟩ := h
  have s (q) (hq : q ∈ S) (le : q.round ≤ τ) : q ∈ T := sub q hq (by omega)
  exact ⟨τ, e, l, a, fun t ht => ⟨(b t ht).1.lift s le_rfl, (b t ht).2.lift s le_rfl⟩, c⟩
/-- The number of gates and of products. -/
def cost (S : Finset (Gate W)) : ℕ × ℕ := ∑ p ∈ S, (1, p.prods)
theorem cost_mono (sub : S ⊆ T) : cost S ≤ cost T := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => zero_le
def Builds (S : Finset (Gate W)) (c : ℕ × ℕ) (Q : Finset (Gate W) → Prop) : Prop :=
  ∃ T, S ⊆ T ∧ cost T ≤ cost S + c ∧ (Closed S → Closed T) ∧ ∀ T', T ⊆ T' → Q T'
namespace Builds
variable {c c' : ℕ × ℕ} {Q Q' : Finset (Gate W) → Prop}
theorem pure (h : ∀ T, S ⊆ T → Q T) : Builds S 0 Q := ⟨S, Subset.rfl, (add_zero _).ge, id, h⟩
theorem mono (h : Builds S c Q) (le : c ≤ c') : Builds S c' Q :=
  let ⟨T, a, b, d, e⟩ := h; ⟨T, a, b.trans (add_le_add le_rfl le), d, e⟩
theorem imp (h : Builds S c Q) (f : ∀ T, S ⊆ T → Q T → Q' T) : Builds S c Q' :=
  let ⟨T, a, b, d, e⟩ := h; ⟨T, a, b, d, fun T' s => f T' (a.trans s) (e T' s)⟩
/-- One program after the other. What the first gives stays. -/
theorem seq (h : Builds S c Q) (f : ∀ T, S ⊆ T → Q T → Builds T c' Q') : Builds S (c + c') fun T => Q T ∧ Q' T := by
  obtain ⟨T, a, b, d, e⟩ := h
  obtain ⟨T', a', b', d', e'⟩ := f T a (e T Subset.rfl)
  exact ⟨T', a.trans a', b'.trans ((add_le_add b le_rfl).trans_eq (add_assoc ..)), d' ∘ d,
    fun U s => ⟨e U (a'.trans s), e' U s⟩⟩
theorem bind (h : Builds S c Q) (f : ∀ T, S ⊆ T → Q T → Builds T c' Q') : Builds S (c + c') Q' :=
  (h.seq f).imp fun _ _ => And.right
/-- Two programs side by side. -/
theorem and (h : Builds S c Q) (h' : Builds S c' Q') : Builds S (c + c') fun T => Q T ∧ Q' T := by
  obtain ⟨T, a, b, d, e⟩ := h
  obtain ⟨T', a', b', d', e'⟩ := h'
  refine ⟨T ∪ T', a.trans subset_union_left, ?_, fun k p hp => ?_,
    fun U s => ⟨e U (subset_union_left.trans s), e' U (subset_union_right.trans s)⟩⟩
  · have u : cost (T ∪ T') + cost (T ∩ T') = cost T + cost T' := sum_union_inter
    have v : cost S ≤ cost (T ∩ T') := cost_mono (subset_inter a a')
    simp only [Prod.le_def, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at *
    omega
  · rcases mem_union.1 hp with hp | hp
    exacts [(d k p hp).lift fun _ h _ => mem_union_left _ h, (d' k p hp).lift fun _ h _ => mem_union_right _ h]
/-- A family side by side. -/
theorem all (s : Finset ι) {c : ι → ℕ × ℕ} {Q : ι → Finset (Gate W) → Prop} (h : ∀ i ∈ s, Builds S (c i) (Q i)) :
    Builds S (∑ i ∈ s, c i) fun T => ∀ i ∈ s, Q i T := by
  induction s using Finset.cons_induction with
  | empty => exact pure fun _ _ _ h => absurd h (notMem_empty _)
  | cons i s hi ih =>
    rw [sum_cons]
    exact ((h i (mem_cons_self ..)).and (ih fun j hj => h j (mem_cons_of_mem hj))).imp fun T _ => (forall_mem_cons hi (Q · T)).2
theorem below (n : ℕ) {c : ℕ → ℕ × ℕ} {Q : ℕ → Finset (Gate W) → Prop} (h : ∀ i < n, Builds S (c i) (Q i)) :
    Builds S (∑ i ∈ range n, c i) fun T => ∀ i < n, Q i T :=
  (all (range n) fun i hi => h i (mem_range.1 hi)).imp fun _ _ a i hi => a i (mem_range.2 hi)
theorem each (n : ℕ) {Q : ℕ → Finset (Gate W) → Prop} (h : ∀ i < n, Builds S c (Q i)) :
    Builds S (n • c) fun T => ∀ i < n, Q i T := (below n h).mono (by simp)
theorem univ [Fintype ι] {c : ι → ℕ × ℕ} {Q : ι → Finset (Gate W) → Prop} (h : ∀ i, Builds S (c i) (Q i)) :
    Builds S (∑ i, c i) fun T => ∀ i, Q i T := (all Finset.univ fun i _ => h i).imp fun _ _ a i => a i (mem_univ i)
end Builds

/-! ## One signal -/

/-- Gates of cost `c` make the signal known after round `τ`. -/
abbrev Makes (S : Finset (Gate W)) (τ : ℕ) (c : ℕ × ℕ) (a : W.Ω → Bit) : Prop := Builds S c (Known · τ a)
variable {a b : W.Ω → Bit} {c c' : ℕ × ℕ}
theorem Known.makes (h : Known S τ a) : Makes S τ 0 a := .pure fun _ => h.up
/-- One gate for a sum of products. -/
theorem dot (s : Finset ι) {f g : W.Ω → ι → Bit} (hf : ∀ i ∈ s, Known S τ (f · i)) (hg : ∀ i ∈ s, Known S τ (g · i)) :
    Makes S (τ + 1) (1, #s) fun ω => ∑ i ∈ s, f ω i * g ω i := by
  let p : Gate W := ⟨fun ω => ∑ i ∈ s, f ω i * g ω i, τ + 1, #s⟩
  refine ⟨insert p S, subset_insert .., ?_, fun k q hq => ?_, fun T s => .gate p (s (mem_insert_self ..)) le_rfl⟩
  · by_cases h : p ∈ S
    · rw [insert_eq_of_mem h]
      exact le_add_of_nonneg_right zero_le
    · rw [cost, sum_insert h, add_comm]
      exact le_rfl
  · rcases mem_insert.1 hq with rfl | hq
    · refine ⟨τ, rfl, s.toList.map fun i => ((f · i), (g · i)), by simp [p], fun t ht => ?_, fun ω => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
        exact ⟨(hf i (mem_toList.1 hi)).up (subset_insert ..), (hg i (mem_toList.1 hi)).up (subset_insert ..)⟩
      · rw [List.map_map]
        exact (sum_map_toList ..).symm
    · exact (k q hq).lift fun _ h _ => mem_insert_of_mem h
/-- One gate for a product. -/
theorem Known.mul (ha : Known S τ a) (hb : Known S τ b) : Makes S (τ + 1) (1, 1) fun ω => a ω * b ω :=
  (dot {()} (f := fun ω _ => a ω) (g := fun ω _ => b ω) (fun _ _ => ha) fun _ _ => hb).imp fun _ _ h => h.congr fun _ => by simp
namespace Makes
theorem later (h : Makes S τ c a) (le : τ ≤ τ') : Makes S τ' c a := h.imp fun _ _ k => k.mono le
theorem congr (h : Makes S τ c a) (e : ∀ ω, b ω = a ω) : Makes S τ c b := h.imp fun _ _ k => k.congr e
theorem add (ha : Makes S τ c a) (hb : Makes S τ c' b) : Makes S τ (c + c') fun ω => a ω + b ω :=
  (ha.and hb).imp fun _ _ h => h.1.add h.2
theorem add_known (ha : Makes S τ c a) (hb : Known S τ b) : Makes S τ c fun ω => a ω + b ω := ha.imp fun _ s h => h.add (hb.up s)
theorem known_add (ha : Known S τ a) (hb : Makes S τ c b) : Makes S τ c fun ω => a ω + b ω := hb.imp fun _ s h => (ha.up s).add h
theorem mul (ha : Makes S τ c a) (hb : Makes S τ c' b) : Makes S (τ + 1) (c + c' + (1, 1)) fun ω => a ω * b ω :=
  (ha.and hb).bind fun _ _ h => h.1.mul h.2
theorem mul_known (ha : Makes S τ c a) (hb : Known S τ b) : Makes S (τ + 1) (c + (1, 1)) fun ω => a ω * b ω :=
  ha.bind fun _ s h => h.mul (hb.up s)
end Makes

/-! ## Ripples and chains of products -/

theorem pair_succ (n : ℕ) : ((n, n) : ℕ × ℕ) + (1, 1) = (n + 1, n + 1) := rfl
/-- The carries of a ripple, one gate each. -/
theorem ripple {x y : W.Ω → ℕ → Bit} (n : ℕ) (hx : ∀ i < n, Known S (τ + i) (x · i)) (hy : ∀ i < n, Known S (τ + i) (y · i))
    (hc : Known S τ a) : Builds S (n, n) fun T => ∀ i ≤ n, Known T (τ + i) fun ω => carry (x ω) (y ω) (a ω) i := by
  induction n with
  | zero => exact .pure fun T s i hi => Nat.le_zero.1 hi ▸ hc.up s
  | succ n ih =>
    refine (((ih (fun i hi => hx i (by omega)) fun i hi => hy i (by omega)).seq fun T s h =>
      (((hx n n.lt_succ_self).up s).add (h n le_rfl)).mul (((hy n n.lt_succ_self).up s).add (h n le_rfl))).imp ?_)
    intro T _ ⟨h, k⟩ i hi
    rcases Nat.of_le_succ hi with hi | rfl
    exacts [h i hi, k.add ((h n le_rfl).mono (Nat.le_succ _))]
/-- No carry comes into a digit above the sum. -/
theorem carry_of_lt {x y i : ℕ} {c : Bit} (h : x + y + c.val < 2 ^ i) : carry (bit x) (bit y) c i = 0 := by
  have := congrFun (Proof.add_bit x y c) i
  rwa [add, Proof.bit_of_lt h, Proof.bit_of_lt (x := x) (by omega), Proof.bit_of_lt (x := y) (by omega), zero_add, zero_add] at this
/-- The digits of a sum under `2 ^ (n + 1)`, with `n` gates. -/
theorem adder {x y : W.Ω → ℕ} (n : ℕ) (hx : Skew S τ fun ω => bit (x ω)) (hy : Skew S τ fun ω => bit (y ω)) (hc : Known S τ a)
    (lt : ∀ ω, x ω + y ω + (a ω).val < 2 ^ (n + 1)) : Builds S (n, n) (Skew · τ fun ω => bit (x ω + y ω + (a ω).val)) :=
  (ripple n (fun i _ => hx i) (fun i _ => hy i) hc).imp fun T s h i => by
    refine .congr ((((hx i).up s).add ((hy i).up s)).add (b := fun ω => carry (bit (x ω)) (bit (y ω)) (a ω) i) ?_)
      fun ω => (congrFun (Proof.add_bit ..) i).symm
    by_cases hi : i ≤ n
    exacts [h i hi, .of_zero fun ω => carry_of_lt ((lt ω).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
/-- A product of `n` factors, one after the other. -/
theorem chain {f : W.Ω → ℕ → Bit} (n : ℕ) (h : ∀ i < n, Known S (τ + (i - 1)) (f · i)) :
    Makes S (τ + (n - 1)) (n - 1, n - 1) fun ω => ∏ i ∈ range n, f ω i := by
  induction n with
  | zero => exact Known.one.makes
  | succ n ih =>
    cases n with
    | zero => exact ((h 0 one_pos).congr fun _ => prod_range_one _).makes
    | succ n => exact ((ih fun i hi => h i (by omega)).mul_known (h _ (Nat.lt_succ_self _))).congr fun _ => prod_range_succ ..
/-- The bit that says that digits `a` to `a + n` agree. -/
theorem agrees {x : W.Ω → ℕ → Bit} (m n : ℕ) (h : ∀ i ≤ n, Known S (τ + (i - 2)) (x · (m + i))) :
    Makes S (τ + (n - 1)) (n - 1, n - 1) fun ω => agree (x ω) m (m + n) :=
  (chain n (f := fun ω i => 1 + x ω (m + i) + x ω (m + i + 1)) fun i hi =>
    ((h i hi.le).mono (by omega)).one_add.add ((h (i + 1) hi).mono (by omega))).congr fun ω => by
      rw [agree, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
end ExactSeeds.Prep.Gates
