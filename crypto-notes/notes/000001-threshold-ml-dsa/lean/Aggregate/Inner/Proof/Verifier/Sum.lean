import Aggregate.Inner.Statement.ProductTrees
import Aggregate.Outer.Proof.Constraints.Aff
import Aggregate.Outer.Proof.Opening.Complete
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.Sum

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees

variable {E : Type} [Field E]

def Deg (d : ℕ) (φ : E → E) : Prop := ∃ p : E[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = φ t

theorem Deg.const (d : ℕ) (a : E) : Deg d fun _ => a := ⟨C a, by simp, by simp⟩

theorem Deg.mono {d d' : ℕ} {φ : E → E} (h : Deg d φ) (hd : d ≤ d') : Deg d' φ :=
  let ⟨p, h1, h2⟩ := h; ⟨p, h1.trans hd, h2⟩

theorem Deg.congr {d : ℕ} {φ ψ : E → E} (h : Deg d φ) (e : ∀ t, φ t = ψ t) : Deg d ψ :=
  let ⟨p, h1, h2⟩ := h; ⟨p, h1, fun t => (h2 t).trans (e t)⟩

theorem Deg.add {d : ℕ} {φ ψ : E → E} (h : Deg d φ) (h' : Deg d ψ) : Deg d fun t => φ t + ψ t :=
  let ⟨p, h1, h2⟩ := h; let ⟨q, h3, h4⟩ := h'
  ⟨p + q, (natDegree_add_le _ _).trans (max_le h1 h3), fun t => by simp [h2, h4]⟩

theorem Deg.mul {d d' : ℕ} {φ ψ : E → E} (h : Deg d φ) (h' : Deg d' ψ) :
    Deg (d + d') fun t => φ t * ψ t :=
  let ⟨p, h1, h2⟩ := h; let ⟨q, h3, h4⟩ := h'
  ⟨p * q, natDegree_mul_le.trans (add_le_add h1 h3), fun t => by simp [h2, h4]⟩

theorem Deg.const_mul {d : ℕ} {φ : E → E} (a : E) (h : Deg d φ) : Deg d fun t => a * φ t := by
  simpa using (Deg.const 0 a).mul h

theorem Deg.pow (k : ℕ) : Deg k fun t : E => t ^ k := ⟨X ^ k, by simp, by simp⟩

theorem Deg.id : Deg 1 fun t : E => t := (Deg.pow 1).congr fun t => pow_one t

theorem Deg.sum {d : ℕ} {α : Type} (s : Finset α) {φ : α → E → E} (h : ∀ a ∈ s, Deg d (φ a)) :
    Deg d fun t => ∑ a ∈ s, φ a t := by
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const d (0 : E)
  | insert a s ha ih =>
    exact ((h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))).congr
      fun t => by rw [sum_insert ha]

theorem Deg.prod {α : Type} (s : Finset α) {φ : α → E → E} (h : ∀ a ∈ s, Deg 1 (φ a)) :
    Deg s.card fun t => ∏ a ∈ s, φ a t := by
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const 0 (1 : E)
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha, add_comm]
    exact ((h a (mem_insert_self _ _)).mul (ih fun b hb => h b (mem_insert_of_mem hb))).congr
      fun t => by rw [prod_insert ha]

theorem Deg.coeffs {d : ℕ} {φ : E → E} (h : Deg d φ) :
    ∃ a : ℕ → E, ∀ t, φ t = ∑ i ∈ range (d + 1), a i * t ^ i :=
  let ⟨p, h1, h2⟩ := h
  ⟨p.coeff, fun t => by rw [← h2, eval_eq_sum_range' (Nat.lt_succ_of_le h1)]⟩

theorem Deg.chance_eq [Fintype E] {d : ℕ} {φ ψ : E → E} (h : Deg d φ) (h' : Deg d ψ)
    (hne : ¬ ∀ t, φ t = ψ t) : chance {t | φ t = ψ t} ≤ (d : ℚ) / Fintype.card E := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨q, h3, h4⟩ := h'
  have h0 : p - q ≠ 0 := fun e => hne fun t => by rw [← h2, ← h4, sub_eq_zero.1 e]
  have := chance_roots (p - q) h0 ((natDegree_sub_le _ _).trans (max_le h1 h3))
  refine le_trans (chance_mono fun t ht => ?_) this
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [eval_sub, h2, h4, ht, sub_self]

def MDeg (d : ℕ) (Q : (ℕ → E) → E) : Prop := ∀ p k, Deg d fun t => Q (Function.update p k t)

theorem mdeg_of_aff {s : Set ℕ} {f : (ℕ → E) → E} (h : AffOn s f) : MDeg 1 f := fun p k =>
  let ⟨a, c, e⟩ := h.aff p k
  ((Deg.const 1 a).add (Deg.id.const_mul c)).congr fun t => (e t).symm

theorem MDeg.const (d : ℕ) (a : E) : MDeg d fun _ => a := fun _ _ => Deg.const d a

theorem MDeg.add {d : ℕ} {Q Q' : (ℕ → E) → E} (h : MDeg d Q) (h' : MDeg d Q') :
    MDeg d fun p => Q p + Q' p := fun p k => (h p k).add (h' p k)

theorem MDeg.mul {d d' : ℕ} {Q Q' : (ℕ → E) → E} (h : MDeg d Q) (h' : MDeg d' Q') :
    MDeg (d + d') fun p => Q p * Q' p := fun p k => (h p k).mul (h' p k)

theorem MDeg.const_mul {d : ℕ} {Q : (ℕ → E) → E} (a : E) (h : MDeg d Q) :
    MDeg d fun p => a * Q p := fun p k => (h p k).const_mul a

theorem MDeg.prod {α : Type} (s : Finset α) {Q : α → (ℕ → E) → E} (h : ∀ a ∈ s, MDeg 1 (Q a)) :
    MDeg s.card fun p => ∏ a ∈ s, Q a p := fun p k => Deg.prod s fun a ha => h a ha p k

theorem mdeg_three {s t u : Set ℕ} {f g h : (ℕ → E) → E} (hf : AffOn s f) (hg : AffOn t g)
    (hh : AffOn u h) (hd : ∀ k, k ∉ s ∨ k ∉ t ∨ k ∉ u) : MDeg 2 fun p => f p * g p * h p := by
  intro p k
  rcases hd k with h0 | h0 | h0
  · exact (((mdeg_of_aff hg p k).mul (mdeg_of_aff hh p k)).const_mul (f p)).congr fun r => by
      beta_reduce; rw [hf.update_of_notMem h0, mul_assoc]
  · exact (((mdeg_of_aff hf p k).mul (mdeg_of_aff hh p k)).const_mul (g p)).congr fun r => by
      beta_reduce; rw [hg.update_of_notMem h0]; ring
  · exact (((mdeg_of_aff hf p k).mul (mdeg_of_aff hg p k)).const_mul (h p)).congr fun r => by
      beta_reduce; rw [hh.update_of_notMem h0]; ring

def Reads (n : ℕ) (Q : (ℕ → E) → E) : Prop := ∀ p p', (∀ b < n, p b = p' b) → Q p = Q p'

theorem reads_of_aff {n : ℕ} {f : (ℕ → E) → E} (h : AffOn (Set.Iio n) f) : Reads n f := h.reads

def wtEq (τ : E) (b : Bool) : E := if b then τ else 1 + τ
def wtOne (_ : E) (_ : Bool) : E := 1

def wSum (wt : E → Bool → E) (Q : (ℕ → E) → E) : List ℕ → (ℕ → E) → E
  | [], p => Q p
  | k :: ks, p => wt (p k) false * wSum wt Q ks (Function.update p k 0) +
      wt (p k) true * wSum wt Q ks (Function.update p k 1)

variable {wt : E → Bool → E} {Q : (ℕ → E) → E} {d : ℕ}

theorem wSum_deg (hQ : MDeg d Q) {k : ℕ} : ∀ {ks : List ℕ}, k ∉ ks → ∀ p,
    Deg d fun t => wSum wt Q ks (Function.update p k t)
  | [], _, p => hQ p k
  | j :: ks, h, p => by
    have hj : j ≠ k := fun e => h (by simp [e])
    have hk : k ∉ ks := fun e => h (by simp [e])
    refine (((wSum_deg hQ hk (Function.update p j 0)).const_mul (wt (p j) false)).add
      ((wSum_deg hQ hk (Function.update p j 1)).const_mul (wt (p j) true))).congr fun t => ?_
    simp only [wSum, Function.update_of_ne hj, Function.update_comm hj]

theorem wSum_perm {ks ks' : List ℕ} (h : ks.Perm ks') : ks.Nodup → ∀ p,
    wSum wt Q ks p = wSum wt Q ks' p := by
  induction h with
  | nil => intros; rfl
  | cons k _ ih => intro hn p; simp only [wSum, ih (List.nodup_cons.1 hn).2]
  | swap a b l =>
    intro hn p
    have hab : b ≠ a := fun e => by simp [e] at hn
    simp only [wSum, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_comm hab]
    ring
  | trans h1 _ ih1 ih2 => intro hn p; rw [ih1 hn, ih2 (h1.nodup_iff.1 hn)]

theorem wSum_desc : ∀ (n : ℕ) (p : ℕ → E), wSum wt Q (List.range n).reverse p =
    ∑ x ∈ range (2 ^ n), (∏ b ∈ range n, wt (p b) (x.testBit b)) * Q (Sys.mixPt n x p)
  | 0, p => by simp [wSum, mixPt_zero]
  | n + 1, p => by
    have hp : ∀ (r : E) (x : ℕ), ∏ b ∈ range n, wt (Function.update p n r b) (x.testBit b) =
        ∏ b ∈ range n, wt (p b) (x.testBit b) := fun r x =>
      prod_congr rfl fun b hb => by rw [Function.update_of_ne (mem_range.1 hb).ne]
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, wSum,
      wSum_desc n, wSum_desc n, sum_pow_succ, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.1 hx
    have h2 : ∏ b ∈ range n, wt (p b) ((2 ^ n + x).testBit b) =
        ∏ b ∈ range n, wt (p b) (x.testBit b) :=
      prod_congr rfl fun b hb => by rw [testBit_add_lt x (mem_range.1 hb)]
    rw [hp, hp, prod_range_succ, prod_range_succ, h2, testBit_low hx', testBit_high hx',
      mixPt_low hx', mixPt_high hx', mixPt_update, mixPt_update]
    ring

theorem wSum_cube {n : ℕ} {ks : List ℕ} (h : ks.Perm (List.range n)) (hQ : Reads n Q) (p : ℕ → E) :
    wSum wt Q ks p =
      ∑ x ∈ range (2 ^ n), (∏ b ∈ range n, wt (p b) (x.testBit b)) * Q (bitsOf x) := by
  rw [wSum_perm (h.trans (List.reverse_perm _).symm) (h.nodup_iff.2 List.nodup_range), wSum_desc]
  refine sum_congr rfl fun x _ => ?_
  rw [hQ (Sys.mixPt n x p) (bitsOf x) fun b hb => by simp [Sys.mixPt, hb]]

theorem wSum_eq {n : ℕ} {ks : List ℕ} (h : ks.Perm (List.range n)) (hQ : Reads n Q) (p : ℕ → E) :
    wSum wtEq Q ks p = ∑ x ∈ range (2 ^ n), eqv n p x * Q (bitsOf x) := wSum_cube h hQ p

theorem wSum_one {n : ℕ} {ks : List ℕ} (h : ks.Perm (List.range n)) (hQ : Reads n Q) (p : ℕ → E) :
    wSum wtOne Q ks p = ∑ x ∈ range (2 ^ n), Q (bitsOf x) := by
  rw [wSum_cube h hQ]; simp [wtOne]

theorem eqv_add {a l : ℕ} (hl : l < 2 ^ a) (b h : ℕ) (P : ℕ → E) :
    eqv (a + b) P (2 ^ a * h + l) = eqv a P l * eqv b (fun k => P (a + k)) h := by
  unfold eqv
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun k hk => by
      rw [Nat.testBit_two_pow_mul_add _ hl, if_pos (mem_range.1 hk)]
  · exact prod_congr rfl fun k _ => by
      rw [Nat.testBit_two_pow_mul_add _ hl, if_neg (show ¬ a + k < a by omega),
        Nat.add_sub_cancel_left]

theorem sum_pow_add {V : Type} [AddCommMonoid V] (a b : ℕ) (F : ℕ → V) :
    ∑ x ∈ range (2 ^ (a + b)), F x = ∑ h ∈ range (2 ^ b), ∑ l ∈ range (2 ^ a), F (2 ^ a * h + l) := by
  rw [pow_add, sum_mul_range]

theorem sum_eqv_add (a b : ℕ) (P : ℕ → E) (F : ℕ → E) :
    ∑ x ∈ range (2 ^ (a + b)), eqv (a + b) P x * F x = ∑ h ∈ range (2 ^ b), ∑ l ∈ range (2 ^ a),
      eqv a P l * eqv b (fun k => P (a + k)) h * F (2 ^ a * h + l) := by
  rw [sum_pow_add]
  exact sum_congr rfl fun h _ => sum_congr rfl fun l hl => by rw [eqv_add (mem_range.1 hl)]

theorem bitsOf_add {a l : ℕ} (hl : l < 2 ^ a) (h k : ℕ) :
    (bitsOf (2 ^ a * h + l) k : E) = if k < a then bitsOf l k else bitsOf h (k - a) := by
  unfold bitsOf
  rw [Nat.testBit_two_pow_mul_add _ hl]
  split_ifs <;> simp_all

def pick (n : ℕ) (σ : ℕ → ℕ) (y : ℕ) : ℕ := Nat.ofBits fun k : Fin n => y.testBit (σ k)

theorem pick_lt (n : ℕ) (σ : ℕ → ℕ) (y : ℕ) : pick n σ y < 2 ^ n := Nat.ofBits_lt_two_pow _

theorem testBit_pick {n k : ℕ} (hk : k < n) (σ : ℕ → ℕ) (y : ℕ) :
    (pick n σ y).testBit k = y.testBit (σ k) := Nat.testBit_ofBits_lt _ _ hk

theorem eq_of_bits {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ k < n, x.testBit k = y.testBit k) : x = y :=
  Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < n
    · exact h k hk
    · have : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem pick_congr {n : ℕ} {σ σ' : ℕ → ℕ} (h : ∀ k < n, σ k = σ' k) (y : ℕ) :
    pick n σ y = pick n σ' y :=
  eq_of_bits (pick_lt _ _ _) (pick_lt _ _ _) fun k hk => by
    rw [testBit_pick hk, testBit_pick hk, h k hk]

theorem pick_add (a b : ℕ) (σ : ℕ → ℕ) (y : ℕ) :
    pick (a + b) σ y = 2 ^ a * pick b (fun k => σ (a + k)) y + pick a σ y := by
  have h1 := pick_lt a σ y
  have h2 := pick_lt b (fun k => σ (a + k)) y
  refine eq_of_bits (pick_lt _ _ _) (by rw [pow_add]; nlinarith) fun k hk => ?_
  rw [testBit_pick hk, Nat.testBit_two_pow_mul_add _ h1]
  split_ifs with h
  · rw [testBit_pick h]
  · rw [testBit_pick (by omega), show a + (k - a) = k by omega]

theorem bitsOf_pick {n k : ℕ} (hk : k < n) (σ : ℕ → ℕ) (y : ℕ) :
    (bitsOf (pick n σ y) k : E) = bitsOf y (σ k) := by
  unfold bitsOf; rw [testBit_pick hk]

def Inv (n : ℕ) (σ τ : ℕ → ℕ) : Prop :=
  (∀ k < n, σ k < n ∧ τ (σ k) = k) ∧ ∀ k < n, τ k < n ∧ σ (τ k) = k

theorem Inv.symm {n : ℕ} {σ τ : ℕ → ℕ} (h : Inv n σ τ) : Inv n τ σ := ⟨h.2, h.1⟩

theorem pick_pick {n y : ℕ} {σ τ : ℕ → ℕ} (h : Inv n σ τ) (hy : y < 2 ^ n) :
    pick n τ (pick n σ y) = y :=
  eq_of_bits (pick_lt _ _ _) hy fun k hk => by
    rw [testBit_pick hk, testBit_pick (h.2 k hk).1, (h.2 k hk).2]

theorem sum_pick {V : Type} [AddCommMonoid V] {n : ℕ} {σ τ : ℕ → ℕ} (h : Inv n σ τ) (F : ℕ → V) :
    ∑ y ∈ range (2 ^ n), F (pick n σ y) = ∑ x ∈ range (2 ^ n), F x :=
  sum_nbij' (pick n σ) (pick n τ) (fun _ _ => mem_range.2 (pick_lt _ _ _))
    (fun _ _ => mem_range.2 (pick_lt _ _ _)) (fun _ hy => pick_pick h (mem_range.1 hy))
    (fun _ hy => pick_pick h.symm (mem_range.1 hy)) fun _ _ => rfl

theorem eqv_pick {n : ℕ} {σ τ : ℕ → ℕ} (h : Inv n σ τ) (P : ℕ → E) (y : ℕ) :
    eqv n (fun k => P (σ k)) (pick n σ y) = eqv n P y := by
  unfold eqv
  refine prod_nbij' σ τ (fun k hk => mem_range.2 (h.1 k (mem_range.1 hk)).1)
    (fun k hk => mem_range.2 (h.2 k (mem_range.1 hk)).1) (fun k hk => (h.1 k (mem_range.1 hk)).2)
    (fun k hk => (h.2 k (mem_range.1 hk)).2) fun k hk => by rw [testBit_pick (mem_range.1 hk)]

theorem affOn_comp {n : ℕ} {f : (ℕ → E) → E} (hf : AffOn (Set.Iio n) f) (σ : ℕ → ℕ) (s : Set ℕ)
    (hs : ∀ k < n, σ k ∈ s) (hσ : ∀ k < n, ∀ k' < n, σ k = σ k' → k = k') :
    AffOn s fun p => f fun k => p (σ k) := by
  refine ⟨fun p b => ?_, fun p p' h => hf.reads _ _ fun b hb => h _ (hs b hb)⟩
  by_cases hb : ∃ k < n, σ k = b
  · obtain ⟨k, hk, rfl⟩ := hb
    obtain ⟨a, c, h⟩ := hf.aff (fun k => p (σ k)) k
    refine ⟨a, c, fun r => ?_⟩
    rw [← h]
    refine hf.reads _ _ fun j hj => ?_
    by_cases e : j = k
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne fun e' => e (hσ j hj k hk e')]
  · refine ⟨f (fun k => p (σ k)), 0, fun r => ?_⟩
    rw [zero_mul, add_zero]
    exact hf.reads _ _ fun j hj => Function.update_of_ne (fun e => hb ⟨j, hj, e⟩) _ _

theorem aff_mul {s t u : Set ℕ} {f g : (ℕ → E) → E} (hf : AffOn s f) (hg : AffOn t g)
    (hd : ∀ k, k ∈ s → k ∉ t) (hs : ∀ k ∈ s, k ∈ u) (ht : ∀ k ∈ t, k ∈ u) :
    AffOn u fun p => f p * g p :=
  (hf.mul hg (Set.disjoint_left.2 hd)).mono fun k hk => hk.elim (hs k) (ht k)

theorem aff_ext1 (n : ℕ) (T : ℕ → E) :
    AffOn (Set.Iio n) fun p => ∑ x ∈ range (2 ^ n), eqv n p x * T x :=
  AffOn.sum _ fun x _ => (AffOn.eqv n x).mul_const _

theorem ext2_eq (nr np : ℕ) (T : ℕ → ℕ → E) (p : ℕ → E) : ext2 nr np T p =
    ∑ x ∈ range (2 ^ (nr + np)), eqv (nr + np) p x * T (x % 2 ^ nr) (x / 2 ^ nr) := by
  rw [sum_eqv_add, ext2, sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun l hl => ?_
  have hl' := mem_range.1 hl
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl', Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hl',
    add_zero]

theorem aff_ext2 (nr np : ℕ) (T : ℕ → ℕ → E) : AffOn (Set.Iio (nr + np)) (ext2 nr np T) := by
  have := aff_ext1 (nr + np) fun x => T (x % 2 ^ nr) (x / 2 ^ nr)
  simpa only [← ext2_eq] using this

section Two
variable [CharP E 2]

theorem sum_eqv_of_bits {n x : ℕ} (hx : x < 2 ^ n) {P : ℕ → E} (h : ∀ k < n, P k = bitsOf x k)
    (F : ℕ → E) : ∑ y ∈ range (2 ^ n), eqv n P y * F y = F x := by
  rw [← sum_eqv_bits hx F]
  exact sum_congr rfl fun y _ => by rw [eqv_congr h]

theorem sum_eqv_pick (n : ℕ) (σ : ℕ → ℕ) (y : ℕ) {P : ℕ → E} (h : ∀ k < n, P k = bitsOf y (σ k))
    (F : ℕ → E) : ∑ x ∈ range (2 ^ n), eqv n P x * F x = F (pick n σ y) :=
  sum_eqv_of_bits (pick_lt _ _ _) (fun k hk => by rw [h k hk, bitsOf_pick hk]) F

theorem ext2_pick (nr np : ℕ) (σ : ℕ → ℕ) (y : ℕ) {P : ℕ → E}
    (h : ∀ k < nr + np, P k = bitsOf y (σ k)) (T : ℕ → ℕ → E) :
    ext2 nr np T P = T (pick nr σ y) (pick np (fun k => σ (nr + k)) y) := by
  have h1 := pick_lt nr σ y
  rw [ext2_eq, sum_eqv_pick _ σ y h, pick_add, Nat.mul_add_mod, Nat.mod_eq_of_lt h1,
    Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h1, add_zero]

theorem aff_ext {n : ℕ} {f g : (ℕ → E) → E} (hf : AffOn (Set.Iio n) f) (hg : AffOn (Set.Iio n) g)
    (h : ∀ y < 2 ^ n, f (bitsOf y) = g (bitsOf y)) (p : ℕ → E) : f p = g p := by
  rw [hf.extends p, hg.extends p]
  exact sum_congr rfl fun y hy => by rw [h y (mem_range.1 hy)]

theorem sum_eqv_one (n : ℕ) (p : ℕ → E) : ∑ x ∈ range (2 ^ n), eqv n p x = 1 := by
  simpa using ((AffOn.const (Set.Iio n) (1 : E)).extends p).symm

end Two

variable [Fintype E]

def RSound (d : ℕ) (wt : E → Bool → E) (round : E → E → Prot (E × E)) : Prop :=
  ∀ τ c φ (κ : ℚ), Deg d φ → (d : ℚ) / Fintype.card E ≤ κ →
    c ≠ wt τ false * φ 0 + wt τ true * φ 1 →
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = φ o.2) (round τ c)

def RLive (d : ℕ) (wt : E → Bool → E) (round : E → E → Prot (E × E)) : Prop :=
  ∀ τ c φ (δ : ℚ) (G : Set E), Deg d φ → 0 ≤ δ → δ < chance G →
    c = wt τ false * φ 0 + wt τ true * φ 1 →
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = φ o.2 ∧ o.2 ∈ G) (round τ c)

theorem rsound_of {M : Type} (g : E → E → M → E → E) (hd : ∀ τ c m, Deg d (g τ c m))
    (hc : ∀ τ c m, wt τ false * g τ c m 0 + wt τ true * g τ c m 1 = c) :
    RSound d wt fun τ c => send M fun m => draw E fun y => ret (g τ c m y, y) := by
  intro τ c φ κ hφ hκ hne m
  refine doomed_draw_of {y | g τ c m y = φ y} (((hd τ c m).chance_eq hφ fun e => hne ?_).trans hκ)
    fun y hy => hy
  rw [← e, ← e, hc]

theorem rlive_of {M : Type} (g : E → E → M → E → E)
    (h : ∀ τ c φ, Deg d φ → c = wt τ false * φ 0 + wt τ true * φ 1 → ∃ m, ∀ y, g τ c m y = φ y) :
    RLive d wt fun τ c => send M fun m => draw E fun y => ret (g τ c m y, y) := by
  intro τ c φ δ G hφ h0 hG hc
  obtain ⟨m, hm⟩ := h τ c φ hφ hc
  exact nd_send m (nd_draw G h0 hG fun y hy hn => hn ⟨hm y, hy⟩)

theorem over_sound {round : E → E → Prot (E × E)} (hr : RSound d wt round) (hQ : MDeg d Q) {κ : ℚ}
    (hκ : (d : ℚ) / Fintype.card E ≤ κ) : ∀ {ks : List ℕ}, ks.Nodup → ∀ st : E × (ℕ → E),
    st.1 ≠ wSum wt Q ks st.2 →
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = Q o.2) (overCoords round ks st)
  | [], _, _, h => h
  | _ :: _, hn, st, h =>
    Doomed.bind (fun _ ho => over_sound hr hQ hκ (List.nodup_cons.1 hn).2 _ ho)
      (hr _ _ _ κ (wSum_deg hQ (List.nodup_cons.1 hn).1 st.2) hκ h)

theorem over_live {round : E → E → Prot (E × E)} (hr : RLive d wt round) (hQ : MDeg d Q) {δ : ℚ}
    (h0 : 0 ≤ δ) (G : ℕ → Set E) (hG : ∀ k, δ < chance (G k)) : ∀ {ks : List ℕ}, ks.Nodup →
    ∀ st : E × (ℕ → E), st.1 = wSum wt Q ks st.2 →
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = Q o.2 ∧ (∀ k ∈ ks, o.2 k ∈ G k) ∧
      ∀ k ∉ ks, o.2 k = st.2 k) (overCoords round ks st)
  | [], _, _, h => fun hn => hn ⟨h, by simp, by simp⟩
  | k :: ks, hn, st, h => by
    have hk := (List.nodup_cons.1 hn).1
    refine nd_bind (fun o ho hd => ?_)
      (hr _ _ _ δ (G k) (wSum_deg hQ hk st.2) h0 (hG k) h)
    refine over_live hr hQ h0 G hG (List.nodup_cons.1 hn).2 (o.1, Function.update st.2 k o.2) ho.1
      (hd.mono le_rfl fun s hs => ⟨hs.1, fun j hj => ?_, fun j hj => ?_⟩)
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [hs.2.2 j hk]; simpa using ho.2
      · exact hs.2.1 j hj
    · have h1 : j ≠ k := fun e => hj (by simp [e])
      rw [hs.2.2 j fun e => hj (by simp [e])]
      simp [Function.update_of_ne h1]

theorem over_live' {round : E → E → Prot (E × E)} (hr : RLive d wt round) (hQ : MDeg d Q) {δ : ℚ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) {ks : List ℕ} (hn : ks.Nodup) (st : E × (ℕ → E))
    (h : st.1 = wSum wt Q ks st.2) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = Q o.2) (overCoords round ks st) := fun hd =>
  over_live hr hQ h0 (fun _ => Set.univ) (fun _ => by rwa [chance_univ]) hn st h
    (hd.mono le_rfl fun _ hs => hs.1)

variable [CharP E 2]

theorem two0 : (2 : E) = 0 := CharTwo.two_eq_zero

theorem eq_sound (d : ℕ) : RSound d wtEq (eqRound (E := E) d) := by
  refine rsound_of (fun τ c (m : Fin d → E) y => c + τ * ∑ i, m i + ∑ i, m i * y ^ ((i : ℕ) + 1))
    (fun τ c m => (Deg.const d _).add (Deg.sum _ fun i _ =>
      ((Deg.pow _).const_mul _).mono i.2)) fun τ c m => ?_
  simp only [wtEq, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, one_pow, mul_one]
  simp only [Bool.false_eq_true, if_false, if_true]
  linear_combination (τ * c + τ * ∑ i, m i + τ ^ 2 * ∑ i, m i) * two0 (E := E)

theorem eq_live (d : ℕ) : RLive d wtEq (eqRound (E := E) d) := by
  refine rlive_of (fun τ c (m : Fin d → E) y => c + τ * ∑ i, m i + ∑ i, m i * y ^ ((i : ℕ) + 1))
    fun τ c φ hφ hc => ?_
  obtain ⟨a, ha⟩ := hφ.coeffs
  have hs : ∀ t, φ t = a 0 + ∑ i : Fin d, a (i + 1) * t ^ ((i : ℕ) + 1) := fun t => by
    rw [ha, sum_range_succ', Fin.sum_univ_eq_sum_range (fun i => a (i + 1) * t ^ (i + 1))]; ring
  refine ⟨fun i => a (i + 1), fun y => ?_⟩
  rw [hc, hs y, hs 0, hs 1]
  simp only [wtEq, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, one_pow, mul_one]
  simp only [Bool.false_eq_true, if_false, if_true]
  linear_combination (τ * a 0 + τ * ∑ i : Fin d, a (i + 1)) * two0 (E := E)

theorem deg_two {a b c : E} : Deg 2 fun y => a + y * (b + y * c) :=
  ((Deg.const 2 a).add (((Deg.id.const_mul b).mono one_le_two).add
    ((Deg.pow 2).const_mul c))).congr fun t => by ring

theorem coeffs_two {φ : E → E} (h : Deg 2 φ) : ∃ a b c, ∀ t, φ t = a + b * t + c * t ^ 2 :=
  let ⟨a, ha⟩ := h.coeffs
  ⟨a 0, a 1, a 2, fun t => by rw [ha]; simp [sum_range_succ]⟩

theorem plain_sound : RSound 2 wtOne fun (_ : E) => plainRound :=
  rsound_of (fun _ c (m : E × E) y => m.1 + y * (c + m.2 + y * m.2)) (fun _ _ _ => deg_two)
    fun _ c m => by simp only [wtOne]; linear_combination (m.1 + m.2) * two0 (E := E)

theorem plain_live : RLive 2 wtOne fun (_ : E) => plainRound := by
  refine rlive_of (fun _ c (m : E × E) y => m.1 + y * (c + m.2 + y * m.2)) fun _ c φ hφ hc => ?_
  obtain ⟨a0, a1, a2, h⟩ := coeffs_two hφ
  refine ⟨(a0, a2), fun y => ?_⟩
  rw [hc, h y, h 0, h 1]; simp only [wtOne]
  linear_combination (y * a0 + y * a2) * two0 (E := E)

theorem diff_sound : RSound 2 wtEq (eqRoundDiff (E := E)) :=
  rsound_of (fun τ c (m : E × E) y => c + τ * m.1 + y * (m.1 + m.2 + y * m.2)) (fun _ _ _ => deg_two)
    fun τ c m => by
      simp only [wtEq, Bool.false_eq_true, if_false, if_true]
      linear_combination (τ * c + τ * m.1 + τ ^ 2 * m.1 + τ * m.2) * two0 (E := E)

theorem diff_live : RLive 2 wtEq (eqRoundDiff (E := E)) := by
  refine rlive_of (fun τ c (m : E × E) y => c + τ * m.1 + y * (m.1 + m.2 + y * m.2))
    fun τ c φ hφ hc => ?_
  obtain ⟨a0, a1, a2, h⟩ := coeffs_two hφ
  refine ⟨(a1 + a2, a2), fun y => ?_⟩
  rw [hc, h y, h 0, h 1]; simp only [wtEq, Bool.false_eq_true, if_false, if_true]
  linear_combination (τ * a0 + τ * a1 + τ * a2 + y * a2) * two0 (E := E)

theorem poly_sound {d : ℕ} (hd : 1 ≤ d) : RSound d wtOne fun (_ : E) => polyRound d := by
  refine rsound_of (fun _ c (m : E × (Fin (d - 1) → E)) y =>
      m.1 + (c + ∑ i, m.2 i) * y + ∑ i, m.2 i * y ^ ((i : ℕ) + 2))
    (fun _ c m => ((Deg.const d _).add ((Deg.id.const_mul _).mono hd)).add (Deg.sum _ fun i _ =>
      ((Deg.pow _).const_mul _).mono (by have := i.2; omega))) fun _ c m => ?_
  simp only [wtOne, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, one_pow, mul_one]
  linear_combination (m.1 + ∑ i, m.2 i) * two0 (E := E)

theorem poly_live {d : ℕ} (hd : 1 ≤ d) : RLive d wtOne fun (_ : E) => polyRound d := by
  refine rlive_of (fun _ c (m : E × (Fin (d - 1) → E)) y =>
      m.1 + (c + ∑ i, m.2 i) * y + ∑ i, m.2 i * y ^ ((i : ℕ) + 2)) fun _ c φ hφ hc => ?_
  obtain ⟨a, ha⟩ := hφ.coeffs
  have hs : ∀ t, φ t = a 0 + a 1 * t + ∑ i : Fin (d - 1), a (i + 2) * t ^ ((i : ℕ) + 2) := fun t => by
    rw [ha, show d + 1 = d - 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ',
      Fin.sum_univ_eq_sum_range (fun i => a (i + 2) * t ^ (i + 2))]; ring
  refine ⟨(a 0, fun i => a (i + 2)), fun y => ?_⟩
  rw [hc, hs y, hs 0, hs 1]
  simp only [wtOne, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, one_pow, mul_one]
  linear_combination (y * a 0 + y * ∑ i : Fin (d - 1), a (i + 2)) * two0 (E := E)

end Aggregate.Iop.Inner.Sum
