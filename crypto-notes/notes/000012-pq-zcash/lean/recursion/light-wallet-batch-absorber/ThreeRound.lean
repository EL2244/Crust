import Mathlib
import OneForkExtraction
import ColumnPolynomialFit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open Finset Classical

noncomputable section
namespace ThreeRoundLeaf
open ColumnLeafSteps OneForkExtraction Polynomial

def uni (α : Type) [Fintype α] : α → ℝ := fun _ => 1 / Fintype.card α
lemma Pr_uni {α : Type} [Fintype α] (p : α → Prop) : Pr (uni α) p = frac p := by
  unfold Pr frac uni
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
lemma frac_prod {α β : Type} [Fintype α] [Fintype β] (p : α → Prop) (q : β → Prop) :
    frac (fun c : α × β => p c.1 ∧ q c.2) = frac p * frac q := by
  unfold frac
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, Fintype.card_prod, ← card_product]
  congr 3
  ext c; simp
lemma frac_true {α : Type} [Fintype α] [Nonempty α] : frac (fun _ : α => True) = 1 := by
  unfold frac; simp
lemma frac_false {α : Type} [Fintype α] (p : α → Prop) (h : ∀ x, ¬ p x) : frac p = 0 := by
  unfold frac; simp [h]
lemma frac_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (p : α → Prop) :
    frac (fun c : α × β => p c.1) = frac p := by
  simpa [frac_true] using frac_prod p (fun _ : β => True)
lemma frac_snd {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (q : β → Prop) :
    frac (fun c : α × β => q c.2) = frac q := by
  simpa [frac_true] using frac_prod (fun _ : α => True) q

lemma le_mid {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty γ]
    (p : α × β × γ → Prop) (q : β → Prop) (h : ∀ c, p c → q c.2.1) : frac p ≤ frac q :=
  (frac_mono _ _ h).trans ((frac_snd (fun u : β × γ => q u.1)).trans (frac_fst q)).le
lemma le_last {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β]
    (p : α × β × γ → Prop) (q : γ → Prop) (h : ∀ c, p c → q c.2.2) : frac p ≤ frac q :=
  (frac_mono _ _ h).trans ((frac_snd (fun u : β × γ => q u.2)).trans (frac_snd q)).le

/-- symbols: erased, a committed column, the test message U with the prover's rule γ for the inner rounds, the opening y -/
inductive Sy (F ρ η Γ : Type) [Field F]
  | er | col (c : ρ → F) (m : η → F) | tst (U : η → F[X]) (γ : Γ) | opn (y : F[X])
instance {F ρ η Γ : Type} [Field F] : Inhabited (Sy F ρ η Γ) := ⟨.er⟩

/-- The parameters, and the inner rounds as one step. The coin θ holds all their challenges, and γ is the rule by which the
prover answers them. Together they name weights om and a test chk on the opened row. For rows W that are no witness,
the true row om W passes with probability at most e2, whatever the rule. -/
structure ColumnLeafIOP (F ρ X Θ Γ : Type) [Field F] [Fintype ρ] [Fintype Θ] where
  d : ℕ
  a0 : ℕ
  t : ℕ
  g : ℕ
  ha : d ≤ a0
  Pall : Finset F
  t0 : 0 < t
  tM : t ≤ Pall.card
  shape : Finset F → Prop
  Rel : X → (ρ → F[X]) → Prop
  om : X → Γ → Θ → ρ → F
  chk : X → Γ → Θ → F[X] → Prop
  e2 : ℝ
  he2 : 0 ≤ e2
  inner : ∀ x W γ, (∀ r, (W r).natDegree ≤ d) → ¬ Rel x W →
    frac (fun θ => chk x γ θ (∑ r, om x γ θ r • W r)) ≤ e2

namespace ColumnLeafIOP
variable {F ρ X Θ Γ : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype Θ] [Nonempty Θ]
  (H : ColumnLeafIOP F ρ X Θ Γ) (η : Type) [Fintype η]

/-- one coin type; round 1 reads R, round 2 θ, round 3 (Q, ground bits) -/
abbrev Coin := (η → ρ → F) × Θ × (H.Pall.powersetCard H.t × (Fin H.g → Bool))
instance : Nonempty (H.Pall.powersetCard H.t) := (powersetCard_nonempty.2 H.tM).to_subtype
instance neC : Nonempty (H.Coin η) := inferInstance
instance neC2 : Nonempty (H.Coin η × H.Coin η) := (H.neC η).elim fun c => ⟨(c, c)⟩
instance neC3 : Nonempty (H.Coin η × H.Coin η × H.Coin η) := (H.neC η).elim fun c => ⟨(c, c, c)⟩
abbrev Str (F ρ η Γ : Type) [Field F] := Option F → Sy F ρ η Γ
variable {η}
def P (a : Str F ρ η Γ) : Finset F := H.Pall.filter fun x => ∃ c m, a (some x) = .col c m
def sh (a : Str F ρ η Γ) (r : ρ) (x : F) : F := match a (some x) with | .col c _ => c r | _ => 0
def mu (a : Str F ρ η Γ) (h : η) (x : F) : F := match a (some x) with | .col _ m => m h | _ => 0
def E' (a : Str F ρ η Γ) (c : H.Coin η) : Sy F ρ η Γ → Option (ρ → F[X])
  | .tst U _ => if (∀ h, (U h).natDegree ≤ H.d) ∧ H.a0 < (agr (H.P a) (sh a) (mu a) c.1 U).card
      then some (Ext (H.P a) (sh a) (mu a) c.1 U) else none
  | _ => none
/-- E(Pi_1, rho_1, Pi_2): interpolate on A; gives up if |A| ≤ a0 or U is malformed -/
def E (a : Str F ρ η Γ) (c : H.Coin η) (b : Str F ρ η Γ) : Option (ρ → F[X]) := H.E' a c (b none)
def Wit (x : X) (u : Option (ρ → F[X])) : Prop :=
  ∃ W, u = some W ∧ (∀ r, (W r).natDegree ≤ H.d) ∧ H.Rel x W
def al1 (p : Str F ρ η Γ × H.Coin η) : Prop := Alive H.d H.a0 (H.P p.1) (sh p.1) (mu p.1) p.2.1
def al2 (x : X) (p q : Str F ρ η Γ × H.Coin η) : Prop :=
  H.al1 p ∨ ∃ W U γ, q.1 none = .tst U γ ∧ H.E p.1 p.2 q.1 = some W ∧
    H.chk x γ q.2.2.1 (∑ r, H.om x γ q.2.2.1 r • W r)
/-- the verifier -/
def V (x : X) (p q s : Str F ρ η Γ × H.Coin η) : Prop :=
  ∃ U γ y, q.1 none = .tst U γ ∧ s.1 none = .opn y ∧ (∀ h, (U h).natDegree ≤ H.d) ∧ y.natDegree ≤ H.d ∧
    H.chk x γ q.2.2.1 y ∧
    (Acc (H.P p.1) (sh p.1) (mu p.1) p.2.1 U (H.om x γ q.2.2.1) y s.2.2.2.1 ∧ H.shape s.2.2.2.1 ∧
      s.2.2.2.2 = fun _ => false)
def alive (x : X) : List (Str F ρ η Γ × H.Coin η) → Prop
  | [p] => H.al1 p
  | [p, q] => H.al2 x p q
  | [p, q, s] => H.V x p q s
  | _ => False
def eps (η : Type) [Fintype η] : ℕ → ℝ
  | 0 => H.Pall.card.choose (H.d+2) / (Fintype.card F : ℝ) ^ Fintype.card η
      / (max H.a0 (H.d+1)).choose (H.d+1)
  | 1 => H.e2
  | _ => (H.a0.choose H.t : ℝ) / H.Pall.card.choose H.t / 2 ^ H.g

/-- V rejects on reading an erased symbol -/
theorem V_erased (x : X) (p q s : Str F ρ η Γ × H.Coin η) (z : F) (hz : z ∈ s.2.2.2.1.1)
    (he : p.1 (some z) = .er) : ¬ H.V x p q s := by
  rintro ⟨U, γ, y, -, -, -, -, -, h, -⟩
  obtain ⟨c, m, h⟩ := (mf.mp (h z hz).1).2
  rw [he] at h; cases h

/-- V reads Pi_1 on Q only -/
theorem V_local (x : X) (a a' b b' e e' : Str F ρ η Γ) (c1 c2 c3 : H.Coin η)
    (h1 : ∀ z ∈ c3.2.2.1.1, a' (some z) = a (some z)) (h2 : b' none = b none) (h3 : e' none = e none)
    (h : H.V x (a, c1) (b, c2) (e, c3)) : H.V x (a', c1) (b', c2) (e', c3) := by
  obtain ⟨U, γ, y, k1, k2, k3, k4, k5, k6, k7⟩ := h
  refine ⟨U, γ, y, h2.trans k1, h3.trans k2, k3, k4, k5, fun z hz => ?_, k7⟩
  have := k6 z hz
  have e1 := h1 z hz
  simp only [P, mf, ColumnLeafSteps.fold, sh, mu, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, e1] at this ⊢
  exact this

theorem round1 (a : Str F ρ η Γ) : frac (fun c => H.al1 (a, c)) ≤ H.eps η 0 := by
  refine (frac_fst (Alive H.d H.a0 (H.P a) (sh a) (mu a))).le.trans
    ((le_of_eq ?_).trans ((column_test_eps1 H.d H.a0 (H.P a) (sh a) (mu a)).trans ?_))
  · congr
  · have : ((H.P a).card.choose (H.d+2) : ℝ) ≤ H.Pall.card.choose (H.d+2) := by
      exact_mod_cast Nat.choose_le_choose _ (card_le_card (filter_subset _ _))
    simp only [eps]; gcongr

lemma E_some {a : Str F ρ η Γ} {c b W} (h : H.E a c b = some W) : ∃ U γ, b none = .tst U γ ∧
    (∀ h, (U h).natDegree ≤ H.d) ∧ H.a0 < (agr (H.P a) (sh a) (mu a) c.1 U).card ∧
    W = Ext (H.P a) (sh a) (mu a) c.1 U := by
  unfold E at h
  cases hb : b none with
  | tst U γ =>
    rw [hb] at h; simp only [E'] at h
    split_ifs at h with k
    exact ⟨U, γ, rfl, k.1, k.2, (Option.some.inj h).symm⟩
  | _ => rw [hb] at h; simp [E'] at h

theorem round2 (x : X) (p : Str F ρ η Γ × H.Coin η) (b : Str F ρ η Γ) (hw : ¬ H.Wit x (H.E p.1 p.2 b))
    (hd : ¬ H.al1 p) : frac (fun c => H.al2 x p (b, c)) ≤ H.eps η 1 := by
  cases hE : H.E p.1 p.2 b with
  | none =>
    rw [frac_false]; exact H.he2
    rintro c (h | ⟨W, _, _, -, h, -⟩)
    · exact hd h
    · rw [hE] at h; cases h
  | some W =>
    obtain ⟨U, γ, k0, k1, k2, k3⟩ := H.E_some hE
    have hW : ∀ r, (W r).natDegree ≤ H.d := fun r =>
      k3 ▸ (column_test_ext H.d H.a0 H.ha _ _ _ _ hd U k1 k2 r).1
    refine le_trans ?_ (H.inner x W γ hW fun h => hw ⟨W, hE, hW, h⟩)
    refine le_mid _ _ ?_
    rintro c (h | ⟨W', U', γ', j, h, k⟩)
    · exact absurd h hd
    · rw [hE] at h; cases h
      have j' : Sy.tst U γ = (Sy.tst U' γ' : Sy F ρ η Γ) := k0.symm.trans j
      cases j'; exact k

theorem round3 (x : X) (p q : Str F ρ η Γ × H.Coin η) (e : Str F ρ η Γ) (hd : ¬ H.al2 x p q) :
    frac (fun c => H.V x p q (e, c)) ≤ H.eps η 2 := by
  by_cases hx : ∃ c, H.V x p q (e, c)
  swap
  · rw [frac_false _ (not_exists.mp hx)]; simp only [eps]; positivity
  obtain ⟨c0, U, γ, y, k1, k2, k3, k4, k5, -⟩ := hx
  have hf : (agr (H.P p.1) (sh p.1) (mu p.1) p.2.1 U).card ≤ H.a0 ∨
      y ≠ ∑ r, H.om x γ q.2.2.1 r • Ext (H.P p.1) (sh p.1) (mu p.1) p.2.1 U r := by
    by_contra hc
    push Not at hc
    refine hd (Or.inr ⟨_, U, γ, k1, ?_, hc.2 ▸ k5⟩)
    unfold E; rw [k1]; simp only [E']; rw [if_pos ⟨k3, hc.1⟩]
  refine le_trans ?_ (column_test_last H.d H.a0 H.t H.g H.ha (H.P p.1) H.Pall _ _ _
    (fun h => hd (Or.inl h)) U k3 _ y k4 hf H.shape)
  refine le_last _ _ ?_
  rintro c ⟨U', γ', y', j1, j2, -, -, -, j⟩
  rw [k1] at j1; cases j1
  have : Sy.opn y = (Sy.opn y' : Sy F ρ η Γ) := k2.symm.trans j2
  cases this
  exact j

/-- ColumnLeafIOP is 2m-RBR: ANY adversary model whose IOP part is ColumnLeafIOP carries a TwoM with E = interpolation. -/
def twoM {Ω S Root : Type} [Fintype Ω] (m : Model Ω S (H.Coin η) Root (Option F) (Sy F ρ η Γ))
    (st : S → X) (hr : m.r = 3) (hμ : ∀ i, m.μ i = uni _) (hal : ∀ s, m.alive s = H.alive (st s))
    (he : m.eps = H.eps η) (hp : m.posns 1 = {none}) : TwoM m (Option (ρ → F[X])) where
  Rel s := H.Wit (st s)
  E _ := H.E
  first s a := by rw [hμ, Pr_uni, hal, he]; exact H.round1 a
  later s i a c h0 hi h1 h2 := by
    rw [hμ, Pr_uni, he]; rw [hal] at h2 ⊢; rw [hr] at hi
    interval_cases i
    · exact H.round2 (st s) (a 0, c 0) (a 1) h1 h2
    · exact H.round3 (st s) (a 0, c 0) (a 1, c 1) (a 2) h2
  full s ω h h1 := by
    obtain ⟨p, hp'⟩ := m.opn_ne s ω h 1 h1
    have := m.opn_sub s ω h 1 h1 hp'
    rw [hp] at this ⊢
    rw [mem_singleton] at this
    rw [singleton_subset_iff, ← this]; exact hp'
  loc s a c b b' h := by unfold E; rw [h none (by rw [hp]; simp)]

/-- a model for EVERY interactive prover (a, b, e), ideal roots -/
def model (x : X) (a : Str F ρ η Γ) (b : H.Coin η → Sy F ρ η Γ) (e : H.Coin η → H.Coin η → Sy F ρ η Γ) :
    Model (H.Coin η × H.Coin η × H.Coin η) (Option (H.Coin η × Option (H.Coin η))) (H.Coin η) Unit
      (Option F) (Sy F ρ η Γ) where
  w := uni _
  hw _ := by unfold uni; positivity
  w1 := by simp only [uni, sum_const, card_univ, nsmul_eq_mul]; exact mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  μ _ := uni _
  r := 3
  rpos := by norm_num
  rd | none => 0 | some (_, none) => 1 | some (_, some _) => 2
  anc s j := match j with | 0 => none | 1 => s.map (fun u => (u.1, none)) | _ => s
  ch s j := match s with
    | none => Classical.arbitrary _
    | some u => match j with | 0 => u.1 | _ => u.2.getD u.1
  vis s ω := match s with
    | none => True | some (c, none) => ω.1 = c | some (c, some c') => ω.1 = c ∧ ω.2.1 = c'
  rho s ω := match s with | none => ω.1 | some (_, none) => ω.2.1 | some (_, some _) => ω.2.2
  fresh s B := by
    simp only [Pr_uni]
    rcases s with _ | ⟨c, _ | c'⟩
    · simp only [true_and]; rw [frac_true, mul_one]; exact frac_fst B
    · dsimp only
      rw [frac_prod (· = c) (fun u : H.Coin η × H.Coin η => B u.1), frac_fst B, frac_fst (· = c), mul_comm]
    · simp only [and_assoc]
      rw [frac_prod (· = c) (fun u : H.Coin η × H.Coin η => u.1 = c' ∧ B u.2), frac_prod (· = c') B,
        frac_prod (· = c) (fun u : H.Coin η × H.Coin η => u.1 = c'), frac_fst (· = c')]
      ring
  posns i := match i with | 0 => H.Pall.map .some | _ => {none}
  use s ω := s = none ∧ H.V x (a, ω.1) (fun _ => b ω.1, ω.2.1) (fun _ => e ω.1 ω.2.1, ω.2.2)
  σ _ ω i := match i with | 0 => none | 1 => some (ω.1, none) | _ => some (ω.1, some ω.2.1)
  rt _ _ _ := ()
  opn _ ω i := match i with | 0 => ω.2.2.2.2.1.1.map .some | _ => {none}
  sym _ ω i := match i with | 0 => a | 1 => fun _ => b ω.1 | _ => fun _ => e ω.1 ω.2.1
  σ0 s ω h := h.1.symm
  σvis s ω h i hi := by interval_cases i <;> simp
  σrd s ω h i hi := by interval_cases i <;> rfl
  σanc s ω h i hi j hj := by interval_cases i <;> interval_cases j <;> rfl
  σch s ω h i hi j hj := by interval_cases i <;> interval_cases j <;> rfl
  opn_ne s ω _ i hi := by
    interval_cases i
    · have := (mem_powersetCard.1 ω.2.2.2.2.1.2).2
      have t0 := H.t0
      exact (map_nonempty (f := Function.Embedding.some)).2 (card_pos.1 (by omega))
    all_goals exact singleton_nonempty _
  opn_sub s ω _ i hi := by
    interval_cases i
    · exact map_subset_map.2 (mem_powersetCard.1 ω.2.2.2.2.1.2).1
    all_goals exact Subset.rfl
  acc _ := H.alive x
  alive _ := H.alive x
  eps := H.eps η
  heps i := by
    have := H.he2
    rcases i with _ | _ | i <;> simp only [eps] <;> positivity
  opened_acc s ω h a' ha :=
    H.V_local x _ _ _ _ _ _ _ _ _
      (fun z hz => ha 0 (by norm_num) (some z) (mem_map_of_mem _ hz))
      (ha 1 (by norm_num) none (mem_singleton_self _))
      (ha 2 (by norm_num) none (mem_singleton_self _)) h.2
  alive_empty_false _ h := h
  acc_imp_alive _ _ _ h := h

def model2m (x : X) (a : Str F ρ η Γ) (b) (e) : TwoM (H.model x a b e) (Option (ρ → F[X])) :=
  H.twoM _ (fun _ => x) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl

/-- the probability that the verifier accepts the prover (a, b, e) -/
def accept (x : X) (a : Str F ρ η Γ) (b : H.Coin η → Sy F ρ η Γ) (e : H.Coin η → H.Coin η → Sy F ρ η Γ) : ℝ :=
  frac fun ω : H.Coin η × H.Coin η × H.Coin η => H.V x (a, ω.1) (fun _ => b ω.1, ω.2.1) (fun _ => e ω.1 ω.2.1, ω.2.2)
lemma accept_one {x a b e} (h : ∀ c1 c2 c3 : H.Coin η, H.V x (a, c1) (fun _ => b c1, c2) (fun _ => e c1 c2, c3)) :
    H.accept x a b e = 1 :=
  le_antisymm ((frac_mono _ _ fun _ _ => trivial).trans frac_true.le) (frac_true.ge.trans (frac_mono _ _ fun _ _ => h _ _ _))
/-- the probability that it accepts and the extractor, with N samples, returns no witness -/
def miss (x : X) (a : Str F ρ η Γ) (b : H.Coin η → Sy F ρ η Γ) (e : H.Coin η → H.Coin η → Sy F ρ η Γ) (N : ℕ) : ℝ :=
  (H.model2m x a b e).ext 1 N fun r => ¬ r.isWit

/-- the first message of a prover that commits to the rows f and the test rows m -/
def cols (f : ρ → F[X]) (m : η → F[X]) : Str F ρ η Γ :=
  fun o => o.elim .er fun z => .col (fun r => (f r).eval z) (fun h => (m h).eval z)

/-- W agrees with the columns of a at more than a0 points -/
def Agrees (a : Str F ρ η Γ) (W : ρ → F[X]) : Prop :=
  ∃ A ⊆ H.P a, H.a0 < A.card ∧ ∀ z ∈ A, ∀ r, (W r).eval z = sh a r z

/-- the decoder returns the rows through the columns that it was given -/
theorem E_agrees {a : Str F ρ η Γ} {c b W} (h : H.E a c b = some W) : H.Agrees a W := by
  obtain ⟨U, -, -, -, h2, rfl⟩ := H.E_some h
  exact ⟨_, fun z hz => (mf.1 hz).1, h2, fun z hz r =>
    Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) hz⟩

lemma Agrees.of_erased {a t : Str F ρ η Γ} {W} (ht : ∀ p, t p = a p ∨ t p = .er) (h : H.Agrees t W) :
    H.Agrees a W := by
  obtain ⟨A, h1, h2, h3⟩ := h
  have k : ∀ z ∈ A, t (some z) = a (some z) := fun z hz => (ht _).resolve_right fun e => by
    obtain ⟨c, m, e'⟩ := (mf.1 (h1 hz)).2
    rw [e] at e'; cases e'
  exact ⟨A, fun z hz => mf.2 ⟨(mf.1 (h1 hz)).1, k z hz ▸ (mf.1 (h1 hz)).2⟩, h2,
    fun z hz r => by rw [h3 z hz r, sh, sh, k z hz]⟩

/-- rows of degree ≤ d that agree with the columns of f are f -/
theorem Agrees.eq {f W : ρ → F[X]} {m : η → F[X]} (hf : ∀ r, (f r).natDegree ≤ H.d)
    (hW : ∀ r, (W r).natDegree ≤ H.d) (h : H.Agrees (cols f m) W) : W = f := by
  obtain ⟨A, -, h2, h3⟩ := h
  exact funext fun r => poly_eq (hW r) (hf r) A (H.ha.trans_lt h2) fun z hz => h3 z hz r

/-- completeness: honest codeword rows, true row passing chk, shape and ground bits met => V accepts -/
theorem V_complete (x : X) (γ : Γ) (f : ρ → F[X]) (m : η → F[X]) (hf : ∀ r, (f r).natDegree ≤ H.d)
    (hm : ∀ h, (m h).natDegree ≤ H.d) (c1 c2 c3 : H.Coin η)
    (hc : H.chk x γ c2.2.1 (∑ r, H.om x γ c2.2.1 r • f r)) (hs : H.shape c3.2.2.1)
    (hg : c3.2.2.2 = fun _ => false) :
    H.V x (cols f m, c1) (fun _ => .tst (fun h => m h + ∑ r, c1.1 h r • f r) γ, c2)
      (fun _ => .opn (∑ r, H.om x γ c2.2.1 r • f r), c3) := by
  have s : ∀ w : ρ → F, (∑ r, w r • f r).natDegree ≤ H.d := fun w =>
    natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_smul_le _ _).trans (hf r)
  refine ⟨_, _, _, rfl, rfl, fun h => (natDegree_add_le _ _).trans (max_le (hm h) (s _)), s _, hc,
    fun z hz => ⟨mf.mpr ⟨(mem_powersetCard.1 c3.2.2.1.2).1 hz, _, _, rfl⟩, fun h => ?_, ?_⟩, hs, hg⟩
  · simp [ColumnLeafSteps.fold, cols, sh, mu, eval_finset_sum]
  · simp [cols, sh, eval_finset_sum]
end ColumnLeafIOP

/-- The prover's messages are needed. Let the relation leave a mask row r₀ free, with weight 1 in the opened row. If the
test under one fixed rule γ, as when nothing is sent, accepts every witness, then the inner error is 1. -/
theorem messages_needed {F ρ X Θ Γ : Type} [Field F] [Fintype ρ] [Fintype Θ] [Nonempty Θ] (H : ColumnLeafIOP F ρ X Θ Γ)
    (x : X) (γ : Γ) (r₀ : ρ) (free : ∀ W p, H.Rel x W → H.Rel x (Function.update W r₀ p)) (wt : ∀ θ, H.om x γ θ r₀ = 1)
    (complete : ∀ W, (∀ r, (W r).natDegree ≤ H.d) → H.Rel x W → ∀ θ, H.chk x γ θ (∑ r, H.om x γ θ r • W r))
    (W W' : ρ → F[X]) (hW : ∀ r, (W r).natDegree ≤ H.d) (hW' : ∀ r, (W' r).natDegree ≤ H.d)
    (yes : H.Rel x W) (no : ¬ H.Rel x W') : 1 ≤ H.e2 := by
  have s : ∀ (w : ρ → F) (f : ρ → F[X]), (∀ r, (f r).natDegree ≤ H.d) → (∑ r, w r • f r).natDegree ≤ H.d := fun w f hf =>
    natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_smul_le _ _).trans (hf r)
  refine le_trans (frac_true.ge.trans (frac_mono _ _ fun θ _ => ?_)) (H.inner x W' γ hW' no)
  let p := W r₀ + (∑ r, H.om x γ θ r • W' r - ∑ r, H.om x γ θ r • W r)
  have k := complete (Function.update W r₀ p) (fun r => by
    rw [Function.update_apply]
    split_ifs
    · exact (natDegree_add_le _ _).trans (max_le (hW _) ((natDegree_sub_le _ _).trans (max_le (s _ _ hW') (s _ _ hW))))
    · exact hW r) (free W p yes) θ
  have e : ∑ r, H.om x γ θ r • Function.update W r₀ p r = ∑ r, H.om x γ θ r • W r + (p - W r₀) := by
    rw [← add_sum_erase _ _ (mem_univ r₀), ← add_sum_erase _ (fun r => H.om x γ θ r • W r) (mem_univ r₀), wt,
      Function.update_self, sum_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]]
    simp only [one_smul]; ring
  rwa [e, show ∑ r, H.om x γ θ r • W r + (p - W r₀) = ∑ r, H.om x γ θ r • W' r by simp only [p]; ring] at k

/-- extract_bound applied to ColumnLeafIOP (with its round errors), any adversary model with single-symbol later messages -/
theorem extract_bound_leaf {F ρ X Θ Γ η Ω S Root : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype Θ] [Nonempty Θ]
    [Fintype η] [Fintype Ω] [Fintype S] (H : ColumnLeafIOP F ρ X Θ Γ)
    (m : Model Ω S (H.Coin η) Root (Option F) (Sy F ρ η Γ))
    (st : S → X) (hr : m.r = 3) (hμ : ∀ i, m.μ i = uni _) (hal : ∀ s, m.alive s = H.alive (st s))
    (he : m.eps = H.eps η) (hp0 : (m.posns 0).card ≤ H.Pall.card)
    (hp : m.posns 1 = {none}) (hp2 : m.posns 2 = {none})
    (K N : ℕ) (M : ℕ → ℕ) (hN : 4 * (K * H.Pall.card) ≤ N) (h1 : 16 * K ≤ M 1 + 1) (h2 : 16 * K ≤ M 2 + 1) :
    (H.twoM m st hr hμ hal he hp).ext K N (fun r => ¬ r.isWit) ≤
      4 * (K * ∑ s, H.eps η (m.rd s) * Pr m.w (m.vis s))
      + (∑ s, Pr m.w (m.use s)) * Real.exp (-(N:ℝ) / 8)
      + (H.twoM m st hr hμ hal he hp).ext K N (· = .coll) + 8 * m.a2 1 K M := by
  have := (H.twoM m st hr hμ hal he hp).extract_bound K N M
    (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp0)) hN) (fun i hi => by
      rw [hr] at hi ⊢
      obtain ⟨a, b⟩ := mem_Ico.1 hi
      interval_cases i
      · rw [hp]; simpa using h1
      · rw [hp2]; simpa using h2)
  simpa only [he] using this

section
variable {F ρ X Θ Γ η : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype Θ] [Nonempty Θ]
  [Fintype η] (H : ColumnLeafIOP F ρ X Θ Γ) (x : X) (a : ColumnLeafIOP.Str F ρ η Γ) (b : H.Coin η → Sy F ρ η Γ)
  (e : H.Coin η → H.Coin η → Sy F ρ η Γ)

theorem model_noColl (s A) : ¬ (H.model x a b e).Coll 1 s A := by
  rintro (h | ⟨u, -, v, -, hu, hv, -, p, -, -, hne⟩)
  · refine absurd h (not_lt.2 (card_le_one.2 fun p hp q hq => ?_))
    obtain ⟨u, -, rfl⟩ := (@mem_image _ _ (_) _ _ _).1 hp
    obtain ⟨v, -, rfl⟩ := (@mem_image _ _ (_) _ _ _).1 hq
    rfl
  · apply hne
    have h1 := hu.2.2
    have h2 := hv.2.2
    rcases s with _ | ⟨c, _ | c'⟩
    · rfl
    · have k1 : u.1 = c := (Prod.mk.inj (Option.some.inj h1)).1
      have k2 : v.1 = c := (Prod.mk.inj (Option.some.inj h2)).1
      show b u.1 = b v.1
      rw [k1, k2]
    · have k1 : u.1 = c := (Prod.mk.inj (Option.some.inj h1)).1
      have k2 : v.1 = c := (Prod.mk.inj (Option.some.inj h2)).1
      have k3 : u.2.1 = c' := Option.some.inj (Prod.mk.inj (Option.some.inj h1)).2
      have k4 : v.2.1 = c' := Option.some.inj (Prod.mk.inj (Option.some.inj h2)).2
      show e u.1 u.2.1 = e v.1 v.2.1
      rw [k1, k2, k3, k4]

lemma loop_noColl (s) : ∀ n A z, (H.model2m x a b e).loop 1 s n A z ≠ .coll := by
  intro n
  induction n with
  | zero => intro A z h; unfold TwoM.loop at h; rw [if_neg (model_noColl H x a b e _ _)] at h; cases h
  | succ n ih =>
    intro A z h; unfold TwoM.loop at h; rw [if_neg (model_noColl H x a b e _ _)] at h
    split_ifs at h
    exact ih _ _ h

lemma Pr_zero {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (p : Ω → Prop) (h : ∀ ω, ¬ p ω) : Pr w p = 0 := by
  unfold Pr; simp [h]

lemma sum_Pr {Ω β : Type} [Fintype Ω] [Fintype β] (w : Ω → ℝ) (f : Ω → β) (p : β → Ω → Prop)
    (h : ∀ c ω, p c ω ↔ f ω = c) : ∑ c, Pr w (p c) = ∑ ω, w ω := by
  unfold Pr; rw [sum_comm]; simp [h]

/-- extract_bound_leaf and the round errors of ColumnLeafIOP composed, interactive prover, ideal roots: the one-fork loop with N ≥ 4M samples
misses a witness on an accepted run w.p. ≤ 4(eps_1+e2+last) + e^(-N/8). -/
theorem interactive (N : ℕ) (hN : 4 * H.Pall.card ≤ N) :
    H.miss x a b e N ≤
      4 * (H.eps η 0 + H.eps η 1 + H.eps η 2) + Real.exp (-(N:ℝ) / 8) := by
  have h := extract_bound_leaf H (H.model x a b e) (fun _ => x) rfl (fun _ => rfl) (fun _ => rfl) rfl
    (card_map _).le rfl rfl 1 N (fun _ => 15) (by omega) le_rfl le_rfl
  have w1 := (H.model x a b e).w1
  have c1 : (H.model2m x a b e).ext 1 N (· = .coll) = 0 := by
    unfold TwoM.ext
    refine sum_eq_zero fun z _ => ?_
    rw [Pr_zero, mul_zero]
    rintro ω ⟨s, -, k⟩; exact loop_noColl H x a b e s _ _ _ k
  have c2 : (H.model x a b e).a2 1 1 (fun _ => 15) = 0 := by
    unfold Model.a2
    refine sum_eq_zero fun z _ => ?_
    rw [sum_eq_zero, mul_zero]
    intro y _
    rw [Pr_zero, mul_zero]
    rintro ω ⟨s, -, -, k⟩
    unfold Model.Late at k
    simp [model_noColl] at k
  have c3 : ∑ s, Pr (H.model x a b e).w ((H.model x a b e).use s) ≤ 1 := by
    rw [Fintype.sum_option, sum_eq_zero (fun s _ => Pr_zero _ _ fun ω k => Option.some_ne_none _ k.1), add_zero, ← w1]
    unfold Pr
    refine sum_le_sum fun ω _ => ?_
    split_ifs
    · exact le_rfl
    · exact (H.model x a b e).hw ω
  have c4 : ∑ s, H.eps η ((H.model x a b e).rd s) * Pr (H.model x a b e).w ((H.model x a b e).vis s)
      = H.eps η 0 + H.eps η 1 + H.eps η 2 := by
    have d0 : Pr (H.model x a b e).w ((H.model x a b e).vis none) = 1 := by
      rw [← w1]; exact sum_congr rfl fun ω _ => if_pos trivial
    have d1 := (sum_Pr (H.model x a b e).w (fun ω => ω.1)
      (fun c => (H.model x a b e).vis (some (c, none))) fun _ _ => Iff.rfl).trans w1
    have d2 := (sum_Pr (H.model x a b e).w (fun ω => (ω.1, ω.2.1))
      (fun c => (H.model x a b e).vis (some (c.1, some c.2))) fun c ω => (Prod.ext_iff (x := (ω.1, ω.2.1)) (y := c)).symm).trans w1
    rw [Fintype.sum_prod_type] at d2
    rw [Fintype.sum_option, Fintype.sum_prod_type, d0]
    simp only [Fintype.sum_option, sum_add_distrib]
    show H.eps η 0 * 1 + (∑ c, H.eps η 1 * _ + ∑ c, ∑ c', H.eps η 2 * _) = _
    simp only [← mul_sum]
    rw [d1, d2]; ring
  have c5 := mul_le_mul_of_nonneg_right c3 (Real.exp_pos (-(N:ℝ) / 8)).le
  unfold ColumnLeafIOP.miss
  unfold ColumnLeafIOP.model2m at c1 ⊢
  rw [c1, c2, c4] at h
  push_cast at h
  linarith

lemma ratio_le {A B C D : ℕ} (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (h : A * D ≤ B * C) :
    (A:ℝ) / B / C ≤ 1 / D := by
  have b : (0:ℝ) < B := Nat.cast_pos.2 hB
  have c : (0:ℝ) < C := Nat.cast_pos.2 hC
  have d : (0:ℝ) < D := Nat.cast_pos.2 hD
  rw [div_div, div_le_div_iff₀ (mul_pos b c) d, one_mul]
  exact_mod_cast h

lemma exp_small : Real.exp (-((2056:ℕ):ℝ) / 8) ≤ 1 / 2 ^ 128 := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have h3 : (2:ℝ) ^ 128 ≤ Real.exp 257 := by
    calc (2:ℝ) ^ 128 ≤ Real.exp 1 ^ 128 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((128:ℕ) * 1) := (Real.exp_nat_mul 1 128).symm
      _ ≤ _ := Real.exp_le_exp.2 (by norm_num)
  rw [show -((2056:ℕ):ℝ) / 8 = -257 by norm_num, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h3

/-- the bound of `interactive` at the parameters of Section G, with no credit for grinding: the inner error is at most 110/2^128
(the inner and halving errors of the page sum to 106/2^128), and g may be zero -/
theorem interactive_params (hF : Fintype.card F = 2 ^ 128) (hη : Fintype.card η = 4) (hM : H.Pall.card = 512)
    (hd : H.d = 115) (ha : H.a0 = 118) (ht : H.t = 52) (he : H.e2 ≤ 110 / 2 ^ 128) :
    H.miss x a b e 2056 ≤ 1 / 2 ^ 119 := by
  refine (interactive H x a b e 2056 (by omega)).trans ?_
  have e0 : H.eps η 0 ≤ 1 / 2 ^ 132 := by
    have h := ratio_le (A := H.Pall.card.choose (H.d + 2)) (B := Fintype.card F ^ Fintype.card η)
      (C := (max H.a0 (H.d + 1)).choose (H.d + 1)) (D := 2 ^ 132) (pow_pos Fintype.card_pos _)
      (Nat.choose_pos (le_max_right _ _)) (by positivity)
      (by rw [hM, hd, ha, hF, hη, show 115 + 2 = 117 from rfl, show 115 + 1 = 116 from rfl,
            show max 118 116 = 118 from rfl]; exact Nat.le_of_lt leafParams_eps1)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have e2 : H.eps η 2 ≤ 1 / 2 ^ 125 := by
    obtain ⟨l0, -⟩ := leafParams_last
    have l1 : Nat.choose 118 52 * 2 ^ 125 ≤ Nat.choose 512 52 := by
      generalize Nat.choose 118 52 = u at *; generalize Nat.choose 512 52 = w at *; omega
    have h := ratio_le (A := H.a0.choose H.t) (B := H.Pall.card.choose H.t) (C := 2 ^ H.g) (D := 2 ^ 125)
      (Nat.choose_pos H.tM) (by positivity) (by positivity)
      (by rw [hM, ha, ht]; exact l1.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have e1 : H.eps η 1 ≤ 110 / 2 ^ 128 := he
  have e3 := exp_small
  have : (4:ℝ) * (1 / 2 ^ 132 + 110 / 2 ^ 128 + 1 / 2 ^ 125) + 1 / 2 ^ 128 ≤ 1 / 2 ^ 119 := by norm_num
  linarith

/-- what the game means, without the extractor: if no rows of degree ≤ d that agree with the committed columns at more
than a0 points satisfy the relation, every prover is accepted with probability at most 2^-119 -/
theorem sound_params (hF : Fintype.card F = 2 ^ 128) (hη : Fintype.card η = 4) (hM : H.Pall.card = 512)
    (hd : H.d = 115) (ha : H.a0 = 118) (ht : H.t = 52) (he : H.e2 ≤ 110 / 2 ^ 128)
    (hx : ∀ W : ρ → F[X], (∀ r, (W r).natDegree ≤ H.d) → H.Agrees a W → ¬ H.Rel x W) :
    H.accept x a b e ≤ 1 / 2 ^ 119 := by
  refine le_trans (le_of_eq ?_) (interactive_params H x a b e hF hη hM hd ha ht he)
  have nw : ∀ n A z, ¬ ((H.model2m x a b e).loop 1 none n A z).isWit := by
    intro n A z h
    cases hl : (H.model2m x a b e).loop 1 none n A z with
    | wit u =>
      obtain ⟨W, h0, h1, h2⟩ := (H.model2m x a b e).loop_wit 1 none n A z u hl
      obtain ⟨B, i, -, hu⟩ := (H.model2m x a b e).loop_out 1 none n A z u hl
      refine hx W h1 (ColumnLeafIOP.Agrees.of_erased H (fun p => ?_) (H.E_agrees (hu.symm.trans h0))) h2
      unfold Model.look
      split_ifs
      · exact .inl rfl
      · exact .inr rfl
    | coll => rw [hl] at h; exact h
    | cap => rw [hl] at h; exact h
  unfold ColumnLeafIOP.accept ColumnLeafIOP.miss TwoM.ext
  have : ∀ z : (H.model x a b e).Tabs (fun _ => 2056),
      Pr (H.model x a b e).w (fun ω => ∃ s, (H.model x a b e).use s ω ∧
        ¬ ((H.model2m x a b e).loop 1 s 2056 ∅ (z s)).isWit) =
      frac (fun ω : H.Coin η × H.Coin η × H.Coin η =>
        H.V x (a, ω.1) (fun _ => b ω.1, ω.2.1) (fun _ => e ω.1 ω.2.1, ω.2.2)) := by
    intro z
    rw [← Pr_uni]
    congr 1
    funext ω
    exact propext ⟨fun ⟨_, h, _⟩ => h.2, fun h => ⟨none, ⟨rfl, h⟩, nw _ _ _⟩⟩
  simp only [this, ← sum_mul, Model.W_sum, one_mul]
end

/-- a field of 2^128 elements exists -/
theorem field_instance : Nat.card (GaloisField 2 128) = 2 ^ 128 := GaloisField.card 2 128 (by norm_num)
#print axioms ColumnLeafIOP.V_erased
#print axioms ColumnLeafIOP.V_local
#print axioms ColumnLeafIOP.V_complete
#print axioms ColumnLeafIOP.E_agrees
#print axioms ColumnLeafIOP.round1
#print axioms ColumnLeafIOP.round2
#print axioms ColumnLeafIOP.round3
#print axioms ColumnLeafIOP.twoM
#print axioms ColumnLeafIOP.model
#print axioms ColumnLeafIOP.model2m
#print axioms messages_needed
#print axioms extract_bound_leaf
#print axioms model_noColl
#print axioms interactive
#print axioms interactive_params
#print axioms sound_params
#print axioms field_instance
end ThreeRoundLeaf
