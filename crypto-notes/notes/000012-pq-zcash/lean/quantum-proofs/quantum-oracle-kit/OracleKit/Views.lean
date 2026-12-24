import OracleKit.ViewDefs
import OracleKit.Closed
/-! Evaluating α and β. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

namespace Prog
variable {H' : X → Y} {f f' : View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → ℝ}
  {q : Cfg X Y M C n T → Op X Y M C n T → Prop}
theorem views_mono (R : View X Y M C n T → Cfg X Y M C n T → Prop)
    (keep : ∀ V c o e, q c o → R V c → R (if o.Seen then ⟨o, e, c.rel, merge c.rel H' 0⟩ :: V else V) (c.next o e))
    (le : ∀ V c o, q c o → R V c → f V c o ≤ f' V c o) :
    ∀ (P : Prog X Y M C n T) V c, P.All q c → R V c → P.views H' f V c ≤ P.views H' f' V c
  | stop, _, _, _, _ => le_rfl
  | step o k, V, c, a, r => add_le_add (le V c o a.1 r)
      (sum_le_sum fun e _ => views_mono R keep le (k e) _ _ (a.2 e) (keep V c o e a.1 r))
theorem views_sum {ι : Type*} (I : Finset ι) (a : ι → ℝ) (f : ι → View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → ℝ) :
    ∀ (P : Prog X Y M C n T) V c, P.views H' (fun V c o => ∑ i ∈ I, a i * f i V c o) V c = ∑ i ∈ I, a i * P.views H' (f i) V c
  | stop, _, _ => by simp [views]
  | step o k, V, c => by
    simp only [views, fun e => views_sum I a f (k e), mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm]
theorem views_nodes (g : Cfg X Y M C n T → Op X Y M C n T → ℝ) :
    ∀ (P : Prog X Y M C n T) V c, P.views H' (fun _ => g) V c = P.sum g (fun _ => 0) c
  | stop, _, _ => rfl
  | step o k, V, c => by simp only [views, Prog.sum, fun e => views_nodes g (k e)]
/-- Only finitely many keys occur. -/
theorem views_keys {K : Type*} [DecidableEq K] (key : View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → K) :
    ∀ (P : Prog X Y M C n T) V c, ∃ s : Finset K, ∀ t ⊇ s, ∀ f,
      P.views H' f V c = P.views H' (fun V c o => if key V c o ∈ t then f V c o else 0) V c
  | stop, _, _ => ⟨∅, fun _ _ _ => rfl⟩
  | step o k, V, c => by
    choose s h using fun e => views_keys key (k e) (if o.Seen then ⟨o, e, c.rel, merge c.rel H' 0⟩ :: V else V) (c.next o e)
    refine ⟨insert (key V c o) (univ.biUnion s), fun t ht f => ?_⟩
    rw [views, views, if_pos (ht (mem_insert_self _ _))]
    exact congrArg _ (sum_congr rfl fun e _ => h e t
      (((subset_biUnion_of_mem s (mem_univ e)).trans (subset_insert _ _)).trans ht) f)
end Prog

variable [Inhabited M] [Inhabited C]
/-- The state of the attacker and H that a view determines. -/
def View.vec : View X Y M C n T → (X → Y) → St Y M n T → ℂ
  | [], _ => fun w => if w = (0, default, 0) then 1 else 0
  | s :: V, H => s.1.kraus (merge s.2.2.1 s.2.2.2 H) 0 s.2.1 (View.vec V H)
/-- A branch is a product of the vector of its view and a number. -/
def Product (H' : X → Y) (V : View X Y M C n T) (c : Cfg X Y M C n T) : Prop := ∃ a : ℂ, ∀ H, c.ψ H H' = a • V.vec H
theorem Product.next {H' : X → Y} {V : View X Y M C n T} {c : Cfg X Y M C n T} (h : Product H' V c) (o : Op X Y M C n T) (e : o.Out) :
    Product H' (if o.Seen then ⟨o, e, c.rel, merge c.rel H' 0⟩ :: V else V) (c.next o e) := by
  obtain ⟨a, h⟩ := h
  have m : ∀ H, merge c.rel (merge c.rel H' 0) H = merge c.rel H' H := fun H => funext fun x => by
    unfold merge; split_ifs <;> rfl
  split_ifs with s
  · refine ⟨a, fun H => ?_⟩
    simp only [Cfg.next, h, View.vec, m, kraus_smul]
    cases o <;> first | rfl | exact s.elim | (cases e <;> rfl)
  cases o with
  | coin E μ => exact ⟨√(μ.p e) * a, fun H => by simp only [Cfg.next, Op.kraus, h, smul_smul]⟩
  | call x => exact ⟨if H' x = e then a else 0, fun H => by simp only [Cfg.next, Op.kraus, h]; split_ifs <;> simp⟩
  | act | round | read => exact (s trivial).elim
  | _ => exact ⟨a, h⟩

/-- The squared norm of a family of states. -/
def mass (v : (X → Y) → St Y M n T → ℂ) : ℝ := 𝔼 H, nm (v H) ^ 2
omit [Inhabited M] [Inhabited C] in
theorem mass_nonneg (v : (X → Y) → St Y M n T → ℂ) : 0 ≤ mass v := expect_nonneg fun _ _ => sq_nonneg _
theorem ratio {φ : ((X → Y) → St Y M n T → ℂ) → ℝ} (hφ : ∀ (a : ℂ) v, φ (fun H => a • v H) = ‖a‖ ^ 2 * φ v)
    {H' : X → Y} {V : View X Y M C n T} {c : Cfg X Y M C n T} (h : Product H' V c) :
    φ V.vec / mass V.vec * mass (c.ψ · H') = φ (c.ψ · H') := by
  obtain ⟨a, h⟩ := h
  have e : mass (fun H => a • V.vec H) = ‖a‖ ^ 2 * mass V.vec := by simp [mass, nm_sq, mul_pow, mul_expect, mul_sum]
  simp only [h]
  rw [e, hφ]
  by_cases z : mass V.vec = 0
  · have : V.vec = fun H => (0 : ℂ) • V.vec H := funext₂ fun H w => by
      have := (expect_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 z H (mem_univ _)
      rw [nm_sq, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at this
      simpa using this w (mem_univ _)
    rw [z, this, hφ]; simp
  · field_simp

/-- Conditioning on a key that fixes the view. At a node with key κ, φ κ x measures how much weight the state puts on x. -/
theorem given (P : Prog X Y M C n T) {K : Type 1}
    (key : View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → (X → Y) → K) (S : Cfg X Y M C n T → Op X Y M C n T → X → Prop)
    (φ : K → X → ((X → Y) → St Y M n T → ℂ) → ℝ) (φ0 : ∀ κ x v, 0 ≤ φ κ x v)
    (hφ : ∀ κ x (a : ℂ) v, φ κ x (fun H => a • v H) = ‖a‖ ^ 2 * φ κ x v) {e : ℝ}
    (hid : ∀ V κ x, φ κ x = 0 ∨ P.passes (fun V' c o H' => (V' = V ∧ key V' c o H' = κ) ∧ S c o x)
      ≤ e * P.passes fun V' c o H' => V' = V ∧ key V' c o H' = κ) :
    𝔼 H', P.views H' (fun V c o => ∑ x, if S c o x then φ (key V c o H') x (c.ψ · H') else 0) [] .start
      ≤ e * 𝔼 H', P.views H' (fun V c o => ∑ x, φ (key V c o H') x (c.ψ · H')) [] .start := by
  choose s hs using fun H' => P.views_keys (H' := H') (fun V c o => (V, key V c o H')) [] .start
  let m : (View X Y M C n T × K) × X → ℝ := fun b => φ b.1.2 b.2 b.1.1.vec / mass b.1.1.vec
  have split : ∀ S : Cfg X Y M C n T → Op X Y M C n T → X → Prop,
      𝔼 H', P.views H' (fun V c o => ∑ x, if S c o x then φ (key V c o H') x (c.ψ · H') else 0) [] .start
      = ∑ b ∈ univ.biUnion s ×ˢ univ, m b * P.passes fun V' c o H' => (V' = b.1.1 ∧ key V' c o H' = b.1.2) ∧ S c o b.2 := fun S => by
    simp only [Prog.passes, mul_expect, ← expect_sum_comm, ← Prog.views_sum]
    refine expect_congr rfl fun H' _ => ?_
    rw [hs H' _ (subset_biUnion_of_mem s (mem_univ H'))]
    have eq : ∀ V c o, Product H' V c → (if (V, key V c o H') ∈ univ.biUnion s then
        ∑ x, if S c o x then φ (key V c o H') x (c.ψ · H') else 0 else 0) = ∑ b ∈ univ.biUnion s ×ˢ univ,
          m b * if (V = b.1.1 ∧ key V c o H' = b.1.2) ∧ S c o b.2 then 𝔼 H, nm (c.ψ H H') ^ 2 else 0 := fun V c o p => by
      rw [sum_product]
      refine Eq.trans (sum_ite_eq _ _ fun _ => _).symm (sum_congr rfl fun ⟨V', κ⟩ _ => ?_)
      by_cases k : (V, key V c o H') = (V', κ)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 k
        rw [if_pos rfl]
        refine sum_congr rfl fun x _ => ?_
        by_cases a : S c o x
        · rw [if_pos a, if_pos ⟨⟨rfl, rfl⟩, a⟩]; exact (ratio (hφ _ x) p).symm
        · rw [if_neg a, if_neg fun b => a b.2, mul_zero]
      · rw [if_neg k]
        exact (sum_eq_zero fun x _ => by rw [if_neg fun b => k (Prod.ext b.1.1 b.1.2), mul_zero]).symm
    have p0 : Product H' [] (Cfg.start : Cfg X Y M C n T) := ⟨1, fun _ => (one_smul _ _).symm⟩
    exact le_antisymm
      (Prog.views_mono (Product H') (fun _ _ o e _ r => r.next o e) (fun V c o _ r => by convert (eq V c o r).le) P _ _ (P.all_true _) p0)
      (Prog.views_mono (Product H') (fun _ _ o e _ r => r.next o e) (fun V c o _ r => by convert (eq V c o r).ge) P _ _ (P.all_true _) p0)
  have := split fun _ _ _ => True
  simp only [if_true, and_true] at this
  rw [split, this, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rcases hid b.1.1 b.1.2 b.2 with z | z
  · simp [m, z]
  · exact (mul_le_mul_of_nonneg_left z (div_nonneg (φ0 ..) (mass_nonneg _))).trans_eq (mul_left_comm _ _ _)

variable (P : Prog X Y M C n T) {W : Type} (w : C → (X → Y) → W) {e : ℝ}
theorem alphaBy_le (who : Cfg X Y M C n T → Prop) (e0 : 0 ≤ e) (hid : P.HiddenFrom w who e) {t : ℝ}
    (few : 𝔼 H', P.inputs H' who ≤ t) : P.alphaBy who ≤ t * e := by
  let φ : Op X Y M C n T × W × Prop → X → ((X → Y) → St Y M n T → ℂ) → ℝ := fun κ x v => match κ.1 with
    | .round inp => if κ.2.2 then 𝔼 H, ∑ u, if Fits inp u then #{j | inp u.2.1 j = some x} * ‖v H u‖ ^ 2 else 0 else 0
    | _ => 0
  have := given P (fun _ c o H' => (o, w c.lab H', who c)) (fun c _ x => x ∈ c.cl \ c.rel) φ
    (fun ⟨o, _⟩ x v => by
      cases o <;> first | exact le_rfl | skip
      simp only [φ]; split_ifs
      exacts [expect_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity, le_rfl])
    (fun ⟨o, _⟩ x a v => by
      cases o with
      | round inp =>
        simp only [φ]
        split_ifs
        swap; · simp
        simp only [mul_expect, mul_sum]
        exact expect_congr rfl fun H _ => sum_congr rfl fun u _ => by split_ifs <;> simp [mul_pow, mul_left_comm]
      | _ => exact (mul_zero _).symm)
    (e := e) fun V ⟨o, a, p⟩ x => by
      cases o with
      | round inp =>
        by_cases k : p
        · simpa only [Prod.mk.injEq, eq_iff_iff, k, iff_true] using Or.inr (hid V inp a x)
        · exact Or.inl (funext fun _ => if_neg k)
      | _ => exact Or.inl rfl
  refine le_trans ?_ (this.trans ((mul_le_mul_of_nonneg_left (le_trans (expect_le_expect fun H' _ => ?_) few) e0).trans_eq
    (mul_comm _ _)))
  · rw [Prog.alphaBy, expect_comm]
    refine expect_le_expect fun H' _ => ?_
    rw [nodes_expect, Prog.nodes, ← Prog.views_nodes (H' := H') _ P []]
    refine Prog.views_mono (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun V c o _ _ => ?_) P _ _ (P.all_true _) trivial
    cases o with
    | round inp =>
      by_cases k : who c
      swap; · simp [φ, k]
      simp only [φ, k, if_true, ← sum_filter (fun x => x ∈ c.cl \ c.rel), ← expect_sum_comm]
      refine expect_le_expect fun H _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      split_ifs with a b b
      · obtain ⟨-, j, x, m, a⟩ := a
        refine le_trans ?_ (single_le_sum (f := fun x => (#{j | inp u.2.1 j = some x} : ℝ) * ‖c.ψ H H' u‖ ^ 2)
          (fun _ _ => by positivity) (mem_filter.2 ⟨mem_univ x, m⟩))
        exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast card_pos.2 ⟨j, by simp [a]⟩)
      · exact absurd a.1 b
      · exact sum_nonneg fun _ _ => by positivity
      · simp
    | _ => simp [wt, Op.Hits, φ]
  · rw [Prog.inputs, nodes_expect, Prog.nodes, ← Prog.views_nodes (H' := H') _ P []]
    refine Prog.views_mono (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun V c o _ _ => ?_) P _ _ (P.all_true _) trivial
    cases o with
    | round inp =>
      by_cases k : who c
      swap; · simp [φ, k]
      simp only [φ, k, if_true, ← expect_sum_comm]
      refine expect_le_expect fun H _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      split_ifs
      · rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : ∑ x, #{j | inp u.2.1 j = some x} = wid (inp u.2.1) := by
          simp only [wid, card_filter]
          exact sum_comm.trans (sum_congr rfl fun j _ => by cases inp u.2.1 j <;> simp)
        exact_mod_cast this.le
      · simp
    | _ => simp [φ]
theorem alpha_le_by {who : Cfg X Y M C n T → Prop} (miss : P.Misses who) : P.alpha ≤ P.alphaBy who :=
  expect_le_expect fun H _ => expect_le_expect fun H' _ => by
    rw [Prog.nodes, Prog.nodes, ← Prog.views_nodes (H' := H') _ P [], ← Prog.views_nodes (H' := H') _ P []]
    refine Prog.views_mono (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun V c o m _ => ?_) P _ _ miss trivial
    split_ifs with k
    · exact le_rfl
    refine (sum_eq_zero fun u _ => ?_).le
    split_ifs with a
    exacts [by rw [show c.ψ H H' u = 0 from by_contra fun z => m k H H' u z a]; simp, rfl]
theorem alpha_le_from (who : Cfg X Y M C n T → Prop) (e0 : 0 ≤ e) (miss : P.Misses who) (hid : P.HiddenFrom w who e) {t : ℝ}
    (few : 𝔼 H', P.inputs H' who ≤ t) : P.alpha ≤ t * e := (alpha_le_by P miss).trans (alphaBy_le P w who e0 hid few)
/-- The view shows the number of rounds so far. -/
theorem hidden_rounds (e0 : 0 ≤ e) (hid : P.Hidden w e) (q : ℕ → Prop) : P.HiddenFrom w (fun c => q c.rounds) e := by
  intro V inp a x
  let k : View X Y M C n T → ℕ := fun V => V.countP fun s => match s.1 with | .round _ => true | _ => false
  have same : ∀ A B : View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → (X → Y) → Prop,
      (∀ V c o H', c.rounds = k V → A V c o H' → B V c o H') → P.passes A ≤ P.passes B := fun A B h =>
    expect_le_expect fun H' _ => Prog.views_mono (fun V c => c.rounds = k V)
      (fun V c o e _ r => by cases o <;> simp [Cfg.next, Op.Seen, k, r, List.countP_cons])
      (fun V c o _ r => by
        split_ifs with a b
        exacts [le_rfl, absurd (h _ _ _ _ r a) b, expect_nonneg fun _ _ => sq_nonneg _, le_rfl]) P _ _ (P.all_true _) rfl
  by_cases z : q (k V)
  · exact (same _ _ fun _ _ _ _ _ b => ⟨⟨b.1.1, b.1.2.1, b.1.2.2.1⟩, b.2⟩).trans ((hid V inp a x).trans
      (mul_le_mul_of_nonneg_left (same _ _ fun _ _ _ _ r b => ⟨b.1, b.2.1, b.2.2, by show q _; rw [r, b.1]; exact z⟩) e0))
  · have p0 : P.passes (fun _ _ _ _ => False) = 0 := by
      simpa [Prog.passes] using expect_congr rfl fun (H' : X → Y) _ => P.views_sum (H' := H') (∅ : Finset Unit) 0 0 [] .start
    exact (same _ (fun _ _ _ _ => False) fun _ _ _ _ r b => z (by rw [← b.1.1, ← r]; exact b.1.2.2.2)).trans
      (p0.trans_le (mul_nonneg e0 (p0.ge.trans (same _ _ fun _ _ _ _ _ => False.elim))))
theorem alpha_le (e0 : 0 ≤ e) (hid : P.Hidden w e) : P.alpha ≤ T * e :=
  alpha_le_from P w (fun _ => True) e0 (Prog.All.mono (fun _ _ _ k => (k trivial).elim) (P.all_true _))
    (fun V inp a x => by simpa only [and_true] using hid V inp a x)
    (expect_le univ_nonempty fun H' _ => expect_le univ_nonempty fun H _ =>
      le_trans (Prog.sum_mono (fun c o => by cases o <;> simp) (fun _ => le_rfl) _ _) (P.budget H H'))

/-- The uncoined Closes with r others before them lie at an antichain. -/
theorem close_mass (H' : X → Y) (r : ℕ) :
    P.nodes (fun c o => if c.closes = r ∧ ∃ Z, o = .close Z then mass (c.ψ · H') else 0) ≤ 1 := by
  have iso : ∀ (c : Cfg X Y M C n T) o, ∑ e, mass ((c.next o e).ψ · H') = mass (c.ψ · H') := fun c o => by
    simp only [mass, ← expect_sum_comm]
    exact expect_congr rfl fun H _ => kraus_iso _ _ o _
  have := Prog.sum_le (f := fun c o => if c.closes = r ∧ ∃ Z, o = .close Z then mass (c.ψ · H') else 0) (g := fun _ => 0)
    (f' := fun _ _ => 0) (g' := fun _ => 0) (fun _ => True) (fun c => if c.closes ≤ r then mass (c.ψ · H') else 0)
    (fun _ _ _ _ _ => trivial) (fun c _ => by split_ifs <;> simp [mass_nonneg]) (fun c o _ _ => ?_) P .start (P.all_true _) trivial
  · refine this.trans (le_of_eq ?_)
    rw [show P.sum (fun _ _ => 0) (fun _ => 0) .start = 0 by simpa using P.sum_mul (f := fun _ _ => 0) (g := fun _ => 0) 0 .start]
    simp [Cfg.start, mass, nm_sq, apply_ite (‖·‖ ^ 2)]
  have up : ∀ e, c.closes ≤ (c.next o e).closes := fun e => by cases o <;> simp [Cfg.next]
  rw [zero_add]
  split_ifs with a b b
  · obtain ⟨a, Z, rfl⟩ := a
    rw [sum_eq_zero fun e _ => if_neg (by simp [Cfg.next, a]), add_zero]
  · exact absurd a.1.le b
  · rw [zero_add, ← iso c o]
    exact sum_le_sum fun e _ => by split_ifs; exacts [le_rfl, mass_nonneg _]
  · rw [sum_eq_zero fun e _ => if_neg fun k => b ((up e).trans k), add_zero]

theorem beta_le {r : ℕ} (e0 : 0 ≤ e) (hid : P.Unguessed w r e) : P.beta r ≤ T * e := by
  let φ : ULift.{1} (Prop × W) → X → ((X → Y) → St Y M n T → ℂ) → ℝ := fun κ x v =>
    if κ.down.1 then compressed v fun _ Γ => Γ x ≠ none else 0
  have := given P (fun _ c o H' => ULift.up (c.closes = r ∧ ∃ Z, o = .close Z, w c.lab H'))
    (fun c o x => ∃ Z, o = .close Z ∧ x ∈ Z) φ
    (fun κ x v => by simp only [φ]; split_ifs; exacts [compressed_nonneg _ _, le_rfl])
    (fun κ x a v => by
      simp only [φ]
      split_ifs
      swap; · simp
      have : ∀ u Γ, amp (fun H => a • v H) u Γ = a * amp v u Γ := fun u Γ => by
        simp only [amp, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← mul_sum, mul_div_assoc]
      simp only [compressed, this, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp [mul_pow])
    (e := e) fun V ⟨p, a⟩ x => by
      by_cases k : p
      swap; · exact Or.inl (funext fun _ => if_neg k)
      refine Or.inr ?_
      simp only [ULift.up.injEq, Prod.mk.injEq, eq_iff_iff, k, iff_true]
      refine (congrArg _ ?_).trans_le ((hid V a x).trans_eq (congrArg (e * P.passes ·) ?_)) <;> ext V' c o H'
      · exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, c, b.1, d⟩, fun ⟨a, c, b, Z, d⟩ => ⟨⟨a, ⟨b, Z, d.1⟩, c⟩, Z, d⟩⟩
      · tauto
  refine le_trans ?_ (this.trans ((mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun H' _ => ?_) e0).trans_eq (mul_comm _ _)))
  · refine expect_le_expect fun H' _ => ?_
    rw [Prog.nodes, ← Prog.views_nodes (H' := H') _ P []]
    refine Prog.views_mono (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun V c o _ _ => ?_) P _ _ (P.all_true _) trivial
    cases o with
    | close Z =>
      by_cases k : c.closes = r
      swap; · simp [k, φ]
      simp only [k, φ, if_true, Op.close.injEq, exists_eq_left', exists_eq', and_self, compressed_eq, ← sum_filter]
      exact cut_union _ fun b _ ⟨x, m, a⟩ => ⟨x, mem_filter.2 ⟨mem_univ _, (mem_sdiff.1 m).1⟩, a⟩
    | _ => simp
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (close_mass P H' r) (Nat.cast_nonneg T)).trans_eq (mul_one _))
    have := P.sum_mul (f := fun c o => if c.closes = r ∧ ∃ Z, o = .close Z then mass (c.ψ · H') else 0) (g := fun _ => 0) T .start
    simp only [mul_zero] at this
    rw [Prog.nodes, ← this, ← Prog.views_nodes (H' := H') _ P []]
    refine Prog.views_mono (fun _ c => c.Small) (fun _ _ o e _ s => s.next o e) (fun V c o _ s => ?_) P _ _
      (P.all_true _) small_start
    by_cases k : c.closes = r ∧ ∃ Z, o = .close Z
    swap; · simp [φ, k]
    have m : mass (c.ψ · H') = ∑ u, ∑ Γ, ‖amp (c.ψ · H') u Γ‖ ^ 2 := by
      simp only [amp_view, ← sum_div, mass, nm_sq, Fintype.expect_eq_sum_div_card]
      rw [sum_comm]
    simp only [φ, if_pos k, m, compressed, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun u _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun Γ _ => ?_
    refine le_trans (le_of_eq (b := entries Γ * ‖amp (c.ψ · H') u Γ‖ ^ 2) (by
      rw [entries, card_filter, Nat.cast_sum, sum_mul]
      exact sum_congr rfl fun x _ => by by_cases a : Γ x = none <;> simp [a])) ?_
    by_cases z : amp (c.ψ · H') u Γ = 0
    · simp [z]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s H' (u, Γ) z).trans u.1.is_le) (sq_nonneg _)

/-- A Close before the first round costs nothing. -/
theorem beta_zero {r : ℕ} (early : P.All (fun c o => ∀ Z, o = .close Z → c.closes = r → c.rounds = 0) .start) :
    P.beta r = 0 := by
  refine le_antisymm (expect_le univ_nonempty fun H' _ => ?_) (expect_nonneg fun H' _ => Prog.sum_nonneg
    (fun c o => by split; split_ifs; exacts [compressed_nonneg _ _, le_rfl, le_rfl]) (fun _ => le_rfl) _ _)
  rw [Prog.nodes, ← Prog.views_nodes (H' := H') _ P []]
  refine (Prog.views_mono (f' := fun _ _ _ => 0) (fun _ c => c.rounds = 0 → ∃ i, ∀ H, c.ψ H H' = i) (fun _ c o e _ s z => ?_)
    (fun V c o a s => ?_) P _ _ early fun _ => ⟨_, fun _ => rfl⟩).trans_eq (by simpa using P.views_sum (H' := H') (∅ : Finset Unit) 0 0 _ _)
  · have r : ¬ o.IsRound := fun r => by cases o <;> first | exact r.elim | simp [Cfg.next] at z
    obtain ⟨i, h⟩ := s (by cases o <;> first | exact z | exact (r trivial).elim)
    exact ⟨o.kraus 0 H' e i, fun H => by simp only [Cfg.next, h, free_of_not_round H' o r e]⟩
  · cases o with
    | close Z =>
      dsimp only
      split_ifs with k
      swap; · rfl
      obtain ⟨i, h⟩ := s (a Z rfl k)
      simp only [h]
      refine le_of_eq (sum_eq_zero fun u _ => sum_eq_zero fun Γ _ => ?_)
      split_ifs with b
      · obtain ⟨x, -, b⟩ := b
        rw [show amp (fun _ => i) u Γ = 0 from by_contra fun z => b (by rw [amp_const z])]; simp
      · rfl
    | _ => exact le_rfl

end OracleKit
