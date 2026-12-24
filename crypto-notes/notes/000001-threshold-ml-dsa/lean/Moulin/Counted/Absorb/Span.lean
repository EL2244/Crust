import Moulin.Counted.Absorb.Find
import Moulin.Counted.Stream.Ops
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit
open Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit.Ab'
variable {L : Lent} {a g : ℕ} {A B B' X Y : Ab'} {c : Code} {i l n p q s' : ℕ} {t : Shape} {o : Op}

theorem Gt'.narrow (h : Gt' L a g c A B n) (e : ∀ t x, A.Has t → lay L a g c t = some x → B'.Has x.out) : Gt' L a g c A B' n :=
  ⟨fun t p => let ⟨x, h1, _, h3⟩ := h.out t p; ⟨x, h1, e t x p h1, h3⟩⟩
theorem lay_live' [h : Live' X] (p : (node X Y).Has t) : lay L a g (.op o) t = wired a o t.left t.right := by
  have e := h.out _ p.2.1
  rcases t with (_ | _) | _ | _ | _
  · exact p.1.elim
  · cases e
  · simp only [lay, e]
  · exact p.1.elim
  · exact p.1.elim
theorem lay_live'' [h : Live' Y] (p : (node X Y).Has t) : lay L a g (.op o) t = wired a o t.left t.right := by
  have e := h.out _ p.2.2
  rcases t with (_ | _) | _ | _ | _
  · exact p.1.elim
  · cases e
  · simp only [lay, e]; split <;> first | rfl | simp_all
  · exact p.1.elim
  · exact p.1.elim
theorem span_width (h : (span l p).Has t) : 1 ≤ t.width ∧ l ≤ t.width ∧ t.width ≤ p := by
  obtain ⟨_, h1, h2, rfl⟩ := h; exact ⟨h1.1, h1.2, h2⟩
class Less (b c : Bool) : Prop where out : b = c
instance {b : Bool} : Less b b := ⟨rfl⟩
theorem via_reg (h : Gt' L a g c (node (reg p) Y) B n) : Gt' L a g c (node (span l p) Y) B n := h.from (nodes (span_reg le_rfl) (.refl _))
instance (priority := 820) gt_shrSpan' : Gt' L a g (.op .shr) (node (span l p) (kn (num i))) (Ab'.nat (p - i) 0)
    (i.size + 2 + (2 * p + i.size) / 2 ^ 64) := via_reg gt_shrReg
instance (priority := 850) gt_shrSpan [h : Less (Nat.ble (i + 1) l) true] : Gt' L a g (.op .shr) (node (span l p) (kn (num i))) (span (l - i) (p - i))
    (i.size + 2 + (2 * p + i.size) / 2 ^ 64) := gt_shrSpan'.narrow fun t x u e => by
  have : i + 1 ≤ l := Nat.le_of_ble_eq_true h.out
  have := span_width u.2.1
  rw [lay_live' u, show t.right = .known (num i) from u.2.2] at e
  cases e; exact span_bits (by change 1 ≤ _ - i; omega) (by change _ ≤ _ - i; omega) (by change _ - i ≤ _; omega)
instance (priority := 850) gt_lowSpan [z : NeZero i] : Gt' L a g (.op .low) (node (span l p) (kn (num i))) (span (l - (l - i)) (min p i))
    (i.size + 2 + (2 * p + i.size) / 2 ^ 64) := (via_reg gt_lowReg).narrow fun t x u e => by
  have := z.pos; have := span_width u.2.1
  rw [lay_live' u, show t.right = .known (num i) from u.2.2] at e
  cases e; exact span_bits (by change 1 ≤ min _ i; omega) (by change _ ≤ min _ i; omega) (by change min _ i ≤ _; omega)
instance (priority := 850) gt_shlSpan : Gt' L a g (.op .shl) (node (span l p) (kn (num i))) (span (l + i) (p + i))
    (i.size + 2 + (2 * p + 2 * i) / 2 ^ 64) := (via_reg gt_shlReg).narrow fun t x u e => by
  have := span_width u.2.1
  rw [lay_live' u, show t.right = .known (num i) from u.2.2] at e
  cases e; exact span_bits (by change 1 ≤ _ + i; omega) (by change _ ≤ _ + i; omega) (by change _ + i ≤ _; omega)
variable [hy : Wid' Y q s']
instance (priority := 850) gt_addSpan : Gt' L a g (.op .add) (node (span l p) Y) (span l (max p q + 1))
    (p + q + 2 + (2 * p + 2 * q + 1) / 2 ^ 64) := (via_reg gt_addReg).narrow fun t x u e => by
  have := span_width u.2.1; have := u.2.2.width.trans hy.out.1
  rw [lay_live' u] at e
  simp only [wired, laid] at e
  cases e; exact span_bits (w' := max t.left.width t.right.width + 1) (by omega) (by omega) (by omega)
instance (priority := 840) gt_addSpan' : Gt' L a g (.op .add) (node Y (span l p)) (span l (max q p + 1))
    (q + p + 2 + (2 * p + 2 * q + 1) / 2 ^ 64) := (gt_addReg'.from (nodes (.refl _) (span_reg le_rfl))).narrow fun t x u e => by
  have := span_width u.2.2; have := u.2.1.width.trans hy.out.1
  rw [lay_live'' u] at e
  simp only [wired, laid] at e
  cases e; exact span_bits (w' := max t.left.width t.right.width + 1) (by omega) (by omega) (by omega)
instance (priority := 850) gt_subSpan : Gt' L a g (.op .sub) (node (span l p) Y) (span l p) (p + q + 2 + (2 * p + q) / 2 ^ 64) :=
  (via_reg gt_subReg).narrow fun t x u e => by
    have := span_width u.2.1
    rw [lay_live' u] at e
    simp only [wired, laid] at e
    cases e; exact span_bits (by omega) (by omega) (by omega)
instance (priority := 850) gt_bitsSpan : Gt' L a g (.op .bits) (node (span l p) Y) (span 1 p.size) (p + q + 0 + s' + 2 + (2 * p + q) / 2 ^ 64) :=
  gt_bits'.narrow fun t x u e => by
    have := span_width u.2.1
    have z : 1 ≤ t.left.width.size := Nat.size_pos.2 this.1
    rw [lay_live' u] at e
    simp only [wired, laid] at e
    cases e; exact span_bits z z (Nat.size_le_size this.2.2)
instance (priority := 850) gt_shrLive [h : Live' Y] : Gt' L a g (.op .shr) (node (span l p) Y) (span l p)
    (p * (q + 1) + q + 0 + s' + 2 + (2 * p + q) / 2 ^ 64) := gt_shr'.narrow fun t x u e => by
  have := span_width u.2.1
  rw [lay_live' u] at e
  simp only [wired, laid, h.out _ u.2.2] at e
  cases e; exact span_bits (by omega) (by omega) (by omega)
instance (priority := 850) gt_eqLive [h : Live' X] {k k' r r' s : ℕ} [Wid' X p s] [Txt' X k] [Txt' Y k'] [Wire' X r] [Wire' Y r'] :
    Gt' L a g (.op .eq) (node X Y) (span 1 1) (k + k' + r + r' + 2 + (p + q + 1) / 2 ^ 64) := gt_eq'.narrow fun t x u e => by
  rw [lay_live' u] at e
  simp only [wired, laid] at e
  cases e; exact span_bits (w' := 1) le_rfl le_rfl le_rfl
omit hy
class Joins (P Q : Ab') (U : outParam Ab') : Prop where out : ∀ t t', P.Has t → Q.Has t' → U.Has (t.join t')
variable {P Q U P' Q' U' : Ab'} {w w' s l' k k' m n' : ℕ} {f f' : Code}
instance (priority := low) [h : Cover P Q U] : Joins P Q U := ⟨fun t t' u u' => h.out.2.2.out _ _ (h.out.1 _ u) (h.out.2.1 _ u')⟩
theorem joins_nat : Joins (span l w) (Ab'.nat w' s) (span l (max w w')) := ⟨fun _ t' ⟨_, h1, h2, e⟩ u => by
  subst e
  rcases t' with (_ | _) | _ | _ | _
  · exact ⟨_, ⟨le_max_of_le_left h1.1, le_max_of_le_left h1.2⟩, max_le_max h2 u.2, rfl⟩
  all_goals first
    | exact u.elim
    | (obtain ⟨u1, u2, u3⟩ := u
       simp only [Shape.left, Shape.right, Val.fst, Val.snd] at u2 u3
       refine ⟨_, ⟨le_max_of_le_left h1.1, le_max_of_le_left h1.2⟩, max_le_max h2 u1, ?_⟩
       simp only [Shape.join, Shape.left, Shape.right, Val.fst, Val.snd]; rw [u2, u3]; rfl)⟩
theorem joins_nat' : Joins (Ab'.nat w' s) (span l w) (span l (max w' w)) := ⟨fun t _ u ⟨_, h1, h2, e⟩ => by
  subst e
  rcases t with (_ | ⟨x, y⟩) | _ | _ | _
  · exact ⟨_, ⟨le_max_of_le_left h1.1, le_max_of_le_left h1.2⟩, max_le (le_max_of_le_right h2) (le_max_of_le_left u.2), rfl⟩
  · obtain ⟨-, ⟨⟩, ⟨⟩⟩ := u; exact ⟨_, h1, le_max_of_le_right h2, rfl⟩
  · obtain ⟨-, rfl, rfl⟩ : _ ∧ _ = _ ∧ _ = _ := u; exact ⟨_, h1, le_max_of_le_right h2, rfl⟩
  · obtain ⟨u1, rfl, rfl⟩ : _ ∧ _ = _ ∧ _ = _ := u
    exact ⟨_, ⟨le_max_of_le_right h1.1, le_max_of_le_right h1.2⟩, max_le_max u1 h2, rfl⟩
  · exact u.elim⟩
instance : Joins (Ab'.nat w' s) (span l w) (span l (max w' w)) := joins_nat'
instance : Joins (span l w) (kn (num i)) (span l (max w i.size)) :=
  ⟨fun _ _ u u' => (joins_nat (s := i.size)).out _ _ u (known_nat le_rfl le_rfl _ u')⟩
instance : Joins (kn (num i)) (span l w) (span l (max i.size w)) :=
  ⟨fun _ _ u u' => (joins_nat' (s := i.size)).out _ _ (known_nat le_rfl le_rfl _ u) u'⟩
theorem gt_joins {b : Code} (h₀ : Gt' L a g b A (span l w) m) (h : Gt' L a g f A P n) (h' : Gt' L a g f' A Q n') (o : Joins P Q U)
    (t₁ : U.txt ≤ k) (t₂ : P.txt ≤ k') (r : U.rd .all ≤ i) : Gt' L a g (.ite b f f') A U (m + (n + n' + k + k' + w + i + 2)) := ⟨fun t u => by
  obtain ⟨⟨_, k₀, κ⟩, e₀, ⟨w', -, h2, rfl⟩, c₀⟩ := h₀.out t u
  obtain ⟨x, e, p, c⟩ := h.out t u
  obtain ⟨y, e', p', c'⟩ := h'.out t u
  have j := o.out _ _ p p'
  have := j.text; have := p.text
  refine ⟨_, by simp only [lay, e₀, e, e', Option.bind_eq_bind, Option.bind_some]; rfl, j, fun d => ?_⟩
  have := j.reads d.le_all'; have := c₀ (.part (w' + 1) .none .none); have := c ((x.out.join y.out).trim d); have := c' ((x.out.join y.out).trim d); have := c₀ .none
  dsimp only at *
  split <;> simp only <;> omega⟩
instance (priority := 900) branch_span [h : Gt' L a g f A P n] [h' : Gt' L a g f' A Q n'] [o : Joins P Q U] [t₁ : Txt' U k] [t₂ : Txt' P k']
    [r : Wire' U i] : Branch L a g (span l w) f f' A U (n + n' + k + k' + w + i + 2) := ⟨fun _ _ h₀ => gt_joins h₀ h h' o t₁.out t₂.out r.out⟩
end Cost.Circuit
