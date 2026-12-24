import Glaze.Game.Quantum.Proof.Pool.Plan
import Glaze.Game.Proof.Sessions.StepsCosts
import Quantum.Extract.Proof.ExactFront
/-! # The pool against quantum calls: what the clerk calls -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Clerked
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Finset hiding image
open Sess (Costs)

/-! ## Weighted counts with a test of the result -/
section Rules
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {a b n : ℕ} {P : α → Prop} {P' : β → Prop}
/-- On each path the calls cost at most `n`, and the result meets `P`. -/
def Bills (c : Q → ℕ) (P : α → Prop) : Prog Q R α → ℕ → Prop
  | .ret a, _ => P a
  | .draw p k, n => ∀ b ∈ p.support, Bills c P (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Bills c P (k r) (n - c x)
namespace Bills
theorem mono {p : Prog Q R α} (h : Bills c P p a) (l : a ≤ b) : Bills c P p b := by
  induction p generalizing a b with
  | ret x => exact h
  | draw q k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem pure {x : α} (h : P x) : Bills c P (Pure.pure x : Prog Q R α) n := h
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Bills c P p a) (hf : ∀ x, P x → Bills c P' (f x) b) (l : a + b ≤ n) :
    Bills c P' (p >>= f) n := by
  induction p generalizing a n with
  | ret x => exact (hf x hp).mono (by omega)
  | draw q k ih => exact fun x hx => ih x (hp x hx) l
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => ih r (hp.2 r) (by have := hp.1; omega)⟩
theorem map {p : Prog Q R α} {f : α → β} (hp : Bills c (fun x => P' (f x)) p n) : Bills c P' (f <$> p) n :=
  hp.bind (b := 0) (fun _ h => h) le_rfl
theorem of_costs {p : Prog Q R α} (hp : Costs c p n) (all : ∀ x, P x) : Bills c P p n := by
  induction p generalizing n with
  | ret x => exact all x
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem mapped {p : Prog Q R α} {f : α → β} (hp : Costs c p n) (all : ∀ x, P' (f x)) : Bills c P' (f <$> p) n := map (of_costs hp all)
/-- A first part whose result is not tested. -/
theorem first {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs c p a) (hf : ∀ x, Bills c P' (f x) b) (l : a + b ≤ n) :
    Bills c P' (p >>= f) n := (of_costs (P := fun _ => True) hp fun _ => trivial).bind (fun x _ => hf x) l
theorem ite {C : Prop} {_ : Decidable C} {p p' : Prog Q R α} (h : C → Bills c P p n) (h' : Bills c P p' n) :
    Bills c P (if C then p else p') n := by split_ifs with e; exacts [h e, h']
theorem elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Bills c P p n) (h' : ∀ x, o = some x → Bills c P (f x) n) :
    Bills c P (o.elim p f) n := by cases o; exacts [h, h' _ rfl]
theorem foldlM {l : List β} {f : α → β → Prog Q R α} (hf : ∀ s x, P s → Bills c P (f s x) a) {s : α} (hs : P s) (le : l.length * a ≤ n) :
    Bills c P (l.foldlM f s) n := by
  induction l generalizing s n with
  | nil => exact hs
  | cons x l ih => exact (hf s x hs).bind (fun _ h => ih h le_rfl) (by rwa [List.length_cons, Nat.succ_mul, Nat.add_comm] at le)
/-- The host answers each call within its weight, on the states of an invariant. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Bills c' (I ·.2) (h x s) (c x))
    {p : Prog Q R α} (hp : Costs c p n) {s : σ} (hs : I s) : Bills c' (I ·.2) (p.serve h s) n := by
  induction p generalizing n s with
  | ret x => exact hs
  | draw q k ih => exact fun x hx => ih x (hp x hx) hs
  | ask x k ih => exact (hh x s hs).bind (fun r i => ih r.1 (hp.2 r.1) i) (by have := hp.1; omega)
theorem costs {p : Prog Q R α} (hp : Bills c P p n) : Costs c p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
end Bills
theorem costs_plain {o : Q → Bool} {f : Prog Q R α} {j : ℕ} (e : ∀ x, o x → c x ≤ a) (h : Law.Plain o f j) : Costs c f (j * a) := by
  induction f generalizing j with
  | ret x => trivial
  | draw q k ih => exact h.elim
  | ask x k ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h.2.1
    exact Costs.bind_le (Costs.call (e x h.1)) (fun r => ih r (h.2.2 r)) (by rw [Nat.succ_mul, Nat.add_comm]; rfl)
/-- A shadow pays for the classical calls of its tree, and for the routines at each input of each layer. -/
theorem costs_shadow {S : Regs} {t : Tree S Q R α} {o ok q d h j} (ht : t.Caps o ok q d h) (hok : ∀ f, ok f → Costs c f j)
    (hn : Costs c t.skel n) (ψ) : Costs c (t.shadow ψ) (d * (Fintype.card S.X * j) + n) := by
  induction t generalizing q d h n ψ with
  | ret x => trivial
  | draw p k ih => exact fun x hx => ih x (ht x hx) (hn x hx) ψ
  | ask x k ih => exact Costs.bind_le (Costs.call le_rfl) (fun r => ih r (ht.2 r) (hn.2 r) ψ) (by have := hn.1; omega)
  | act m op k ih => exact fun i _ => ih i (ht.2 i) (hn i (by simp)) _
  | layer l f k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht.2.2.1
    exact Costs.bind_le (Costs.map (Costs.each fun _ => hok _ (ht.1 _))) (fun _ => ih ht.2.2.2 hn _)
      (by rw [Nat.succ_mul, Nat.add_sub_cancel]; omega)
theorem costs_compress {C T Y : Type} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T) {S : Regs}
    {t : Extract.Player S C T Y R α} {w : Call C T Q → ℕ} (hn : Costs w t.skel n) (L) :
    Costs (fun x => w (.other x)) (Extract.compress mark t L).skel n := by
  induction t generalizing n L with
  | ret x => trivial
  | draw p k ih => exact fun x hx => ih x (hn x hx) L
  | ask x k ih =>
    cases x with
    | hash x => exact fun _ _ => (ih _ (hn.2 _) _).mono (Nat.sub_le ..)
    | extract τ => exact fun _ _ => (ih _ (hn.2 _) _).mono (Nat.sub_le ..)
    | other x => exact ⟨hn.1, fun r => ih r (hn.2 r) L⟩
  | act m op k ih => exact fun i hi => ih i (hn i hi) L
  | layer l f k ih => exact fun _ _ => ih hn L
theorem costs_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α}
    (hp : Costs (Sum.elim c fun _ => a) p n) : Costs c (aside ν p) n := by
  refine Costs.map (Costs.serve (fun y T => ?_) hp _)
  rcases y with x | z
  · exact Costs.map (Costs.call le_rfl)
  · simp only [keeps]; split
    exacts [Costs.pure, Costs.sample.map]
end Rules

/-! ## The clerk -/
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {a m o b n : ℕ}
/-- Marks the oracles of the game that slots may call: `H` and the typed oracles of sessions but for masks. -/
def passed : Move (scheme₂ Γ) → Bool
  | .oracle (.inl _) => true | .oracle (.inr (.inl (.mask ..))) => false | .oracle (.inr (.inl _)) => true | _ => false
/-- The weights: `m` for a mask, `o` for an oracle of the pool, `a` for another oracle and `b` for another move. -/
def rate (a m o b : ℕ) : Move (scheme₂ Γ) → ℕ
  | .oracle (.inl _) => a | .oracle (.inr (.inl (.mask ..))) => m | .oracle (.inr (.inl _)) => a | .oracle (.inr (.inr _)) => o | _ => b
def fee (a m o b : ℕ) : Call (Cell₂ Γ) (Label Γ × Dig) (Move (scheme₂ Γ) ⊕ Z ⊕ Mine₂ Γ) → ℕ
  | .other x => Sum.elim (rate a m o b) (fun _ => a) x | _ => 0
def deep (a : ℕ) : Call (Cell₂ Γ) (Label Γ × Dig) (Mine₂ Γ) → ℕ | .other _ => a | _ => 0
theorem costs_inside {p : Deep₂ Γ α} (h : Costs (deep a) p n) : Costs (fee a m o b) (inside (V := V) p) n :=
  h.via fun x => by cases x <;> exact Costs.call le_rfl
theorem costs_mine (z : Mine₂ Γ) : Costs (fee a m o b) (inside (V := V) (mine₂ z)) a := costs_inside (Costs.call le_rfl)
theorem costs_commitment (s : Lists Γ) (h x salt) : Costs (fee a m o b) (inside (V := V) (s.commitment h x salt)) 0 :=
  costs_inside (Costs.elim (Costs.call le_rfl) fun _ => Costs.ite Costs.pure (Costs.call le_rfl))
theorem costs_find (s : Lists Γ) (h cm) : Costs (fee a m o b) (inside (V := V) (s.find h cm)) 0 :=
  costs_inside (Costs.ite Costs.pure (Costs.map (Costs.call le_rfl)))
theorem costs_outside (x : Move (scheme₂ Γ)) : Costs (fee a m o b) (outside (V := V) x) (rate a m o b x) := Costs.call le_rfl
theorem costs_given (z : Ora₂ Γ) : Costs (fee a m o b) (given₂ (V := V) z) o := Costs.call le_rfl
theorem costs_excess (z : Ora₂ Γ) [Sub z.Ans] : Costs (fee a m o b) (excess (V := V) z) (a + o) :=
  (costs_mine _).bind fun _ => (costs_given _).bind_free fun _ => Costs.pure
/-- No pool at the clerk has more than `2¹⁶` attempts. -/
def Small (s : Clerk Γ) : Prop := ∀ i id p, s.chair i id = some p → p.size ≤ 2 ^ 16
variable {s : Clerk Γ} (hs : Small s) (hN : Γ.ρ.N ≤ 20)
theorem Small.sit (hs : Small s) {i id} {p : Chair Γ} (hp : p.size ≤ 2 ^ 16) : Small (s.sit i id p) := fun l j u e => by
  by_cases c : l = i
  · subst c
    by_cases d : j = id
    · subst d; simp only [Clerk.sit, update_self, Option.some.injEq] at e; exact e ▸ hp
    · simp only [Clerk.sit, update_self, update_of_ne d] at e; exact hs _ _ _ e
  · simp only [Clerk.sit, update_of_ne c] at e; exact hs _ _ _ e
theorem length_set (S : Finset (Party Γ.ρ)) : S.toList.length ≤ Γ.ρ.N := by
  rw [length_toList]; exact (card_le_univ S).trans (Fintype.card_fin _).le
include hs
theorem bills_copy (zs) : Bills (fee a m o b) Small (s.copy (V := V) zs) (zs.length * o) := by
  refine .foldlM (fun _ _ h => .ite (fun _ => ?_) (.pure h)) hs le_rfl
  exact .mapped (costs_given _) fun _ => by exact h
theorem bills_expose (z z' under) {l : ℕ} (hl : ∀ x, (under x).length ≤ l) :
    Bills (fee a m o b) Small (s.expose (V := V) z z' under) (o + l * o) :=
  .ite (fun _ => .first (costs_given _) (fun _ => (bills_copy (by exact hs) _).mono (Nat.mul_le_mul_right o (hl _))) le_rfl) (.pure hs)
theorem bills_replace (i h cm) : Bills (fee a m o b) Small (s.replace (V := V) i h cm) o := by
  rw [Clerk.replace]; split
  exacts [hs, .first (costs_find ..) (fun _ => .first (b := 0) (costs_given _) (fun _ => hs) le_rfl) (by omega)]
include hN
theorem bills_tosses (id) : Bills (fee a m o b) Small (s.tosses (V := V) id) (a + 26214440 * o) := by
  refine .first (costs_outside _) (fun y => .foldlM (a := o + (1 + 20 * 2 ^ 16) * o) (fun s i h => .elim (.pure h) ?_) hs
    (n := 26214440 * o) ?_) le_rfl
  · rintro ⟨p, x⟩ e
    have hp : p.size ≤ 2 ^ 16 := by
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, ⟨e, -⟩, _, -, rfl, -⟩ := e
      exact h _ _ _ e
    refine bills_expose h _ _ _ fun seed => ?_
    rw [List.length_cons, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate_nat]
    have := Nat.mul_le_mul ((length_set p.set).trans hN) hp
    omega
  · rw [List.length_finRange]; exact (Nat.mul_le_mul_right _ hN).trans (by omega)
theorem bills_checks (id) : Bills (fee a m o b) Small (s.checks (V := V) id) (26214440 * o) := by
  refine .foldlM (a := o + 2 ^ 16 * o + o) (fun s i h => .elim (.pure h) ?_) hs ?_
  · rintro ⟨p, x⟩ e
    have hp : p.size ≤ 2 ^ 16 := by
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, ⟨e, -⟩, _, -, rfl, -⟩ := e
      exact h _ _ _ e
    exact (bills_expose h _ _ _ (l := 2 ^ 16) fun seed => by simpa using hp).bind (b := o) (fun t ht => (bills_copy ht [_]).mono (one_mul o).le) le_rfl
  · rw [List.length_finRange]; exact (Nat.mul_le_mul_right _ hN).trans (by omega)
theorem bills_before (i id) {p : Chair Γ} (hp : p.size ≤ 2 ^ 16) (x) : Bills (fee a m o b) (Small ·.2) (s.before (V := V) i id p x) (40 * o) := by
  have fits (kind S cms y) : Costs (fee a m o b) (s.fits (V := V) kind id S cms y) (40 * o) :=
    (Costs.map (Costs.forMembers fun _ => costs_commitment ..)).mono (Nat.zero_le _)
  cases x with
  | pool2 _ lines =>
    refine .ite (fun _ => .bind (b := 0) (.foldlM (a := o + o) (fun t l h => (bills_replace h ..).bind (fun _ h => bills_replace h ..) le_rfl) hs
      (n := 40 * o) ?_) (fun _ h => h) le_rfl) hs
    exact (Nat.mul_le_mul_right _ ((length_set _).trans hN)).trans (by omega)
  | pool3 | pool5 | pool7 => exact .ite (fun _ => .mapped (fits ..) fun _ => hs) hs
  | pool6 _ commits =>
    refine .ite (fun _ => .first (a := 0) (Costs.foldlM (a := 0) (fun _ _ => costs_find ..) _) (fun t => .first (b := 0)
      (Costs.forMembers fun _ => costs_given _) (fun _ => Small.sit (by exact hs) hp) le_rfl) ?_) hs
    have := Nat.mul_le_mul_right o hN
    omega
  | _ => exact hs
variable (C : Finset (Party Γ.ρ))
theorem bills_after (i id) {p : Chair Γ} (hp : p.size ≤ 2 ^ 16) (x y) :
    Bills (fee a m o b) (Small ·.2) (s.after (V := V) C i id p x y) (26214440 * (a + o)) := by
  unfold Clerk.after
  split
  · refine .map (.mono (a := a + 26214440 * o) ?_ (by omega))
    refine bills_tosses ?_ hN _
    exact Small.sit (by exact hs) hp
  · exact .first (b := 0) (costs_outside _) (fun _ => hs.sit hp) (show a + 0 ≤ _ by omega)
  · refine .map (.mono (a := 26214440 * o) ?_ (by omega))
    refine bills_checks ?_ hN _
    exact Small.sit (by exact hs) hp
  · refine .first (b := 0) (Costs.forMembers fun _ => costs_excess _) (fun _ => Small.sit (by exact hs) hp) ?_
    have := Nat.mul_le_mul_right (a + o) hN
    omega
  · exact Small.sit (by exact hs) hp
  · exact hs.sit hp
  · exact hs
theorem bills_note (i x y) : Bills (fee a m o b) (Small ·.2) (s.note (V := V) C i x y) (20 * m + 20 * a) := by
  unfold Clerk.note
  split
  · exact Small.sit (by exact hs) (min_le_right ..)
  · exact hs
  · split
    · exact .first (Costs.masks (a := m) fun _ => costs_outside _) (fun _ => .first (b := 0) (Costs.masks fun _ => costs_mine _) (fun _ => hs) le_rfl)
        (add_le_add (Nat.mul_le_mul_right m hN) (Nat.mul_le_mul_right a hN))
    · exact hs
  · exact hs
omit hs in
theorem costs_renamed (id S) {B : ℕ} (hB : B * Γ.ρ.K < 2 ^ 16) (last named) :
    Costs (fee a m o b) (s.renamed (V := V) C id S B last named) (26214440 * (a + o)) := by
  refine Costs.bind_free ((Costs.each fun _ => Costs.forMembers fun _ => Costs.map (Costs.forMembers (a := a + o) fun _ => ?_)).mono ?_)
    fun _ => Costs.pure
  · exact costs_excess (.pads ..)
  exact (Nat.mul_le_mul hB.le (Nat.mul_le_mul hN (Nat.mul_le_mul_right _ hN))).trans (by omega)
/-- An oracle call costs one call, and another move costs one move, 20 masks and fewer than `2²⁵ - 20` other calls. -/
theorem bills_clerking (x) : Bills (fee a m o b) (Small ·.2) (clerking (V := V) C x s)
    (if Sum.elim Move.isOracle (fun _ => true) x then a else b + 20 * m + 30000000 * (a + o)) := by
  have out (x : Move (scheme₂ Γ)) {n} (l : rate a m o b x ≤ n) : Bills (fee a m o b) (Small ·.2) ((·, s) <$> outside (V := V) x) n :=
    .mapped ((costs_outside x).mono l) fun _ => hs
  rcases x with ((x | z | z) | ⟨i, run, t | x⟩ | i | ⟨c, x⟩) | z
  · exact out _ le_rfl
  · cases z
    case mask => exact .mapped (costs_mine _) fun _ => hs
    all_goals exact out _ le_rfl
  · refine .mapped ?_ fun _ => hs
    cases z
    case tossCommit | checkCommit | shareCommit => exact (costs_commitment ..).mono (Nat.zero_le _)
    all_goals exact costs_inside (Costs.elim (Costs.ite (Costs.call le_rfl) (Costs.call le_rfl)) fun _ => Costs.pure)
  · exact out _ (show b ≤ b + _ + _ by omega)
  · show Bills _ _ _ (b + 20 * m + 30000000 * (a + o))
    refine .elim (.first (a := b) (costs_outside _) (fun y => ?_) (b := 20 * m + 20 * a) (by omega)) fun id _ => ?_
    · cases y; exacts [hs, .map (bills_note hs hN ..)]
    split
    · exact hs
    split
    · rename_i p e
      refine (bills_before hs hN i id (hs _ _ _ e) x).bind (b := b + 26214440 * (a + o)) ?_ (by omega)
      rintro ⟨x', t⟩ ht
      cases x'
      · exact hs
      refine .first (a := b) (costs_outside _) (fun y => ?_) le_rfl
      cases y
      · exact ht
      refine .map (bills_after ht hN _ _ _ ?_ ..)
      cases e' : t.chair i id
      exacts [hs _ _ _ e, ht _ _ _ e']
    · exact hs
  · exact out _ (show b ≤ b + _ + _ by omega)
  · show Bills _ _ _ (b + 20 * m + 30000000 * (a + o))
    cases c <;> cases x
    case none.make id S B last named =>
      exact .ite (fun e => .first (costs_renamed hN C _ _ e ..) (fun _ => out _ le_rfl) (show _ + b ≤ _ by omega)) hs
    all_goals exact out _ (show b ≤ b + _ + _ by omega)
  · exact .mapped (Costs.call le_rfl) fun _ => hs

end Glaze.Game.Quantum.Pool.Clerked
