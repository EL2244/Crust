import Graupel.Adaptive.Quantum.Proof.After.Tools
import Graupel.Adaptive.Quantum.Proof.CoinTop
/-! # After influenced keys, with calls in superposition: the coin of a list is fresh -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Falls.Wide (Setting Memory Dealt Table' Waiting Good)
open Graupel.Falls.Wide.Steady (Agree Owes Exit.Box Exit.Left Exit.Right Exit.Calm Exit.boxAt Exit.judge)
variable (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool) (B : Asker S E)
namespace Coins
/-- The tables of the game with fresh coins, among those of the layer and the box. -/
def part : Up.Part (realPads S F n N rel) ((tossing S F n N rel).comp (Toss.Steady.ideal Wide.coins)).ν where
  e | .coin z => .inr (.inl z) | .fresh z => .inr (.inr z) | z => .inl z
  m | .coin _ | .fresh _ | .top _ | .seal _ | .own _ | .gate _ | .pad _ | .place _ | .prf .. => id
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  law z := by cases z <;> exact PMF.map_id _
/-- The states before the change: no coin was drawn or claimed. -/
def Start (s : Exit.Left E) (s' : Exit.Right E) (w : Exit.Box × Unit) : Prop :=
  (s.Same s' ∧ s.pads = s'.pads) ∧ w.1 = ⟨0, [], [], false⟩
section
variable {g g' : (z : Table') → z.Ans} {b : Wide.coins.X ⊕ Wide.coins.K × Digest → Digest}
  (same : ∀ z, (∀ p, z ≠ .coin p) → (∀ p, z ≠ .fresh p) → g' z = g z) (base : ∀ p, g' (.coin p) = b (.inl p))
  (new : ∀ z, g' (.fresh z) = b (.inr z))
include same base
theorem early (P : Setting E) (κ : Dealt) : Early (Wide.waiting P κ (Wide.Steady.Exit.padAt P) Wide.Steady.boxed) (Wide.Steady.Exit.extraL P)
    (Exit.judge g g' b) (Wide.waiting P κ (Wide.Steady.Exit.padAt P) Wide.Steady.fresh) (Wide.Steady.Exit.extraR P)
    (fun _ _ => Start) 0 0 := by
  refine ⟨fun _ _ _ _ _ _ _ r => r, fun C s s' => ?_, ?_⟩
  · by_cases e : s.Same s' ∧ s.pads = s'.pads
    · rw [show Start s s' = fun w => w.1 = ⟨0, [], [], false⟩ from funext fun _ => propext (and_iff_right e)]
      exact Wide.Steady.Exit.reads (P := P) (m := fresh C) same base e.1 e.2 (fun _ _ => by simp) 0
    · exact ⟨fun _ _ _ r => (e r.1).elim, fun _ _ _ _ r => (e r.1).elim, fun _ _ _ r => (e r.1).elim, fun _ _ _ _ _ _ r => (e r.1).elim,
        fun _ _ _ _ _ r => (e r.1).elim, fun _ _ _ _ _ r => (e r.1).elim⟩
  · rintro C i k ⟨s1, s2, s3, s4, s5, p, c⟩ ⟨_, _, _, _, _, _, c'⟩ w - ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, r⟩
    exact Judge.ret _ ⟨rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, r⟩
include new
/-- From the change on, the games are those with no change. -/
theorem late {κ m s s' v t} (G : Good (Wide.Steady.setting F n N κ) m) (r : Exit.Calm (Wide.Steady.setting F n N κ) m s s' t) (p) :
    val ((Exit.boxAt b).under (Wide.Steady.tossing F n N rel) g).host ((Exit.boxAt b).under (Wide.Steady.tossing F n N rel) g).fin p
      ((κ, m, s, v), t) ≤ val (bottom.under (Wide.Steady.realPads F n N rel) g').host (bottom.under (Wide.Steady.realPads F n N rel) g').fin p
      ((κ, m, s', v), ()) := by
  refine Wide.Steady.val_lost F n N rel (Exit.boxAt b) bottom g g'
    (fun κ m s s' w => s.2 = s'.2 ∧ Good (Wide.Steady.setting F n N κ) m ∧ Exit.Calm (Wide.Steady.setting F n N κ) m s.1 s'.1 w.1) (·.bad)
    Wide.Steady.Exit.bad_stays (fun v t d => ?_) (fun _ z => Wide.Steady.Exit.cells same (.top z)) (fun κ m s s' t _ v r => indB_le ?_) ?_
    ⟨rfl, G, r⟩ p
  · rcases d with d | rfl <;> simp [indB, *]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.2.2.1.1, ← r.2.2.2.1]; tauto
  · rintro κ x m ⟨s, v⟩ ⟨s', _⟩ ⟨t, _⟩ ⟨rfl, G, r⟩ live d
    exact Wide.Steady.Exit.step same base new x G live r d v
end
theorem claimed (n1 : 1 ≤ n) : (Toss.Steady.ideal Wide.coins).chance ((tossing S F n N rel).run B) ≤ (realPads S F n N rel).chance B := by
  have : ∀ z, Countable (((tossing S F n N rel).comp (Toss.Steady.ideal Wide.coins)).V z) := fun
    | .inl z => Wide.table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  rw [← chance_comp]
  refine Up.compare' (.self _) (part S F n N rel) B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  let gL (z : Table') : z.Ans := g (.inl z); let gR : (z : Table') → z.Ans := (part S F n N rel).pull g
  have same (z : Table') (a : ∀ p, z ≠ .coin p) (c : ∀ p, z ≠ .fresh p) : gR z = gL z := by
    cases z <;> first | rfl | exact absurd rfl (a _) | exact absurd rfl (c _)
  refine loaded_le S F n N rel (Exit.boxAt fun z => g (.inr z)) bottom gL gR rfl rfl n1 (fun _ => rfl) (fun _ => Start)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun z => Wide.Steady.Exit.cells same (.top z)) (early same fun _ => rfl)
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ ?_ B
  rintro C d ⟨s1, s2, s3, s4, s5, p, c⟩ ⟨_, _, _, _, _, _, c'⟩ ⟨_, ⟨⟩⟩ few ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ K
  refine Judge.ret _ fun h κ q => late (named F h) n N rel (g := covered gL K) (g' := covered gR K) (fun z a c => ?_) (fun _ => rfl)
    (fun _ => rfl) (good_fresh _ few d).2 ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr ⟨rfl, fun _ u => absurd u List.not_mem_nil⟩⟩ q
  exact congrArg (fun u => (written (padsOf gL K) z).getD u) (same z a c)
theorem profile : (tossing S F n N rel).Profile (isOra S) Toss.Steady.Call.isLook (max · 2) :=
  loaded_profile S F n N rel Wide.Steady.Exit.weigh
theorem own (n1 : 1 ≤ n) {m : ℕ} (h : Sends (isOra S) B m) {c : Toss.Steady.Call Wide.coins → Bool} (l : ∀ x, c x → x.isLook ∨ x.reads) :
    (tossing S F n N rel).Own (isOra S) (onBelow c) B (2 * m) := by
  have := loaded_own S F n N rel (w := Wide.Steady.Exit.rated) (c := c) (up := fun z => Wide.table (.top z))
    (code := fun P κ => Wide.waiting P κ (Wide.Steady.Exit.padAt P) Wide.Steady.boxed) (extra := fun P => Wide.Steady.Exit.extraL P)
    (s₀ := Waiting.start (.start : Book (Wide.Input E)) fun _ => []) (ok := fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad)
    (enter := fun v s => pure { s with gate := { s.gate with value := v } }) (fun y => Wide.Steady.Exit.marks l (.inl y)) 0 2 n1
    (Owes fun _ => none) (fun _ _ _ _ _ _ l r => ⟨by have := r.1; omega, r.2⟩) (fun _ _ _ _ _ _ l r => ⟨r.1.trans l, r.2⟩)
    (fun _ _ _ z k u r => ⟨Nat.zero_le _, fun a => ⟨a, rfl, r⟩⟩)
    (fun P κ i k s s' u r => (Wide.Steady.Exit.owed P κ).mark _ i k s s' u ⟨by have := r.1; dsimp only at *; omega, r.2⟩)
    (fun P κ => message_spent (Wide.Steady.Exit.owed P κ) (Wide.Steady.owes_value Wide.Steady.boxed P κ (Wide.Steady.Exit.padAt P) (fun _ => rfl) _)
      (Wide.Steady.Exit.owed_before P) (Wide.Steady.Exit.owed_after P) le_rfl)
    (fun k => ⟨(Nat.zero_add k).le, nofun⟩) (fun K v k s s' u r => ⟨s, le_trans (by exact Nat.add_le_add_left (Nat.le_add_right ..) _) r.1, r.2⟩) h
  rw [show 11 * 0 + 2 * m = 2 * m from Nat.zero_add _] at this; exact this
end Coins
theorem tosses_le : Tosses := fun S E F n N rel B n1 _ _ v m pos gains sends => by
  have pr := Coins.profile S F n N rel
  have κ : Dealt := ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)
  have passed := (passes _ _ _ _ _ _ _ _ (tossing S F n N rel) _ _ _ pr).1 ⟨.inl (false, κ, .start, .start .start fun _ => [])⟩ B v (2 * m)
    (Coins.own S F n N rel B n1 sends fun _ => .inl) gains
  have near := Toss.Steady.bound Wide.coins _ (v.under (max · 2) (2 * m)) (2 * m) (fun _ _ _ _ h => pos _ _ _ _ h) passed
    (Wide.Steady.calls_own pr (by rintro (_ | _ | _ | _ | _) h <;> first | rfl | cases h) (Coins.own S F n N rel B n1 sends fun _ => .inr) ())
  simp only [Gains.under, show max 1 2 = 2 from rfl, show 2 * m + 1 * (2 * m) = 4 * m by omega] at near
  exact chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (Coins.claimed S F n N rel B n1) _) le_rfl near
end Graupel.Adaptive.After.Steady
