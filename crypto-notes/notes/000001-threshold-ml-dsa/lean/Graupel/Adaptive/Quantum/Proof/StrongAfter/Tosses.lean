import Graupel.Adaptive.Quantum.Proof.Strong.Tosses
import Graupel.Adaptive.Quantum.Proof.StrongAfter.WaitsTools
/-! # After influenced keys, for any verdict: the coin of a list is fresh -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Adaptive.After.Steady (Coins.Start Coins.early)
open Graupel.Adaptive.Strong (Verdict)
open Graupel.Adaptive.Strong.TossHop (ended_from own_relast cells_free)
open Graupel.Falls.Wide (Dealt Table' Good)
open Graupel.Falls.Wide.Steady (Exit.Calm Exit.boxAt)
namespace TossHop
variable (S : Source) {E : Evaluator} {α : Type} (F : Primitives E) (n N : ℕ) (fin : Verdict E α) (B : Asking S E α)
/-- From the change on, the games are those with no change. -/
theorem late {g g' : (z : Table') → z.Ans} {b : Wide.coins.X ⊕ Wide.coins.K × Digest → Digest}
    (same : ∀ z, (∀ p, z ≠ .coin p) → (∀ p, z ≠ .fresh p) → g' z = g z) (base : ∀ p, g' (.coin p) = b (.inl p))
    (new : ∀ z, g' (.fresh z) = b (.inr z)) {κ m s s' v t} (G : Good (Wide.Steady.setting F n N κ) m)
    (r : Exit.Calm (Wide.Steady.setting F n N κ) m s s' t) (p) :
    val ((Exit.boxAt b).under (Adaptive.Strong.tossing F n N fin) g).host ((Exit.boxAt b).under (Adaptive.Strong.tossing F n N fin) g).fin p
      ((κ, m, s, v), t) ≤ val (bottom.under (Adaptive.Strong.realPads F n N fin) g').host
      (bottom.under (Adaptive.Strong.realPads F n N fin) g').fin p ((κ, m, s', v), ()) := by
  refine ended_from F n N fin (Exit.boxAt b) bottom g g'
    (fun κ m s s' w => s.2 = s'.2 ∧ Good (Wide.Steady.setting F n N κ) m ∧ Exit.Calm (Wide.Steady.setting F n N κ) m s.1 s'.1 w.1) (·.bad)
    Wide.Steady.Exit.bad_stays (fun v t d => ?_) (fun _ z => Wide.Steady.Exit.cells same (.top z)) (fun κ m s s' t _ v r => indB_le ?_) ?_
    ⟨rfl, G, r⟩ p
  · rcases d with d | rfl <;> simp [indB, *]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← r.2.2.1.1, ← r.2.2.2.1]; tauto
  · rintro κ x m ⟨s, v⟩ ⟨s', _⟩ ⟨t, _⟩ ⟨rfl, G, r⟩ live d
    exact Wide.Steady.Exit.step same base new x G live r d v
theorem claimed (n1 : 1 ≤ n) : (Toss.Steady.ideal Wide.coins).chance ((tossing S F n N fin).run B) ≤ (realPads S F n N fin).chance B := by
  have : ∀ z, Countable (((tossing S F n N fin).comp (Toss.Steady.ideal Wide.coins)).V z) := fun
    | .inl z => Wide.table_countable z | .inr _ => inferInstanceAs (Countable Digest)
  let W := Steady.Coins.part S F n N true
  let part : Up.Part (realPads S F n N fin) ((tossing S F n N fin).comp (Toss.Steady.ideal Wide.coins)).ν :=
    { e := W.e, m := W.m, inj := W.inj, law := W.law }
  rw [← chance_comp]
  refine Up.compare' (.self _) part B B fun g => (congrArg (·.worth B) ((Up.fix_comp ..).trans
    (congrArg (Up.Fix.under · _ _) (box_fix ..)))).trans_le (le_of_le_of_eq ?_ (fix_bottom ..).symm)
  let gL (z : Table') : z.Ans := g (.inl z); let gR : (z : Table') → z.Ans := part.pull g
  have same (z : Table') (a : ∀ p, z ≠ .coin p) (c : ∀ p, z ≠ .fresh p) : gR z = gL z := by
    cases z <;> first | rfl | exact absurd rfl (a _) | exact absurd rfl (c _)
  refine Stage.loaded_le S F n N fin (Exit.boxAt fun z => g (.inr z)) bottom gL gR rfl rfl n1 (fun _ => rfl) (fun _ => Coins.Start)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun z => Wide.Steady.Exit.cells same (.top z)) (Coins.early same fun _ => rfl)
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ ?_ B
  rintro C d ⟨s1, s2, s3, s4, s5, p, c⟩ ⟨_, _, _, _, _, _, c'⟩ ⟨_, ⟨⟩⟩ few ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ K
  refine Judge.ret _ fun h κ q => late (named F h) n N fin (g := covered gL K) (g' := covered gR K) (fun z a c => ?_) (fun _ => rfl)
    (fun _ => rfl) (good_fresh _ few d).2 ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr ⟨rfl, fun _ u => absurd u List.not_mem_nil⟩⟩ q
  exact congrArg (fun u => (written (padsOf gL K) z).getD u) (same z a c)
theorem own (n1 : 1 ≤ n) {m : ℕ} (h : Sends (isOra S) B m) {c : Toss.Steady.Call Wide.coins → Bool} (l : ∀ x, c x → x.isLook ∨ x.reads) :
    (tossing S F n N fin).Own (isOra S) (onBelow c) B (2 * m) := by
  refine own_relast (Steady.tossing S F n N true) none ?_ (Steady.Coins.own S F n N true _ n1 (fun i => Law.calls_map.2 (h i)) l)
  rintro _ (_ | ⟨_ | _, _⟩)
  exacts [trivial, trivial, Law.calls_map.2 (cells_free _)]
end TossHop
theorem tosses : Tosses := fun S E F n N α fin B n1 _ _ _ v m pos gains sends => by
  have pr : (tossing S F n N fin).Profile (isOra S) Toss.Steady.Call.isLook (max · 2) := Steady.Coins.profile S F n N true
  have κ : Dealt := ((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)
  have passed := (passes _ _ _ _ _ _ _ _ (tossing S F n N fin) _ _ _ pr).1 ⟨.inl (false, κ, .start, .start .start fun _ => [])⟩ B v (2 * m)
    (TossHop.own S F n N fin B n1 sends fun _ => .inl) gains
  have near := Toss.Steady.bound Wide.coins _ (v.under (max · 2) (2 * m)) (2 * m) (fun _ _ _ _ h => pos _ _ _ _ h) passed
    (Wide.Steady.calls_own pr (by rintro (_ | _ | _ | _ | _) h <;> first | rfl | cases h) (TossHop.own S F n N fin B n1 sends fun _ => .inr) ())
  simp only [Gains.under, show max 1 2 = 2 from rfl, show 2 * m + 1 * (2 * m) = 4 * m by omega] at near
  exact Common.chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (TossHop.claimed S F n N fin B n1) _) le_rfl near
end Graupel.Adaptive.After.Strong
