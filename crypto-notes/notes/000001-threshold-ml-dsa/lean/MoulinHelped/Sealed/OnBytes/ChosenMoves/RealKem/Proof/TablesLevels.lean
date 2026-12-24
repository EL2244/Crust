import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.DataWide
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesLevels
/-! # Hedges, draws, secrets and pair keys are hidden, for these laws -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
open Many (Up low lowLaw isEval)
set_option exponentiation.threshold 600
variable [Data]

theorem primed_eq (k : ℕ) (B : Caller (Prim.Ans (G := G))) :
    (primed G k).chance B = (lazy (wideLaw G) ((B ()).via (direct k)) (fun _ => none) true).toReal := by
  rw [primed, chance_on]
  refine congrArg (fun p => (lazy (wideLaw G) p (fun _ => none) true).toReal) ?_
  show (B ()).serve (fun x s => (·, s) <$> direct k x) () >>= (fun r => pure r.1) = _
  induction B () with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show ((_ <$> direct _ x) >>= _) >>= _ = direct _ x >>= _
    rw [bind_map_left, LawfulMonad.bind_assoc]; exact congrArg _ (funext ih)
/-- One level: the cells of both games lie among the cells of the box, through the map e. -/
theorem level {N K X : Type} [Fintype N] [Nonempty N] {Y : X → Type} [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) (k : ℕ)
    (e : WideAt G → Hop.Keyed.Cell N K X ⊕ WideAt G) (c : ∀ z, Many.Low N K Y (Wide G) (e z) = Wide G z)
    (inj : Injective e) (law : ∀ z, (lowLaw ν (wideLaw G) (e z)).map (cast (c z)) = wideLaw G z)
    (r : (z : WideAt G) → Prog _ (Up N K Y (Wide G)) (Wide G z))
    (early : ∀ q, (direct k q).via (fun z => cast (c z) <$> call (e z)) = ((direct (k + 1) q).via r).via (low false))
    (late : ∀ q, (direct (k + 1) q).via (fun z => cast (c z) <$> call (e z)) = ((direct (k + 1) q).via r).via (low true))
    (o cnt : Prim G → Bool)
    (marked : ∀ q : Prim G, o q → Once ((direct (k + 1) q).via r))
    (quiet : ∀ q : Prim G, ¬ o q → Law.Calls Many.isAsk ((direct (k + 1) q).via r) 0)
    (few : ∀ q : Prim G, Upto isEval ((direct (k + 1) q).via r) (cnt q).toNat)
    (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds o B) (h : Law.Calls cnt (B ()) m) :
    Near ((primed G k).chance B) ((primed G (k + 1)).chance B) (v.hideX 1 0 (m / Fintype.card N))
      (v.hideE 1 0 (m / Fintype.card N) + m ^ 2 / (2 * Fintype.card N)) := by
  have := Many.hidden m ν (wideLaw G) (fun q => (direct (k + 1) q).via r) o (fun q u => (marked q u).out) quiet B v hv (Upto.via ⟨h⟩ few).1
  rw [via_twice, via_twice, ← funext early, ← funext late, ← via_twice, ← via_twice,
    tools.tables.1 _ _ _ _ _ _ _ e (fun z => cast (c z)) _ inj law, tools.tables.1 _ _ _ _ _ _ _ e (fun z => cast (c z)) _ inj law] at this
  rwa [primed_eq k, primed_eq (k + 1)]
theorem level₀ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked B) (h : Law.Calls Prim.draws (B ()) m) :
    Near ((primed G 0).chance B) ((primed G 1).chance B) (v.hideX 1 0 (m / Fintype.card Dig))
      (v.hideE 1 0 (m / Fintype.card Dig) + m ^ 2 / (2 * Fintype.card Dig)) := by
  refine level (fun _ => unif Dig) 0 place₀ same₀ (LeftInverse.injective (g := back₀) fun z => ?_) (fun z => ?_) route₀ (fun q => ?_) (fun q => ?_)
    Prim.marked Prim.draws (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
theorem level₁ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked B) (h : Law.Calls Prim.draws (B ()) m) :
    Near ((primed G 1).chance B) ((primed G 2).chance B) (v.hideX 1 0 (m / Fintype.card Dig))
      (v.hideE 1 0 (m / Fintype.card Dig) + m ^ 2 / (2 * Fintype.card Dig)) := by
  refine level (fun _ => unif Dig) 1 place₁ same₁ (LeftInverse.injective (g := back₁) fun z => ?_) (fun z => ?_) route₁ (fun q => ?_) (fun q => ?_)
    Prim.marked Prim.draws (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
theorem level₂ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked B) (h : Law.Calls Prim.draws (B ()) m) :
    Near ((primed G 2).chance B) ((primed G 3).chance B) (v.hideX 1 0 (m / Fintype.card Dig))
      (v.hideE 1 0 (m / Fintype.card Dig) + m ^ 2 / (2 * Fintype.card Dig)) := by
  refine level (laws (fun _ => unif (Fin 64 → Dig)) fun _ => unif Short) 2 place₂ same₂ (LeftInverse.injective (g := back₂) fun z => ?_) (fun z => ?_) route₂ (fun q => ?_) (fun q => ?_)
    Prim.marked Prim.draws (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
theorem level₆ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked' B) (h : Law.Calls Prim.evals (B ()) m) :
    Near ((primed G 6).chance B) ((primed G 7).chance B) (v.hideX 1 0 (m / Fintype.card Dig))
      (v.hideE 1 0 (m / Fintype.card Dig) + m ^ 2 / (2 * Fintype.card Dig)) := by
  have law {z w} (h : place₆ (G := G) z = w) (e) (u : (lowLaw Rest₆.law (wideLaw G) w).map (cast e) = wideLaw G z) :
      (lowLaw Rest₆.law (wideLaw G) (place₆ z)).map (cast (same₆ z)) = wideLaw G z := by subst h; exact u
  have pad (h' rid) (p : Party G × Party G) (R) : route₆ (G := G) (.inl (.inl (.inr (.pad h' rid p (marks h' R p.1 p.2))))) =
      .ask (.inl (.eval (h', pairOf p.1 p.2) (.inl (.pad rid (marks h' R p.1 p.2))))) .ret :=
    if_pos ⟨R, rfl⟩
  have echo (h' a b w e R) : route₆ (G := G) (.inl (.inl (.inr (.echo h' a b (marks h' R a b) w e)))) =
      .ask (.inl (.eval (h', pairOf a b) (.inl (.echo (marks h' R a b) w e)))) .ret := if_pos ⟨R, rfl⟩
  have mark (h' l a b w R) : route₆ (G := G) (.inl (.inl (.inr (.mark h' l a b (nums h' R a b) w)))) =
      .ask (.inl (.eval (h', pairOf a b) (.inl (.mark l (nums h' R a b) w)))) .ret := if_pos ⟨R, rfl⟩
  have seven (h' u R) : (direct 7 (.eval h' u R)).via (route₆ (G := G)) = route₆ (.inl (.inl (.inr (extraOf h' R u)))) >>= fun y => .ret (extraAs h' R u y) := rfl
  refine level Rest₆.law 6 place₆ same₆ (LeftInverse.injective back_place₆) (fun z => ?_) route₆ (fun q => ?_) (fun q => ?_)
    Prim.marked' Prim.evals (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with
      | base x => cases x with | keyed _ u => cases u <;> exact PMF.map_id _ | _ => exact PMF.map_id _
      | _ => exact PMF.map_id _
    · cases c with
      | base x => cases x <;> exact PMF.map_id _
      | echo h' a b n =>
        by_cases e : ∃ R, n = marks h' R a b
        exacts [law (if_pos e) rfl (PMF.map_id _), law (if_neg e) rfl (PMF.map_id _)]
      | pad h' _ p n =>
        by_cases e : ∃ R, n = marks h' R p.1 p.2
        exacts [law (if_pos e) rfl (PMF.map_id _), law (if_neg e) rfl (PMF.map_id _)]
      | mark h' _ a b n =>
        by_cases e : ∃ R, n = nums h' R a b
        exacts [law (if_pos e) rfl (PMF.map_id _), law (if_neg e) rfl (PMF.map_id _)]
      | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w R => rw [seven]; rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> simp only [extraOf, pad, echo, mark] <;> cases h' <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w R =>
      rw [seven]
      refine (congrArg (· >>= fun y => Prog.ret (extraAs h' R w y)) (at_place₆ (place_extra h' R w) (by rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl))).trans ?_
      rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> simp only [extraOf, pad, echo, mark] <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => exact absurd rfl u
    | more x => exact absurd rfl u
    | eval h' w R => rw [seven]; rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> simp only [extraOf, pad, echo, mark] <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w R => rw [seven]; rcases w with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> simp only [extraOf, pad, echo, mark] <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
theorem drawsHidden : DrawsHidden := fun G B v m hv h k hk => by
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num, ← card_dig]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  exacts [level₀ B v m hv h, level₁ B v m hv h, level₂ B v m hv h]
theorem keysHidden : KeysHidden := fun G B v m hv h => by
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num, ← card_dig]; exact level₆ B v m hv h
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
