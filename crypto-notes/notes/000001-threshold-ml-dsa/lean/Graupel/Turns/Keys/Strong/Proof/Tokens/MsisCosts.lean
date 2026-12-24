import Graupel.Proof.OneMore.Solvers
import Graupel.Turns.Keys.Proof.Tokens.PrfCosts
import Graupel.Turns.Keys.Strong.Statement.Tokens
/-! # After key generation, the strong forms with tokens: the counts of the reduction to MSIS -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Proof
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_via costs_serve costs_of_calls costs_ite costs_elim costs_add costs_drawn)
open Graupel.Turns.Whole.Priced (rate rate_step)
attribute [local irreducible] Tamper.Short
section
variable {Aux Mark O D : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {o : Origin} {ora : (z : Oracle) → Prog O RO z.Ans}
  {n d k a : ℕ} {C : Finset Party} {M : Model S} {K : Key → Dealt S D}
  {planted : Rho × Mat → (z : O) → Prog (Bytes ⊕ O) (Two (fun _ => Out) RO) (RO z)}
theorem costs_listed {Q : Type} {R : Q → Type} {w : Q → ℕ} {hash : Bytes → Prog Q R Out} (h : ∀ y, Proof.Whole.Costs w (hash y) d) (pk)
    (y : Many Aux Mark) : Proof.Whole.Costs w (marked n hash pk y) (d * (7 * 1 * n)) :=
  OneMore.Solver.costs_marked n h pk (⟨pk, committee 0 0⟩, y.2)
section
variable {Q Y N α β σ : Type} {R : Q → Type} {V : Y → Type} {K : Dealt S D} {ν : (z : Y) → PMF (V z)}
  {up : (z : O) → Prog (Q ⊕ Y) (Two R V) (RO z)} {u : σ} {host : FormZero.Runs.Host S (Two R V) σ} {note : Noting S N}
  {last : α → List N → Config S × σ → Prog (Q ⊕ Y) (Two R V) β} {lost : β}
theorem pays_stages {w : Q → ℕ} {e b : ℕ} (first : Proof.Whole.Costs (sided w e) ((K.opening C).via up) a)
    (step : ∀ x s, Proof.Whole.Costs (sided w e) (host x s) (if x.isOracle then d else k))
    (fin : ∀ y l s, Proof.Whole.Costs (sided w e) (last y l s) b) :
    Pays (K.playing o C ν up u host note last lost) w e (fun x => if isOracle o x then d else k) a b := by
  rw [Dealt.playing_eq]
  refine ⟨fun _ => costs_map first, fun x s => ?_, ?_⟩
  · rcases x with (x | _) | _ <;> simp only [staged] <;> split_ifs
    any_goals first | trivial | exact fun _ _ => trivial
    exacts [costs_map (costs_map ((step ..).mono (if_pos ‹_›).le)), costs_map (costs_map ((step ..).mono (if_neg ‹_›).le))]
  · rintro y ⟨t, _ | b, s⟩
    exacts [trivial, costs_map (fin ..)]
theorem oracle_stages (e : ∀ z s, host (.oracle z) s = (·, s) <$> up z) (quiet : ∀ κ g z r, note κ g (.oracle z) r = []) (z s) :
    (K.playing o C ν up u host note last lost).host (.inl (.inl (.oracle z))) s = (·, s) <$> up z := by
  refine (if_pos (.inr rfl)).trans ((congrArg _ ((if_pos (.inr rfl)).trans (congrArg _ (Text.map_twice ..)))).trans ?_)
  simp only [e, quiet, Text.map_twice]
  exact (congrArg _ (Text.map_twice ..)).trans (Text.map_twice ..)
end
theorem pays_toMsis {w : Bytes → ℕ} (plant : ∀ x z, Proof.Whole.Costs (sided w d) (planted x z) d)
    (deal : ∀ ρ, Proof.Whole.Costs (fun _ => d) (K ρ).deal a)
    (answer : ∀ x g, Proof.Whole.Costs (fun _ => d) (M.answer x g) (if x.isOracle then d else k))
    (hash : ∀ y, Proof.Whole.Costs (fun _ => d) (ora (.H y)) d) :
    Pays (toMsis o ora n C M K planted) w d (fun x => if isOracle o x then d else k) a (d * (7 * 1 * n)) :=
  have p (x : Rho × Mat) := pays_stages (o := o) (C := C) (K := K x.1) (ν := (K x.1).dist) (u := ())
    (note := fun _ _ _ _ => ([] : List Unit)) (lost := (0, 0)) (costs_via (plant x) (costs_map (deal _)))
    (fun y g => costs_map (costs_via (plant x) (answer y g.1)))
    fun y _ g => costs_map (costs_listed (n := n) (fun _ => costs_via (plant x) (hash _)) g.1.log.pub.pk y)
  ⟨fun x => costs_map ((p x).first ()), fun y s => costs_map ((p s.1).host y s.2), fun y s => (p s.1).last y s.2⟩
theorem profile_toMsis (plant : ∀ x z j, Weigh (fun _ => false) j (planted x z) 1) :
    (toMsis o ora n C M K planted).Profile (isOracle o) (fun _ => false) fun _ => 1 := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  refine ⟨planted s.1 z, (congrArg _ (oracle_stages (fun z _ => ?_) (fun _ _ _ _ => rfl) z s.2)).trans (Text.map_twice ..), plant _ z⟩
  simp only [Model.answer, Hop.via_map, via_call, Text.map_twice]
end
namespace Tokens
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) (n : ℕ) {d : ℕ}
theorem costs_answer (x g) : Proof.Whole.Costs (fun _ => d) ((Whole.model F Z).answer x g) (if x.isOracle then d else 8960 * d) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact costs_map (costs_call _ le_rfl)
  · refine costs_ite (fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_serve (w := fun _ => d) ?_
      (costs_via (w := fun _ => d) (fun _ => costs_call _ le_rfl) (costs_elim (by trivial) fun x => costs_map
        ((costs_via (w := rate d 0 0) ?_ (rate_step ..)).mono (by simp)))) _) fun _ => by trivial) trivial
    · rintro (z | e) u; exacts [costs_map (costs_call _ le_rfl), e.elim]
    · rintro ((z | y | ⟨j, y⟩) | (q | y | ⟨j, y⟩ | ⟨j, y⟩))
      exacts [costs_call _ le_rfl, trivial, trivial, costs_call _ le_rfl, trivial, trivial, trivial]
  · trivial
  · exact x.elim
/-- The reduction never calls the hash of its problem, whatever the weight w of such a call. -/
theorem pays_msis {w : Bytes → ℕ} :
    Pays (msis F Z o C n) w d (fun x => if isOracle o x then d else 8960 * d) (d * 3) (d * (7 * 1 * n)) := by
  refine pays_toMsis (fun a z => ?_) (fun ρ => costs_of_calls (c := fun _ => true) ?_ fun _ => (mul_one d).ge) (costs_answer F Z)
    fun _ => costs_call _ le_rfl
  · rcases z with z | z
    · cases z
      case expandA => exact costs_ite (fun _ => trivial) (costs_call _ le_rfl)
      all_goals exact costs_call _ le_rfl
    · exact costs_call _ le_rfl
  · exact fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
theorem profile_msis : (msis F Z o C n).Profile (isOracle o) (fun _ => false) fun _ => 1 := by
  refine profile_toMsis fun a z j => ?_
  rcases z with z | z
  · cases z
    case expandA => dsimp only; split_ifs; exacts [trivial, weigh_side _ le_rfl]
    all_goals exact weigh_side _ le_rfl
  · exact weigh_side _ le_rfl
theorem asks_msis (A : WithTokens.Caller F Z o Listed) (a) : Asks ((msis F Z o C n).run A a) 0 :=
  ((Crew.costs_run (pays_msis F Z o C n (d := 0) (w := fun _ => 1)) (n := 0)
    (fun i => (Crew.Priced.free (A i)).weaken (fun x => by split_ifs <;> rfl) le_rfl) a).mono (by simp)).calls fun _ => le_rfl
end Tokens
end Graupel.Turns.Keys.Strong
