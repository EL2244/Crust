import Graupel.Keygen.Quantum.Proof.Committees.Passing
import Graupel.Keygen.Quantum.Proof.Named
/-! # Counts that do not grow along a list of systems -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Function Common Common.Hop Links _root_.Quantum
open Counts (Weighs)
open Graupel.Proof.Whole (sided costs_add costs_map costs_via costs_serve costs_of_calls costs_right)

section
variable {I Q α I' Q' α' I'' Q'' α'' Z β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}
  {u : Q → ℕ} {u' : Q' → ℕ} {u'' : Q'' → ℕ} {a w : ℕ} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
/-- An answer weighs no more than its call, where a private call weighs a. -/
structure Even (L : Layer I R α I' R' α') (u : Q → ℕ) (u' : Q' → ℕ) (a : ℕ) : Prop where
  first : ∀ i, Weighs (sided u' a) (L.first i) 0
  host : ∀ x s, Weighs (sided u' a) (L.host x s) (u x)
  last : ∀ y s, Weighs (sided u' a) (L.last y s) 0
theorem Even.comp (e : Even L u u' a) (e' : Even L' u' u'' a) : Even (L.comp L') u u'' a := by
  have inner (y : Q' ⊕ L.Z) (s) : Weighs (sided u'' a) (L'.inner L.V y s) (sided u' a y) := by
    cases y; exacts [costs_right (e'.host ..), ⟨le_rfl, fun _ => trivial⟩]
  exact ⟨fun i => costs_add (m := 0) (costs_right (e'.first i)) fun y => costs_map (costs_serve inner (e.first _) _),
    fun x s => costs_map (costs_serve inner (e.host ..) _), fun y s => costs_add (m := 0) (costs_serve inner (e.last ..) _) fun r =>
      costs_right (e'.last ..)⟩
theorem Even.steps (e : Even L u u' a) {c : Q' ⊕ L.Z → Bool} (l : ∀ y, (c y).toNat ≤ sided u' a y) (few : ∀ x, ¬ o x → u x ≤ w) :
    L.Steps o c (fun _ => True) w :=
  ⟨fun i => Law.calls_iff.1 (((e.first i).mono w.zero_le).calls l), fun x s hx _ => Law.calls_iff.1 (((e.host x s).mono (few x hx)).calls l),
    fun y s _ => ((e.last y s).mono w.zero_le).calls l⟩
theorem leans_one {f : Prog (Q' ⊕ Z) (Two R' V) β} (e : Weigh o' 1 f 1) : Leans o' f 1 := by
  have none {g : Prog (Q' ⊕ Z) (Two R' V) β} (e : Weigh o' 1 g 0) : ∃ b, g = .ret b := by
    rcases g with b | _ | ⟨_ | _, _⟩
    exacts [⟨b, rfl⟩, e.elim, absurd e.2.1 (by decide), absurd e.1 (by decide)]
  rcases f with b | _ | ⟨x | z, g⟩
  exacts [trivial, e.elim, ⟨e.1, fun r => none (e.2.2 r)⟩, ⟨one_pos, fun v => let ⟨_, h⟩ := none (e.2 v); h ▸ trivial⟩]
/-- One call for a call, w calls and one move for a move. -/
structure Plainly (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (w : ℕ) : Prop where
  profile : L.Profile o o' (max · 1)
  calls : Even L (weight o w) (weight o' w) 1
  sends : Even L (fun x => (!o x).toNat) (fun x => (!o' x).toNat) 0
theorem Plainly.comp {o'' : Q'' → Bool} (p : Plainly L o o' w) (p' : Plainly L' o' o'' w) : Plainly (L.comp L') o o'' w :=
  ⟨profile_mono (Pass.profile_comp p.profile p'.profile) fun k => show max (max k 1) 1 ≤ max k 1 by omega, p.calls.comp p'.calls, p.sends.comp p'.sends⟩
theorem Plainly.passes (p : Plainly L o o' w) : Passes L o o' 1 w 1 := by
  refine ⟨fun x s hx => let ⟨f, e, a⟩ := p.profile x s hx; ⟨f, leans_one (a 1), e⟩, ⟨_, p.calls.steps ?_ fun x hx => by simp [weight, hx]⟩,
    _, p.sends.steps ?_ fun _ _ => Bool.toNat_le _⟩ <;> rintro (y | z)
  · show (o' y).toNat ≤ weight o' w y; unfold weight; split <;> simp_all
  all_goals exact le_rfl
theorem Plainly.thin (p : Plainly L o o' w) : Thin L o o' w :=
  have l (y : Q' ⊕ L.Z) : sided (weight o' w) 0 y ≤ sided (weight o' w) 1 y := by cases y; exacts [le_rfl, zero_le_one]
  ⟨⟨1, p.passes.marked⟩, fun i => (p.calls.first i).weaken l le_rfl, fun x s => (p.calls.host x s).weaken l le_rfl,
    fun y s => (p.calls.last y s).weaken l le_rfl⟩
end

namespace System
variable {α : Type} {S S' : System α} {w : ℕ} {Y : Type} {RY : Y → Type} {c : Y → Bool}
theorem Suits.heavy (u : S.Suits w) (x y s) :
    Weighs (sided (weight (Sum.elim (fun _ => true) c) w) 1) (S.inside (RY := RY) (S.answer x y s)) (weight S.mark w y) := by
  refine costs_via (w := fun _ => 1) (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) ?_
  unfold weight; split_ifs with hy
  · obtain ⟨f, a, e⟩ := (u x).1 y s hy
    exact e ▸ costs_map (costs_of_calls (d := 1) a.calls fun _ => le_rfl)
  · exact (costs_of_calls (d := 1) ((u x).2 y s hy) fun _ => le_rfl).mono (one_mul _).le
theorem silent {β : Type} (p : Prog _ _ β) (n) :
    Weighs (sided (fun y => (!Sum.elim (fun _ => true) c y).toNat) 0) (S.inside (RY := RY) p) n :=
  (costs_via (w := fun _ => 0) (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (costs_of_calls (d := 0) (calls_none p) fun _ => le_rfl)).mono (by omega)
theorem Suits.weigh (u : S.Suits w) (x y s) (hy : S.mark y) : ∃ f, (fun r => (r.1, x, r.2)) <$> S.inside (RY := RY) (S.answer x y s) = (·, x, s) <$> f ∧
    ∀ k, Weigh (Sum.elim (fun _ => true) c) k f (max k 1) := by
  obtain ⟨f, a, e⟩ := (u x).1 y s hy
  refine ⟨S.inside f, by simp only [e, inside, Common.via_map, Functor.map_map], fun k => ?_⟩
  rcases plain_one a with ⟨b, rfl⟩ | ⟨z | z, -, g, rfl⟩
  exacts [trivial, ⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
theorem plainly_left (u : S'.Suits w) : Plainly (S.left S') (S.both S').marks S.marks w := by
  refine ⟨?_, ⟨fun _ _ _ => trivial, ?_, fun _ _ => trivial⟩, fun _ _ _ => trivial, ?_, fun _ _ => trivial⟩
  · rintro (z | y | y) s hy
    exacts [⟨.ask (.inl (.inl z)) .ret, rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩,
      ⟨.ask (.inl (.inr y)) .ret, rfl, fun k => ⟨hy, le_max_left .., fun _ => trivial⟩⟩, u.weigh _ y _ hy]
  all_goals rintro (z | y | y) s
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, costs_map (u.heavy _ y _),
    ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, costs_map (silent _ _)]
theorem plainly_right (u : S.Suits w) : Plainly (S.right S') (S.both S').marks S'.marks w := by
  refine ⟨?_, ⟨fun _ _ _ => trivial, ?_, fun _ _ => trivial⟩, fun _ _ _ => trivial, ?_, fun _ _ => trivial⟩
  · rintro (z | y | y) s hy
    exacts [⟨.ask (.inl (.inl z)) .ret, rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩, u.weigh _ y _ hy,
      ⟨.ask (.inl (.inr y)) .ret, rfl, fun k => ⟨hy, le_max_left .., fun _ => trivial⟩⟩]
  all_goals rintro (z | y | y) s
  exacts [⟨le_rfl, fun _ => trivial⟩, costs_map (u.heavy _ y _), ⟨le_rfl, fun _ => trivial⟩,
    ⟨le_rfl, fun _ => trivial⟩, costs_map (silent _ _), ⟨le_rfl, fun _ => trivial⟩]
end System
end Graupel.Keygen.Quantum
