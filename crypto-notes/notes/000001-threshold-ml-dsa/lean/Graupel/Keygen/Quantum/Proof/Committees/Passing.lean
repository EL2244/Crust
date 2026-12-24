import Graupel.Keygen.Quantum.Proof.Committees.All
/-! # The calls of systems and of the reductions to one system -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Function Common Links _root_.Quantum
open Counts (Weighs)
open Graupel.Proof.Whole (sided costs_add costs_le costs_map costs_via costs_serve costs_of_calls costs_right)
open MoulinUnaided.Joined (serve_calls via_calls)

/-! ## Layers that do not raise a weight -/
section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool}
  {w : ℕ} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
/-- A marked call weighs 1, and any other call weighs w. -/
def weight (o : Q → Bool) (w : ℕ) (x : Q) : ℕ := if o x then 1 else w
structure Thin (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (w : ℕ) : Prop where
  marked : ∃ k, ∀ x s, o x → ∃ f, Leans o' f k ∧ L.host x s = (·, s) <$> f
  first : ∀ i, Weighs (sided (weight o' w) 0) (L.first i) 0
  host : ∀ x s, Weighs (sided (weight o' w) 0) (L.host x s) (weight o w x)
  last : ∀ a s, Weighs (sided (weight o' w) 0) (L.last a s) 0
theorem Thin.comp (u : Thin L o o' w) (v : Thin L' o' o'' w) {k w' m} (p : Passes L' o' o'' k w' m) : Thin (L.comp L') o o'' w := by
  have inner (y : Q' ⊕ L.Z) (s) : Weighs (sided (weight o'' w) 0) (L'.inner L.V y s) (sided (weight o' w) 0 y) := by
    cases y; exacts [costs_right (v.host ..), ⟨le_rfl, fun _ => trivial⟩]
  obtain ⟨j, marked⟩ := u.marked
  refine ⟨⟨j + k, fun x s hx => ?_⟩, fun i => costs_add (m := 0) (costs_right (v.first i)) fun y => costs_map (costs_serve inner (u.first _) _),
    fun x s => costs_map (costs_serve inner (u.host ..) _), fun a s => costs_add (m := 0) (costs_serve inner (u.last ..) _) fun r =>
      costs_right (v.last ..)⟩
  obtain ⟨f, e₁, e₂⟩ := marked x s.1 hx
  obtain ⟨f', e₃, e₄⟩ := leans_inner p e₁ s.2
  refine ⟨f', e₃, ?_⟩
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (L'.inner L.V) s.2 = _
  rw [e₂, Common.serve_map, e₄, Functor.map_map, Functor.map_map]; rfl
theorem Thin.acts [∀ x, Nonempty (R x)] [Nonempty α'] (u : Thin L o o' w) {A q d h M} (a : Acts o q d h A) (s : Sends o A M) :
    Acts o' q d (h + w * M) (L.run A) := by
  have less (y : Q' ⊕ L.Z) : (onBelow o' y).toNat ≤ sided (weight o' w) 0 y := by
    cases y
    · rename_i y; show (o' y).toNat ≤ weight o' w y; unfold weight; split <;> simp_all
    · exact le_rfl
  obtain ⟨k, marked⟩ := u.marked
  exact a.run L (w₁ := 0) (w₃ := 0) (B := fun _ => True) marked s (fun j => Law.calls_iff.1 ((u.first j).calls less))
    (fun x t hx _ => Law.calls_iff.1 (((u.host x t).mono (by simp [weight, hx])).calls less)) fun y t _ => (u.last y t).calls less
end

namespace System
variable {α β : Type} {S S' : System α} {w : ℕ}
theorem plain_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (one : ∀ x, Law.Plain o (g x) 1)
    {f : Prog Q R β} (u : Law.Plain (fun _ => true) f 1) : Law.Plain o (f.via g) 1 := by
  rcases plain_one u with ⟨b, rfl⟩ | ⟨x, -, e, rfl⟩
  · trivial
  · show Law.Plain o ((g x).bind _) 1
    rcases plain_one (one x) with ⟨b, eq⟩ | ⟨y, hy, e', eq⟩ <;> rw [eq]
    exacts [trivial, ⟨hy, one_pos, fun _ => trivial⟩]
theorem Suits.both (u : S.Suits w) (v : S'.Suits w) : (S.both S').Suits w := fun x => by
  refine ⟨?_, ?_⟩ <;> rintro (y | y) s hy
  · obtain ⟨f, a, e⟩ := (u x).1 y s.1 hy
    exact ⟨inLeft S S' f, plain_via (by rintro (_ | _) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) a, by
      simp only [e, inLeft, via_map, Functor.map_map]⟩
  · obtain ⟨f, a, e⟩ := (v x).1 y s.2 hy
    exact ⟨inRight S S' f, plain_via (by rintro (_ | _) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) a, by
      simp only [e, inRight, via_map, Functor.map_map]⟩
  · exact Law.calls_map.2 (via_calls (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) ((u x).2 y s.1 hy))
  · exact Law.calls_map.2 (via_calls (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) ((v x).2 y s.2 hy))
theorem suits_all {l : List (System α)} (u : ∀ S ∈ l, S.Suits w) : (all l).Suits w := by
  induction l with
  | nil => exact fun _ => ⟨fun y => y.elim, fun y => y.elim⟩
  | cons S l ih => exact (u S (.head _)).both (ih fun T m => u T (.tail _ m))
section
variable {Y : Type} {RY : Y → Type} {c : Y → Bool} (u : S.Suits w) (x : Strings) (y : S.Q) (s : S.S)
include u
theorem Suits.leans (hy : S.mark y) : ∃ f, Leans (Sum.elim (fun _ => true) c) f 1 ∧ (fun r => (r.1, x, r.2)) <$> S.inside (RY := RY) (S.answer x y s) =
    (·, x, s) <$> f :=
  let ⟨f, a, e⟩ := (u x).1 y s hy
  ⟨S.inside f, leans_side (a := fun _ => true) (plain_via (by rintro (_ | _) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) a), by
    simp only [e, inside, via_map, Functor.map_map]⟩
theorem Suits.few (hy : ¬ S.mark y) {a} : Law.Calls a (S.inside (RY := RY) (S.answer x y s)) w :=
  via_calls (c := fun _ => true) (by rintro (_ | _) <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩) ((u x).2 y s hy)
theorem Suits.costs : Weighs (sided (weight (Sum.elim (fun _ => true) c) w) 0) (S.inside (RY := RY) (S.answer x y s)) (weight S.mark w y) := by
  refine costs_via (w := fun _ => 1) (by rintro (_ | _); exacts [⟨le_rfl, fun _ => trivial⟩, ⟨zero_le_one, fun _ => trivial⟩]) ?_
  unfold weight; split_ifs with hy
  · obtain ⟨f, a, e⟩ := (u x).1 y s hy
    exact e ▸ costs_map (costs_of_calls (d := 1) a.calls fun _ => le_rfl)
  · exact (costs_of_calls (d := 1) ((u x).2 y s hy) fun _ => le_rfl).mono (one_mul _).le
omit u in
theorem quiet {c : Links.Public ⊕ Y → Bool} (e : ∀ z, c (.inl z) = false) (p : Prog _ _ β) : Law.Calls (onBelow c) (S.inside (RY := RY) p) 0 :=
  via_calls (c := fun _ => false) (by rintro (z | _); exacts [⟨by simp [e], fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]) (calls_none p)
end
theorem passes_left (u : S'.Suits w) : Passes (S.left S') (S.both S').marks S.marks 1 w 1 ∧ Thin (S.left S') (S.both S').marks S.marks w := by
  have marked (y : Links.Public ⊕ (S.both S').Q) (s) (hy : (S.both S').marks y) : ∃ f, Leans S.marks f 1 ∧ (S.left S').host y s = (·, s) <$> f := by
    rcases y with z | y | y
    exacts [⟨.ask (.inl (.inl z)) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩, ⟨.ask (.inl (.inr y)) .ret, ⟨hy, fun r => ⟨r, rfl⟩⟩, rfl⟩, u.leans _ y _ hy]
  refine ⟨⟨marked, ⟨fun _ => True, fun _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩, fun _ => True, fun _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩,
    ⟨1, marked⟩, fun _ _ _ => trivial, ?_, fun _ _ => trivial⟩
  · rintro (z | y | y) s hy -
    exacts [absurd rfl hy, ⟨(Bool.toNat_eq_zero.2 (Bool.eq_false_iff.2 hy)).trans_le w.zero_le, fun _ => trivial⟩, Law.calls_iff.1 (Law.calls_map.2 (u.few _ y _ hy))]
  · rintro (z | y | y) s hy -
    exacts [absurd rfl hy, ⟨Bool.toNat_le _, fun _ => trivial⟩, Law.calls_iff.1 (Law.calls_map.2 (Law.calls_mono (quiet (fun _ => rfl) _) zero_le_one))]
  · rintro (z | y | y) s
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, costs_map (u.costs _ y _)]
theorem passes_right (u : S.Suits w) : Passes (S.right S') (S.both S').marks S'.marks 1 w 1 ∧ Thin (S.right S') (S.both S').marks S'.marks w := by
  have marked (y : Links.Public ⊕ (S.both S').Q) (s) (hy : (S.both S').marks y) : ∃ f, Leans S'.marks f 1 ∧ (S.right S').host y s = (·, s) <$> f := by
    rcases y with z | y | y
    exacts [⟨.ask (.inl (.inl z)) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩, u.leans _ y _ hy, ⟨.ask (.inl (.inr y)) .ret, ⟨hy, fun r => ⟨r, rfl⟩⟩, rfl⟩]
  refine ⟨⟨marked, ⟨fun _ => True, fun _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩, fun _ => True, fun _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩,
    ⟨1, marked⟩, fun _ _ _ => trivial, ?_, fun _ _ => trivial⟩
  · rintro (z | y | y) s hy -
    exacts [absurd rfl hy, Law.calls_iff.1 (Law.calls_map.2 (u.few _ y _ hy)), ⟨(Bool.toNat_eq_zero.2 (Bool.eq_false_iff.2 hy)).trans_le w.zero_le, fun _ => trivial⟩]
  · rintro (z | y | y) s hy -
    exacts [absurd rfl hy, Law.calls_iff.1 (Law.calls_map.2 (Law.calls_mono (quiet (fun _ => rfl) _) zero_le_one)), ⟨Bool.toNat_le _, fun _ => trivial⟩]
  · rintro (z | y | y) s
    exacts [⟨le_rfl, fun _ => trivial⟩, costs_map (u.costs _ y _), ⟨le_rfl, fun _ => trivial⟩]
theorem calls_keeps {Q Z : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {c : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) β} {n}
    (u : Law.Calls (onBelow c) p n) : Law.Calls c (aside ν p) n := by
  refine Law.calls_map.2 (serve_calls ?_ u _)
  rintro (y | z) T
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ _ => trivial]
/-- The reductions add no move. -/
theorem sends_left {A : (S.both S').Adversary} {M} (u : Sends (S.both S').marks A M) : Sends S.marks ((S.left S').run A) M := fun x => by
  refine calls_keeps _ fun s _ => Hop.calls_le (p := (A x).serve _ _) (m := 0) (serve_calls ?_ (u x) _) (fun _ => trivial) le_rfl
  rintro (z | y | y) s
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, Law.calls_map.2 (Law.calls_mono (quiet (fun _ => rfl) _) (Nat.zero_le _))]
theorem sends_right {A : (S.both S').Adversary} {M} (u : Sends (S.both S').marks A M) : Sends S'.marks ((S.right S').run A) M := fun x => by
  refine calls_keeps _ fun s _ => Hop.calls_le (p := (A x).serve _ _) (m := 0) (serve_calls ?_ (u x) _) (fun _ => trivial) le_rfl
  rintro (z | y | y) s
  exacts [⟨le_rfl, fun _ => trivial⟩, Law.calls_map.2 (Law.calls_mono (quiet (fun _ => rfl) _) (Nat.zero_le _)), ⟨le_rfl, fun _ => trivial⟩]
attribute [local irreducible] Strings.draw in
/-- Born's rule. -/
theorem byBorn (u : S.Suits w) (𝒜 : Attacker Strings _ (Two Links.Public.Ans S.R) α) {q d h} (a : 𝒜.Caps S.marks 1 q d h) :
    Program.Quantum.ByBorn (laws Links.Public.dist S.ν) ((𝒜.inside S.code).tree ()) 𝒜.start (S.chance 𝒜.shadow) := by
  have pw : Law.Pointwise S.marks (fun _ => true) 1 S.code.host := by
    rintro (z | y) s hy
    · exact ⟨.ask (.inl z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · obtain ⟨f, b, e⟩ := (u s.1).1 y s.2 hy
      exact ⟨f, b, (congrArg _ e).trans (Functor.map_map ..)⟩
  exact Program.Quantum.byBorn (q := q) (d := d) _ a.1 (.after (calls_none _) fun y => Program.Quantum.Plays.loose ⟨.refl _, a.2 y.1⟩ pw _ _)
end System
end Graupel.Keygen.Quantum
