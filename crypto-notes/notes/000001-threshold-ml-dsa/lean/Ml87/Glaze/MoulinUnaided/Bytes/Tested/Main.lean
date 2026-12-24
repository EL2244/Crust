import Ml87.Glaze.MoulinUnaided.Bytes.Tested.Heard
-- A copy of `MoulinUnaided.Bytes.Tested.Main`, with no constant changed.
/-! # The test of forms, calls for parts and one call of the hash: the theorems -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α B X : Type}
attribute [local irreducible] ZMod

/-- The digest under a reply that serves a stream is the value of an input that serves it too. -/
theorem under {x d c} (m : Γ.Hashes (.inl (.inr (d, c))) x) : ∃ y, Γ.Hashes (.inl y) x ∧ d = Γ.hash (.inl y) := by
  rcases x with ⟨e, i, j, v, _⟩ | ⟨s, _⟩
  · rcases m with ⟨_ | ⟨c', l⟩, m, e⟩ | ⟨_, _, e⟩
    · cases e
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj e))
      exact ⟨_, .inl ⟨l, (List.mem_tails ..).2 ((List.suffix_cons ..).trans ((List.mem_tails ..).1 m)), rfl⟩, chain_eq ..⟩
    · cases e
  · cases m
variable {V : Format G X B} {h : B → Piece}
theorem thrice_write (y) : V.thrice h (V.writing.write y) = h (V.outer h y) := by rcases y with (_ | _) | _ <;> rfl
theorem single (bytes : Γ.hash = h ∘ V.outer h) {x x' y y'} (m : Γ.Hashes y x) (m' : Γ.Hashes y' x') (ne : V.writing.write y ≠ V.writing.write y')
    (same : h (V.outer h y) = h (V.outer h y')) : ∃ z z' b b', (Γ.Hashes z x ∨ Γ.Hashes z x') ∧ (Γ.Hashes z' x ∨ Γ.Hashes z' x') ∧
      V.Calls h z b ∧ V.Calls h z' b' ∧ b ≠ b' ∧ h b = h b' := by
  by_cases e : V.outer h y = V.outer h y'
  swap; · exact ⟨y, y', _, _, .inl m, .inr m', .inl rfl, .inl rfl, e, same⟩
  have mixed {s d c u} (m : Γ.Hashes (.inl (.inr (d, c))) u) (e : V.outer h (.inl (.inl s)) = V.outer h (.inl (.inr (d, c)))) :
      ∃ z, Γ.Hashes z u ∧ V.sid h s ≠ V.outer h z ∧ h (V.sid h s) = h (V.outer h z) := by
    obtain ⟨z, a, b⟩ := under m
    exact ⟨.inl z, a, by rcases z with _ | _ <;> exact V.labels.1 _ _ _ _, (V.links _ _ _ _ e).1.trans (b.trans (congrFun bytes _))⟩
  rcases y with (s | ⟨d, c⟩) | r <;> rcases y' with (s' | ⟨d', c'⟩) | r'
  · obtain ⟨a, b⟩ := V.links _ _ _ _ e
    by_cases u : V.sid h s = V.sid h s'
    swap; · exact ⟨_, _, _, _, .inl m, .inr m', .inr ⟨s, rfl, .inl rfl⟩, .inr ⟨s', rfl, .inl rfl⟩, u, a⟩
    obtain ⟨a, c⟩ := V.opens _ _ _ _ u
    exact ⟨_, _, _, _, .inl m, .inr m', .inr ⟨s, rfl, .inr rfl⟩, .inr ⟨s', rfl, .inr rfl⟩, fun u => ne (congrArg Sum.inl (Prod.ext u (Prod.ext c b))), a⟩
  · obtain ⟨z, a, b⟩ := mixed m' e
    exact ⟨_, z, _, _, .inl m, .inr a, .inr ⟨s, rfl, .inl rfl⟩, .inl rfl, b⟩
  · exact absurd e.symm (V.labels.2 _ _ _)
  · obtain ⟨z, a, b⟩ := mixed m e.symm
    exact ⟨_, z, _, _, .inr m', .inl a, .inr ⟨s', rfl, .inl rfl⟩, .inl rfl, b⟩
  · exact absurd (congrArg Sum.inr e) ne
  · exact absurd (congrArg Sum.inr e) ne
  · exact absurd e (V.labels.2 _ _ _)
  · exact absurd (congrArg Sum.inr e) ne
  · exact absurd (congrArg Sum.inr e) ne
theorem code_injective (n : 0 < G.n) : Injective (Shape.code (G := G)) := fun u v e => by
  have small {a b : Fin (2 ^ 16)} (e : ((a : ℕ) : Moulin.Fp) = (b : ℕ)) : a = b := by
    have lt (c : Fin (2 ^ 16)) : (c : ℕ) < Moulin.P := c.2.trans (by norm_num [Moulin.P])
    exact Fin.ext (by simpa only [Nat.mod_eq_of_lt (lt _)] using (ZMod.natCast_eq_natCast_iff' ..).1 e)
  refine Prod.ext (Finset.ext fun j => ?_) (funext fun i => small (congrFun (congrFun e ⟨0, n⟩) i.succ))
  have : (if j ∈ u.1 then 1 else 0 : Moulin.Fp) = if j ∈ v.1 then 1 else 0 := congrFun (congrFun e j) 0
  split_ifs at this <;> simp_all

namespace Tested
theorem tests : Tests := fun _ _ _ _ _ _ =>
  ⟨fun _ _ => ⟨speaks_iff.2 (screens.hears ..), fun a => screens.same (speaks_iff.1 a), fun o n =>
      ⟨fun a => screens.calls o _ _ n n a le_rfl, fun a => screens.lawCalls o _ _ n n a le_rfl⟩⟩,
    fun _ _ => ⟨screens.passing.hears .., fun a => screens.passing.same a, fun o n =>
      ⟨fun a => screens.passing.calls o _ _ n n a le_rfl, fun a => screens.passing.lawCalls o _ _ n n a le_rfl⟩⟩⟩
theorem aside : Aside := fun _ _ _ _ _ _ _ _ ν => ⟨fun _ => speaks_iff, fun _ a => speaks_iff.2 (hears_map.2 (Ear.Hears.keeps a ν _))⟩
attribute [local irreducible] partsFrom toHash toBytes collision in
theorem byParts : ByParts := fun _ _ _ _ _ _ _ _ _ _ _ _ bytes start sp => hash_le bytes (safe_partsFrom start sp)
theorem padded : Padded := fun _ _ _ _ _ _ Ψ _ _ a =>
  hears_map.2 (Ear.Hears.keeps (S := fun _ _ => True) (hears_map.2 (Ear.Hears.serve a (hears_paddingParts Ψ) _)) _ _)
theorem oneCall : OneCall := fun G F Γ α X B V h K D bytes => by
  refine ⟨bytes.trans (funext fun y => (thrice_write y).symm), ?_⟩
  unfold onCalls toBytes toCalls
  generalize D.serve (keeps fun _ => unif _) (fun _ => none) = p
  refine (collision_bind _ (V.thrice h) p _).trans_le ((Env.pr_mono_map _ _ fun r m u => ?_).trans_eq (collision_bind _ h p _).symm)
  obtain ⟨⟨_, _⟩, ⟨y, x, t, a, rfl⟩, ⟨y', x', t', a', rfl⟩, ne, same⟩ := found u.1
  obtain ⟨z, z', b, b', m, m', k, k', u⟩ := single bytes a a' ne ((thrice_write y).symm.trans (same.trans (thrice_write y')))
  exact (chosen (p := fun p : B × B => (∃ y x, r.2 x ≠ none ∧ Γ.Hashes y x.2 ∧ V.Calls h y p.1) ∧ (∃ y x, r.2 x ≠ none ∧ Γ.Hashes y x.2 ∧ V.Calls h y p.2) ∧
    p.1 ≠ p.2 ∧ h p.1 = h p.2) _ ⟨(b, b'), m.elim (⟨z, x, t, ·, k⟩) (⟨z, x', t', ·, k⟩), m'.elim (⟨z', x, t, ·, k'⟩) (⟨z', x', t', ·, k'⟩), u⟩).2.2
theorem byPlace : ByPlace := fun G X B V bytes Parses shape n fixes skips => by
  have read (u : Shape G) ns c : bytes (invFun Shape.code (marked u.code ns c).body.y) (marked u.code ns c) = bytes u c :=
    (congrArg (bytes · _) (leftInverse_invFun (code_injective n) u)).trans (skips ..)
  refine ⟨{ V with
    part c := bytes (invFun Shape.code c.body.y) c
    Form s k c := ∃ c₀, Parses (shape s k) c₀ ∧ c = marked (shape s k).code s.2 c₀
    reply := ?_ }, rfl, fun _ _ => rfl, fun _ _ _ => .rfl, fun _ d u ns c => congrArg (V.link d) (read u ns c)⟩
  rintro s k _ _ ⟨c, a, rfl⟩ ⟨c', b, rfl⟩ e
  exact fixes _ c c' a b ((read ..).symm.trans (e.trans (read ..))) _ _
end Tested
theorem whole_le {K : After F α} {D : Open K Γ Prop} (bytes : Γ.hash = h ∘ V.outer h) (safe : Safe (Asked V.writing Γ) D fun _ => True) :
    onWhole K D ≤ onCalls K V h D := by
  obtain ⟨e, one⟩ := Tested.oneCall G F Γ α X B V h K D bytes
  exact (hash_le e safe).trans one
variable {ρ : Rules G} {L : Limits} {w₀ : Crs G → Desk G} {K : After F α} (bytes : Γ.hash = h ∘ V.outer h) (start : ∀ s, (w₀ s).nonces = fun _ => none)
attribute [local irreducible] openFrom partsFrom onWhole onCalls
include bytes start in
theorem wire_le {A : Attacker F Γ α} (a : ∀ x, (moves V.writing).InForm (A x)) : onWhole K (openFrom ρ L w₀ K A) ≤ onCalls K V h (openFrom ρ L w₀ K A) :=
  whole_le bytes (safe_openFrom start fun x => speaks_iff.2 (a x))
include bytes start in
theorem parts_le {A : Asker F Γ α} (a : ∀ x, (moves V.writing).beside.InForm (A x)) : onWhole K (partsFrom ρ L w₀ K A) ≤ onCalls K V h (partsFrom ρ L w₀ K A) :=
  whole_le bytes (safe_partsFrom start a)
theorem behind_inForm (W : Writing G B) (A : Attacker F Γ α) (x) : (moves W).InForm (behind W A x) := screens.hears ..
theorem behindParts_inForm (W : Writing G B) (A : Asker F Γ α) (x) : (moves W).beside.InForm (behindParts W A x) := screens.passing.hears ..
end MoulinUnaided.EngineWire.Bytes
