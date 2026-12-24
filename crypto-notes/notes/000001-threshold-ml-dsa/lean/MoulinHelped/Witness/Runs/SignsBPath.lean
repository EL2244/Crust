import MoulinHelped.Witness.Runs.SignsMet
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles)

def PathN (z : Play G) (xs : List (Move G)) (z' : Play G) : Prop := Path Task.plan g z xs z' ∧ ∀ x ∈ xs, NoWave x

theorem PathN.nil (z : Play G) : PathN g z [] z := ⟨.nil z, fun _ h => absurd h List.not_mem_nil⟩

theorem PathN.append {z z' z'' : Play G} {xs ys : List (Move G)} (h : PathN g z xs z') (h' : PathN g z' ys z'') :
    PathN g z (xs ++ ys) z'' :=
  ⟨Path.append g h.1 h'.1, fun x hx => (List.mem_append.1 hx).elim (h.2 x) (h'.2 x)⟩

theorem PathN.single {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) (hx : NoWave x := by intro c ts m; refine ⟨fun h => ?_, fun v h => ?_⟩ <;> cases h) :
    PathN g z [x] y :=
  ⟨Path.single g h, fun x' h' => by rw [List.mem_singleton] at h'; subst h'; exact hx⟩

theorem PathN.pinned (T : Table G) (δ : Row → ℕ → Pair) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (hP : Pins) {x : Move G} {z : Play G} {r : x.Reply} {y : Play G} (h : step Task.plan (pin g T δ) x z = PMF.pure (r, y))
    (hx : NoWave x := by intro c ts m; refine ⟨fun h => ?_, fun v h => ?_⟩ <;> cases h) : PathN g z [x] y :=
  ⟨Path.pinned g T δ hδ hP h, fun x' h' => by rw [List.mem_singleton] at h'; subst h'; exact hx⟩

theorem PathN.met {xs : List (Move G)} {z z' : Play G} (h : PathN g z xs z') : z'.2.1.attemptsSpent = z.2.1.attemptsSpent :=
  met_path h.1 h.2
end MoulinHelped.Witness
