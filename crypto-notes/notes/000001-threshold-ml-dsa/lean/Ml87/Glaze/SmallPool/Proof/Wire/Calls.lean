import Ml87.Glaze.Joined.Proof.Wire.Calls
import Ml87.Glaze.SmallPool.Proof.Wire.Names
import Ml87.Glaze.SmallPool.Proof.Wire.Below
-- At the constants of ML-DSA-87.
/-! # The calls of `couple` on real messages

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Squares
open Common hiding Vec
open Function Classical
open Moulin.Engine (Crs)
open MoulinUnaided.EngineWire (Suite)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {r : ℕ} {s : Crs (setup Γ C)}

/-- The marked calls for a call of the network, if `k` bounds the mark on a seat and on the late session, and `f` on a reply. -/
def price (c : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ → Bool) (k f : ℕ) : (deferred (wired Φ r)).Net → ℕ
  | .inl .crs | .inl (.fetch _) => 0 | .inl (.start j S n) => (c (.inl (.inl (.start j ⟨.batch S 0 n 4⟩)))).toNat | .inl (.act y) => (c (.inl (.inl y))).toNat
  | .inl (.seat ..) => 3 * k | .inr _ => k + 3 * f
theorem couple_calls {c : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ → Bool} {k f : ℕ} (alarm : c (.inl (.inr none)) = false) (seat : ∀ y, (c (.inl (.inr y))).toNat ≤ k)
    (late : ∀ y, (∀ id u, y ≠ .finish id u) → (c (.inr y)).toNat ≤ k) (reply : ∀ n x held tags, (c (.inl (.inl (.reply n x held tags)))).toNat ≤ f) (x z) :
    (couple r s x z).Calls c (price c k f x) := by
  have le (y) {n} (h : (c y).toNat ≤ n) : (call (R := Both Φ) y).Calls c n := ⟨h, fun _ => trivial⟩
  have one (y) : (call (R := Both Φ) y).Calls c (c y).toNat := le y le_rfl
  rcases x with x | y
  · refine Prog.Calls.map ?_
    rcases x with _ | ⟨j, S, n⟩ | y | ⟨id, n⟩ | _
    · trivial
    · simp only [Net.forward, via_map, via_call]; exact Prog.Calls.map (one _)
    · cases y with
      | start => trivial
      | reply n x held tags =>
        simp only [Net.forward]
        rcases z.1.runs[n]? with _ | a
        · trivial
        simp only [Option.elim_some, via_ite, via_map, via_call]
        exact .ite trivial (Prog.Calls.map (one _))
      | pass n tags =>
        simp only [Net.forward, via_bind, via_call, via_ite, via_pure]
        exact (one _).bind_le (b := 0) (fun _ => .ite ((le _ (n := 0) (by rw [alarm]; rfl)).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial) le_rfl
      | _ => simp only [Net.forward, via_map, via_call]; exact Prog.Calls.map (one _)
    · simp only [Net.forward]
      rcases z.1.runs[n]? with _ | a
      · trivial
      simp only [Option.elim_some, via_ite, via_map, via_call]
      refine .ite (Prog.Calls.map (Prog.Calls.bind_le (a := k) (b := k + k) ?_ (fun _ => (le _ (late _ fun _ _ e => by cases e)).bind_le (fun _ => le _ (seat _)) le_rfl)
        (by simp only [price]; omega))) trivial
      cases (Moulin.Engine.honest a.2.1.old).head?
      exacts [trivial, le _ (late _ fun _ _ e => by cases e)]
    · trivial
  · refine Prog.Calls.bind_le (a := k) (b := 3 * f) (le _ (late _ fun _ _ e => by cases e)) (fun seen => ?_) le_rfl
    have fold (n G) (q : List (Run Γ)) : ∀ u : Option (List Four) × Record Φ, Prog.Calls c (q.foldlM (fun u x => do
        let m ← (feed n x u.2).via fun y => call (R := Both Φ) (.inl y)
        pure (if x matches .open .. then m.1.map (linksIn ·.body.vals G) else u.1, m.2)) u) (q.length * f) := by
      induction q with
      | nil => exact fun _ => trivial
      | cons x q ih =>
        refine fun u => Prog.Calls.bind_le (a := f) (Prog.Calls.bind_le (a := f) (b := 0) ?_ (fun _ => trivial) le_rfl) ih (by rw [List.length_cons]; exact (by ring : f + q.length * f = (q.length + 1) * f).le)
        simp only [feed, via_map, via_call]; exact Prog.Calls.map (le _ (reply ..))
    generalize (do pure (← seen, ← z.1.seat y) : Option _) = o
    rcases o with _ | ⟨p, n⟩
    · trivial
    refine Prog.Calls.bind_le (b := 0) (fold ..) (fun _ => trivial) (Nat.mul_le_mul_right _ ?_)
    simp only [List.length_drop, spoken, List.length_append]
    have (α : Type) (o : Option α) : o.toList.length ≤ 1 := by cases o <;> simp
    grind
theorem couple_never (x z) : Law.Calls (finishes (Φ := Φ)) (couple r s x z) 0 := by
  refine Law.calls_mono (couple_calls (k := 0) (f := 0) rfl (fun _ => le_rfl) (fun y h => by cases y <;> first | exact le_rfl | exact absurd rfl (h _ _)) (fun _ _ _ _ => le_rfl) x z).law ?_
  rcases x with (_ | _ | _ | _ | _) | _ <;> exact le_rfl
end Glaze.Game.Joined.OnEngine.Wire.Squares
