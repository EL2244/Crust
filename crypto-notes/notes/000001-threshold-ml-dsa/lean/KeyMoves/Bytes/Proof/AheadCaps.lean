import KeyMoves.Bytes.Proof.CoreFlatAhead
import KeyMoves.Bytes.Proof.PlanKeeps

/-! # The calls ahead of an act make no new encapsulation -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {α : Type}

/-- Calls for strings, decapsulations, and encapsulations that were read before. -/
def Known (u : Store F) : Call F → Prop
  | .str _ | .kem (.open ..) => True
  | .coins p K j n => (u.coins (p, K, j, n)).isSome
  | .kem (.link x) => (u.links x).isSome
  | _ => False
theorem known_caps {u v : Store F} {p : Prog (Call F) Call.Ans α} {n} (h : Flat (Known u) (fun _ => 1) p n)
    (e : v.caps = u.caps ∧ v.coins = u.coins ∧ v.links = u.links) : (solve X.ω (p.serve (Store.answer X.G) v)).2.caps = u.caps := by
  induction p generalizing v n with
  | ret a => exact e.1
  | draw => exact h.elim
  | ask c k ih =>
    rw [Prog.serve, ← Prog.bind_eq, solve_bind]
    refine ih _ (h.2.2 _) ?_
    have ok := h.1
    rcases c with _ | o | _ | (x | _) | _ | _ | _ <;> simp only [Store.answer]
    case str =>
      split; · exact e
      have : ∀ k, (v.term X.G o).1 ≠ .cap k := fun k e => by
        cases o <;> simp only [Store.term, Book.term] at e <;> (repeat' split at e) <;> cases e
      rw [solve_map, Case.fresh_eq]
      refine ⟨Eq.trans (List.countP_cons_of_neg ?_) e.1, e.2⟩
      split
      · rename_i f; split at f
        exacts [(nomatch f), (this _ f).elim]
      · nofun
    case coins => obtain ⟨a, f⟩ := Option.isSome_iff_exists.1 ok; rw [e.2.1, f]; exact e
    case kem.link => obtain ⟨a, f⟩ := Option.isSome_iff_exists.1 ok; rw [e.2.2, f]; exact e
    case kem.open => exact e
    all_goals exact ok.elim
theorem ahead_caps' {C : Picks (On T)} {i : Bool} {z y} (h : X.Inv C i z y) (x : Act (On T)) :
    (solve X.ω ((lift (ahead X.G.P z.1.1.1 x)).serve (namer X.G) z.2)).2.caps = z.2.caps := by
  obtain ⟨tr, base⟩ := h.base
  replace base := base _ fun _ _ => rfl
  have : Lets (Known z.2) := ⟨fun _ => trivial, fun _ _ => trivial⟩
  simp only [lift, serve_via, serve_call, namer]
  refine known_caps (ahead_asks X.G.P _ x fun p n K j q hp seat asked => ?_) ⟨rfl, rfl, rfl⟩
  have r := (base.rel.place p).asked n
  rw [asked] at r
  generalize (y.2.2.1.1.place p).asked n = o at r
  cases r with | some r =>
  obtain ⟨a, b, c, cap⟩ := r
  rw [a, ← show X.G.com q.1.K = _ from congrArg Request.K (b _ le_rfl base.fine)] at c
  have has := c ▸ (Case.has_cap (fun v l f => congrArg Request.ct (b v l f)) base.fine c).1
  unfold Again
  rcases Case.slot_cases (X := X) (own' := K) (K := q.1.K) (j := q.2 % 256) hp cap with ⟨e, no⟩ | ⟨s, e, -⟩ <;> rw [e]
  · rcases base.wf.called has with ⟨_, _, _, _, c, d⟩ | ⟨_, -, _, _, c, d⟩
    · obtain ⟨rfl, c', rfl, rfl⟩ := Key.kept.inj c
      cases X.G.com_inj c'; exact d
    · obtain ⟨-, rfl, rfl, -⟩ := Key.kept.inj c
      exact (no (by simp [Scene.IsSlot, d])).elim
  · exact Option.isSome_iff_exists.2 ⟨_, base.linked.slot p K j _ _ _ s (by rw [(base.rel.place p).seat, seat]; rfl) e has⟩

end KeyMoves.Bytes
