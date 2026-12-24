import RimeCapped.Levers.Statement.Bound
import RimeCapped.Proof.End.HostsFront
/-! # The front makes at most two calls of H for a move -/
noncomputable section
namespace RimeCapped.Levers.Count
open Classical Function Common RimeCapped.Count
variable {ρ : Row} {D : Draws ρ} {β : Type} {k : ℕ}
open Levers.Front
theorem few_core (c : Core.Call ρ) : Few Core.Call.isHash c.isHash.toNat (core D c) := .lift (.call c)
theorem few_draw (p : PMF β) : Few Core.Call.isHash 0 (draw D p) := .lift (.sample p 0)
theorem few_fresh (p : PMF β) : FewOp Core.Call.isHash 0 (fresh D p) := FewOp.lift (few_draw p)
theorem few_write (c : Cell ρ) (v : c.Ans D) : Few Core.Call.isHash 0 (write D c v) := .modify _
theorem few_look (c : Cell ρ) : Few Core.Call.isHash 0 (look D c) :=
  Few.get.bind fun _ => .elim ((few_draw _).bind fun _ => (few_write _ _).bind fun _ => .pure _) fun _ => .pure _
theorem few_take {h n : ℕ} {step : Shadow ρ → Dig → OptionT (Front.Code D) (β × Shadow ρ)}
    (hs : ∀ u gid, FewOp Core.Call.isHash k (step u gid)) : Few Core.Call.isHash k (Front.take D h n step) :=
  Few.get.bind fun _ => Few.first
    (FewOp.run ((FewOp.need _).bind fun _ => (FewOp.test _).bind fun _ => (FewOp.need _).bind fun _ => hs _ _)) fun _ =>
    (Few.modify _).bind fun _ => .ite
      ((Few.each fun _ => .elim (.pure _) fun _ => few_core _).discard.bind fun _ => .pure _) (.pure _)
theorem few_digest (pk : PK) (msg : Bytes) : Few Core.Call.isHash 2 (digest (fun y => core D (.hash y)) pk msg) :=
  (few_core (.hash _)).add (n := 1) fun _ => (few_core (.hash _)).first fun _ => .pure _

theorem few_answer (i : Fin ρ.T) (a : Rho × Mat) (m : Move ρ) :
    Few Core.Call.isHash (if m.isOracle then 1 else 2) (Front.answer D i a m) := by
  have two {α : Type} {x : Front.Code D α} (h : Few Core.Call.isHash 0 x) : Few Core.Call.isHash 2 x := h.mono (by omega)
  cases m with
  | hash y => exact few_core (.hash y)
  | ask c => exact (few_look c).mono (by simp)
  | deal rest => exact two ((few_core _).bind fun _ => (Few.modify _).bind fun _ => .pure _)
  | name gid => exact .modify _
  | commit =>
    exact two (FewOp.run (FewOp.get.bind fun _ => (FewOp.need _).bind fun _ => (FewOp.lift (.each fun _ => few_draw _)).bind fun _ =>
      (FewOp.need _).bind fun _ => (few_fresh _).bind fun _ => (few_fresh _).bind fun _ => (FewOp.test _).bind fun _ =>
      (few_fresh _).bind fun _ => (FewOp.modify _).bind fun _ => .pure _))
  | «open» h F list S =>
    exact two (few_take fun _ _ => FewOp.get.bind fun _ => (FewOp.need _).bind fun _ => (FewOp.lift (few_core _)).bind fun _ =>
      (FewOp.test _).bind fun _ => (FewOp.lift (few_look _)).bind fun _ =>
      (FewOp.lift (few_look _)).bind fun _ => (few_fresh _).bind fun _ => FewOp.get.bind fun _ =>
      (FewOp.lift (.each fun _ => few_core _)).discard.bind fun _ => (FewOp.lift (.each fun _ => few_core _)).bind fun _ =>
      (FewOp.need _).bind fun _ => (FewOp.lift (few_write _ _)).bind fun _ =>
      (FewOp.lift (.each fun _ => .elim (.pure _) fun _ => few_write _ _)).discard.bind fun _ => .pure _)
  | refine h sds es =>
    exact two (few_take fun _ _ =>
      (FewOp.each fun _ => (FewOp.lift (few_look _)).bind fun _ => (FewOp.test _).bind fun _ => .need _).bind fun _ =>
      (FewOp.test _).bind fun _ => (FewOp.lift (.each fun _ => FewOp.run ((FewOp.need _).bind fun _ =>
        (FewOp.lift (few_core _)).bind fun _ => (FewOp.test _).bind fun _ => few_fresh _))).bind fun _ => .pure _)
  | reveal h msg live =>
    exact few_take fun _ _ => (FewOp.test _).bind fun _ => FewOp.get.bind fun _ => (FewOp.need _).bind fun _ =>
      (FewOp.lift (few_digest _ _)).first fun _ => (few_fresh _).bind fun _ => FewOp.get.bind fun _ =>
      (FewOp.lift (.each fun _ => few_core _)).bind fun _ => (FewOp.need _).bind fun _ => (few_fresh _).bind fun _ =>
      (FewOp.lift (few_write _ _)).bind fun _ =>
      (FewOp.lift (.each fun _ => .elim (.pure _) fun _ => few_write _ _)).discard.bind fun _ => .pure _
  | sign h sds =>
    exact two (few_take fun _ _ =>
      (FewOp.each fun _ => (FewOp.lift (few_look _)).bind fun _ => (FewOp.test _).bind fun _ => .need _).discard.bind fun _ =>
      (FewOp.test _).bind fun _ => (FewOp.lift (.each fun _ => .ite (few_core _) (.pure _))).bind fun _ => .pure _)
  | respond h j =>
    exact two (few_take fun _ _ => (FewOp.test _).bind fun _ => (FewOp.mk (few_core _)).bind fun _ => .pure _)
  | expire h => exact two (few_take fun _ _ => .failure).discard

theorem front_calls (i : Fin ρ.T) (𝒜 : Adversary D) {q n : ℕ} (h : Counted D 𝒜 q n) (x) :
    Law.Calls Core.Call.isHash (front D i 𝒜 x) (q + 2 * n) := by
  obtain ⟨a, s⟩ := x
  intro r _
  cases r with
  | none => trivial
  | some r =>
    have := calls_serve_two (o' := Core.Call.isHash) (k := 1) (k' := 2) (fun m s => (few_answer i a m s).law)
      (h (a, r.2.dropLast ++ [s])).1 (h (a, r.2.dropLast ++ [s])).2 ⟨fun _ => none, none, none, []⟩
    rw [one_mul] at this
    exact calls_map this
end RimeCapped.Levers.Count
