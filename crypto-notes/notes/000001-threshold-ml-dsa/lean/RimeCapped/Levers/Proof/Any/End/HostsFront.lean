import RimeCapped.Levers.Statement.Any.Bound
import RimeCapped.Levers.Proof.End.HostsFront
/-! # Any T of N: the front makes at most two calls of H for a move -/
noncomputable section
namespace RimeCapped.Levers.Any.Count
open Classical Function Common RimeCapped.Count

section Steps
variable {Q α β σ : Type} {R : Q → Type} {o : Q → Bool} {k : ℕ}
theorem fewOp_ite {c : Prop} [Decidable c] {x y : Op σ Q R α} (hx : FewOp o k x) (hy : FewOp o k y) :
    FewOp o k (if c then x else y) := by split <;> assumption
theorem fewOp_map {x : Op σ Q R α} (f : α → β) (hx : FewOp o k x) : FewOp o k (f <$> x) := hx.first (f := fun a => pure (f a)) fun _ => .pure _
theorem fewOp_elim {v : Option β} {x : Op σ Q R α} {f : β → Op σ Q R α} (hx : FewOp o k x) (hf : ∀ b, FewOp o k (f b)) :
    FewOp o k (v.elim x f) := by
  cases v
  exacts [hx, hf _]
end Steps

variable {G : Sharing} {D : Draws G} {β : Type} {k : ℕ}
theorem few_core (c : Core.Call G) : Few Core.Call.isHash c.isHash.toNat (Front.core D c) := .lift (.call c)
theorem few_draw (p : PMF β) : Few Core.Call.isHash 0 (Front.draw D p) := .lift (.sample p 0)
theorem few_fresh (p : PMF β) : FewOp Core.Call.isHash 0 (Front.fresh D p) := FewOp.lift (few_draw p)
theorem few_write (c : Cell G) (v : c.Ans D) : Few Core.Call.isHash 0 (Front.write D c v) := .modify _
theorem few_mark (P : Front.Shadow G → Prop) (f : Front.Shadow G → Front.Shadow G) : Few Core.Call.isHash 0 (Front.mark D P f) := .modify _
theorem few_look (c : Cell G) : Few Core.Call.isHash 0 (Front.look D c) :=
  Few.get.bind fun _ => .elim ((few_draw _).bind fun _ => (few_write _ _).bind fun _ => .pure _) fun _ => .pure _
theorem few_take {h n : ℕ} {step : Front.Shadow G → Dig → OptionT (Front.Code D) (β × Front.Shadow G)}
    (hs : ∀ u gid, FewOp Core.Call.isHash k (step u gid)) : Few Core.Call.isHash k (Front.take D h n step) :=
  Few.get.bind fun _ => .elim (.pure _) fun _ => Few.first
    (FewOp.run ((FewOp.test _).bind fun _ => (FewOp.need _).bind fun _ => hs _ _)) fun _ =>
    (Few.modify _).bind fun _ => .ite ((Few.each fun _ => few_core _).discard.bind fun _ => .pure _) (.pure _)
theorem few_digest (pk : PK) (msg : Bytes) : Few Core.Call.isHash 2 (digest (fun y => Front.core D (.hash y)) pk msg) :=
  (few_core (.hash _)).add (n := 1) fun _ => (few_core (.hash _)).first fun _ => .pure _

theorem few_answer (a : Rho × Mat) (m : Move G) :
    Few Core.Call.isHash (if m.isOracle then 1 else 2) (Front.answer D a m) := by
  have two {α : Type} {x : Front.Code D α} (h : Few Core.Call.isHash 0 x) : Few Core.Call.isHash 2 x := h.mono (by omega)
  cases m with
  | hash y => exact few_core (.hash y)
  | ask c => exact (few_look c).mono (by simp)
  | deal rest => exact two ((few_core _).bind fun _ => (Few.modify _).bind fun _ => .pure _)
  | name gid => exact .modify _
  | commit i =>
    exact two (FewOp.run (FewOp.get.bind fun _ => (FewOp.need _).bind fun _ => (FewOp.test _).bind fun _ =>
      (FewOp.lift (.each fun _ => few_draw _)).bind fun _ =>
      (FewOp.need _).bind fun _ => (few_fresh _).bind fun _ => (few_fresh _).bind fun _ => (FewOp.test _).bind fun _ =>
      (few_fresh _).bind fun _ => (FewOp.modify _).bind fun _ => .pure _))
  | «open» h F S list sums =>
    exact two (few_take fun _ _ => FewOp.get.bind fun _ => (FewOp.need _).bind fun _ => (FewOp.lift (few_core _)).bind fun _ => (FewOp.need _).bind fun _ => (FewOp.test _).bind fun _ =>
      (FewOp.lift (few_look _)).bind fun _ => (FewOp.lift (few_look _)).bind fun _ => (few_fresh _).bind fun _ => FewOp.get.bind fun _ =>
      (FewOp.lift (.each fun _ => few_core _)).discard.bind fun _ => (FewOp.lift (.each fun _ => few_core _)).bind fun _ =>
      (FewOp.need _).bind fun _ => (FewOp.lift (few_write _ _)).bind fun _ =>
      (FewOp.lift (.each fun _ => .elim (.pure _) fun _ => few_write _ _)).discard.bind fun _ =>
      (FewOp.lift (few_mark _ _)).bind fun _ => .pure _)
  | refine h sds es =>
    refine two (few_take fun _ _ => (FewOp.need _).bind fun _ =>
      (FewOp.each fun _ => (FewOp.lift (few_look _)).bind fun _ => (FewOp.test _).bind fun _ => .need _).bind fun _ =>
      (FewOp.test _).bind fun _ => (FewOp.lift (.each fun _ => FewOp.run ((FewOp.need _).bind fun _ => ?_))).bind fun _ =>
      (FewOp.lift (few_look _)).bind fun _ => .pure _)
    refine fewOp_ite ?_ ?_
    · refine (FewOp.pure _).bind fun _ => ?_
      exact (FewOp.lift (few_core (.refine _ _))).bind fun _ => (FewOp.test _).bind fun _ => few_fresh _
    · refine (FewOp.lift (few_look _)).bind fun _ => ?_
      generalize Row.offer _ _ _ _ = I
      refine (fewOp_map _ (FewOp.need I)).bind fun _ => ?_
      exact (FewOp.lift (few_core (.refine _ _))).bind fun _ => (FewOp.test _).bind fun _ => few_fresh _
  | reveal h msg live =>
    exact few_take fun _ _ => (FewOp.need _).bind fun _ => (FewOp.need _).bind fun _ => (FewOp.test _).bind fun _ =>
      FewOp.get.bind fun _ => (FewOp.need _).bind fun _ =>
      (FewOp.lift (few_digest _ _)).first fun _ => (FewOp.lift (few_look _)).bind fun _ => (few_fresh _).bind fun _ =>
      FewOp.get.bind fun _ => (FewOp.lift (.each fun _ => few_core _)).bind fun _ => (FewOp.need _).bind fun _ =>
      (few_fresh _).bind fun _ => (FewOp.lift (few_write _ _)).bind fun _ => (few_fresh _).bind fun _ =>
      (FewOp.modify _).bind fun _ => (FewOp.lift (.each fun _ => .elim (.pure _) fun _ => few_write _ _)).discard.bind fun _ =>
      (FewOp.lift (few_mark _ _)).bind fun _ => .pure _
  | sign h sds tags =>
    exact two (few_take fun _ _ => (FewOp.need _).bind fun _ =>
      (FewOp.each fun _ => (FewOp.lift (few_look _)).bind fun _ => (FewOp.test _).bind fun _ => .need _).discard.bind fun _ =>
      FewOp.get.bind fun _ => (FewOp.test _).bind fun _ =>
      (FewOp.lift (.each fun _ => .ite (few_core _) (.pure _))).bind fun _ => .pure _)
  | respond h j =>
    exact two (few_take fun _ _ => (FewOp.test _).bind fun _ => (FewOp.mk (few_core _)).bind fun _ => FewOp.get.bind fun z =>
      (fewOp_elim (few_fresh _) fun _ => .pure _).bind fun _ =>
      (FewOp.modify _).bind fun _ => .pure _)
  | expire h => exact two (few_take fun _ _ => .failure).discard

theorem front_calls (𝒜 : Adversary D) {q n : ℕ} (h : Counted D 𝒜 q n) (x) :
    Law.Calls Core.Call.isHash (front D 𝒜 x) (q + 2 * n) := by
  have := calls_serve_two (o' := Core.Call.isHash) (k := 1) (k' := 2) (fun m s => (few_answer (D := D) x.1 m s).law)
    (h x).1 (h x).2 ⟨fun _ => none, none, none, [], fun _ => none, 0⟩
  rw [one_mul] at this
  exact calls_map this
end RimeCapped.Levers.Any.Count
