import MoulinUnaided.Bytes.Tested.Main
/-! # A format that skips fields -/
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α : Type}

/-- The forms of `skipping`, where the list of nonces is written as a reply that lists one number for each party. So it can equal the common part of another reply. -/
def listing (G : Setup) : Format G (Common G) (Moulin.Engine.Task G ⊕ (Bool × Piece × Common G) ⊕ Common G) where
  task s := .inl (four s.1)
  other s := ⟨{}, s.2, fun _ => [], 0⟩
  opening d x := .inr (.inl (true, d, x))
  roster s := ⟨{}, fun _ => .inr 0, fun j => [(s.2 j).elim id id], 0⟩
  part c := ⟨{ c.body with y := 0 }, fun _ => .inr 0, c.aux, 0⟩
  link d x := .inr (.inl (false, d, x))
  whole r := .inr (.inr r)
  Named := (skipping G).Named
  Form := (skipping G).Form
  name _ _ a b e e' := Prod.ext (a.symm.trans ((Sum.inl.inj e).trans b)) (congrArg (·.nonces) e')
  opens _ _ _ _ e := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2
  links _ _ _ _ e := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2
  reply s k c c' a b e := (skipping G).reply s k 0 c c' a b (congrArg (fun x => Sum.inl (Sum.inr (0, x))) e)
  rest _ _ e := Sum.inr.inj (Sum.inr.inj e)
  labels := ⟨fun _ _ _ _ => nofun, fun _ _ _ => nofun⟩
/-- **The format has the forms of `skipping`**, it skips the count of a batch and the field `y`, and each list of nonces is the common part of a reply in form. -/
def Listed : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G), moves (F := F) (Γ := Γ) (listing G).writing = moves (skipping G) ∧
  (∀ h P home no ns, (listing G).sid h (⟨.batch P home no 4⟩, ns) = (listing G).sid h (⟨.batch P home no 8⟩, ns)) ∧
  (∀ c y, (listing G).part { c with body.y := y } = (listing G).part c) ∧ ∀ s k, ∃ c, (listing G).Form s k c ∧ (listing G).part c = (listing G).roster s
theorem Tested.listed : Listed := fun _ _ _ =>
  ⟨congrArg (Ear.mk · _) (funext fun _ => funext fun x => by cases x <;> rfl), fun _ _ _ _ _ => rfl, fun _ _ => rfl,
    fun s _ => ⟨⟨{}, s.2, fun j => [(s.2 j).elim id id], 0⟩, ⟨rfl, rfl, rfl⟩, rfl⟩⟩
end MoulinUnaided.EngineWire.Bytes
