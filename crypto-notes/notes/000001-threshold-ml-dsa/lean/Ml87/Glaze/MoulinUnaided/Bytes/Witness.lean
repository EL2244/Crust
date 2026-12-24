import Ml87.Glaze.MoulinUnaided.Bytes.Statement
import Ml87.Glaze.MoulinUnaided.Witness.EngineWireRelay
-- A copy of `MoulinUnaided.Bytes.Witness`, cut to what is used here, with no constant changed.
/-! # A writing that skips fields, a network that speaks in form, and one that does not -/
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α : Type}

/-- The task with the count 4, if it is a batch. -/
def four (t : Moulin.Engine.Task G) : Moulin.Engine.Task G := match t.kind with | .batch P home no _ => ⟨.batch P home no 4⟩ | _ => t
/-- A writing that skips the count of a batch, and in a reply the nonces, the announced sums and the handle. It keeps all other fields at each place, among them
the sums of products, which the relay returns and the specification does not. -/
def skipping (G : Setup) : Writing G (Hashed G) where
  write
    | .inl (.inl s) => .inl (.inl (four s.1, s.2))
    | .inl (.inr x) => .inl (.inr (x.1, ⟨{ x.2.body with y := 0 }, fun _ => .inr 0, x.2.aux, 0⟩))
    | .inr r => .inr r
  Named s := four s.1 = s.1
  Form s _ c := c.nonces = s.2 ∧ c.body.y = 0 ∧ c.handle = 0
  name s s' a b e := by
    obtain ⟨e, e'⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj e))
    exact Prod.ext (a.symm.trans (e.trans b)) e'
  label _ _ := nofun
  digest _ _ e := (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj e))).1
  reply := fun s _ _ ⟨⟨_, _, _, _, _⟩, _, _, _⟩ ⟨⟨_, _, _, _, _⟩, _, _, _⟩ ⟨a, b, c⟩ ⟨a', b', c'⟩ e => by
    dsimp only at a b c a' b' c' e
    subst a b c a' b' c'
    cases e; rfl
  rest r := fun | .inl (.inl _), e | .inl (.inr _), e => nomatch e | .inr _, e => e.symm
/-- **The relay of a batch speaks in form**, also if a program follows it that makes moves of the later protocol alone. -/
def RelaySpeaks : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α : Type) P home no L n v x {Q : Type} {R : Q → Type} (p : Prog Q R α)
  (up : (y : Q) → F.Q) (down : (y : Q) → Option (F.R (up y)) → R y),
  Speaks (skipping G) (Witness.relay (F := F) (Γ := Γ) ⟨.batch P home no 4⟩ L n v x >>= fun _ => p.via fun y => down y <$> call (Move.base (up y))) .empty
/-- The network starts one party on two batches that differ in their count alone, and hands it the last echo in each. -/
def twice (j : Moulin.Engine.Party G) (P : Finset (Moulin.Engine.Party G)) (home no : ℕ) (v : F.W) (a : α) : Attacker F Γ α := fun _ =>
  .ask (.start j ⟨.batch P home no 4⟩) fun _ => .ask (.pass 0 v default) fun _ =>
  .ask (.start j ⟨.batch P home no 8⟩) fun _ => .ask (.pass 1 v default) fun _ => .ret a
/-- **Control.** For a hash that skips the count, and with matrices for the batch at the start, four moves put the term on whole replies at 1, whatever `H` is. So `OnBytes` needs its premise on the network. -/
def Needed : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α : Type) (H : Hashed G → Piece) (ρ : Rules G) (L : Limits) (w₀ : Crs G → Desk G) (K : After F α)
  i j P home no v a, Γ.hash = H ∘ (skipping G).write → (⟨.batch P home no 4⟩ : Moulin.Engine.Task G).Ok → i ∈ P \ G.C → j ∈ P \ G.C → i ≠ j → P.card ≤ 256 → 2 ≤ ρ.nb →
  (∀ s, (w₀ s).seeded (home, no % (L.tries + 1)) ≠ none) →
  collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K (openFrom ρ L w₀ K (twice (Γ := Γ) j P home no v a))) = 1
end MoulinUnaided.EngineWire.Bytes
