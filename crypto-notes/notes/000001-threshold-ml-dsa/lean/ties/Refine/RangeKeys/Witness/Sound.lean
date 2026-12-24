import Refine.RangeKeys.Proof.Game.Match
/-! # A run of the game in which all links hold -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Code Bridge

/-- The first state of the game. -/
def start (Y : Setting) : State Y := ⟨⟨fun _ _ => .idle, [], fun _ => none⟩,
  fun _ _ => ⟨fun _ => [], fun _ => none, [], [], fun _ => none, []⟩, [], True, False, []⟩
/-- The requests xs, and then a request to answer, whose reply is the result. -/
def sends {Y : Setting} : List (Fin Y.U × Fin Y.n × Ask) → Fin Y.U → Fin Y.n → Slice U8 → Prog (Move Y) Move.Reply Told
  | [], κ, l, req => (·.1) <$> Prog.ask (Move.ask κ l (.answer req)) Prog.ret
  | x :: xs, κ, l, req => Prog.ask (Move.ask x.1 x.2.1 x.2.2) fun _ => sends xs κ l req
/-- **Some run keeps all links.** Parties join, deal, decide and sign, and an honest party answers with a share of a
response, while all links hold and every call returns. So the term for failed links is not one in every game. -/
def SoundRun : Prop := Wide → ∃ (Y : Setting) (T : Table Y.sam) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) (grp : shape.Group)
  (xs : List (Fin Y.U × Fin Y.n × Ask)) (κ : Fin Y.U) (l : Fin Y.n) (req : Slice U8), Y.Ok ∧ GroupIs grp (groupOf a k) ∧
  (∀ i, k i ∈ Y.keygen.support) ∧ ∃ u ∈ (Common.fixed (fun _ : Empty => ()) ((sends xs κ l req).serve (host T a k grp) (start Y))).support,
    u.2.sound ∧ ¬ u.2.broke ∧ ∃ r, u.1 = some (.ok r) ∧ r ≠ []

end Refine.RangeKeys.Witness
