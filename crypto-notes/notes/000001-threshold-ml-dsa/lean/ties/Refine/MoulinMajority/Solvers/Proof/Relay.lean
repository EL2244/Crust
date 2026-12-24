import Refine.MoulinMajority.Solvers.Statement
import Refine.MoulinMajority.Join.FedCost
import MoulinMajority.Algorithms.Fronts.Main
import MoulinMajority.Algorithms.Main
/-! # The relay is a layer in front -/
namespace Refine.MoulinMajority
open Common _root_.MoulinMajority _root_.MoulinMajority.Algorithms Refine.Moulin Refine.Moulin.Fed
theorem relay_shape (G : Setup) (k : Kit G) (α : Type) :
    Hop.ShapedAbove (Moulin.relay k α) Call.isOra ByteMove.isOra (fun _ => ()) (fun _ => True) id 2 2 1 False ∧
    Hop.Uniform (Moulin.relay k α).ν [] ∧ Hop.Small Call.isOra (Call.Reply (G := G)) := by
  have sm := (UniformRelay.Approved.claims.1 G).1
  refine ⟨⟨fun _ x => Prod.fst <$> (Moulin.relay k α).host x ({}, []), fun _ => True, ⟨fun s x hx => ?_, fun _ x n hx => ?_⟩,
    ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (calls_below (relayed_msgs k x s)), fun _ _ _ => trivial⟩,
    fun _ _ => trivial, False.elim⟩, ⟨fun e => e.elim, fun e => e.elim⟩, Hop.small_of_kinds _ sm fun x hx => ?_⟩
  · cases x <;> first | rfl | cases hx
  · cases x <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | cases hx
  · rw [show (Sum.elim ByteMove.isOra fun _ => true : ByteMove G ⊕ (Moulin.relay k α).Z → Bool) = onBelow ByteMove.isOra from
      funext fun y => by rcases y with y | e; exacts [rfl, e.elim]]
    exact Law.calls_iff.1 (calls_below (relayed_ora k x s))
  · cases x
    case ora z => exact UniformRelay.Approved.real_kind (G := G) (.ora z) rfl
    case fn f => exact UniformRelay.Approved.real_kind (G := G) (.fn f) rfl
    all_goals cases hx
theorem relay_in_front : RelayInFront := fun G k α => by
  refine ⟨fun x s hx => ?_, ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (calls_below (relayed_ora k x s)), fun _ _ _ => trivial⟩,
    fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (calls_below (relayed_msgs k x s)), fun _ _ _ => trivial⟩
  cases x
  case ora z => exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩
  case fn f => exact .inr ⟨.inl (.fn f), rfl, rfl, rfl⟩
  all_goals cases hx
variable {G : Setup} {k : Kit G} {α β I' Q' T : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β}
theorem behind {o' F} {data : L.σ → T} {fits w} (h : BehindFronts L o' F data fits w) : Behind k L o' F data fits w := by
  have r := relay_shape G k α
  obtain ⟨a, b⟩ := h _ _ _ _ _ _ (Moulin.relay k α) (fun _ => ()) (fun _ => True) id 2 2 [] r.1 r.2.1 r.2.2
  simp only [true_and] at b
  exact ⟨a, b⟩
theorem kem_behind (hk : k.Ok) {last} (l : PerReport last) : KemBehind (α := α) k last := by
  have one {I' Q' : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' Bool} {F}
      (h : GrowsBehindFronts L F) : KemRun k L F :=
    have r := relay_shape G k α
    h.2 _ _ _ _ _ _ (Moulin.relay k α) (fun _ => ()) (fun _ => True) id 2 2 [] r.1 r.2.1 r.2.2
  obtain ⟨a, b⟩ := (Algorithms.stored_shares G k hk).2 α last l
  exact ⟨one a, fun m h => one (b m h)⟩
theorem solversNamed : SolversNamed := ⟨relay_in_front, Algorithms.same_advantage, fun G k hk =>
  ⟨fun κ => ⟨behind (Algorithms.behind_any_front.2.1 G k κ hk).2.1, behind (Algorithms.behind_any_front.2.1 G k κ hk).2.2⟩,
    fun b => kem_behind hk fun a s => Law.calls_mono (Algorithms.on_the_wire.1 G b a s).1 (by omega),
    kem_behind hk (Algorithms.stored_shares G k hk).1,
    fun κ all => ⟨behind ((Algorithms.behind_any_front.2.1 G k κ hk).1 all).1, behind ((Algorithms.behind_any_front.2.1 G k κ hk).1 all).2⟩,
    fun all b => kem_behind hk fun a s => Law.calls_mono ((Algorithms.on_the_wire.1 G b a s).2 all) (by omega)⟩⟩
end Refine.MoulinMajority
