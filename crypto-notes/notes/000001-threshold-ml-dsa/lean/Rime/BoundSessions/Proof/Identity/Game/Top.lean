import Rime.BoundSessions.Proof.Game.All
import Rime.BoundSessions.Proof.Identity.Game.BaseTop
import Rime.BoundSessions.Proof.Identity.Game.Carry
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Hop Pos calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model
export Rime.Model (setting Output claim counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Identity
export Rime.Model.Identity (Rarely)
end Rime.BoundSessions.Model.Identity
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit pos_counted pos_quantum pos_under)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (weight)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (With small weight z)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen Rime.Tool Rime.BoundSessions.Identity
open Rime.Model.Identity (Rarely)
variable {ρ : Row} {W : World ρ.n}

theorem typed_pass (A : Player (_root_.Rime.BoundSessions.Model.typed (signer ρ W)) (Output ρ W)) {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    v.Bounds Call.isOra (fromTyped A) ∧ Sends Call.isOra (fromTyped A) N := by
  obtain ⟨b', n', -⟩ := (relayed ρ W).1 _ _ A v N
  have r := (relayed ρ W).2 _ _ _ _ _ (Call.Reply (T := signer ρ W)) (fun | .inl z => .ora z | .inr y => y.call)
    (fun | .inl _, r => r | .inr _, r => r) Sum.isLeft Call.isOra (by rintro (z | y); rfl; cases y <;> rfl)
    ((down ρ W (_root_.Rime.BoundSessions.Model.typed (signer ρ W)).Rep).run A) v N
  exact ⟨r.1 (b' b), r.2 (n' n)⟩
theorem bytes_pass {C : Whole.Coding (signer ρ W)} {whole} (A : Player (_root_.Rime.BoundSessions.Model.bytes C whole) (Output ρ W)) {v : Gains} {N}
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    (v.under (Whole.weight whole) 0).Bounds Call.isOra (fromBytes A) ∧ Sends Call.isOra (fromBytes A) N :=
  Whole.typed_pass C tools whole (pass_bytes relayed C whole A b n).1 (pass_bytes relayed C whole A b n).2
theorem both_pass {C : Whole.Coding (signer ρ W)} (A : Player (_root_.Rime.BoundSessions.Model.both C) (Output ρ W)) {v : Gains} {N}
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat _).run (fromBoth A)) ∧ Sends Call.isOra ((Wide.toMat _).run (fromBoth A)) N := by
  obtain ⟨b₀, n₀⟩ := pass_both relayed C A b n
  obtain ⟨b₁, n₁⟩ := ((Wide.passing tools).2 _ _).1 C _ v _ b₀ n₀
  obtain ⟨b₂, n₂⟩ := (Wide.passing tools).1 _ _ _ _ Call.isOra Wide.Plain (.ora <| .a ·) (fun _ A => A) _ v _
    (fun _ => rfl) b₁ n₁
  unfold fromBoth
  exact ⟨b₂, n₂⟩
variable (H : Identity.Hop)
include H
theorem both_le (hρ : ρ ∈ Rime.allowed) {C' : PieceSet (setting ρ W)} {ld y δ d weak} {v : Gains} {N} (f : Bound.Fit C' ld) (u : Rarely W.identity δ) (p : Pos v)
    {w : Encoding.Wire (setting ρ W)} (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    Model.onBoth C' ld y weak A v N ≤ onBoth δ d C' ld y weak A v N := by
  obtain ⟨b', n'⟩ := both_pass A b n
  have h := (((faced ρ W).2 (code w)).2 A).1
  have a := hidden_le (A := fromBoth A) (d := d) H (fit hρ f) u p b' n' h (claim weak)
    (masked C' y) (30 * calls (setting ρ W) (Share.work ρ) N)
  unfold Model.onBoth onBoth
  unfold fromBoth at a ⊢
  dsimp only
  exact add_le_add le_rfl a
theorem raised_of : Raised := fun ρ hρ W C' ld y f _ δ d weak v N u p => by
  refine ⟨fun A b n => ?_, fun w => ⟨fun whole A b n => ?_, fun A b n => ⟨both_le H hρ f u p A b n, fun hw => ?_⟩⟩⟩
  · obtain ⟨b', n'⟩ := typed_pass A b n
    have a := whole_le (d := d) H (fit hρ f) u p b' n' ((faced ρ W).1 A).1 (claim weak)
      (masked C' y)
    unfold Model.onTyped onTyped Bound.termsMasked termsMasked
    unfold fromTyped at a ⊢
    exact add_le_add le_rfl a
  · obtain ⟨b', n'⟩ := bytes_pass A b n
    have h := (((faced ρ W).2 _).1 whole A).1
    have p' := pos_under p (Whole.weight whole) 0
    have a := add_le_add (whole_le (d := d) H (fit hρ f) u p' b' n' h (claim weak)
      (masked C' y)) (heading_le (d := d) H (fit hρ f) u p' b' n' h)
    unfold Model.onBytes onBytes Bound.termsMasked termsMasked
    unfold fromBytes at a ⊢
    exact add_le_add le_rfl a
  · obtain ⟨-, m⟩ := least ρ hρ W w A hw
    exact sum_le_sum fun h hh => both_le (W := counting W h) H hρ ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ u p _
      ((m h).2.1 v b) ((m h).2.2 N n)
theorem terms_of : Terms := fun ρ hl W C' ld y f ok δ d A v N u p b n h => by
  have a (c) : Bound.termsMasked solvers C' y c ld A v N ≤ termsMasked δ d C' y c ld A v N := by
    unfold Bound.termsMasked termsMasked; exact whole_le H (fit hl f) u p b n h c _
  obtain ⟨e, four⟩ := BoundSessions.claims.1.1 ρ hl W C' ld y f ok A v N p b n
  exact ⟨fun c => ⟨a c, (e c).trans (a c)⟩, four.trans (add_le_add (a _) le_rfl)⟩
theorem bound_of : Bound := fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => by
  obtain ⟨a, b⟩ := claims.2.1 ρ hρ W C' ld y f oy x k weak v N ok un
  have r (p) := raised_of H ρ hρ W C' ld y f oy δ d weak v N u p
  refine ⟨fun A p n => (a A p n).trans ((r p.1).1 A p.2 n), fun w hw => ⟨fun whole A p n =>
    ((b w hw).1 whole A p n).trans (((r p.1).2 w).1 whole A p.2 n), fun A p n => ?_⟩⟩
  have c := (b w hw).2 A p n; have e := ((r p.1).2 w).2 A p.2 n
  exact ⟨c.1.trans e.1, c.2.trans (e.2 hw)⟩
omit H in
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => have b := H ρ hρ W C' ld y f oy δ d x k weak v N u ok un
    ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
      fun A p => (b.2 w hw).2 A (h _ _ _ _ _ _ _ p)⟩⟩
theorem counted_of : Counted := each_mono (by
  rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) (bound_of H)
theorem quantum_of : Quantum := each_mono (by
  rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) (bound_of H)
theorem printed_of : Printed := fun ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw A out n =>
  (printed_le x _ k True weak out A).trans (((counted_of H ρ hρ W C' ld y f oy δ d x k weak _ N u ok un).2 w hw).2 (capped k out A)
    ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i)).2
end Rime.BoundSessions.Model.Identity
