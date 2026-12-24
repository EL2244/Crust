import Rime.BoundSessions.Proof.Game.FlagsTie
import Rime.BoundSessions.Proof.Game.Sessions.FlagsTop
namespace Rime.BoundSessions.Model
export Rime.Model (Output claim)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Flags

end Rime.BoundSessions.Model.Flags
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {ρ : Row} {W : World ρ.n}

theorem steady_faces (S : Steadies) {P : _root_.Rime.BoundSessions.Model.Face (signer ρ W) → Prop} (h : ∀ Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W), Φ.Steady → P Φ) : Faces P :=
  have s := S ρ W
  ⟨h _ s.1, fun w hw => ⟨fun whole => h _ ((s.2 w hw.masked).1 whole), h _ (s.2 w hw.masked).2⟩⟩
theorem chance_eq {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (st : Φ.Steady) (x k least weak A) :
    chance x Φ k least weak A = Model.chance x Φ k least weak (lifted A) :=
  (tie ρ W Φ x _ (fun f s => (final k least weak f s).via Φ.text) _ st).trans (by rw [lifted_map]; rfl)
theorem printed_eq {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (st : Φ.Steady) (x k least weak A) :
    printed x Φ k least weak A = Model.printed x Φ k least weak (lifted A) :=
  (tie ρ W Φ x _ (fun f s => (final k least weak f s).via Φ.text) _ st).trans (by rw [lifted_tallied]; rfl)
theorem equal_of (S : Steadies) : Equal := fun _ _ => steady_faces S fun _ st x k least weak A =>
  ⟨chance_eq st x k least weak A, printed_eq st x k least weak A⟩
theorem each_of {P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (keep : ∀ ρ W (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (A : Player Φ (Output ρ W)) v, P Sum.isLeft A v → P Sum.isLeft (lifted A) v)
    (S : Steadies) (H : Model.Each P) : Each P := fun ρ hρ W C' ld y f oy x k weak v N ok u => by
  obtain ⟨a, b⟩ := H ρ hρ W C' ld y f oy x k weak v N ok u
  have s := S ρ W
  have n (Φ A) := (passes ρ W Φ (Output ρ W) A).2.1 N
  refine ⟨fun A p m => ?_, fun w hw => ⟨fun whole A p m => ?_, fun A p m => ?_⟩⟩
  · exact (chance_eq s.1 ..).trans_le (a _ (keep _ _ _ A v p) (n _ A m))
  · exact (chance_eq ((s.2 w hw.masked).1 whole) ..).trans_le ((b w hw.masked).1 whole _ (keep _ _ _ A v p) (n _ A m))
  · have c := (b w hw.masked).2 _ (keep _ _ _ A v p) (n _ A m)
    exact ⟨(chance_eq (s.2 w hw.masked).2 ..).trans_le c.1, (chance_eq (s.2 w hw.masked).2 ..).trans_le c.2⟩
theorem bound_of (S : Steadies) (H : Model.Bound) : Bound :=
  each_of (fun ρ W Φ A v p => ⟨p.1, (passes ρ W Φ _ A).1 v p.2⟩) S H
theorem counted_of (S : Steadies) (H : Model.Counted) : Counted :=
  each_of (fun ρ W Φ A _ ⟨q, e, c⟩ => ⟨q, e, (passes ρ W Φ _ A).2.2 q c⟩) S H
theorem quantum_of (S : Steadies) (H : Model.Quantum) : Quantum := each_of (fun ρ W Φ _ _ ⟨F, q, d, h, e, a, c⟩ =>
  let ⟨_, s₀, host, fin, _, _, b⟩ := lifts ρ W Φ; let b := b F q d h c
    ⟨⟨F.S, F.start, fun i => Model.Hosted.tree host fin (F.tree i) s₀⟩, q, d, h, e, a ▸ b.1.symm, b.2.1⟩) S H
theorem printed_of (S : Steadies) (H : Model.Printed) : Printed := fun ρ hρ W C' ld y f oy x k weak N ok u w hw A d m =>
  (printed_eq ((S ρ W).2 w hw.masked).2 ..).trans_le
    (H ρ hρ W C' ld y f oy x k weak N ok u w hw.masked _ d ((passes ρ W _ _ A).2.1 N m))
theorem claims_of (H : Model.Claims) : Claims :=
  have S : Steadies := H.1.2.2.2.1
  ⟨tie, equal_of S, passes, records, bound_of S H.2.1, counted_of S H.2.2.1, quantum_of S H.2.2.2.1, printed_of S H.2.2.2.2.1,
    hosts, lifts⟩
end Rime.BoundSessions.Model.Flags
