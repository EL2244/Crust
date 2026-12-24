import Rime.BoundSessions.Proof.Carry.Carry
import Rime.BoundSessions.Proof.Game.ClosedAll
import Rime.BoundSessions.Proof.Game.FlagsTop
import Rime.BoundSessions.Proof.Identity.Game.BaseClosed
import Rime.BoundSessions.Proof.Identity.Game.BaseRow
import Rime.BoundSessions.Proof.Identity.Game.Top
import Rime.BoundSessions.Witness.Base.KeyRun
import Rime.BoundSessions.Witness.Base.Steer
import Rime.Proof.Identity.Game.More
open Rime.Model.Closed
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Model
export Rime.Model (Closed.Advantages setting Identity.Three Identity.calls_le_size Identity.side_add Identity.three Output claim counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Closed
export Rime.Model.Closed (Advantages eps endFactor lin_counted size sub)
end Rime.BoundSessions.Model.Closed
namespace Rime.BoundSessions.Model.Identity
export Rime.Model.Identity (Rarely Three added calls_le_size side_add three)
end Rime.BoundSessions.Model.Identity
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit passes)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (Three With small)
end Rime.BoundSessions.Wide
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.BoundSessions.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.BoundSessions.Identity
open Rime.BoundSessions (keyStage inner)
open Rime.BoundSessions.Model.Closed (direct)
open Rime.Model.Closed (size eps lin_counted)
open Rime.Model.Identity (Rarely added)
variable {ρ : Row} {W : World ρ.n}
variable (H : Hop)
include H
theorem covers_of (hρ : ρ ∈ Rime.allowed) {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {δ : ℝ} {d : W.identity.Sig} {weak : Bool} {q N : ℕ}
    {a : Closed.Advantages} (f : Bound.Fit C' ld) (cap : W.qRun ≤ 2 ^ 64)
    (u : Rarely W.identity δ) {w : Encoding.Wire (setting ρ W)} {A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)} (b : (Gains.counted q).Bounds Sum.isLeft A)
    (n : Sends Sum.isLeft A N) (K : Covers d C' ld weak (Closed.direct A) (eps (Closed.size ρ q N)) a) :
    Closed.Covers C' ld weak (Closed.direct A) (eps (Closed.size ρ q N))
      { a with identity := a.identity + added ρ W N δ (eps (Closed.size ρ q N)) } := by
  refine ⟨?_, K.kem, K.prf, K.mlwe, K.last⟩
  obtain ⟨b', n'⟩ := both_pass A b n
  have h₂ := (((faced ρ W).2 (code w)).2 A).1
  have k := K.identity
  have e : (Wide.toMat (signer ρ W)).run (fromBoth A) = keyStage (Closed.direct A) := by unfold keyStage Closed.direct fromBoth; rfl
  rw [e] at b' n' h₂
  unfold hedgedForger hedgedForgerHeads at k
  unfold identityForger identityForgerHeads added
  generalize keyStage (Closed.direct A) = B at b' n' h₂ k ⊢
  exact both_keys H (fit hρ f) cap u ((lin_counted q).under (· + 1) 0)
    (Nat.le_add_left _ _) (calls_le_size hρ q N) b' (fun i => Law.calls_mono (n' i) (by omega)) h₂ k
theorem closed_of : Closed := by
  intro ρ hρ W C' ld f cap δ d x k weak q N w A u ok un hw c n ε
  obtain ⟨l, r⟩ := Closed.claim ρ hρ W C' ld f cap x k weak q N w A ok un hw c n
  have b := (tools.meets _ _ _ _ _).1 A q c
  refine ⟨fun a K => ?_, fun a K => (r _ (covers_of H hρ f cap.1 u b n K)).trans_eq (side_add ..)⟩
  obtain ⟨-, m⟩ := least ρ hρ W w A hw
  refine (l (fun h => { a h with identity := (a h).identity + added ρ W N δ ε }) fun h hh => ?_).trans_eq
    (sum_congr rfl fun h _ => side_add ..)
  exact covers_of (W := counting W h) (A := moved h A) H hρ ⟨hh, f.sub, f.lead, f.small, f.sound⟩ cap.1 u ((m h).2.1 _ b)
    ((m h).2.2 N n) (K h hh)
theorem flags_of : Three FlagsEach ∧ FlagsPrinted := by
  have S : Steadies := smalls.2.1
  refine ⟨three (fun P P' h E ρ hρ W C' ld y f oy δ d x k weak v N u ok un =>
      have b := E ρ hρ W C' ld y f oy δ d x k weak v N u ok un
      ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
        fun A p => (b.2 w hw).2 A (h _ _ _ _ _ _ _ p)⟩⟩) fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => ?_,
    fun ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw A out m => (Flags.printed_eq ((S ρ W).2 w hw.masked).2 ..).trans_le
      (printed_of H ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw.masked _ out ((Flags.passes ρ W _ _ A).2.1 N m))⟩
  obtain ⟨a, b⟩ := bound_of H ρ hρ W C' ld y f oy δ d x k weak v N u ok un
  have s := S ρ W
  have n (Φ A) := (Flags.passes ρ W Φ (Output ρ W) A).2.1 N
  have g (Φ A) := (Flags.passes ρ W Φ (Output ρ W) A).1 v
  refine ⟨fun A p m => ?_, fun w hw => ⟨fun whole A p m => ?_, fun A p m => ?_⟩⟩
  · exact (Flags.chance_eq s.1 ..).trans_le (a _ ⟨p.1, g _ A p.2⟩ (n _ A m))
  · exact (Flags.chance_eq ((s.2 w hw.masked).1 whole) ..).trans_le ((b w hw.masked).1 whole _ ⟨p.1, g _ A p.2⟩ (n _ A m))
  · have c := (b w hw.masked).2 _ ⟨p.1, g _ A p.2⟩ (n _ A m)
    exact ⟨(Flags.chance_eq (s.2 w hw.masked).2 ..).trans_le c.1, (Flags.chance_eq (s.2 w hw.masked).2 ..).trans_le c.2⟩
theorem claims_of : Claims :=
  ⟨faced, raised_of H, terms_of H, bound_of H, counted_of H, quantum_of H, printed_of H, closed_of H, flags_of H⟩
end Rime.BoundSessions.Model.Identity
