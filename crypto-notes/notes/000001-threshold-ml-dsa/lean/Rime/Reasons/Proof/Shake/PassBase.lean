import Rime.Proof.Shake.FullPassBase
import Rime.Reasons.Statement.Shake.Reductions
open Common.Hop
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool
namespace Passing
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (Model.signer ρ (marked W₀ lab σ)))
  {S : Coded C.L VK σ} {c n m : ℕ}
variable (ok : S.Ok c)
include ok
variable {d h y w} (bits : Bits (W₀ := W₀) (lab := lab) (σ := σ) d h y w)
include bits
namespace Shown
omit ok in
theorem on_hashed {p : Code C.L α} (u : Law.Calls (fun _ => true) p n) :
    Law.Calls (onBelow d) (Shown.hashed (W := marked W₀ lab σ) (σ := σ) p) (h.toNat * n) :=
  by refine calls_into (fun z => ?_) u; exact And.intro (congrArg Bool.toNat (bits.1 z)).le fun _ => trivial
omit ok in
theorem on_moved (z) : Law.Calls (onBelow d) (Shown.moved (σ := σ) (L := C.L) z) y.toNat :=
  And.intro (congrArg Bool.toNat (bits.2.1 z)).le fun _ => trivial
omit ok in
theorem on_wanted (j) (mr : Mark σ) : Law.Calls (onBelow d) (Shown.wanted (W := marked W₀ lab σ) (L := C.L) j mr) w.toNat :=
  And.intro (congrArg Bool.toNat (bits.2.2 _)).le fun _ => trivial
omit ok in
theorem on_settle (j r o) : Law.Calls (onBelow d) (Shown.settle C j r o) w.toNat := by
  rcases o with _ | (_ | ⟨_, _⟩ | _ | _ | ⟨_, _, _, _⟩)
  all_goals first | exact Law.calls_map.2 (on_wanted C bits ..) | trivial
theorem on_relay (x s) : Law.Calls (onBelow d) (Shown.relay C S x s) (h.toNat * (ρ.n * (c + 3) + 3) + y.toNat + w.toNat) := by
  cases x
  case name | start | request => exact Law.calls_map.2 (Law.calls_mono (on_moved C bits _) (by omega))
  case deliver m r =>
    unfold Shown.relay
    dsimp only
    split
    · refine calls_ite trivial (calls_le (on_hashed C bits (few_reply C ok ..)) (fun _ => calls_add (on_moved C bits _) fun _ =>
        calls_add (m := 0) (on_settle C bits ..) fun _ => trivial) (by omega))
    · trivial
  case recover j r =>
    unfold Shown.relay
    dsimp only
    split
    · exact calls_le (on_hashed C bits (few_rec C ok ..)) (fun _ => Law.calls_map.2 (on_moved C bits _)) (by omega)
    · trivial
  case ack j gid =>
    exact calls_le (on_moved C bits _) (fun o => Law.calls_map.2 (by obtain ⟨_ | _, _⟩ := o; exacts [trivial, on_wanted C bits ..])) (by omega)
theorem on_last (f s) : Law.Calls (onBelow d) ((Shown.marker C S).last f s) (h.toNat * (ρ.n * (c + 3) + 3)) := by
  refine Law.calls_map.2 ?_
  cases s.params; exacts [trivial, on_hashed C bits (few_rec C ok ..)]
end Shown
end Passing
end Rime.Shake
