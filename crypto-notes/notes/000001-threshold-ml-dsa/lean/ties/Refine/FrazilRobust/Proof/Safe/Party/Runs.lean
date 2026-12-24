import Refine.FrazilRobust.Proof.Safe.Party.Runs.Run
import Refine.FrazilRobust.Proof.Safe.Party.Runs.Audit
/-! # A batch, its run and its audit return -/
noncomputable section
set_option linter.unusedVariables false
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open Common (Bytes)
open frazil_robust.ahead (Ahead)

variable [Ext] {aes : Cipher} (O : Outside aes) {u : ℕ} (hu : u < 2 ^ 62)
include O hu
theorem joins_goes {h : holder.Holder} (L : Live h u) (salt) {request : Slice U8} (hr : request.val.length < 2 ^ 40) :
    Goes (joins salt request) h fun r h' => h' = { h with signer := h'.signer, crew := h'.crew } ∧ Live h' (u + 512) ∧
      ∀ a, r = .ok a → Busy aes h.share h.keys a.1 u ∧ Early a.1 ∧ a.2.length < 2 ^ 50 ∧ a.1.source.order.attempts.val ≤ 128 :=
  Work.joins_goes O hu L salt request
variable {b : Bench} (L : Live b.holder u) (F : FitBench b) (B : Busy aes b.holder.share b.holder.keys b.work u)
include L F B
theorem stepped_goes {reply : Slice U8} (hr : reply.val.length < 2 ^ 40)
    (hc : Early b.work ∨ ∀ x ∈ b.shelf, x.source.rid = b.work.source.rid → x.source = b.work.source) :
    Goes (stepped aes reply) b fun r b' => After aes b u b' ∧ Brief r := Work.stepped_goes O hu L F B reply hc
theorem summing_goes (v : Bytes) : Goes (summing aes v) b fun r b' => After aes b u b' ∧ Brief r :=
  Work.summing_goes O hu L F B v
theorem keying_goes (v : Bytes) : Goes (keying aes v) b fun r b' => After aes b u b' ∧ Brief r :=
  Work.keying_goes O hu L F B v
theorem takes_goes (v : Bytes) : Goes (takes v) b fun _ b' => After aes b u b' :=
  Work.takes_goes O hu L F B v
theorem accounting_goes {v : Bytes} (hv : v.length < 2 ^ 40) : Goes (accounting aes v) b fun r b' => After aes b u b' ∧ Brief r :=
  Work.accounting_goes O hu L F B v
theorem asking_goes {v : Slice U8} (hv : v.val.length < 2 ^ 40) : Goes (asking v) b fun r b' => After aes b u b' ∧ Brief r :=
  Work.asking_goes O hu L F B v

end Refine.FrazilRobust.Proof
