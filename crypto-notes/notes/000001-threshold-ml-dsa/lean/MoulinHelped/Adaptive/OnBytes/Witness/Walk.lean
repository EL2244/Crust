import Common.Hops.Proof.LawVia
import MoulinHelped.Adaptive.OnBytes.Witness.Low
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing)
variable {G : Setup} {β : Type}

def Walk (k : Kit G) (g : Tab k) (st : (Mid G).σ × (Lows k).σ) (p : Prog (Vault G) Vault.Reply β) (b : β)
    (st' : (Mid G).σ × (Lows k).σ) : Prop :=
  (b, st') ∈ (fixed g (raise (p.serve (handler k) st))).support

theorem walk_ret (k : Kit G) (g : Tab k) (st : (Mid G).σ × (Lows k).σ) (b : β) : Walk k g st (.ret b) b st :=
  (PMF.mem_support_pure_iff _ _).2 rfl

theorem walk_ask (k : Kit G) (g : Tab k) {st st' st'' : (Mid G).σ × (Lows k).σ} {q : Vault G} {K : q.Reply → Prog (Vault G) Vault.Reply β}
    {r : q.Reply} {b : β} (h : (r, st') ∈ (fixed g (raise (handler k q st))).support) (h' : Walk k g st' (K r) b st'') :
    Walk k g st (.ask q K) b st'' := by
  unfold Walk at *
  show _ ∈ (fixed g (raise (handler k q st >>= fun r => (K r.1).serve (handler k) r.2))).support
  erw [raise_bind, fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨(r, st'), h, h'⟩

theorem answers_of_walk (k : Kit G) (g : Tab k) (s : St k) (x : ByteMove G) (r : x.Reply) (w : Wires G)
    (st' : (Mid G).σ × (Lows k).σ) (h : Walk k g (s.1.2, s.2) (Wires.answer k x s.1.1) (r, w) st') :
    Answers k g s x r ((w, st'.1), st'.2) := by
  unfold Answers
  rw [host_serve]
  erw [raise_map]
  erw [← bind_pure_comp]
  erw [fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨((r, w), st'), h, (PMF.mem_support_pure_iff _ _).2 rfl⟩
end MoulinHelped.Adaptive.OnBytes.Witness
