import Common.Hops.Proof.LawVia
import MoulinHelped.Adaptive.OnBytes.Witness.HandLow
open Common.Hop Moulin.Proof.Box
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing)
variable {G : Setup} {β : Type}

def VWalk (k : Kit G) (g : Tab k) (st : Stand G × (Lows k).σ) (p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) β) (b : β)
    (st' : Stand G × (Lows k).σ) : Prop :=
  (b, st') ∈ (fixed g (raise (p.serve (lowH k) st))).support

theorem vwalk_ret (k : Kit G) (g : Tab k) (st : Stand G × (Lows k).σ) (b : β) : VWalk k g st (.ret b) b st :=
  (PMF.mem_support_pure_iff _ _).2 rfl

theorem vwalk_ask (k : Kit G) (g : Tab k) {st st' st'' : Stand G × (Lows k).σ} {y : StepCall G ⊕ SecretCall G}
    {K : Beneath G y → Prog (StepCall G ⊕ SecretCall G) (Beneath G) β} {r : Beneath G y} {b : β}
    (h : (r, st') ∈ (fixed g (raise (lowH k y st))).support) (h' : VWalk k g st' (K r) b st'') :
    VWalk k g st (.ask y K) b st'' := by
  unfold VWalk at *
  show _ ∈ (fixed g (raise (lowH k y st >>= fun r => (K r.1).serve (lowH k) r.2))).support
  erw [raise_bind, fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨(r, st'), h, h'⟩

theorem handler_of_vwalk (k : Kit G) (g : Tab k) (q : Vault G) (z : Stand G) (lo : (Lows k).σ) (r : q.Reply) (z' : Stand G)
    (lo' : (Lows k).σ) (h : VWalk k g (z, lo) (Vault.answer false q) r (z', lo')) :
    (r, (((), z'), lo')) ∈ (fixed g (raise (handler k q (((), z), lo)))).support := by
  rw [hand_vault]
  erw [raise_map]
  erw [← bind_pure_comp]
  erw [fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨(r, (z', lo')), h, (PMF.mem_support_pure_iff _ _).2 rfl⟩

theorem fixed_oraLift (k : Kit G) (g : Tab k) (P : X β) : fixed g (raise (oraLift k P)) = fixed (oraTab k g) P := by
  induction P with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext ih)
  | ask o f ih => exact ih (oraTab k g o)

theorem lowH_bare_point (k : Kit G) (g : Tab k) (b : StepCall G) (z : Stand G) (lo : (Lows k).σ) (y : b.Reply) (z' : Stand G)
    (h : (y, z') ∈ (fixed (oraTab k g) (b.answer z)).support) :
    (y, (z', lo)) ∈ (fixed g (raise (lowH k (.inl b) (z, lo)))).support := by
  show _ ∈ (fixed g (raise ((fun r => (r.1, (r.2, lo))) <$> oraLift k (b.answer z)))).support
  erw [raise_map]
  erw [← bind_pure_comp]
  erw [fixed_bind, PMF.mem_support_bind_iff]
  refine ⟨(y, z'), ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  rw [fixed_oraLift]
  exact h
end MoulinHelped.Adaptive.OnBytes.Witness
