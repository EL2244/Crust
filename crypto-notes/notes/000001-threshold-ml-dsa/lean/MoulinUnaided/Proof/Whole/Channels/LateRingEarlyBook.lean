import Common.Tools.Prog
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Whole.Channels.LateNetBase
import MoulinUnaided.Proof.Whole.Channels.LateNetSound
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Ring
open Classical Finset MoulinUnaided.Whole.Pairwise
open Common (Tab)
open Common (Game)
variable {G : Moulin.Engine.Setup} {It Pad Share Long I Q α σ : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}

def Gated (b : Book G It) : Prop := ∀ y ∈ b.sent, ∀ e, y.name = .inr e → ∃ g ∈ b.gates, g.rid = y.hold.rid
section
variable {B : Stack G It Pad Share Long σ R} {b : Book G It} {v v' : View G It}
theorem gated_step {o N x n} (ha : Gated b) (h : Noting A B b v v' o N x n) : Gated n.2 := by
  have le := h.le
  have old {z} (hz : z ∈ b.sent) (e) (he : z.name = .inr e) : ∃ g ∈ n.2.gates, g.rid = z.hold.rid :=
    let ⟨g, h1, h2⟩ := ha z hz e he; ⟨g, le.gates.subset h1, h2⟩
  have pad (w) (e : n = b.pad A B w) : Gated n.2 := fun z hz => old (by
    rcases pad_cases (A := A) (B := B) (b := b) w with e' | ⟨_, _, _, _, _, e'⟩ <;> rw [e, e'] at hz <;> exact hz)
  cases h with
  | first => exact List.forall_mem_cons.2 ⟨nofun, fun _ => old⟩
  | next c r ns held y d e d' e' ρ n x =>
    rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e] at old ⊢
    exacts [fun _ => old, List.forall_mem_cons.2 ⟨nofun, fun _ => old⟩]
  | opened | turned => exact pad _ rfl
  | told r j x y e m h1 =>
    exact List.forall_mem_cons.2 ⟨fun _ _ => ⟨_, List.mem_of_getElem? (of_through h1).1, (holds_rid y _).symm⟩, fun _ => old⟩
  | took r j l g last y _ h1 _ e =>
    subst e
    exact List.forall_mem_cons.2 ⟨fun _ _ => ⟨_, List.mem_of_getElem? (of_through h1).1, (holds_rid y _).symm⟩, fun _ => old⟩
  | _ => exact fun _ => old
end
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good view Has}
theorem gated_stays (hB : B.Lawful Λ Good view Has) (last x) (z : (Book G It × Λ.σ) × Tab Λ.V) :
    ∀ r ∈ ((atop A nb Λ B last).law x z).support, Gated z.1.1 → Gated r.2.1.1 := by
  intro r hr ha
  cases x with
  | pass x off =>
    rw [law_pass hB] at hr
    rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, -, o, -, N, rfl⟩
    exacts [ha, gated_step ha (noting ..)]
  | book => rw [law_book hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact ha
  | free x => rw [law_free hB last x z r hr]; exact ha
end MoulinUnaided.Whole.DigestLayer.Ring
