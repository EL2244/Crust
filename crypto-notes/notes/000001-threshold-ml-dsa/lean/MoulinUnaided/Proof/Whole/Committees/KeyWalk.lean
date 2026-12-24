import MoulinUnaided.Proof.Whole.Committees.KeyEarlyTop
import MoulinUnaided.Proof.Whole.Committees.KeyLate
import MoulinUnaided.Proof.Whole.Committees.KeyPadGame
import MoulinUnaided.Proof.Whole.Committees.KeyWalkBase
open _root_.Common Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins avg)
open Common.Hop (val)
variable {G : Setup} {T : Kinds} {α β ω : Type} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [U : Under B]
variable (K : Kem) (nb : ℕ) (f : Prf G T) (sk pk : Host N → Bytes) (tab : Slot N → Bytes) (last : α → B.σ → PMF Bool)

theorem keeps_hold : Keeps := keeps keepsEarly (keepsLate keepsEcho)
theorem safe_ends {H : Bytes → Out} {g : Ghost B.sight} (hL : Lawful' H g) (text s : Bool) (A : Prog (Up B N) (Up.Reply B N) α) {u}
    {w : Ground B N} (h : Safe g text u w) : ∀ o ∈ (runs H K nb f sk pk tab text s A u w).support, Safe g text o.2.1 o.2.2 := by
  induction A generalizing u w with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | draw p k ih => intro r hr; obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih i h r hi
  | ask x k ih =>
    intro r hr; rw [runs_ask] at hr
    obtain ⟨o, ho, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ (keeps_hold G T N B g H K nb f sk pk tab hL text s x u w h o ho) r hi
theorem joins (hP : HopPads) {g : Ghost B.sight} (hL : Lawful' 0 g) (hl : ∀ a z, g.lost z → last a z true = 1) (A) {i z}
    (hz : (i, z) ∈ (distM 0 B.init).support) :
    Hop.val (kern K nb f pk tab 3 (random K sk)) (fin last) A (.init, (B.notes i, z), .empty, fun _ => none) ≤
      mean (runs 0 K nb f sk pk tab false false A .init ((B.notes i, z), .empty, fun _ => none))
        fun r => last r.1 r.2.2.1.2 true := by
  have hp : g.Pays fun a z => last a z true := fun a z => ⟨PMF.coe_le_one _ _, hl a z⟩
  refine le_trans ?_ ((hopSeals keeps_hold G T N B g 0 K nb f sk pk tab hL α _ A i z hp hz).trans
    (hP G T N B g 0 K nb f sk pk tab hL α _ A i z hp hz))
  unfold kern
  rw [serving_eq]
  refine Moulin.Base.mean_mono (runs 0 K nb f sk pk tab true true A .init _) fun r hr => ?_
  obtain hr | hr := safe_ends K nb f sk pk tab hL true true A (.inr (inv_start hL hz true)) r hr
  · exact (Tool.Hyb.avg_le_one _ fun _ => Tool.Hyb.ind_le _).trans (hl _ _ hr).ge
  · simp only [fin, hr.calm, Bool.or_false]
    exact (Tool.Hyb.avg_ind _).le
end MoulinUnaided.Whole.Pairwise.OnHosts
