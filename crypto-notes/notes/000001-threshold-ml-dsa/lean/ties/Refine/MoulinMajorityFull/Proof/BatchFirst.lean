import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.Game.Run.CodeProgram
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Program

theorem all_first {α : Type} [Zero α] {n : ℕ} (hn : 0 < n) (p : ℕ → Program Fp α) (hp : ∀ i, (p i).Flies) :
    (all n p).Flies ∧ (all n p).first = ((List.range n).map p).flatMap Program.first := by
  have hl : ∀ q ∈ (List.range n).map p, q.Live := by
    intro q hq; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq; exact (hp i).live
  obtain ⟨-, h2, h3, -⟩ := live_beside hl
  rw [all_eq]
  refine ⟨(flies_map _ _).2 (h3 ⟨p 0, List.mem_map.2 ⟨0, List.mem_range.2 hn, rfl⟩, hp 0⟩), by rw [first_map, h2]⟩

theorem block_sends (e cx : ℕ → Fp) : (nonceBlock e cx : Program Fp (ℕ → Fp)).Flies := by
  unfold nonceBlock mulShared maskedOpen openRelations; exact trivial
theorem paired_sends (g : ℕ) (b : ℕ → Fp) : (MoulinMajority.paired g b : Program Fp (ℕ → Fp)).Flies := by
  unfold MoulinMajority.paired mulShared maskedOpen openRelations; exact trivial

theorem par_bind_first {α β γ : Type} {T : Program Fp α} {C : Program Fp β} (f : α × β → Program Fp γ) (hT : T.Flies)
    (hC : C.Flies) : ((T.par C) >>= f).Live ∧ ((T.par C) >>= f).first = T.first ++ C.first := by
  have hp := flies_par hT.live hC.live (.inl hT)
  obtain ⟨h1, h2, -⟩ := hp.bind f
  exact ⟨h1.live, h2.trans (first_par hT.live hC.live)⟩

theorem batching_first (r : Row) (kept e : ℕ → Fp) {K : ℕ} (hK : 0 < K / 4) (live : ℕ → ℕ) :
    (batchingC r kept e K live).Live ∧ (batchingC r kept e K live).first =
      ((List.range (K / 4)).map fun b => nonceBlock (after (247808 * b) e)
        (fun g => after (2816 * live (4 * b + g / 2816)) kept (g % 2816))).flatMap Program.first ++
      ((List.range K).map fun i => MoulinMajority.paired 320 fun j => bit (e (61952 * K + 764 * i + if j < 552 then j else j + 124))).flatMap
        Program.first := by
  have hK' : 0 < K := by omega
  obtain ⟨f1, e1⟩ := all_first hK (fun b => nonceBlock (after (247808 * b) e)
    (fun g => after (2816 * live (4 * b + g / 2816)) kept (g % 2816))) (fun b => block_sends _ _)
  obtain ⟨f2, e2⟩ := all_first hK' (fun i => MoulinMajority.paired 320 fun j => bit (e (61952 * K + 764 * i + if j < 552 then j else j + 124)))
    (fun i => paired_sends _ _)
  unfold batchingC coinsC
  dsimp only
  obtain ⟨l, e⟩ := par_bind_first _ (f1.bind _).1 (f2.bind _).1
  refine ⟨l, e.trans ?_⟩
  rw [(f1.bind _).2.1, (f2.bind _).2.1, e1, e2]

end Refine.MoulinMajorityFull.Batch
