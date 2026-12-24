import MoulinMajority.Witness.Packed.LatePlan
import MoulinMajority.Witness.Packed.LoadBase
open Common MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def loadImage (g : Oracles) (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) (τ : ℕ) : Option (Vec 6 Fq) :=
  ((κK key z.1.runs.length T δ).revealed τ).map fun x => fun k => (((loadD₀ z key T δ).reply 4).word (1536 * τ + k)).2 +
    Common.image (g (Ora.a key.rho)) (rounded (ta key) x 0) k
def LoadedAt (g : Oracles) (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) (s'' : State five) : Prop :=
  LHalf g (ta key) three (loadOwn z key T δ) (loadNo z key T δ) (loadD₀ z key T δ) (loadQ z key T δ) (loadIdx z) 2 ∅ s'' ∧
  ∀ j ∈ three, ∃ d, lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 2 j =
    .done (some ⟨key, g (Ora.a key.rho), d, loadImage g z key T δ⟩)

theorem ready_of_loaded {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair} {s'' : State five}
    (hhome : key.committee = 0) (h : LoadedAt g z key T δ s'') (w : World five) (b : Bool)
    (hT : ∀ j ∈ three, Tied (tk key) (w, (s'', b)) j (loadD₀ z key T δ).past) : ReadyAt (tk key) (w, (s'', b)) := by
  intro j hj
  have hj3 : j ∈ three := by rw [← tk_keepers hhome]; exact (mem_sdiff.1 hj).1
  obtain ⟨d, hp⟩ := h.2 j hj3
  have hr := h.1.runs j hj3
  rw [if_neg (notMem_empty j)] at hr
  obtain ⟨hseat, -, hdg⟩ := lrun_seat g (ta key) three (loadOwn z key T δ) (loadNo z key T δ) (loadD₀ z key T δ)
    (loadQ z key T δ) 2 j
  refine ⟨_, List.mem_of_getElem? hr, hseat, ?_, ⟨⟨key, g (Ora.a key.rho), d, loadImage g z key T δ⟩, ?_⟩, ?_⟩
  · rw [hdg, Dl_t]; exact Transcript.after_t _
  · show (settleRun _ (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 2 j)).result = _
    rw [hp]; rfl
  · exact (hT j hj3).mono (by rw [hdg]; exact (List.suffix_cons _ _).trans (List.suffix_cons _ _))

end MoulinMajority.Packed.Wit
