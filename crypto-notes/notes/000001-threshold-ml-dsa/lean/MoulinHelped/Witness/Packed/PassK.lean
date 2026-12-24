import MoulinHelped.Witness.Packed.Early
import MoulinHelped.Witness.Packed.Pass
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (Vw : ℕ → View G) (key : KeyInfo)
  (S : Finset (Party G))

def enterAllK (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) : List (Party G) → State G → State G
  | [], s => s
  | j :: l, s => enterAllK P n κ l (let e := entryAtK t T δ Vw P n j (κ j)
      enteredBatch S key 4 e (update e.out .key (MoulinMajority.cut (2944, 1280) ((s.share (.batch S key 4) e.party).getD 0))) s)

theorem enters_allK (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) :
    ∀ (l : List (Party G)), (∀ j ∈ l, (entryAtK t T δ Vw P n j (κ j)).transcript.task = .batch S key 4) →
    ∀ s, EntersK g t T δ Vw P n κ l s (enterAllK t T δ Vw key S P n κ l s)
  | [], _, _ => rfl
  | j :: l, he, s => by
    obtain ⟨said, hs⟩ := enter_batch g (entryAtK t T δ Vw P n j (κ j)) S key 4 (he j List.mem_cons_self) s
    exact ⟨_, hs, enters_allK P n κ l (fun i hi => he i (List.mem_cons_of_mem _ hi)) _⟩

variable {g t T δ Vw key S}
theorem entryAtK_t (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (j : Party G) (κ : PrepResult G) :
    (entryAtK t T δ Vw P n j κ).transcript.task = t.afterCommit := Transcript.after_t _

def three : Finset (Party five) := univ.filter fun j => j.val < 3
theorem tk_eq {key : KeyInfo} (h : key.committee = 0) : tk key = .batch univ key ⟨4, 2, 3, {1, 2, 3}⟩ := by
  simp only [tk, tp, h, five_on0]
theorem tk_holders {key : KeyInfo} (h : key.committee = 0) : (tk key).holders = three := by
  rw [tk_eq h]
  exact (show (Task.batch univ ⟨0, 0, 0, 0, 0⟩ ⟨4, 2, 3, {1, 2, 3}⟩ : Task five).holders = three by decide)
theorem tk_after {key : KeyInfo} (h : key.committee = 0) : (tk key).afterCommit = .batch three key 4 := by
  rw [← tk_holders h, tk_eq h]; rfl
theorem mem_C {j : Party five} : j ∈ five.corrupt ↔ j.val = 4 := by
  constructor
  · intro h; rw [Finset.mem_singleton.1 h]
  · intro h; exact Finset.mem_singleton.2 (Fin.ext h)
end MoulinHelped.Packed.Wit
