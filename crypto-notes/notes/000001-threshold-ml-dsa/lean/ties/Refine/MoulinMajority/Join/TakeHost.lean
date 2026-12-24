import Refine.MoulinMajority.Join.Step
import Refine.MoulinMajority.Join.TakeMid
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables)

theorem hostIs_wide (h : Host) (j : Party G) (b : GameState G × Safe G × KemState G) (f : Feed) (v : Sixty') (u : List Sixty')
    (hH : HostIs k h j b f) (hf : f.u = v :: u) : HostIs k h.later j (b.1, wideSafe X b.2.1 v, b.2.2) ⟨u, f.i⟩ := by
  refine ⟨hH.seed, ?_, fun n hn => ?_⟩
  · show (b.2.1.hedge.1, b.2.1.hedge.2 + 1) = ([], h.calls + 1)
    rw [hH.hedge]
  · have := hH.reads (n + 1) (by rw [hf]; simp only [List.length_cons] at hn ⊢; omega)
    rw [hf] at this
    simpa [Host.later] using this
theorem hostIs_safe (h : Host) (j : Party G) (b : GameState G × Safe G × KemState G) (f : Feed) (s : Safe G)
    (hH : HostIs k h j b f) (hs : s.hedge = b.2.1.hedge) : HostIs k h j (b.1, s, b.2.2) f :=
  ⟨hH.seed, by rw [← hH.hedge]; exact hs, hH.reads⟩
end Refine.Moulin
