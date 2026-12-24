import Refine.MoulinMajorityFull.Proof.JoinStep
import Refine.MoulinMajorityFull.Proof.JoinTakeMid
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables)

omit k X in
theorem Host.le_aim (h : Host) (p : ℕ) : le 8 (h.aim p).calls = le 8 (upTo p h.calls) := by
  show le 8 (upTo p h.calls % 2 ^ 64) = _
  generalize upTo p h.calls = c
  unfold le
  refine List.map_congr_left fun i hi => Fin.ext ?_
  have hi : i < 8 := List.mem_range.1 hi
  show c % 2 ^ 64 / 256 ^ i % 256 = c / 256 ^ i % 256
  interval_cases i <;> omega
theorem hostIs_wide (h : Host) (j : Party G) (b : GameState G × Safe G × KemState G) (f : Feed) (v : Sixty') (u : List Sixty')
    (hH : HostIs k h j b f) (hG : h.Gives) (hc : f.u.length = 3) (hf : f.u = v :: u) :
    HostIs k (h.aim 3).fresh.2 j (b.1, wideSafe X b.2.1 v, b.2.2) ⟨u, f.i⟩ := by
  have hG' : (h.aim 3).Gives := hG
  have hs : (h.aim 3).fresh.2 =
      { h with calls := ((h.aim 3).calls + 1) % 2 ^ 64, tape := fun n => h.tape (n + 1), lasts := h.lasts - 1 } := by
    unfold Host.fresh; simp only [if_pos hG']; rfl
  refine ⟨by rw [hs]; exact hH.seed, ⟨by rw [hs]; exact hH.hedge.1, fun hu => ?_⟩, fun n hn => ?_⟩
  · rw [hf, List.length_cons] at hc; dsimp only at hu; omega
  · rw [hs]
    have := hH.reads (n + 1) (by rw [hf]; simp only [List.length_cons] at hn ⊢; omega)
    rw [hf] at this
    simpa using this
theorem hostIs_safe (h : Host) (j : Party G) (b : GameState G × Safe G × KemState G) (f : Feed) (s : Safe G)
    (hH : HostIs k h j b f) (hs : s.hedge = b.2.1.hedge) : HostIs k h j (b.1, s, b.2.2) f :=
  ⟨hH.seed, by show s.hedge.1 = _ ∧ (_ → s.hedge.2 = _); rw [hs]; exact hH.hedge, hH.reads⟩
end Refine.MoulinMajorityFull
