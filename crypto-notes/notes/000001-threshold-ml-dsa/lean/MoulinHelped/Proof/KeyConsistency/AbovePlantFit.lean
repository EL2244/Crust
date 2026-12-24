import MoulinHelped.Proof.KeyConsistency.StepLatePlant
open MoulinMajority
noncomputable section
namespace MoulinHelped.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles}

theorem curve_add_fn {V : Type} [AddCommGroup V] [Module Twin V] (f : ℕ) (a b : ℕ → V) (e : ℕ) :
    curve f (fun k => a k + b k) e = curve f a e + curve f b e := by
  simp [curve, smul_add, Finset.sum_add_distrib]
theorem curve_smul_fn (f : ℕ) (a : ℕ → Twin) (v : Vals) (e : ℕ) :
    curve f (fun k => a k • v) e = curve f a e • v := by
  simp only [curve, Finset.sum_smul, smul_smul, smul_eq_mul]

theorem fit_plant (ok : G.Ok) {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) (n : ℕ → Omega) :
    ∀ C ∈ (z.1.crowds ds).mapIdx (fun no C => shiftE (z.shift n no) C), C.t matches .keygen _ →
      ∃ c : ℕ → OutputShares, ∀ j ∈ C.t.parties \ G.corrupt, ∀ x, x ≠ .pad → x ≠ .wideMask → C.E j x = curve C.t.f (c · x) (G.point j) := by
  intro C hC hm
  obtain ⟨no, hno, rfl⟩ := List.mem_mapIdx.1 hC
  have hC0 : (z.1.crowds ds)[no] ∈ z.1.crowds ds := List.getElem_mem hno
  obtain ⟨c, hc⟩ := hw.fit _ hC0 hm
  rcases shift_cases z n no with h0 | ⟨I, v, ρ, hp, hI, -, hsh⟩
  · refine ⟨c, fun j hj x h1 h2 => ?_⟩
    simp only [shiftE, h0, Pi.zero_apply, add_zero]
    exact hc j hj x h1 h2
  · have hlen : no < ds.length := by simpa [World.crowds] using hno
    obtain ⟨y, hy, hyr, -⟩ := forall₂_getElem? hw.owes (List.getElem?_eq_getElem hlen)
    rw [hy, Option.some.injEq] at hp
    subst hp
    have hbase : ((z.1.crowds ds)[no]).base = ds[no].base := by simp [World.crowds, Transcript.after_of_rid hyr hI]
    have ht : ((z.1.crowds ds)[no]).t = .keygen ρ := by
      rw [Crowd.t, hbase, ← rid_fst hyr, hI]
    obtain ⟨cz, hcz⟩ := zAt_deg ok ρ
    refine ⟨fun k => c k + Pi.single .seedCoin (cz k • ofP (nth (n (z.keyNo no)))), fun j hj x h1 h2 => ?_⟩
    have hj' : j ∈ ((z.1.crowds ds)[no]).t.parties \ G.corrupt := hj
    simp only [shiftE, hsh, Pi.add_apply, hc j hj' x h1 h2]
    rw [curve_add_fn]
    congr 1
    by_cases hx : x = .seedCoin
    · subst hx
      simp only [Pi.single_eq_same]
      rw [curve_smul_fn, Z_eq, hcz, ht]
      rfl
    · simp only [Pi.single_eq_of_ne hx]
      simp [curve]
end MoulinHelped.Key
