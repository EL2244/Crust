import Gyre.Engine.Proof.Parts
import Gyre.Engine.Proof.Shape
import Gyre.Engine.Proof.Said
import Gyre.Engine.Proof.Invariant
/-! # A batch outside the record holds the same values on both coins before its lock -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- Before the lock a program does not read the key. -/
theorem front_keyless {S : Type} [CommRing S] [Algebra Fq S] (n : ℕ) (s1 s1' : Vec 5 S) (τ : ℕ → S) (task : Task p) (V : View p)
    (h : ((programIn Γ H E n s1 τ task).run V).2 = false) :
    ((programIn Γ H E n s1 τ task).run V).1.front = ((programIn Γ H E n s1' τ task).run V).1.front := by
  cases task with
  | keygen => rfl
  | sign name w B =>
    simp only [programIn] at h ⊢
    split_ifs at h ⊢
    · rw [sign_eq] at h
      rw [sign_eq, sign_eq]
      exact ((hole_batch τ _).before _ _ V h).2.1
    · rfl

theorem outside (hN : Natural) (hR : Reaches) : Outside := by
  intro p Γ G H E g N π ω₁ ω₂ k δ hp hl s hs sid j x hx hout hun
  obtain ⟨h0, s', hlater, hluck, hrec, hborn, -⟩ := hs
  have B := (hR p Γ G H E ω₁ hp).2 s h0
  have B' := (hR p Γ G H E ω₁ hp).2 s' (h0.trans hlater)
  have ext := ((hR p Γ G H E ω₁ hp).1 s s' hlater).1
  by_cases hne : x.view = []
  · rw [hne]; rfl
  obtain ⟨D, h, W, hV, -, -, ht⟩ := B.tested sid j x hx hne
  have rows : ∀ i ∈ D, rowPoly ω₁ sid.2 h i = rowPoly ω₂ sid.2 h i := fun i hi => by
    have := ht i
    rw [if_pos hi] at this
    obtain ⟨-, kk, hk, hc⟩ := this
    have hk : h i = some kk := hk
    funext t
    split_ifs at hc with hC
    · obtain ⟨v, hv, -⟩ := hc
      have hv : kk.points = some v := hv
      simp only [rowPoly, hk, hv]
    · obtain ⟨⟨y, hy, -⟩, -⟩ := hc
      obtain ⟨y', hy', -⟩ := ext.member (Option.mem_def.1 hy)
      obtain ⟨m, hm, hpm, -, htask, hmem⟩ := member_spec hy'
      have same : ω₁.of m = ω₂.of m := hl.same m fun b hb i' ⟨D', h', V', e, hi', hC', hm'⟩ => by
        obtain ⟨hu, U, n, hU⟩ := batch_used hborn (hrec ▸ hb : b ∈ (record Γ H E g s').batches)
        obtain ⟨hl', -, a, v, hsaid⟩ := B'.first.2 _ _ _ hU
        obtain ⟨z, hz, hUz, -⟩ := B'.said _ _ _ hsaid
        obtain ⟨L, hLU, hL⟩ := exists_lockedAt hl'
        have e' : b.view = L := by rw [hu]; exact B'.lockView_eq hN G hp hluck hz (hLU.trans hUz) hL
        obtain ⟨T, hT⟩ := hLU.trans hUz
        obtain ⟨D'', h'', V'', e'', -, -, ht'⟩ := B'.tested _ _ z hz (by rw [← hT, ← e', e]; simp)
        rw [← hT, ← e', e] at e''
        obtain ⟨⟨rfl, rfl⟩, -⟩ : (D' = D'' ∧ h' = h'') ∧ V' ++ T = V'' := by simpa using e''
        have := ht' i'
        rw [if_pos hi'] at this
        obtain ⟨-, k', -, hc'⟩ := this
        rw [if_neg hC'] at hc'
        obtain ⟨⟨y'', hy'', -⟩, -⟩ := hc'
        obtain ⟨m', hm'', hpm', -, htask', hmem'⟩ := member_spec (Option.mem_def.1 hy'')
        obtain rfl : m' = m := Option.some.inj (hm''.symm.trans hm')
        obtain rfl : y'' = y' := Option.some.inj (hpm'.symm.trans hpm)
        exact hout b hb (Prod.ext (htask'.symm.trans htask) (Option.some.inj (hmem'.symm.trans hmem)))
      simp only [rowPoly, hk, hm, Option.getD_some, same]
  have tapes : tapePoly ω₁ sid.2 D h = tapePoly ω₂ sid.2 D h := funext fun y => sum_congr rfl fun i hi => by rw [rows i hi]
  rw [skeleton_bare hN G ω₁] at hun
  rw [hV] at hun ⊢
  simp only [sharing] at hun ⊢
  rw [← tapes]
  exact front_keyless _ _ _ _ _ W hun

theorem step_parts_twin : StepParts :=
  stepParts natural (reaches_of natural) invariant (outside natural (reaches_of natural))
end Gyre.Engine
