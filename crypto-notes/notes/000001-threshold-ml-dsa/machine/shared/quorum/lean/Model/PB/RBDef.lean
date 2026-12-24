import Model.PB.Truth
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel

def StepB (E : Env) (cap : Caps) (k : FKey) (j : Nat) (q : VQ) : Prop :=
  ∀ s s' τ f f', Inv E cap k j s → LinkB E cap k j s s' τ → Legal E s.1 cap q →
    Cont (guarded E cap (core2 E k j)) (coreF E cap k j) (fun s => won j s []) (winF E k) (LinkB E cap k j) f f' →
    ex (core2 E k j s.2 q) τ (fun r τ' => f (r.1, ((q, r.1) :: s.1, r.2)) τ') ≤ ex (coreF E cap k j s' q) τ f'

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}
theorem nk_of_lin (B : Base E cap k j h g) {n : Nat} (hn : n ∈ g.s.lin) : j < g.s.nk := by
  obtain ⟨n0, c, _⟩ := (B.lin n).1 hn
  rw [B.nk]; exact (List.getElem?_eq_some_iff.1 c).1
/-- The functionality holds the shift of the key. -/
theorem key_te (hI : Inv E cap k j (h, g)) (L : LinkB E cap k j (h, g) (s, ps) τ) {k' : Key} (c : KeyAt E k h g k') :
    ∃ y, s.te = some y ∧ k' = k.key E y.1 ∧ ps.kr.e = some y.1 := by
  obtain ⟨n, hn, i, ρ, d, v, f, rfl⟩ := c
  have kr : ps.kr = if g.s.nk ≤ j then {} else ⟨some g.w, s.te.map (·.1), s.d2.isSome⟩ := L.kr
  rw [if_neg (Nat.not_le.2 (nk_of_lin (g := g) hI.1 hn))] at kr
  cases e : s.te with
  | none => exact absurd f (L.ten e n hn i ρ d v)
  | some y =>
    obtain ⟨n', hn', i', ρ', d', v', f', ey⟩ := L.tes y e
    have := (truth_tz hI hn (.inr ⟨v, f⟩)).2 n' hn' i' ρ' d' v' f'
    subst this
    exact ⟨y, rfl, by rw [ey], by rw [kr, e]; rfl⟩
theorem bat_key (hI : Inv E cap k j (h, g)) {n : Nat} {R : Par} (hn : n ∈ g.s.lin) (e : h.pars[n]? = some R) (c : R.kind = .batch) :
    ∃ k', KeyAt E k h g k' := by
  obtain ⟨n0, _, r⟩ := (hI.1.lin n).1 hn
  cases r with
  | self a b => rw [e] at a; cases a; rw [c] at b; cases b
  | step p _ => exact ⟨_, truth_keyAt hI hn p⟩

end E2E.PB
