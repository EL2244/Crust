import Model.AR.CorruptionZA
namespace E2E.AR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK
variable {K : Kem1}
namespace Fz
section
variable {bx : ISt K → BQ K → KP K (BA K × ISt K)} {nk cm : Nat} {x : SB K} (F : BAX K × SB K → Rat)
theorem kx_key {p k} (e : x.2.keys p = some k) : (kx bx nk cm x (.key p)).E F = F (.key k.1 k.2, x) := by
  simp only [kx, boxX, withKey, e, E_map, E_pure]
theorem kx_log : (kx bx nk cm x .log).E F = F (.log x.2.log, x) := by simp only [kx, boxX, E_map, E_pure]
theorem kx_trees : (kx bx nk cm x .trees).E F = F (.names (x.1.names.map fun n => if SB.isTree n then n else .val []), x) := by
  simp only [kx, boxX, E_map, E_pure]
end
variable (c : Cx) (z : RW K) (g : BAA K × RW K → Rat)
noncomputable def right (T : XP K (BAA K × AK.LSt K)) : Rat := (runR c (onX c.cd c.nk c.cm fun _ => T) z).E g
attribute [local irreducible] kx implG in
theorem right_read {q a k} (n : ∀ y, q ≠ .q y) (h : ∀ F, (kx (boxI c.cd true) c.nk c.cm z.x q).E F = F (a, z.x)) :
    right c z g (.ask q k) = right c z g (k a) := by
  have e : locX c.cd c.nk c.cm z.x q = .coin (kx (boxI c.cd true) c.nk c.cm z.x q) .ret := by
    cases q <;> first | rfl | exact absurd rfl (n _)
  simp only [right, runR, onX, via, e, Prog.map, Prog.bind, run, E_map, E_bind, h]
theorem coins_le {p} {T : XP K (BAA K × AK.LSt K)} (h : Coins p T) {σ : Type} (st : Step σ (BQX K) (BAX K)) (x : σ) (f : _ × σ → Rat)
    (H : ∀ r, p r → f (r, x) ≤ g (r.1, { z with x := setL z.x r.2 })) : (T.run st x).E f ≤ right c z g T := by
  induction T with
  | ret r => simp only [right, runR, onX, via, Prog.map, Prog.bind, run, E_map, E_pure]; exact H r h
  | ask q k ih => exact h.elim
  | coin d k ih =>
    simp only [right, runR, onX, via, Prog.map, Prog.bind, run, E_map, E_bind] at ih ⊢
    exact E_mono_supp fun b hb => ih b (h b hb)
end Fz
open Fz in
theorem stCorruption0 (K : Kem1) : StCorruption0 K := fun c p x z hs so hk f g H _ _ _ => by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 hk
  have e2 : z.x.2 = x.2 := by rw [hs.rest]
  have e1 : z.x.1.names = x.1.names := by rw [hs.rest]
  show _ ≤ right c z g (corruption0 z.x.2.L p)
  rw [E_map, e2]
  unfold corruption0 named
  rw [right_read c z g (q := .key p) nofun fun F => kx_key F (e2 ▸ e), right_read c z g (q := .log) nofun kx_log,
    right_read c z g (q := .trees) nofun kx_trees, e1, e2]
  simp only [run, E_bind, Cx.kx, kx_key _ e, kx_log, kx_trees]
  refine coins_le c z g (p := fun r => CorruptionOut p x (setL x r.2)) ?_ _ x _ fun r y => H (r.1, setL x r.2) _ ⟨rfl, y, rfl⟩
  exact coins_label (s := opened x p) fun _ _ y => out_of so y

end E2E.AR
