import Frm.KeyMod
import Frm.AdEng
namespace Frm.Ad.Eng
open Skel Skel.Prog Skel.Dist Classical Lean.Grind
section alg
variable {K M : Type} [CommRing K] [Mod K M]
theorem add_zs (a b : M) : a + (0 : K) ⋆ b = a := by rw [Mod.zero_smul, Key.add_zero K]
theorem add_s0 (r : K) (a : M) : a + r ⋆ (0 : M) = a := by rw [Lss.smul_zero, Key.add_zero K]
theorem comb (a y : M) (r s : K) : a + r ⋆ y + s ⋆ y = a + (r + s) ⋆ y := by rw [Mod.add_assoc (K := K), Mod.add_smul]
theorem swap (K : Type) [CommRing K] [Mod K M] (a b c : M) : a + b + c = a + c + b := by
  rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) b, ← Mod.add_assoc (K := K)]
end alg

variable {Pt Pb X σ : Type}
def Ext (c c' : Cache Pb X) : Prop := ∀ g, (c g).isSome → c' g = c g
theorem Ext.refl (c : Cache Pb X) : Ext c c := fun _ _ => rfl
theorem Ext.some {c c' : Cache Pb X} (h : Ext c c') {g} (hg : (c g).isSome) : (c' g).isSome := by rw [h g hg]; exact hg
theorem Ext.trans {c c' c'' : Cache Pb X} (h : Ext c c') (h' : Ext c' c'') : Ext c c'' :=
  fun g hg => (h' g (h.some hg)).trans (h g hg)
theorem Ext.val {c c' : Cache Pb X} (h : Ext c c') (x0 : X) {g} (hg : (c g).isSome) : c'.val x0 g = c.val x0 g := by
  simp only [Cache.val, h g hg]
theorem val_x0 {c : Cache Pb X} (x0 x1 : X) {g} (hg : (c g).isSome) : c.val x0 g = c.val x1 g := by
  simp only [Cache.val]; cases h : c g with
  | none => rw [h] at hg; cases hg
  | some _ => rfl
theorem keep_ext (c : Cache Pb X) (g : Nat) (x) : Ext c (c.keep g x) := fun a ha => by
  unfold Cache.keep; split
  · rfl
  · exact put_ne _ _ fun e => by subst e; contradiction
variable (st : Step σ (Pt × Nat) (Option (Pb × X)))
theorem read1_mono (c : Cache Pb X) (i : Pt) (g : Nat) (s : σ) {G G' : (Option Pb × Cache Pb X) × σ → Rat}
    (h : ∀ r, Ext c r.1.2 → (r.1.1.isSome → (r.1.2 g).isSome) → G r ≤ G' r) :
    ((read1 c i g).run st s).E G ≤ ((read1 c i g).run st s).E G' := by
  simp only [read1, Prog.run, E_bind]
  refine E_mono _ fun r => ?_
  cases r.1 with
  | none => simp only [Prog.run, E_pure]; exact h _ (Ext.refl _) fun x => by cases x
  | some x => simp only [Prog.run, E_pure]; exact h _ (keep_ext _ _ _) fun _ => keep_some _ _ _
theorem readAll_mono (i : Pt) (l : List Nat) : ∀ (c : Cache Pb X) (s : σ) {G G' : (Bool × Cache Pb X) × σ → Rat},
    (∀ r, Ext c r.1.2 → (r.1.1 = true → ∀ g ∈ l, (r.1.2 g).isSome) → G r ≤ G' r) →
    ((readAll i l c).run st s).E G ≤ ((readAll i l c).run st s).E G' := by
  induction l with
  | nil => intro c s G G' h; simp only [readAll, Prog.run, E_pure]; exact h _ (Ext.refl _) fun _ _ x => by cases x
  | cons g l ih =>
    intro c s G G' h
    simp only [readAll, E_run_bind]
    refine read1_mono st c i g s fun r e hs => ?_
    split
    · rename_i hr
      exact ih _ _ fun r' e' h' => h _ (e.trans e') fun t a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact e'.some (hs hr)
        · exact h' t a ha
    · simp only [Prog.run, E_pure]; exact h _ e fun x => by cases x
theorem supp_of_mono {β : Type} {d : Dist β} {P : β → Prop}
    (h : ∀ G G' : β → Rat, (∀ r, P r → G r ≤ G' r) → d.E G ≤ d.E G') {x : β} (hx : d.Supp x) : P x :=
  Classical.byContradiction fun n => by
    have e := h (fun y => if y = x then 1 else 0) (fun _ => 0) fun r hr => by
      rw [if_neg fun (e : r = x) => n (e ▸ hr)]; exact Rat.le_refl
    rw [E_zero] at e
    obtain ⟨w, hw, h0⟩ := hx
    have le : w * 1 ≤ d.E fun y => if y = x then 1 else 0 := by
      have := Skel.le_lsum_of_mem (f := fun p : β × Rat => p.2 * if p.1 = x then 1 else 0) (fun p hp =>
        Rat.mul_nonneg (d.nn p hp) (by split <;> decide)) hw
      simpa only [if_true, Dist.E] using this
    grind

end Frm.Ad.Eng
