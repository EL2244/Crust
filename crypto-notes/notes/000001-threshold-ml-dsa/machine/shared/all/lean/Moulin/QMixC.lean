import Moulin.QTilt
import Moulin.JBlocksA
/-! Tables whose entries are read in groups from one uniform answer. -/
namespace Threshold.Moulin.Blk
open Skel Skel.Prog Skel.Dist Skel.Q E2E MM Classical
variable {X G A B α : Type} [DecidableEq X] [DecidableEq G] {uA : List A} {uB : List B} (grp : X → G) (rd : X → B → A)

/-- Point x reads a part of the answer that can be drawn again and that no other point of its group reads. -/
def Apart (uB : List B) (x : X) : Prop := ∃ put : B → B → B,
  (∀ F : B → Rat, (unif uB).E F = (unif uB).E fun b => (unif uB).E fun b' => F (put b b')) ∧
    (∀ b b', rd x (put b b') = rd x b') ∧ ∀ z, z ≠ x → grp z = grp x → ∀ b b', rd z (put b b') = rd z b
theorem regroup (hB : Full uB) (a₀ : A) (b₀ : B) (h : ∀ x, Apart grp rd uB x) {gs : List G} (hg : gs.Nodup) (zs : List X) (hn : zs.Nodup)
    (hz : ∀ x ∈ zs, grp x ∈ gs) (F : (X → A) → Rat) :
    (prodF (fun x => (unif uB).map (rd x)) (fun _ => a₀) zs).E F =
      (tabs uB b₀ gs).E fun Ω => F fun x => if x ∈ zs then rd x (Ω (grp x)) else a₀ := by
  induction zs generalizing F with
  | nil =>
    simp only [prodF, E_pure, List.not_mem_nil, if_false]
    rw [E_const, tabs_mass hB, Rat.one_mul]
  | cons x l ih =>
    have hn' := List.nodup_cons.1 hn
    have hx := hz x List.mem_cons_self
    obtain ⟨put, p1, p2, p3⟩ := h x
    have ih := ih hn'.2 fun z m => hz z (List.mem_cons_of_mem _ m)
    have e : ∀ (Ω : G → B) b b', (fun z => if z ∈ x :: l then rd z (setAt Ω (grp x) (put b b') (grp z)) else a₀) =
        setAt (fun z => if z ∈ l then rd z (setAt Ω (grp x) b (grp z)) else a₀) x (rd x b') := fun Ω b b' => funext fun z => by
      by_cases c : z = x
      · rw [c, if_pos List.mem_cons_self, setAt_self, setAt_self, p2]
      · rw [setAt_ne _ _ c]
        by_cases m : z ∈ l
        · rw [if_pos m, if_pos (List.mem_cons_of_mem _ m)]
          by_cases k : grp z = grp x
          · rw [k, setAt_self, setAt_self, p3 z c k]
          · rw [setAt_ne _ _ k, setAt_ne _ _ k]
        · rw [if_neg m, if_neg fun a => (List.mem_cons.1 a).elim c m]
    have r : (tabs uB b₀ gs).E (fun Ω => F fun z => if z ∈ x :: l then rd z (Ω (grp z)) else a₀) =
        (tabs uB b₀ gs).E fun Ω => (unif uB).E fun b => (unif uB).E fun b' =>
          F (setAt (fun z => if z ∈ l then rd z (setAt Ω (grp x) b (grp z)) else a₀) x (rd x b')) :=
      (tabs_resample hB b₀ hg hx _).trans (E_congr _ fun Ω => (p1 _).trans
        (E_congr _ fun b => E_congr _ fun b' => congrArg F (e Ω b b')))
    rw [r]
    simp only [prodF, E_bind, E_map, ih]
    exact (E_comm ..).trans (tabs_resample hB b₀ hg hx _)

theorem pv_congr {zs : List X} {h h' : X → A} (e : ∀ x ∈ zs, h x = h' x) (g : α → Rat) {P : Prog X A α} (c : Br.PCov zs P) :
    Skel.Q.pv h g P = Skel.Q.pv h' g P := by
  induction P with
  | ret a => rfl
  | ask x k ih =>
    show Skel.Q.pv h g (k (h x)) = Skel.Q.pv h' g (k (h' x))
    rw [← e x c.1]; exact ih _ (c.2 _)
  | coin d k ih => exact E_congr_supp fun b hb => ih b (c b hb)
theorem pv_onto (Ω : G → B) (g : α → Rat) (P : Prog X A α) :
    Skel.Q.pv Ω g (onto (fun x => .ask (grp x) fun b => .ret (rd x b)) P) = Skel.Q.pv (fun x => rd x (Ω (grp x))) g P := by
  induction P with
  | ret a => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact E_congr _ ih
theorem pcov_onto {zs : List X} {gs : List G} (hz : ∀ x ∈ zs, grp x ∈ gs) {P : Prog X A α} (c : Br.PCov zs P) :
    Br.PCov gs (onto (fun x => .ask (grp x) fun b => .ret (rd x b)) P) := by
  induction P with
  | ret a => trivial
  | ask x k ih => exact ⟨hz x c.1, fun b => ih _ (c.2 _)⟩
  | coin d k ih => exact fun b hb => ih b (c b hb)
theorem pv_den {R : Reg X A} (t : X → A) (T : QP R X A Bool) : Skel.Q.pv t ind (T.den id) = ev t ind T R.v0 := by
  show Skel.Q.pv _ ind ((readAll R.y0 R.pts).bind _) = _
  rw [Br.pv_bind', Br.pv_read, Br.born_congr (fun x hx => Br.rd_mem R.y0 t hx), ev_born, Reg.nrm_v0, Rat.one_mul]
theorem lower {a b ε F : Rat} (h1 : ε ≤ 1 / 16) (hF : (1 - ε) * F ≤ 1) (hb : 0 ≤ b) (h : a ≤ F * b) : (1 - ε) * a ≤ b := by
  have x := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - ε by grind)
  have y := Rat.mul_le_mul_of_nonneg_right hF hb
  grind

theorem tilt_groups {R : Reg X A} (hA : Full uA) (hB : Full uB) (b₀ : B) (h : ∀ x, Apart grp rd uB x) {ε η F : Rat} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / 16) (hη : 0 < η) (hF : (1 - ε) * F ≤ 1)
    (hd : ∀ x, Skel.Dom (1 + ε) ((unif uB).map (rd x)) (unif uA) ∧ Skel.Dom F (unif uA) ((unif uB).map (rd x)))
    (T : QP R X A Bool) {n : Nat} (hT : T.Budget (fun _ => 1) 1 n) :
    Skel.Q.val uA [] T ≤ (1 + η) * ((onto (fun x => .ask (grp x) fun b => .ret (rd x b)) (T.den id)).run (lazy uB) []).E (fun r => ind r.1) +
      (1 + η⁻¹) * (2 * n * ε) ^ 2 := by
  obtain ⟨zs, hn, hp, -, c⟩ := exists_cov hA T []
  obtain ⟨gs, hg, hz⟩ := exists_cover (zs.map grp)
  have hz : ∀ x ∈ zs, grp x ∈ gs := fun x m => hz _ (List.mem_map.2 ⟨x, m, rfl⟩)
  have pc : Br.PCov zs (T.den id) := (Br.pcov_read R.y0 R.pts hp).bind fun t => Br.pcov_born t T c _
  have t := tilt hA (fun _ => unif uA) (fun x => (unif uB).map (rd x))
    (fun x => ⟨Br.unif_mass hA R.y0, (PF.mass_map ..).trans (Br.unif_mass hB b₀)⟩) h0 h1 hη
    (fun x z => ⟨dom_iff.1 (hd x).1 z, lower h1 hF (pmf_nonneg ..) (dom_iff.1 (hd x).2 z)⟩) hn hp T c hT
  have e : (prodF (fun x => (unif uB).map (rd x)) (fun _ => R.y0) zs).E (fun t => ev t ind T R.v0) =
      ((onto (fun x => .ask (grp x) fun b => .ret (rd x b)) (T.den id)).run (lazy uB) []).E fun r => ind r.1 := by
    rw [regroup grp rd hB R.y0 b₀ h hg zs hn hz, Br.run_pv hB b₀ hg ind _ (pcov_onto grp rd hz pc) []]
    exact E_congr _ fun Ω => ((pv_den _ T).symm.trans (pv_congr (fun x m => if_pos m) ind pc)).trans (pv_onto grp rd Ω ind _).symm
  rw [← e]
  exact Rat.le_trans (le_of_eq' (val_eq hA hn hp T c [])) t
end Threshold.Moulin.Blk
