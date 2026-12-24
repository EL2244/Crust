import Model.AR.Hot
/-! The store with labels, call by call. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1}
attribute [local irreducible] unifT

abbrev KS (K : Kem1) := KL K
/-- The KEM below the store, without and with the log of coins. -/
noncomputable def kstep (K : Kem1) (nk cm : Nat) : Step (KS K) (KemQ K.toKem) (KemA K.toKem) := fun k q =>
  ((kemSys K.toKem nk cm false).step k.toKSt q).map fun r => (r.1, { k with toKSt := r.2 })
/-- The calls that the labels hand on. -/
def Pass : BQ K → Prop
  | .enc .. => False | .encTo .. => False | .dec .. => False | .pair .. => False | .tell _ => False | .vkey .. => False | _ => True
def NoEnc : BQ K → Prop | .enc .. => False | _ => True
theorem Pass.noEnc {q : BQ K} (h : Pass q) : NoEnc q := by cases q <;> first | trivial | exact h.elim
theorem supp_eqv {α : Type} {d d' : Dist α} (h : ∀ F, d.E F = d'.E F) {r : α} (hr : d.Supp r) : d'.Supp r := by
  refine byContradiction fun n => ?_
  have e : d.E (fun a => if a = r then 1 else 0) = 0 := by
    rw [h, E_congr_supp (g := fun _ => 0) fun a ha => if_neg fun q : a = r => n (q ▸ ha), E_zero]
  obtain ⟨w, m, p⟩ := hr
  have key : ∀ l : List (α × Rat), (∀ a ∈ l, 0 ≤ a.2) → 0 ≤ Skel.lsum l (fun a => a.2 * if a.1 = r then 1 else 0) ∧
      ((r, w) ∈ l → w ≤ Skel.lsum l fun a => a.2 * if a.1 = r then 1 else 0) := fun l => by
    induction l with
    | nil => exact fun _ => ⟨Rat.le_refl, nofun⟩
    | cons a l ih =>
      intro nn
      have ih := ih fun b hb => nn b (List.mem_cons_of_mem _ hb)
      have a0 := nn a List.mem_cons_self
      have a1 : 0 ≤ a.2 * if a.1 = r then 1 else 0 := by split <;> grind
      rw [Skel.lsum_cons]
      refine ⟨by grind, fun q => ?_⟩
      rcases List.mem_cons.1 q with rfl | q
      · simp only [if_true]; grind
      · have := ih.2 q; grind
  have := (key d.atoms d.nn).2 m
  unfold Dist.E at e; rw [e] at this; grind

variable {α : Type} {nk cm : Nat} {bx : ISt K → BQ K → KP K (BA K × ISt K)}
theorem run_kstep (T : KP K α) (k : KS K) (F : α × KS K → Rat) : (T.run (kstep K nk cm) k).E F =
    (T.run (kemSys K.toKem nk cm false).step k.toKSt).E fun r => F (r.1, { k with toKSt := r.2 }) := by
  induction T generalizing k with
  | ret a => simp only [Prog.run, E_pure]
  | ask q f ih => simp only [Prog.run, E_bind, kstep, E_map]; exact E_congr _ fun r => ih _ _
  | coin d f ih => simp only [Prog.run, E_bind]; exact E_congr _ fun r => ih _ _
variable (x : SB K)
theorem kx_q {q : BQ K} (hq : NoEnc q) (F : AK.BAX K × SB K → Rat) : (kx bx nk cm x (.q q)).E F =
    ((bx x.1 q).run (kstep K nk cm) x.2).E fun r => F (.a r.1.1, (r.1.2, r.2)) := by
  rw [run_kstep]
  cases q <;> first | exact hq.elim | simp only [kx, AK.boxX, E_map]
theorem ksA_E (q) (F : AK.BAA K × SB K → Rat) :
    (ksA bx nk cm x q).E F = ((AK.boxL x.2.L q).run (kx bx nk cm) x).E fun r => F (r.1.1, setL r.2 r.1.2) := E_map _ _ _
theorem ks_L (q) (F : BA K × SB K → Rat) : (ks bx nk cm x q).E F =
    ((AK.boxL x.2.L (.q q)).run (kx bx nk cm) x).E fun r => match r.1.1 with | .a a => F (a, setL r.2 r.1.2) | _ => 0 := by
  unfold ks; rw [E_bind, ksA_E]
  exact E_congr _ fun r => by dsimp only; cases r.1.1 <;> simp only [E_pure, E_zero_dist]
theorem boxL_pass (L : AK.LSt K) {q : BQ K} (hq : Pass q) : AK.boxL L (.q q) = AK.low (.q q) fun a => .ret (.a a, L) := by
  cases q <;> first | exact hq.elim | rfl
theorem ks_E {q : BQ K} (hq : Pass q) (F : BA K × SB K → Rat) : (ks bx nk cm x q).E F =
    ((bx x.1 q).run (kstep K nk cm) x.2).E fun r => F (r.1.1, (r.1.2, r.2)) := by
  rw [ks_L, boxL_pass _ hq]
  simp only [AK.low, Prog.run, E_bind]
  rw [kx_q x hq.noEnc, run_kstep, run_kstep]
  exact E_congr _ fun r => E_pure _ _
variable {x}
theorem st_E {c : Cx} (q : BQ K) (F : BA K × SB K → Rat) (hq : Pass q := by trivial) : (c.st K x q).E F =
    ((RO.early (boxI c.cd true) x.1 q).run (kstep K c.nk c.cm) x.2).E fun r => F (r.1.1, (r.1.2, r.2)) := ks_E x hq F
theorem kst_E {cd} (q : BQ K) (F : BA K × SB K → Rat) (hq : Pass q := by trivial) : (kst K cd nk cm x q).E F =
    ((boxI cd true x.1 q).run (kstep K nk cm) x.2).E fun r => F (r.1.1, (r.1.2, r.2)) := ks_E x hq F
theorem ks_supp {q : BQ K} (hq : Pass q) {r} (h : (ks bx nk cm x q).Supp r) : ((bx x.1 q).run (kstep K nk cm) x.2).Supp ((r.1, r.2.1), r.2.2) := by
  obtain ⟨u, hu, e⟩ := supp_map (supp_eqv (d' := ((bx x.1 q).run (kstep K nk cm) x.2).map fun r => (r.1.1, (r.1.2, r.2)))
    (fun F => (ks_E x hq F).trans (E_map _ _ _).symm) h)
  rw [e]; exact hu
end E2E.AR
