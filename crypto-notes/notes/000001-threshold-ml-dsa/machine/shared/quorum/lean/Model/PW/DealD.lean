import Model.PW.DealA
/-! Late coins and kits that are read from the draw of a batch. -/
namespace E2E.PW.Dl
open Lean.Grind MM Fields Classical Skel Skel.Dist PF2 E2E.PF
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat draws iid

def setS (nv : Nat) (ex : Nat → FP) (κ : Nat → List FP) : Nat → List FP :=
  fun p => if p < nv then tab 10 fun e => ex (8192 * p + e) else κ p
def amtB (κ : Nat → List FP) (m : Nat) : FP := (κ (m / 8192)).getD (m % 8192) 0
theorem add_swap (a b : FP) : a + b = b + a := by grind

theorem stepB {nv : Nat} (h1 : nv ≤ 32) (G : (Nat → List FP) → Rat) :
    (draws unifP 0 262144).E (fun ex => keyTab.E fun κ => G (setS nv (fun n => (ex n : FP)) κ)) = keyTab.E G := by
  refine trick (draws_mass unifP_massL _ _) (fun (ex : Nat → Nat) κ => G (setS nv (fun n => (ex n : FP)) κ))
    (fun ex κ => G (setS nv (fun n => (ex n : FP) + amtB κ n) κ)) _
    (fun κ => draws_shift 262144 (amtB κ) (fun ex => G (setS nv ex κ)) fun x y h => congrArg G (funext fun p =>
      ite_congr rfl (fun z => tab_ext fun e he => h _ (by omega)) fun _ => rfl)) fun ex => ?_
  let fS : Nat → List FP → List FP := fun p v => if p < nv then tab 10 fun e => v.getD e 0 + (ex (8192 * p + e) : FP) else v
  refine Eq.trans (E_congr _ fun κ => congrArg G (funext fun p => ?_)) (prodF_move (fun _ => key10) (fun _ => []) (List.range 32) fS
    (fun p _ => ?_) (fun p hp v => if_neg fun c => hp (List.mem_range.2 (by omega))) G)
  · refine ite_congr rfl (fun z => tab_ext fun e he => ?_) fun _ => rfl
    show (ex (8192 * p + e) : FP) + amtB κ (8192 * p + e) = (κ p).getD e 0 + (ex (8192 * p + e) : FP)
    unfold amtB
    rw [show (8192 * p + e) / 8192 = p by omega, show (8192 * p + e) % 8192 = e by omega]
    exact add_swap _ _
  · by_cases c : p < nv
    · have e : fS p = fun v => tab 10 fun e => v.getD e 0 + (ex (8192 * p + e) : FP) := funext fun v => if_pos c
      rw [e]; exact key10_shift fun e => (ex (8192 * p + e) : FP)
    · exact eqv_id _ fun _ => if_neg c

def third (vt : List Nat) (p : Nat) : List Nat := (vt.drop (3 * p)).take 3
noncomputable def setE (vt : List Nat) (er : Nat → KitDraw) (c : Nat × Nat → Cell) : Nat × Nat → Cell :=
  fun j => if j ∈ (List.range (vt.length / 3)).map (·, 0) then ⟨(third vt j.1).map er, (c j).T⟩ else c j
theorem third_idx {vt : List Nat} (hn : vt.Nodup) {p t : Nat} (h : t ∈ third vt p) : t ∈ vt ∧ vt.idxOf t / 3 = p := by
  obtain ⟨m, hm, e⟩ := List.getElem_of_mem h
  unfold third at hm e
  rw [List.getElem_take, List.getElem_drop] at e
  rw [List.length_take, List.length_drop] at hm
  subst e
  exact ⟨List.getElem_mem _, by rw [hn.idxOf_getElem]; omega⟩
theorem stepC {vt : List Nat} (hn : vt.Nodup) (hv : ∀ t ∈ vt, t < 128) (hl : vt.length / 3 ≤ 32) (G : (Nat × Nat → Cell) → Rat) :
    cells.E (fun c => (draws kitDraw kit0 128).E fun er => G (setE vt er c)) = cells.E G := by
  have mem : ∀ j : Nat × Nat, j ∈ (List.range (vt.length / 3)).map (·, 0) → j.1 < vt.length / 3 ∧ j.2 = 0 := fun j h => by
    obtain ⟨p, a, rfl⟩ := List.mem_map.1 h; exact ⟨List.mem_range.1 a, rfl⟩
  have len : ∀ p, p < vt.length / 3 → (third vt p).length = 3 := fun p h => by
    unfold third; rw [List.length_take, List.length_drop]; omega
  refine Eq.trans ?_ (mixS (k := cellLaw) (c := iid kitDraw 3) (draws_mass kit_mass kit0 128) (fun x y => ⟨y, x.T⟩) (fun g => ?_)
    (fun y j => (third vt j.1).map y) (fun y j z t => if t ∈ third vt j.1 then z.getD ((third vt j.1).idxOf t) kit0 else y t)
    ((List.range (vt.length / 3)).map (·, 0))
    (fun j hj F => ?_) (fun y j hj z hz i hi => ?_) (fun j hj => res_prod cell_mass _ (mem_cellIx.2 ⟨?_, ?_⟩)) _ (fun _ h => h) G)
  · refine E_congr _ fun c => E_congr _ fun er => congrArg G (funext fun j => ?_)
    unfold setE
    by_cases h : j ∈ (List.range (vt.length / 3)).map (·, 0)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · rw [E_cell_T fun T => (iid kitDraw 3).E fun y => g ⟨y, T⟩, E_cell, E_comm]
  · rw [← mix_er (third vt j.1) (fun t m => hv t (third_idx hn m).1) F, len _ (mem j hj).1, E_comm]
  · have lz := iid_length _ _ hz
    have lj := len _ (mem j hj).1
    by_cases e : i = j
    · subst e
      rw [if_pos rfl]
      have nd : (third vt i.1).Nodup := (hn.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
      refine List.ext_getElem (by rw [List.length_map, lj, lz]) fun m a b => ?_
      rw [List.getElem_map, if_pos (List.getElem_mem _), nd.idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]; rfl
    · rw [if_neg e]
      refine List.map_congr_left fun t m => if_neg fun m' => e (Prod.ext ?_ ((mem i hi).2.trans (mem j hj).2.symm))
      exact (third_idx hn m).2.symm.trans (third_idx hn m').2
  · have := (mem j hj).1; omega
  · have := (mem j hj).2; omega

end E2E.PW.Dl
