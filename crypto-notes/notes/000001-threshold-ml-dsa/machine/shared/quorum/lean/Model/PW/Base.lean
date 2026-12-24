import Model.PW.Stmt
import Model.PF2.LinkA
import Model.PE.LawGen
/-! Small facts on the laws and on runs of the dealer. -/
namespace E2E.PW
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT draws unifNat

abbrev CP (α : Type) := Prog (CQ (Nat × Nat)) Cell α
theorem tb_mass : tbLaw.mass = 1 := (PF.mass_map _ _).trans (@PF.unifT_mass _ _ ⟨fun _ _ _ => 0⟩)
theorem E_tb (G : Tb → Rat) : tbLaw.E G = (unifT (Id → Id → Fin 60 → FP)).E fun x => G fun l k => ofFin (x l k) 0 := E_map ..
theorem tb_shift (c : Tb) (G : Tb → Rat) : tbLaw.E (fun T => G fun l k n => T l k n + if n < 60 then c l k n else 0) = tbLaw.E G := by
  rw [E_tb, E_tb, ← PF.unifT_inj (fun (x : Id → Id → Fin 60 → FP) l k n => x l k n + c l k n)
    (fun a b e => funext fun l => funext fun k => funext fun n => by have := congrFun (congrFun (congrFun e l) k) n; grind)
    fun x => G fun l k => ofFin (x l k) 0]
  refine E_congr _ fun x => congrArg G (funext fun l => funext fun k => funext fun n => ?_)
  by_cases h : n < 60
  · simp only [ofFin, Nat.zero_add, h, dite_true, if_true]
  · simp only [ofFin, Nat.zero_add, h, dite_false, if_false]; grind
theorem E_cell (G : Cell → Rat) : cellLaw.E G = (iid kitDraw 3).E fun er => tbLaw.E fun T => G ⟨er, T⟩ := by
  simp only [cellLaw, E_bind, E_map]
theorem cell_mass : cellLaw.mass = 1 := PF.mass_bind (iid_mass kit_mass _) fun _ => (PF.mass_map _ _).trans tb_mass
theorem E_cell_T (G : Tb → Rat) : cellLaw.E (fun c => G c.T) = tbLaw.E G := by
  rw [E_cell]; exact PF.E_one (iid_mass kit_mass 3) (tbLaw.E G)
theorem E_cell_er (G : Er → Rat) : cellLaw.E (fun c => G c.er) = (iid kitDraw 3).E G := by
  rw [E_cell]; exact E_congr _ fun er => PF.E_one tb_mass (G er)
theorem iid_supp {α : Type} {d : Dist α} : ∀ {n : Nat} {l : List α}, (iid d n).Supp l → l.length = n ∧ ∀ x ∈ l, d.Supp x
  | 0, _, h => by rw [supp_pure h]; exact ⟨rfl, fun _ m => nomatch m⟩
  | n + 1, _, h => by
    obtain ⟨a, ha, h⟩ := supp_bind h
    obtain ⟨t, ht, rfl⟩ := supp_map h
    have := iid_supp ht
    exact ⟨congrArg (· + 1) this.1, fun x m => (List.mem_cons.1 m).elim (fun e => e ▸ ha) (this.2 x)⟩
theorem iid_take {α : Type} {d : Dist α} (hd : d.mass = 1) : ∀ {m n : Nat}, m ≤ n → ∀ G : List α → Rat,
    (iid d n).E (fun l => G (l.take m)) = (iid d m).E G
  | 0, n, _, G => by simp only [List.take_zero, iid, E_pure]; exact PF.E_one (iid_mass hd n) _
  | m + 1, n + 1, h, G => by
    simp only [iid, E_bind, E_map, List.take_succ_cons]
    exact E_congr _ fun x => iid_take hd (by omega) fun l => G (x :: l)
theorem keyTab_mass : keyTab.mass = 1 := prodF_mass _ (fun _ => key_massK) _
theorem cells_mass : (prodF (fun _ => cellLaw) (fun _ => cell0) cellIx).mass = 1 := prodF_mass _ (fun _ => cell_mass) _
theorem key10_len {x : List FP} (h : key10.Supp x) : x.length = 10 := by
  obtain ⟨y, -, rfl⟩ := supp_map h
  simp [tab]
theorem prodF_at {J α : Type} [DecidableEq J] {k : J → Dist α} {e₀ : J → α} {u : List J} {e : J → α} (h : (prodF k e₀ u).Supp e) (j : J) :
    if j ∈ u then (k j).Supp (e j) else e j = e₀ j := by
  induction u generalizing e with
  | nil => rw [supp_pure h, if_neg List.not_mem_nil]
  | cons i u ih =>
    obtain ⟨x, hx, h⟩ := supp_bind h
    obtain ⟨y, hy, rfl⟩ := supp_map h
    by_cases c : j = i
    · subst c; rw [if_pos List.mem_cons_self, setAt_self]; exact hx
    · have := ih hy
      simp only [List.mem_cons, c, false_or, setAt_ne _ _ c]; exact this
theorem er_supp {x : KitDraw} (h : kitDraw.Supp x) (s : Nat) : x.r s < 16291530649 := by
  obtain ⟨a, -, h⟩ := supp_bind h
  obtain ⟨e, -, h⟩ := supp_bind h
  obtain ⟨r, hr, rfl⟩ := supp_map h
  unfold draws at hr
  have := prodF_at hr s
  split at this
  · exact PF.unifNat_supp this
  · show r s < _
    rw [this]; decide
theorem mem_cellIx {x : Nat × Nat} : x ∈ cellIx ↔ x.1 < 32 ∧ x.2 < 2 := by
  obtain ⟨p, o⟩ := x
  simp only [cellIx, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨a, h, c, d, e, f⟩ => ⟨e ▸ h, f ▸ d⟩, fun h => ⟨p, h.1, o, h.2, rfl, rfl⟩⟩
/-- The law of a program on fresh cells. -/
noncomputable def fr {α : Type} (T : CP α) : Dist α := (T.run (fresh cellLaw cell0) ()).map Prod.fst
section
variable {α β : Type} (g : α → Rat)
theorem E_fr (T : CP α) : (fr T).E g = (T.run (fresh cellLaw cell0) ()).E fun r => g r.1 := E_map ..
theorem fr_ret (a : α) : (fr (.ret a)).E g = g a := by simp only [E_fr, run, E_pure]
theorem fr_coin (d : Dist β) (f : β → CP α) : (fr (.coin d f)).E g = d.E fun b => (fr (f b)).E g := by simp only [E_fr, run, E_bind]
theorem fr_fail : (fr (Prog.fail : CP α)).E g = 0 := by simp [E_fr]
theorem fr_read (b j) (f : Cell → CP α) : (fr (.ask (.read b j) f)).E g = cellLaw.E fun c => (fr (f c)).E g := by
  simp only [E_fr, run, fresh, E_bind, E_map]
theorem fr_fill (b) (f : Cell → CP α) : (fr (.ask (.fill b) f)).E g = (fr (f cell0)).E g := by
  simp only [E_fr, run, fresh, E_bind, E_pure]
theorem fr_bind (T : CP β) (f : β → CP α) : (fr (T.bind f)).E g = (fr T).E fun b => (fr (f b)).E g := by simp only [E_fr, E_run_bind]
theorem fr_map (T : CP β) (f : β → α) : (fr (T.map f)).E g = (fr T).E fun b => g (f b) := by simp only [E_fr, E_run_map]
end
theorem find_idx {α : Type} {l : List α} {p : α × Nat → Bool} {x : α} {u : Nat} (h : l.zipIdx.find? p = some (x, u)) :
    l[u]? = some x ∧ p (x, u) = true := ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), List.find?_some h⟩
theorem SD.at_some {s : SD} {b I φ u} (h : s.at b I = some (φ, u)) : s.phs[u]? = some φ ∧ φ.b = b ∧ φ.I = I :=
  ⟨(find_idx h).1, _root_.of_decide_eq_true (find_idx h).2⟩
theorem shape_le {I : List Nat} (h : Shape I) : (nonces I).length ≤ 3 ∧ phNo I < 32 := by
  have := h.2.2.1
  exact ⟨by simp only [nonces, List.length_map, List.length_dropLast]; omega, h.2.2.2.2.1⟩
end E2E.PW
