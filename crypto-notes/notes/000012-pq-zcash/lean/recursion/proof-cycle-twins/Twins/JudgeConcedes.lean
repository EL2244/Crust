import Twins.ToyLastStep
/-! The judge can concede: a later leaf with the same digest changes the table that it reads. -/
open Classical
namespace LazyTwins.BindingToy
open Sys
variable {K : Type} [Fintype K] [Inhabited K]
/-- The log repeats a digest, and the judge concedes under every depth limit, after the check has passed. -/
theorem concedes : ∃ (D : L (T K)) (u : Node (T K)), (∃ a ∈ D, ∃ b ∈ D, a.1 ≠ b.1 ∧ a.2 = b.2) ∧
    (∀ n, (S fun _ => True).jud n u (D, []) = .ret none) ∧ run (get D) ((S fun _ => True).hear u (D, [])) = some none := by
  generalize hS : (S fun _ => True : Sys (T K)) = Z
  let z : K := default
  obtain ⟨w, ew⟩ : ∃ w, w = cd (z, [], [Msg.fld []], [((9, [], [], none), z), ((5, [0, 0], [z], none), z),
    ((1, [0], [z], some (.fld [])), z)]) := ⟨_, rfl⟩
  have k1 := (chk_ok (cm := fun _ => True) (i := 0) (h := z) (f := z) (ks := []) (by simp) (by simp) nofun (.inl ⟨rfl, rfl⟩)
    (by simp [ap, LazyTwins.get]) (by simp [LazyTwins.get]) rfl (by simp [LazyTwins.get, z]) ew).1
  obtain ⟨y, ey⟩ : ∃ y, y = cd ((z, [], [], []) : Tb K) := ⟨_, rfl⟩
  have ny : ∀ x : K ⊕ K, ¬ Chk (fun _ => True) ⟨0, 0, x⟩ y := fun x c => by
    cases c with
    | mk _ a _ => simp [ap, prs, ey, dc_cd, LazyTwins.get] at a
  let k : Kd K := ⟨0, z, z, .inr z, z, z, z, w, false⟩
  let D : L (T K) := [((4, [y], [], none), z), ((0, [2], [z], some (.bit false)), z), ((0, [1], [z], some (.com z)), z),
    ((0, [0], [z], some (.one 0 0 (.inr z) z)), z), ((2, [], [z, z], none), z), ((3, [0], [z, z], none), z),
    ((4, [w], [], none), z)]
  have v : run (get D) (Z.ver Z.reg (nd k)) = some (z, [(.bit false, z), (.com z, z), (.one 0 0 (.inr z) z, z)]) :=
    hS ▸ ver_nd.2 ⟨rfl, z, z, z, z, by simp [k, D, LazyTwins.get], by simp [k, D, LazyTwins.get], by simp [k, D, LazyTwins.get, z],
      by simp [k, D, LazyTwins.get, z], by simp [k, D, LazyTwins.get], by simp [k, D, LazyTwins.get], fun _ => ⟨by simp [k, ew, cd], k1⟩, rfl⟩
  have P : ∀ e c, (S fun _ => True : Sys (T K)).cell e = some c → Z.parse c = some e ∧ Z.cls c = e.cls := fun e c h =>
    hS ▸ ⟨parse_cell (keys (D := [])) h, cls_parse (parse_cell (keys (D := [])) h)⟩
  have p1 := P (.leaf () y) _ rfl
  have p2 := fun n m => P (.step (.inl ()) n z m) _ rfl
  have p3 := P (.root () [z, z]) _ rfl
  have p4 := P (.node () 0 z z) _ rfl
  have dg : Z.dg z = z := hS ▸ rfl
  have tb : Z.tab D (nd k) = some y := by
    have l : Z.len (nd k).id = 2 := hS ▸ rfl
    have f0 : ∀ n < 3, ∃ m, Z.find D (.step (.inl ()) n, z) = some (.step (.inl ()) n z m, z) ∧ (n = 1 → m = .com z) ∧
        (n = 2 → m = .bit false) := fun n h => by
      obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      all_goals simp [D, find, p1, p2, dg, Ent.cls]
    obtain ⟨m0, a0, -⟩ := f0 0 (by omega)
    obtain ⟨_, a1, e1, -⟩ := f0 1 (by omega)
    obtain ⟨_, a2, -, e2⟩ := f0 2 (by omega)
    have f1 : Z.find D (.root (), z) = some (.root () [z, z], z) := by simp [D, find, p1, p2, p3, dg, Ent.cls]
    have f2 : Z.find D (.node () 1, z) = some (.node () 0 z z, z) := by simp [D, find, p1, p2, p3, p4, dg, Ent.cls]
    have f3 : Z.find D (.node () 0, z) = some (.leaf () y, z) := by simp [D, find, p1, dg, Ent.cls]
    simp only [tab, v, l, Option.bind_some, chn, a0, a1, a2, e1 rfl, e2 rfl, Option.map_some, sideP, cap]
    generalize Z.find D = f at *
    subst hS
    simp [S, mk, bOf, tree, f1, f2, f3]
  have j : ∀ n, Z.jud n (nd k) (D, []) = .ret none := fun n => by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [jud, v, tb, List.not_mem_nil, ite_false]
      rw [if_neg fun ⟨x, _, c⟩ => ny x (by subst hS; exact c)]
  refine ⟨D, nd k, ⟨_, .head _, _, .tail _ (.head _), by simp, rfl⟩, j, run_bind_some.2 ⟨_, run_logged
    (run_bind_some.2 ⟨_, v, run_test.2 (hS ▸ ⟨nofun, fun _ => trivial⟩)⟩ : _ = some ()), ?_⟩⟩
  rw [j]; rfl
end LazyTwins.BindingToy
