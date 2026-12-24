import ExactSeeds.SlotBatch.Proof.Prep.ComputedSync
/-! # Each round of the run has the replies of the batch on values -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Design
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.SlotBatch.Proof.Batch
open SeedEngine.Setting (known)
open SeedEngine.Proof.Promise (run_later run_true)
open scoped BigOperators

variable {N : ℕ} {D : Design N}
section Truth
variable {G : SeedEngine.Setting} [G.Chosen] {P : G.Program} (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies) {p : G.Place}
theorem truth_input {j value} (c : P.role p = .input j value) : P.truth h x e p =
    value (P.own j h (x j)) (P.pub (P.before (P.round p) e)) - (G.kind _).pr (P.masked p none h) := by
  simp only [SeedEngine.Setting.Program.truth, c]
theorem truth_kept {S φ} (c : P.role p = .kept S φ) :
    P.truth h x e p = (G.kind _).pr (P.form φ 1 none h (P.before (P.round p) e) - P.masked p none h) := by
  simp only [SeedEngine.Setting.Program.truth, c]
theorem truth_opened {S φ how} (c : P.role p = .opened S φ how) :
    P.truth h x e p = (G.kind _).pr (P.form φ 1 none h (P.before (P.round p) e)) := by
  simp only [SeedEngine.Setting.Program.truth, SeedEngine.Setting.Program.masked, c, sub_zero]
theorem form_eq {k : SeedEngine.Kind G.H G.σ} (prods : List (G.Wire k × G.Wire k)) (lin : List (G.Wire k)) :
    P.form ⟨prods, lin⟩ 1 none h e =
      (prods.map fun t => P.wire t.1 none h e * P.wire t.2 none h e).sum + (lin.map fun w => P.wire w none h e).sum := by
  simp only [SeedEngine.Setting.Program.form, SeedEngine.Setting.Program.linear, Pi.one_apply, one_mul]
theorem run_named {named : G.Replies} {r : ℕ} (f : ¬ P.Formed p) (a : 1 ≤ P.round p) (b : P.round p ≤ r) :
    P.run h x named r p = named p := by
  obtain ⟨k, e⟩ : ∃ k, P.round p = k + 1 := ⟨P.round p - 1, by omega⟩
  rw [run_later e.le (e ▸ b)]
  exact (if_pos e).trans (if_neg f)
end Truth
theorem shift_congr {r : BatchReq N} {o o' : Opened} (a : Col D.n D.ι) (h : a.1 = .round → o.diff = o'.diff) :
    shift r o a = shift r o' a := by
  obtain ⟨s, g, d⟩ := a
  unfold shift
  cases s
  case round => simp only [absorbed, h rfl]
  all_goals rfl

namespace Scene
variable {c : Scene D} (k : c.Ok)
include k
theorem Ok.right_named {i : In D.n D.ι} {b : ℕ} (a : D.since c.y.r (.inl i) = some b) (lt : b ≤ c.r)
    (d : c.y.dealer i.1.2.2 ∈ D.base.plus.1) : c.Right (.enter i) (c.run (.enter i)) := by
  obtain ⟨eb, pos, w⟩ := k.since_pos a
  have f : ¬ c.P.Formed (.enter i) := by
    have : c.P.role (.enter i) = _ := role_enter a
    simp only [SeedEngine.Setting.Program.Formed, this]
    exact not_not.2 d
  rw [Right, run, run_named _ _ f (pos.trans w.ge) (w.le.trans lt), tot_eq, if_neg (by simpa using d), v, entered,
    if_pos (show c.p.inside _ from d), names, if_pos (eb ▸ lt), Option.getD_some, named, if_pos rfl, add_zero, add_comm]
theorem Ok.right_enter {i : In D.n D.ι} {b : ℕ} (a : D.since c.y.r (.inl i) = some b) (u : c.Until b)
    (d : c.y.dealer i.1.2.2 ∉ D.base.plus.1) (H : i.1.1 = .round → c.δ = c.X.diff) :
    c.Right (.enter i) (c.P.truth c.h c.x c.run (.enter i)) := by
  obtain ⟨eb, pos, w⟩ := k.since_pos a
  rw [Right, truth_input _ _ _ (role_enter a), masked_input _ _ (role_enter a), show c.P.round (.enter i) = b from w, seen_pub,
    k.seen_eq u, own_eq, k.column_eq, v, entered, if_neg (show ¬ c.p.inside _ from d), Pieces.due,
    shift_congr (o' := { Opened.blank with diff := c.δ }) _ fun e => by
      rw [H e]
      exact before_diff c.X k.fits (by rw [eb, e]; exact k.design.times.2.2.2.1)]
  have m := (congrArg D.base.prE (map_tot c.h (up D) (c.y.dealer i.1.2.2) (·.2 (.enter i))).symm).trans (pr_up _)
  exact (congrArg (fun z : Bit => _ + (_ - z)) m).trans (add_sub_cancel ..)
theorem Ok.right_node {n : D.Node} (a : D.keeps c.y.r n) (u : c.Until (D.round n)) : c.Right (.node n) (c.P.truth c.h c.x c.run (.node n)) := by
  obtain ⟨m, e⟩ : ∃ m, D.round n = m + 1 := ⟨D.round n - 1, by have := k.nodes n a; omega⟩
  rw [Right, truth_kept (P := c.P) c.h _ _ (p := .node n) (if_pos a), masked_kept _ _ (p := .node n) (if_pos a), form_eq,
    show c.P.round (.node n) = D.round n from if_pos a, List.map_map]
  simp only [comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fun x => k.val_sum u x, ← map_mul]
  rw [← map_tot _ (up D), ← comp_def (up D), ← List.map_map, ← map_list_sum, ← map_add, ← map_sub]
  refine (congrArg (_ + ·) (pr_up _)).trans ((add_sub_cancel ..).trans ?_)
  rw [e, through, Sum.elim_inr, if_pos e, Nat.add_sub_cancel]
theorem Ok.right_opens {o : Opening D.n} (a : D.InUse c.y.r o) (u : c.Until (D.times.opens o)) :
    c.Right (.opens o) (c.P.truth c.h c.x c.run (.opens o)) := by
  rw [Right, truth_opened (P := c.P) c.h _ _ (p := .opens o) (if_pos a), form_eq,
    show c.P.round (.opens o) = D.times.opens o from if_pos a]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  exact ((congrArg D.base.prE (k.val_sum u _)).trans (pr_up _)).trans ((k.design.computes c.X.toStart c.ξ c.v rfl k.order.fits.1).1 o a)
theorem Ok.right_diff {l : Fin D.n} (a : l < D.count c.y.r .round) (u : c.Until D.times.diff) :
    c.Right (.diff l) (c.P.truth c.h c.x c.run (.diff l)) := by
  have ha : l / 1536 < c.y.r.attempts.length := by have : l.val < 1536 * _ := a; omega
  rw [Right, truth_opened (P := c.P) c.h _ _ (p := .diff l) (if_pos a), form_eq, show c.P.round (.diff l) = D.times.diff from if_pos a]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  refine (val_diff ..).trans ?_
  rw [k.row_eq a, funext (k.val_nonceWire u k.design.times.2.2.1 ha), Run.diff,
    if_pos (show _ < c.X.r.attempts.length from ha)]
  exact (map_sub D.toQ ..).symm
theorem Ok.right_power {s : Use} {l : Fin D.n} {e : Fin 64} (a : l < D.count c.y.r (.mask s.1) ∧ 2 ≤ e.val ∧ e.val < 2 ^ s.bits)
    (u : c.Until (D.times.high + e)) : c.Right (.power s l e) (c.P.truth c.h c.x c.run (.power s l e)) := by
  have e₁ : (e - 1).val = e.val - 1 := by rw [Fin.coe_sub_iff_le.2 (by show 1 ≤ e.val; omega)]; rfl
  rw [Right, truth_kept (P := c.P) c.h _ _ (p := .power s l e) (if_pos a), masked_kept _ _ (p := .power s l e) (if_pos a), form_eq,
    show c.P.round (.power s l e) = D.times.high + e from if_pos a]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (add_sub_cancel ..).trans ?_
  refine (congrArg₂ (· * ·) (k.val_power u a.1 1 (by show 1 < _; omega) (by omega) (by show _ + 1 < _; omega))
    (k.val_power u a.1 (e - 1) (by omega) (by omega) (by omega))).trans ?_
  rw [← map_mul, ← pow_add, e₁, show (1 : Fin 64).val + (e.val - 1) = e.val by show 1 + _ = _; omega]
/-- All named rounds have these replies, if the differences that dealers read are the true ones. -/
theorem Ok.until (H : D.times.enter .round ≤ c.r → c.δ = c.X.diff) {ρ : ℕ} (le : ρ ≤ c.r + 1) : c.Until ρ := by
  induction ρ with
  | zero => exact fun _ _ a => (Nat.not_lt_zero _ a).elim
  | succ ρ ih =>
    have u := ih (by omega)
    intro p pos lt
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · exact u p pos lt
    have formed (f : c.P.Formed p) : c.run p = c.P.truth c.h c.x c.run p := run_true f pos (by show D.when _ _ ≤ _; omega)
    cases p with
    | enter i =>
      obtain ⟨b, a⟩ : ∃ b, D.since c.y.r (.inl i) = some b := by
        cases a : D.since c.y.r (.inl i) with
        | none => rw [when, a] at pos; cases pos
        | some b => exact ⟨b, rfl⟩
      obtain ⟨eb, -, w⟩ := k.since_pos a
      by_cases d : c.y.dealer i.1.2.2 ∈ D.base.plus.1
      · exact k.right_named a (by omega) d
      · have : c.P.role (.enter i) = _ := role_enter a
        rw [formed (by simpa only [SeedEngine.Setting.Program.Formed, this, Design.plus_eq] using d)]
        exact k.right_enter a (w ▸ u) d fun e => H (by rw [e] at eb; change b = D.times.enter .round at eb; omega)
    | node n =>
      have a : D.keeps c.y.r n := by by_contra a; rw [when, if_neg a] at pos; cases pos
      have : c.P.role (.node n) = .kept _ _ := if_pos a
      rw [formed (by simp only [SeedEngine.Setting.Program.Formed, this])]
      exact k.right_node a (by rwa [when, if_pos a] at u)
    | opens o =>
      have a : D.InUse c.y.r o := by by_contra a; rw [when, if_neg a] at pos; cases pos
      have : c.P.role (.opens o) = .opened _ _ _ := if_pos a
      rw [formed (by simp only [SeedEngine.Setting.Program.Formed, this])]
      exact k.right_opens a (by rwa [when, if_pos a] at u)
    | diff l =>
      have a : l < D.count c.y.r .round := by by_contra a; rw [when, if_neg a] at pos; cases pos
      have : c.P.role (.diff l) = .opened _ _ _ := if_pos a
      rw [formed (by simp only [SeedEngine.Setting.Program.Formed, this])]
      exact k.right_diff a (by rwa [when, if_pos a] at u)
    | power s l e =>
      have a : l < D.count c.y.r (.mask s.1) ∧ 2 ≤ e.val ∧ e.val < 2 ^ s.bits := by
        by_contra a; rw [when, if_neg a] at pos; cases pos
      have : c.P.role (.power s l e) = .kept _ _ := if_pos a
      rw [formed (by simp only [SeedEngine.Setting.Program.Formed, this])]
      exact k.right_power a (by rwa [when, if_pos a] at u)
    | sum l => trivial
end Scene
end ExactSeeds.SlotBatch.Prep.Proof
