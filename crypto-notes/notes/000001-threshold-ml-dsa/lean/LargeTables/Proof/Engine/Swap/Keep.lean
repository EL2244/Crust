import LargeTables.Proof.Engine.Swap.Slid

/-! Rows keep their values under the change. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}
variable {D : G.H → G.Drafts} {ρ : G.Rg}

/-- What a value should hold, on values by slot. -/
def phi (Pr : G.Program) (w : G.Slotted) (u : G.Kept ρ) : G.V ρ :=
  ((Pr.reads u.how).map fun t => t.1 * (G.kind ρ).out (Form.at [t.2.2] (w t.2.1.1)) t.2.1.2).sum
theorem form_one (t : G.Term ρ) (a : G.Pts) : Form.at [t] a = (t.factors a).1 * (t.factors a).2 := by simp [Form.at]
theorem row_value {w : G.Slotted} {x : G.Value ρ} {u} (hu : Pr.value ρ x = some u) :
    Pr.rowValue w (.value x) = phi Pr w u - (G.kind ρ).out (w u.pos.1 ρ (.prog u.wire)) u.pos.2 := by
  simp only [rowValue_value Pr w hu, phi, form_one]
theorem list_sub {ι : Type} (l : List ι) (a b : ι → G.V ρ) : (l.map fun t => a t - b t).sum = (l.map a).sum - (l.map b).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
theorem sum_list {ι κ : Type} (S : Finset κ) (l : List ι) (a : κ → ι → G.V ρ) : ∑ j ∈ S, (l.map (a j)).sum = (l.map fun t => ∑ j ∈ S, a j t).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
theorem out_form (φ : G.Form ρ) (a : G.Pts) (c : G.V ρ) (b) :
    (φ.map fun t => c * (G.kind ρ).out (Form.at [t] a) b).sum = c * (G.kind ρ).out (Form.at φ a) b := by
  induction φ with
  | nil => simp [Form.at]
  | cons t l ih => rw [List.map_cons, List.sum_cons, ih]; simp [Form.at, mul_add]
theorem checked_of (g : Pr.Good) {r S} {t : G.Term ρ} (a : Pr.Reads r S t) (le : r ≤ Pr.depth) : t.In Pr.Checked := Term.In.and (a.in' (by omega))
theorem unit_sum (g : Pr.Good) {x : G.Value ρ} {u} (hu : Pr.value ρ x = some u) (c : G.Kept ρ → G.V ρ) :
    (G.kind ρ).out ((∑ w, ((Pr.value ρ w).map fun u' => if u'.wire = u.wire then c u' • u'.unit else 0).getD 0) u.pos.1) u.pos.2 = c u := by
  rw [Finset.sum_apply, map_sum, Finset.sum_apply, sum_eq_single x _ fun a => absurd (mem_univ x) a]
  · have := (g.values ρ x u hu).2.2.2.1 x u hu rfl
    simp [hu, this]
  · intro w _ ne
    cases hw : Pr.value ρ w with
    | none => simp
    | some u' =>
      by_cases c' : u'.wire = u.wire
      · have := (g.values ρ w u' hw).2.2.2.1 x u hu c'.symm
        simp [c', this, ne.symm]
      · simp [c']
theorem slots_within (d : Data C C' Pr e δ h v) (B) (x : G.Wire ρ) : slots C C' Pr y e δ h B ρ x ∈ (Pr.shape ρ x).domain := by
  have w := (d.good.wires ρ x).2.2
  unfold slots; split
  · exact neg_mem (d.piece ρ x)
  · rename_i a; rw [a] at w; exact sum_mem fun p _ => w p _
  · refine add_mem (neg_mem (d.piece ρ x)) (sum_mem fun a _ => ?_)
    cases ha : Pr.value ρ a with
    | none => exact zero_mem _
    | some u =>
      simp only [Option.map_some, Option.getD_some]; split_ifs with c
      exacts [c ▸ Ring.Shape.smul_mem _ (d.good.values ρ a u ha).2.2.1, zero_mem _]
  · exact zero_mem _

variable (d : Data C C' Pr e δ h v) (side : Beside C' Pr e (base C C' Pr y e δ h v) D)
include d side
theorem out_slid {x : G.Value ρ} {u} (hu : Pr.value ρ x = some u) :
    (G.kind ρ).out (slid Pr e D u.pos.1 ρ (.prog u.wire)) u.pos.2 = rise C C' Pr y e (early C C' Pr y e δ h) ρ u := by
  obtain ⟨a, b, -⟩ := d.good.values ρ x u hu
  have two := (d.good.wires ρ u.wire).2.2
  rw [a] at two
  rw [slid_prog d side (by simp only [Program.slice, a]; omega) b]
  simp only [slots, a, Pi.add_apply, map_add]
  rw [unit_sum d.good hu fun u' => rise C C' Pr y e (early C C' Pr y e δ h) ρ u' + (G.kind ρ).out (h.1 ρ u.wire u'.pos.1) u'.pos.2]
  simp
/-- The change on a wire that takes a slice lies in its domain. -/
theorem slid_guard {x : G.Held ρ} (hx : Pr.slice x ≠ 0) (i) :
    Ring.guarded ((Pr.held x).guards i) (fun s => if s ∈ (Pr.held x).used then slid Pr e D s ρ x else 0) = 0 := by
  cases x with
  | prog x =>
    have m := slots_within (y := y) d (early C C' Pr y e δ h) x
    rw [← m.2 i]; congr 1; funext s
    split_ifs with c
    exacts [slid_prog d side hx c, (m.1 s c).symm]
  | seed l =>
    have hl : Pr.liftRound l ≠ 0 := by
      cases c : Pr.lift ρ l with
      | none => simp [Program.slice, c] at hx
      | some u => have := d.good.liftRound c; omega
    obtain ⟨p, -, -, a⟩ := slid_seed d side hl
    have L := (d.ok.shapes ρ).1
    simp only [LargeTables.Setting.Program.held, L.1, mem_univ, if_true]
    exact ((L.2 _).2 fun s => ⟨_, a s⟩).2 i
  | root l => simp [slid_root side, Ring.guarded]
  | iota l => simp [slid_iota side, Ring.guarded]
  | blind l => simp [slid_blind side, Ring.guarded]
  | _ => simp [LargeTables.Setting.Program.held, Ring.guarded]
variable (fits : Fit Pr.Checked Cᶜ y (through Cᶜ y))
include fits
theorem form_gap {φ : G.Form ρ} (hφ : ∀ t ∈ φ, t.In Pr.Checked) (s : G.σ) : slotsOf ρ (fun j => if j ∈ C' then 0 else
    Form.at φ (after Pr y e (early C C' Pr y e δ h) j) - Form.at φ (y j)) s = Form.at φ ((through Cᶜ y + slid Pr e D) s) - Form.at φ (through Cᶜ y s) :=
  slots_gap d side fits (F := Form.at φ) (fun a => a.form hφ) (fun j => by rw [side.after]) s
theorem rise_phi {x : G.Value ρ} {u} (hu : Pr.value ρ x = some u) :
    rise C C' Pr y e (early C C' Pr y e δ h) ρ u = phi Pr (through Cᶜ y + slid Pr e D) u - phi Pr (through Cᶜ y) u := by
  obtain ⟨-, -, -, -, rd, cv⟩ := d.good.values ρ x u hu
  have le := d.good.round_le u.wire
  simp only [phi, ← list_sub, rise]
  cases hh : u.how with
  | values l =>
    simp only [hh, LargeTables.Setting.Program.reads] at rd ⊢
    rw [sum_list]
    refine congrArg _ (List.map_congr_left fun t ht => ?_)
    rw [← mul_sub, ← Pi.sub_apply, ← map_sub, ← form_gap d side fits (φ := [t.2.2]) (by simpa using checked_of d.good (rd t ht) le), ← mul_sum,
      ← Finset.sum_apply, ← map_sum]
    refine congrArg (fun a => t.1 * (G.kind ρ).out a t.2.1.2) ?_
    symm
    refine (sum_subset (subset_univ Cᶜ) fun j _ c => by simp [d.sub (show j ∈ C by simpa using c)]).symm.trans (sum_congr rfl fun j _ => ?_)
    beta_reduce
    split_ifs with c
    · rw [side.after, side.zero j c, add_zero, sub_self]; rfl
    · rfl
  | elements l =>
    have cv := cv l hh
    simp only [LargeTables.Setting.Program.reads]
    clear rd hh
    induction l with
    | nil => simp
    | cons t l ih =>
      obtain ⟨φ, c⟩ := cv t (by simp)
      have a := form_gap d side fits (φ := φ) (fun t ht => checked_of d.good ((d.good.covers ρ _ _ φ c).2.2.2 t ht) le) t.2.1.1
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih fun t ht => cv t (by simp [ht]), c,
        Option.map_some, Option.getD_some, List.map_map, Function.comp_def, list_sub, out_form]
      congr 1
      rw [← mul_sub, ← Pi.sub_apply, ← map_sub, ← a]
      exact congrArg (fun q => t.1 * (G.kind ρ).out (slotsOf ρ q t.2.1.1) t.2.1.2)
        (funext fun j => by simp only [cover, c, Option.map_some, Option.getD_some])
end LargeTables.Engine.Swap
