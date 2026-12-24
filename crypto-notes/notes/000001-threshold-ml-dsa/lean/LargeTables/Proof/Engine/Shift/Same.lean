import LargeTables.Proof.Engine.Shift.Pads
import LargeTables.Proof.Engine.Move.Affine

/-! What reads which wires, and the change of points. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped TensorProduct
namespace Setting
variable {G : Setting} {ρ : G.Rg}
/-- The points agree on U. -/
def On (U : G.Among) (y y' : G.Pts) : Prop := ∀ ρ x, U ρ x → y ρ x = y' ρ x
namespace Program
variable {P : G.Program} {y y' y'' : G.Pts}
theorem Same.refl (y : G.Pts) : P.Same y y := fun _ _ _ => rfl
theorem Same.symm (h : P.Same y y') : P.Same y' y := fun ρ x u => (h ρ x u).symm
theorem Same.trans (h : P.Same y y') (h' : P.Same y' y'') : P.Same y y'' := fun ρ x u => (h ρ x u).trans (h' ρ x u)
theorem Same.add (h : P.Same y y') {d d' : G.Pts} (h' : P.Same d d') : P.Same (y + d) (y' + d') := fun ρ x u => by
  simp only [Pi.add_apply, h ρ x u, h' ρ x u]
theorem used_of_stands {r : ℕ} {x : G.Held ρ} (h : P.Stands r ρ x) : P.Used x := by cases x <;> first | trivial | exact h.1
theorem used_of_slice {x : G.Held ρ} (h : P.slice x ≠ 0) : P.Used x := by cases x <;> first | trivial | exact h
theorem Good.stands_of_used (g : P.Good) {x : G.Held ρ} (h : P.Used x) : P.Stands P.depth ρ x := by
  cases x <;> first | exact g.round_le _ | exact g.stands h
theorem Same.stands (h : P.Same y y') (r : ℕ) : On (P.Stands r) y y' := fun ρ x u => h ρ x (used_of_stands u)
theorem Same.checked (h : P.Same y y') : On P.Checked y y' := fun ρ x u => h ρ x (used_of_stands u.1)

section Check
variable (g : P.Good) (h : On P.Checked y y')
include g h
theorem row_congr (z : G.Row ρ) : P.row y z = P.row y' z := by
  rw [row_eq, row_eq]
  exact List.map_congr_left fun e he => by simp only [Symbol.at, (g.rowsIn.low z e he).1.congr h, (g.rowsIn.low z e he).2.congr h]
variable (hρ : ρ ∈ P.rings)
include hρ
theorem wire_congr {x : G.Held ρ} (hx : P.slice x ≠ 0) (hf : ∀ t, x ≠ .form t) : y ρ x = y' ρ x := h ρ x (checked g hx hf)
theorem first_congr (c : G.Coins) : P.first ρ y c = P.first ρ y' c := by
  have a (t) : y ρ (.x₀ t) = y' ρ (.x₀ t) := wire_congr g h hρ (by simp [slice, hρ]) nofun
  have b (t) : y ρ (.y₀ t) = y' ρ (.y₀ t) := wire_congr g h hρ (by simp [slice, hρ]) nofun
  simp only [first, row_congr g h, a, b]
theorem mask_congr {i : ℕ} {m : Fin 14} (hm : m.val < 2 * (P.blocks ρ).getD i 0 - 2) : mask ρ y i m = mask ρ y' i m := by
  unfold mask; split_ifs
  exacts [congrArg _ (funext fun t => wire_congr g h hρ (by simp only [slice]; rw [if_pos ⟨hρ, m, hm, rfl⟩]; exact one_ne_zero) nofun), rfl]
theorem folded_congr (v : G.Seen) {i : ℕ} (hi : i ≤ (P.blocks ρ).length) : P.folded ρ y v i = P.folded ρ y' v i := by
  induction i with
  | zero => exact first_congr g h hρ _
  | succ i ih =>
    simp only [folded, ih (by omega)]
    congr 1; funext s; congr 1
    exact sum_congr rfl fun m hm => by rw [mask_congr g h hρ (mem_filter.1 hm).2]
theorem final_congr (v : G.Seen) : P.final ρ y v = P.final ρ y' v := folded_congr g h hρ v le_rfl
omit hρ
theorem levelTerm_congr (j : G.H) (v : G.Seen) (i : ℕ) (ρ : G.Rg) (m : Fin 14) : P.levelTerm j y v i ρ m = P.levelTerm j y' v i ρ m := by
  simp only [levelTerm]; split_ifs with c
  · have hi : i < (P.blocks ρ).length := by
      by_contra n; have := c.2; rw [List.getD_eq_default _ _ (not_lt.1 n)] at this; omega
    rw [folded_congr g h c.1 v hi.le, mask_congr g h c.1 c.2]
  · rfl
theorem lastPoint_congr : P.lastPoint y = P.lastPoint y' := by
  funext ρ; simp only [lastPoint]; split_ifs with c
  exacts [congrArg _ (funext fun t => wire_congr g h c (by simp [slice, c]) nofun), rfl]
theorem blindTerm_congr (hρ : ρ ∈ P.rings) (j : G.H) (v : G.Seen) (o) : P.blindTerm j y v o ρ = P.blindTerm j y' v o ρ := by
  have b (t) : y ρ (.blind t) = y' ρ (.blind t) := wire_congr g h hρ (by simp [slice, hρ]) nofun
  simp only [blindTerm, final_congr g h hρ, lastPoint_congr g h, b]
theorem openTerm_congr (v : G.Seen) {d d' : G.Drafts} (hd : ∀ ρ ∈ P.rings, ∀ t, d.2.1 ρ (.opened t) = d'.2.1 ρ (.opened t)) :
    P.openTerm y v d = P.openTerm y' v d' := by
  funext ρ; simp only [openTerm]; split_ifs with c
  exacts [by simp only [final_congr g h c, hd ρ c], rfl]
end Check
theorem formPoint_congr (h : ∀ ρ x, P.slice x ≠ 0 → y ρ x = y' ρ x) (j : G.H) (c : G.Coins) : P.formPoint j y c = P.formPoint j y' c := by
  funext ρ; simp only [formPoint]; split_ifs with e
  · congr 1
    exacts [congrArg _ (funext fun t => h ρ _ (by simp [slice, e])), sum_congr rfl fun x hx => by rw [h ρ x.1 (mem_filter.1 hx).2.1]]
  · rfl
theorem Same.formPoint (h : P.Same y y') (j : G.H) (c : G.Coins) : P.formPoint j y c = P.formPoint j y' c :=
  formPoint_congr (fun ρ x u => h ρ x (used_of_slice u)) j c
theorem formPoint_add (j : G.H) (y d : G.Pts) (c : G.Coins) : P.formPoint j (y + d) c = P.formPoint j y c + P.formPoint j d c := by
  funext ρ; simp only [formPoint, Pi.add_apply]; split_ifs
  · simp only [Kind.glue_add, mul_add, add_smul, sum_add_distrib]; abel
  · simp
theorem lastPoint_add (y d : G.Pts) : P.lastPoint (y + d) = P.lastPoint y + P.lastPoint d := by
  funext ρ; simp only [lastPoint, Pi.add_apply]; split_ifs <;> simp [Kind.glue_add]
theorem formPoint_zero (j : G.H) (c : G.Coins) : P.formPoint j 0 c = 0 := by simpa using formPoint_add (P := P) j 0 0 c

/-! ## The places of a round read wires of earlier rounds -/
section Places
variable (g : P.Good) {r : ℕ} (h : On (P.Stands (r - 1)) y y') {d d' : G.Drafts} (hd : P.Agree d d')
include g h hd
theorem veiled_congr : P.veiled d y r = P.veiled d' y' r := by
  funext ρ t; simp only [veiled]
  rcases e : P.cover ρ t with _ | ⟨r', φ⟩
  · rfl
  · simp only [Option.map_some, Option.getD_some]; split_ifs with c
    · subst c
      rw [Form.at_congr (fun a ha => ((g.covers ρ t _ φ e).2.2.2 a ha).in' (by omega)) h, (hd ρ).2.1 (.prog t) (by simp [Veils, e])]
    · rfl
theorem valued_congr (j : G.H) : P.valued j d y r = P.valued j d' y' r := by
  funext ρ v; simp only [valued]
  rcases e : P.value ρ v with _ | u
  · rfl
  · obtain ⟨k, -, -, -, rd, -⟩ := g.values ρ v u e
    simp only [Option.bind_some]
    cases w : u.how with
    | elements l => rfl
    | values l =>
      simp only; split_ifs with c
      · have two := (g.wires ρ u.wire).2.2; rw [k] at two
        rw [(hd ρ).1 (.prog u.wire) ⟨by simp only [slice, k]; omega, nofun, nofun⟩, List.map_congr_left fun t ht => by
          rw [Form.at_congr (φ := [t.2.2]) (fun a ha => by
            cases List.mem_singleton.1 ha; exact (rd t (by rw [w]; exact ht)).in' (by omega)) h]]
      · rfl
theorem lifted_congr : P.lifted d y r = P.lifted d' y' r := by
  funext ρ l; simp only [lifted]
  rcases e : P.lift ρ l with _ | u
  · rfl
  · simp only [Option.map_some, Option.getD_some]; split_ifs with c
    · have a := g.liftRound e
      rw [h ρ (.seed l) ⟨by simp [slice, e], by simp only [slice, e, Option.isSome_some, if_true]; omega⟩,
        (hd ρ).2.1 (.square l) (by simp only [Veils]; omega)]
      congr 1
      rcases f : u.form with _ | φ
      · rfl
      · simp only [Option.map_some, Option.getD_some]
        rw [Form.at_congr (fun a ha => ((g.lifts ρ l u e).2.2.2.2.2.2 φ f a ha).in' (by omega)) h, (hd ρ).2.2 l (by simp [Formed, e, f])]
    · rfl
end Places
theorem Agree.refl (d : G.Drafts) : P.Agree d d := fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Agree.symm {d d' : G.Drafts} (h : P.Agree d d') : P.Agree d' d :=
  fun ρ => ⟨fun x u => ((h ρ).1 x u).symm, fun x u => ((h ρ).2.1 x u).symm, fun x u => ((h ρ).2.2 x u).symm⟩
theorem Agree.add_left {d d' : G.Drafts} (h : P.Agree d d') (c : G.Drafts) : P.Agree (c + d) (c + d') := fun ρ =>
  ⟨fun x u => congrArg (c.1 ρ x + ·) ((h ρ).1 x u), fun x u => congrArg (c.2.1 ρ x + ·) ((h ρ).2.1 x u), fun x u => congrArg (c.2.2 ρ x + ·) ((h ρ).2.2 x u)⟩

/-! ## The change of points -/
theorem cast_add (h : G.bit = ρ) (a b : G.P G.bit) : (h ▸ (a + b) : G.P ρ) = (h ▸ a : G.P ρ) + (h ▸ b : G.P ρ) := by subst h; rfl
theorem cast_zero (h : G.bit = ρ) : (h ▸ (0 : G.P G.bit) : G.P ρ) = 0 := by subst h; rfl
theorem points_add (j : G.H) (d D : G.Drafts) (a e : Givens G) (sl : G.Pts) : P.points j (d + D) (a + e) sl = P.points j d a sl + P.moved D e := by
  funext ρ x
  cases x with
  | prog x =>
    simp only [points, moved, Pi.add_apply]
    cases P.role ρ x with
    | parity ρ' l h => simp only [Prod.fst_add, Pi.add_apply]; rw [← cast_add, ← map_add]; congr 2; ring
    | _ => simp only [Prod.fst_add, Pi.add_apply] <;> ring
  | _ => simp only [points, moved, Pi.add_apply, Prod.fst_add] <;> ring
theorem moved_zero : P.moved 0 0 = 0 := by
  funext ρ x
  cases x with
  | prog x =>
    simp only [moved]
    cases P.role ρ x with
    | parity ρ' l h => simp only [Prod.fst_zero, Pi.zero_apply, map_zero, cast_zero]
    | _ => rfl
  | _ => rfl
theorem moved_agree (g : P.Good) {D D' : G.Drafts} (h : P.Agree D D') (e : Givens G) : P.Same (P.moved D e) (P.moved D' e) := by
  intro ρ x u
  cases x with
  | prog x =>
    have w := (g.wires ρ x).2.2
    have k (s : P.slice (.prog x) ≠ 0) := (h ρ).1 (.prog x) ⟨s, nofun, nofun⟩
    simp only [moved, slice] at k ⊢
    cases r : P.role ρ x with
    | parity ρ' l e' => rw [r] at w; simp only; rw [(h ρ').1 (.seed l) ⟨by simp [slice, isSome_of_liftRound w.2], nofun, nofun⟩]
    | drawn | chosen => rw [r] at k; exact k one_ne_zero
    | kept n => rw [r] at k w; exact k (by have := w.1; simp only; omega)
    | _ => rfl
  | root | iota => rfl
  | _ => exact (h ρ).1 _ ⟨u, nofun, nofun⟩
/-- The change of points reads D on the wires of the program and on seeds, and else on the wire itself. -/
theorem moved_congr {D D' : G.Drafts} (e : Givens G) (hp : ∀ ρ x, D.1 ρ (.prog x) = D'.1 ρ (.prog x)) (hs : ∀ ρ l, D.1 ρ (.seed l) = D'.1 ρ (.seed l))
    {x : G.Held ρ} (hx : D.1 ρ x = D'.1 ρ x) : P.moved D e ρ x = P.moved D' e ρ x := by
  cases x with
  | prog x => simp only [moved, hp, hs]
  | root | iota => rfl
  | _ => exact hx
end Program
end Setting
end LargeTables
