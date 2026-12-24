import Refine.Serac.Statement.Programs
import Refine.Serac.Proof.Tables
/-! # Scripts leave the wide panel as it is -/
noncomputable section
namespace Refine.Serac.Proof.Scripts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open Refine.NunatakCores (Build Build.call Build.act Build.look Build.times Build.source Build.given Build.open Build.product Build.turn word32 Serves preparing gates)
open Refine.NunatakCores (Gate.ready Gate.first Gate.shrink Gate.total)
variable {α β : Type}

def Same (x : Build α) : Prop := ∀ c a d, x c = ok (a, d) → d.wide = c.wide
theorem same_pure (a : α) : Same (pure a) := fun _ _ _ h => (pure_ok h).2 ▸ rfl
theorem Same.bind {x : Build α} {f : α → Build β} (h : Same x) (k : ∀ a, Same (f a)) : Same (x >>= f) := fun _ _ _ e => by
  obtain ⟨a, d, u, v⟩ := run_bind_ok e
  exact (k _ _ _ _ v).trans (h _ _ _ u)
theorem Same.map {x : Build α} (g : α → β) (h : Same x) : Same (g <$> x) := fun _ _ _ e => by
  obtain ⟨a, u, -⟩ := map_ok e
  exact h _ _ _ u
theorem same_item (l : List α) (i : ℕ) : Same (item l i) := fun _ _ _ h => (item_ok h).2 ▸ rfl
theorem same_call (f : Program → Result (α × Program)) : Same (Build.call f) := fun _ _ _ h => by
  obtain ⟨_, -, rfl⟩ := call_ok h; rfl
theorem same_act (f) : Same (Build.act f) := fun _ _ _ h => by obtain ⟨_, -, rfl⟩ := act_ok h; rfl
theorem same_look (f) : Same (Build.look f) := fun _ _ _ h => by obtain ⟨_, -, -, rfl⟩ := look_ok h; rfl
theorem Same.ite {p : Prop} [Decidable p] {x y : Build α} (a : Same x) (b : Same y) : Same (if p then x else y) := by split <;> assumption
theorem same_foldlM {l : List α} {f : β → α → Build β} (h : ∀ t a, Same (f t a)) (t : β) : Same (l.foldlM f t) := by
  induction l generalizing t with
  | nil => exact same_pure _
  | cons a l ih => rw [List.foldlM_cons]; exact (h t a).bind ih
theorem same_mapM {l : List α} {f : α → Build β} (h : ∀ a, Same (f a)) : Same (l.mapM f) := by
  induction l with
  | nil => exact same_pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => same_pure _
theorem same_forM {l : List α} {f : α → Build Unit} (h : ∀ a, Same (f a)) : Same (l.forM f) := fun _ _ _ e => by
  obtain ⟨out, u⟩ := forM_mapM e
  exact same_mapM h _ _ _ u
theorem same_gate {f : nunatak_cores.circuit.Builder → Result (α × Program)} {x : Build α}
    (h : ∀ c, x c = (do let (w, p) ← f c; ok (w, { c with program := p }))) : Same x := fun c _ _ e => by
  rw [h] at e
  obtain ⟨⟨w, p⟩, -, u⟩ := bind_ok e
  obtain ⟨-, rfl⟩ : w = _ ∧ { c with program := p } = _ := by simpa using u
  rfl
theorem same_xor (a b) : Same (Gate.xor gates a b) := same_gate fun _ => rfl
theorem same_and (a b) : Same (Gate.and gates a b) := same_gate fun _ => rfl
theorem same_flip (a b) : Same (Gate.flip gates a b) := same_gate fun _ => rfl
theorem same_keep (a b) : Same (Gate.keep gates a b) := same_gate fun _ => rfl
theorem same_sum (a b) : Same (fun c => sums.sum c a b) := same_gate fun _ => rfl
theorem same_ready (a) : Same (Gate.ready gates a) := fun c _ _ e => by
  obtain ⟨r, -, u⟩ := bind_ok e
  obtain ⟨-, rfl⟩ : r.val = _ ∧ c = _ := by simpa using u
  rfl
theorem same_first (l) : Same (Gate.first gates l) := (same_mapM same_ready).bind fun _ => (same_item _ _).bind fun _ => same_pure _
theorem same_shrink : ∀ n a b, Same (Gate.shrink gates n a b)
  | 0, _, _ => same_pure _
  | n + 1, _, _ => (same_pure _).ite <| (same_first _).bind fun _ => (same_first _).bind fun _ =>
    .ite ((same_keep _ _).bind fun _ => (same_xor _ _).bind fun _ => same_shrink n _ _)
      ((same_first _).bind fun _ => (same_xor _ _).bind fun _ => (same_xor _ _).bind fun _ => (same_keep _ _).bind fun _ =>
        (same_xor _ _).bind fun _ => same_shrink n _ _)
theorem same_total (l) : Same (Gate.total gates l) :=
  (same_item _ _).bind fun _ => same_foldlM (fun _ _ => (same_xor _ _).bind fun _ => same_pure _) _
theorem same_addFrom : ∀ rest column, Same (Gate.addFrom gates column rest)
  | [], _ => fun _ _ _ e => by simp [Gate.addFrom] at e
  | [_], _ => (same_total _).bind fun _ => .ite ((same_pure _).bind fun _ => (same_total _).bind fun _ => same_pure _)
      ((same_keep _ _).bind fun _ => (same_pure _).bind fun _ => (same_total _).bind fun _ => same_pure _)
  | _ :: more :: rest, _ => (same_shrink _ _ _).bind fun _ => (same_item _ _).bind fun _ =>
      (same_addFrom (more :: rest) _).bind fun _ => same_pure _
theorem same_products (l) : Same (Draw.products gates l) := (same_item _ _).bind fun _ => same_foldlM (fun _ _ =>
  ((same_item _ _).ite ((same_item _ _).bind fun _ => (same_item _ _).bind fun _ => same_keep _ _)).bind fun _ => same_pure _) _
theorem same_terms (a f l) : Same (Draw.terms sums a f l) := (same_pure _).ite ((same_sum _ _).map _)
theorem same_below (cells a l) : Same (Draw.below sums cells a l) := by
  refine (same_foldlM (fun t _ => ?_) _).bind fun _ => same_item _ _
  cases t with
  | none => exact (same_terms _ _ _).bind fun o => by cases o; exacts [same_pure _, (same_keep _ _).map _]
  | some x => exact (same_xor _ _).bind fun _ => (same_terms _ _ _).bind fun _ => (same_keep _ _).map _
theorem same_choice (cells a k l) : Same (Draw.choice sums cells a k l) :=
  same_mapM fun _ => (same_terms _ _ _).bind fun _ => (same_item _ _).bind fun _ => (same_terms _ _ _).bind fun _ => same_pure _
theorem same_draw (cells n a l) : Same (Draw.draw sums cells n a l) :=
  (same_products _).bind fun _ => (same_below _ _ _).bind fun _ => same_choice _ _ _ _
theorem same_coin (k l) : Same (Draw.coin sums k l) := (same_mapM fun _ => (same_draw _ _ _ _).bind fun _ => same_mapM fun _ => same_keep _ _).bind
  fun _ => (same_below _ _ _).bind fun _ => (same_mapM fun _ => same_keep _ _).bind fun _ => same_pure _
theorem same_cells (e b E) : Same (Draw.cells sums e b E) :=
  (same_item _ _).bind fun _ => (same_item _ _).bind fun _ => (same_flip _ _).bind fun _ => (same_item _ _).bind fun _ =>
  (same_item _ _).bind fun _ => (same_item _ _).bind fun _ => (same_and _ _).bind fun _ => (same_foldlM (fun _ _ =>
    (same_item _ _).bind fun _ => (same_xor _ _).bind fun _ => (same_item _ _).bind fun _ => (same_flip _ _).bind fun _ =>
    (same_item _ _).bind fun _ => (Same.ite ((same_item _ _).bind fun _ => (same_item _ _).bind fun _ => (same_and _ _).bind fun _ => same_keep _ _)
      (same_pure _)).bind fun _ => same_pure _) _).bind fun _ => (same_addFrom _ _).bind fun _ => same_products _
theorem same_times (n) {x : Build α} (h : Same x) : Same (Build.times n x) := same_mapM fun _ => h
theorem same_square (A n l) : Same (square A n l) := (same_call _).bind fun _ => (same_call _).bind fun _ => same_pure _
theorem copies : ∀ x, (Draw.gates sums).coremarkerCopyInst.cloneInst.clone x = .ok x := fun _ => rfl

end Refine.Serac.Proof.Scripts
