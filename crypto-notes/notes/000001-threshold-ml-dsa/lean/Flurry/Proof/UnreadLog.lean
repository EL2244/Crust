import Flurry.Proof.UnreadStep
import Common.Prog
import Common.MLDSA
import Common.Oracle
import Common.Basic
import Common.Laws
/-! # A request adds at most 2 N + 8 entries to the log -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

/-- On every path the act adds at most n entries to the log. -/
def Adds (n : ℕ) (α : Type) (p : MidAct G α) : Prop :=
  ∀ l, ALeaves (fun K => K.log.length ≤ l) p fun _ K => K.log.length ≤ l + n
theorem graded_adds : Graded (Adds (G := G)) :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ a b h h' l => (h l).bind (fun x => by simpa [add_assoc] using h' x (l + a))
    fun _ h => by omega, fun _ _ _ _ h e l => (h l).conseq (fun _ h => h) fun _ _ h => by omega⟩
theorem Adds.up (p : Prog _ (Plain G) α) : Adds 0 α (up p) := fun _ => .up p fun _ _ h => h
theorem Adds.get : Adds (G := G) 0 _ get := fun _ => .get fun _ h => h
theorem Adds.modify {n : ℕ} (e : Mid G → Mid G) (h : ∀ K, (e K).log.length ≤ K.log.length + n) : Adds n _ (modify e) :=
  fun _ => .modify e fun K hK => (h K).trans (by omega)
theorem Adds.then {p : MidAct G α} {f : α → MidAct G β} (h : Adds 0 α p) (h' : ∀ a, Adds 0 β (f a)) : Adds 0 β (p >>= f) :=
  graded_adds.front h h'
theorem Adds.rows {f : Fin G.N → MidAct G α} (h : ∀ j, Adds 0 α (f j)) : Adds 0 _ (each G.N f) := graded_adds.each (k := 0) h
theorem Adds.byPair (m : Mem G) (i j x) : Adds 0 _ (byPair m i j x) := .up _
theorem Adds.pick (c : Prop) [Decidable c] {p p' : MidAct G α} (h : Adds 0 α p) (h' : Adds 0 α p') :
    Adds 0 α (if c then p else p') := Graded.ite c h h'
theorem Adds.baseOf (m : Mem G) (k w sum) : Adds 0 _ (baseOf m k w sum) :=
  .then (.rows fun _ => .pick _ (.byPair _ _ _ _) (graded_adds.pure _)) fun _ => graded_adds.pure _
theorem Adds.shutLate (m : Mem G) (x v) : Adds 0 _ (shutLate m x v) :=
  .then (.up _) fun _ => .then (.modify _ fun _ => le_rfl) fun _ => graded_adds.pure _
theorem Adds.settle (mine last) (m : Mem G) (k a ct c β) : Adds 0 _ (settle mine last m k a ct c β) := by
  refine .then (.rows fun _ => .pick _ (.byPair _ _ _ _) (graded_adds.pure _)) fun v => .then (graded_adds.map (.up _) _) fun r => ?_
  intro l K hK
  rw [act_run_bind, get_run, pure_bind]
  dsimp only
  rw [act_run_ite]
  split_ifs
  · exact hK
  · rw [act_run_bind, up_run, bind_map_left]
    exact leaves_bind' (leaves_true' _) fun _ _ => hK

theorem parts_opened (A : Mat) (w : Prop) (m : Mem G) : Parts Adds (opened A w) ⟨1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0⟩ m where
  h x := ⟨fun l K hK => leaves_map' _ fun v => by
      cases mark x v
      · exact hK.trans (Nat.le_add_right ..)
      · exact Nat.succ_le_succ hK,
    fun l K hK => by rw [act_act_run, Functor.map_map]; exact leaves_map' _ fun _ => hK.trans (Nat.le_add_right ..)⟩
  f y := ⟨fun l K hK => by rw [lift_run, Code.callH, Functor.map_map]; exact leaves_map' _ fun _ => Nat.succ_le_succ hK,
    fun l K hK => by rw [act_act_run, Functor.map_map]; exact leaves_map' _ fun _ => hK.trans (Nat.le_add_right ..)⟩
  offer grp i := .then (.up _) fun _ => .then (.shutLate _ _ _) fun _ => .then
    (.then (.rows fun _ => .pick _ (.byPair _ _ _ _) (.up _)) fun _ => .then (.modify _ fun _ => le_rfl) fun _ => graded_adds.pure _)
    fun _ => graded_adds.pure _
  «open» o k := graded_adds.front (.up _) fun _ => graded_adds.back (.modify _ fun _ => le_rfl) _
  keep κ k r w sum := .then (.baseOf _ _ _ _) fun _ => .then (.modify _ fun _ => le_rfl) fun _ => .byPair _ _ _ _
  enter κ k r w sum v := .then (.baseOf _ _ _ _) fun _ => .then .get fun _ => .then (.byPair _ _ _ _) fun _ =>
    .then (graded_adds.need _ _) fun _ => .then (.modify _ fun _ => le_rfl) fun _ => .up _
  commit k := .then (.up _) fun _ => .shutLate _ _ _
  reveal τ k a ct := graded_adds.front (.up _) fun _ => graded_adds.back (.modify _ fun _ => le_rfl) _
  answer τ k a ct w e β := .settle _ _ _ _ _ _ _ _
  give k j x := .byPair _ _ _ _
  take k j x tag := .then (.byPair _ _ _ _) fun _ => graded_adds.pure _

theorem log_step (A : Mat) (w : Prop) (rho : Rho) (x : Call G) (s : Mem G × Mid G) :
    Leaves (fun r => r.2.2.log.length ≤ s.2.log.length + (2 * G.N + 8)) ((step (guard (opened A w)) rho A x).run s) := by
  rw [show s = (s.1, s.2) from rfl, step_run]
  refine leaves_bind' (graded_adds.inner ((parts_opened A w s.1).guard graded_adds) rho A x _ s.2 le_rfl) fun r h => ?_
  refine h.trans (Nat.add_le_add_left ?_ _)
  cases x <;> simp only [Costs.step] <;> omega
end Flurry
