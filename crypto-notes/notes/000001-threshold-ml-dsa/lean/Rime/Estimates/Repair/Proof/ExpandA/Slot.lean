import Rime.Estimates.Proof.ExpandA.Slot
import Rime.Estimates.Repair.Proof.ExpandA.Plan
import Rime.Estimates.Repair.Proof.MoveSeedCount
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Wide.Slot
open Rime.Estimates.Wide Rime.Estimates.Wide.Slot
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen hiding work cost_answer game_last cost_ending ending
open Rime.Estimates.Repair.Keygen (work)
open Rime.Estimates.Repair.Still.Keygen (Fit)
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {β Z : Type}
def isA : Ora T → Bool | .a _ => true | _ => false
def sorted : (z : Ora T) → Prog (Key ⊕ Ora T) (Apart Ora.Ans) z.Ans | .a rho => .ask (.inl rho) .ret | z => .ask (.inr z) .ret
export Rime.Estimates.Wide.Slot (sortedB back)
theorem work_big (G : Setting) (w : ℕ) : 600 * (G.width + 1) ^ 2 + 24 * w ≤ work G w := by
  simp only [work, Still.Keygen.work]
  generalize G.n * (G.n + 1) = Q
  have h1 : 8 * w ≤ (2 * Q + 8) * (Q + w) := Nat.le_trans (by omega : 8 * w ≤ 8 * (Q + w)) (Nat.mul_le_mul_right _ (by omega))
  linarith
theorem few_first (c) : Law.Calls isA (raise ((Repair.game T c).first ())) (work G w) := by
  refine (back _).symm ▸ Cost.any (Cost.le (cost_bind (cost_sample _) fun x => cost_bind (cost_sample _) fun _ => cost_bind (cost_each fun i =>
    cost_ite (show Cost (H (T := T) (.identity (x i))).run 1 from cost_H _) (cost_pure _)) fun _ => cost_pure _) ?_) _
  have := n_le (G := G); have := work_big G w; have hs : G.width + 1 ≤ (G.width + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  simp only [Nat.max_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero]; linarith
theorem few_host (fit : Fit T C' ld w) (x s) : Law.Calls isA (answer (T := T) x s) (work G w) :=
  ((Moves.Seed.cost_answer fit x s).le (by have := work_big G w; have hs : G.width + 1 ≤ (G.width + 1) ^ 2 := Nat.le_self_pow (by norm_num) _; have := n_le (G := G); linarith)).any _
theorem none_heads (l : List Bytes) : Law.Calls (isA (T := T)) (Recorded.heads (fun y => (call (Ora.f y) : X T _)) l) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨le_rfl, fun o => calls_add (m := 0) (f := fun r => pure ((x, take 48 o) :: r)) ih fun _ => trivial⟩
theorem few_last {l : Whole.Last T} (e : Whole.Ending l) (f s) : Law.Calls isA (raise (l f s)) (work G w) := by
  rcases e with ⟨c, rfl⟩ | ⟨E, rfl⟩
  · rw [Moves.Seed.game_last, back]; exact ((Moves.Seed.cost_ending c f s).le (by have := work_big G w; have hs : G.width + 1 ≤ (G.width + 1) ^ 2 := Nat.le_self_pow (by norm_num) _; have := n_le (G := G); linarith)).any _
  · refine (back _).symm ▸ ?_
    cases s.description with
    | none => trivial
    | some p =>
      refine calls_le (m := 7) (Cost.any (cost_check p f.recoveryData) _) (fun g => ?_) (by have := work_big G w; have hs : G.width + 1 ≤ (G.width + 1) ^ 2 := Nat.le_self_pow (by norm_num) _; have := n_le (G := G); linarith)
      cases g with
      | none => trivial
      | some g => exact calls_add (m := 0) (Cost.any (cost_pointOf (fun _ => cost_call _) ..) _) fun _ =>
          calls_add (m := 0) (none_heads _) fun _ => trivial
theorem left {p : X T β} {n : ℕ} (h : Law.Calls isA p n) : Law.Calls Sum.isLeft (p.via sorted) n :=
  one_mul n ▸ calls_via h fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem leftB (C : Whole.Coding T) {p : X T β} {n : ℕ} (h : Law.Calls isA p n) :
    Law.Calls Sum.isLeft ((p.via C.text).via (sortedB C.L)) n := by
  rw [via_via]
  exact one_mul n ▸ calls_via h fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem slotting (tl : Tools) : Slotting := fun G T C' ld w l fit e => by
  refine ⟨⟨sorted, fun z => ?_, ⟨(⟨0, fun _ => none, none, [], [], [], fun _ => T.empty, [], 0, [], [], [], [], 0⟩ : State T)⟩, fun z => by cases z <;> exact (bind_pure _).symm,
      fun β p => ?_, fun rho s => ⟨id, rfl, fun _ => rfl⟩, fun c s k h => ?_, left (few_first .weak),
      fun c s _ => left ((back _).symm ▸ few_host fit c s), fun a s => left (few_last e a s)⟩,
    fun C => ⟨sortedB C.L, fun | .o _ => inferInstanceAs (Countable (B C.L)) | .a _ => inferInstanceAs (Countable Mat),
      ⟨(⟨0, fun _ => none, none, [], [], [], fun _ => T.empty, [], 0, [], [], [], [], 0⟩ : State T)⟩, fun z => by cases z <;> exact (bind_pure _).symm,
      fun β p => ?_, fun rho s => ⟨id, rfl, fun _ => rfl⟩, fun c s k h => ?_, (back _).symm ▸ leftB C (few_first .weak),
      fun c s h => ?_, fun a s => (back _).symm ▸ leftB C (few_last e a s)⟩⟩
  · change Countable (Ora.Ans z)
    rcases z with x | _ | x | _
    · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
    all_goals first | exact fit.count x | infer_instance
  · let e : Ora T → Key ⊕ Ora T := fun | .a rho => .inl rho | z => .inr z
    let m : (z : Ora T) → Apart Ora.Ans (e z) → z.Ans := fun | .a _ => id | .h _ => id | .s _ => id | .f _ => id
    refine Eq.trans ?_ (tl.tables.1 _ _ β Ora.Ans (Apart Ora.Ans) Ora.law (laws (fun _ => unif Mat) Ora.law) e m p
      (fun a b h => by cases a <;> cases b <;> simp_all [e]) fun z => by cases z <;> exact PMF.map_id _)
    congr 2; funext z; cases z <;> rfl
  · cases c with
    | ora z => cases z with
      | a rho => exact (k rho rfl).elim
      | h x => exact ⟨.h x, id, rfl⟩
      | s x => exact ⟨.s x, id, rfl⟩
      | f x => exact ⟨.f x, id, rfl⟩
    | _ => cases h
  · let e : Whole.Hash → Key ⊕ Whole.Hash := fun | .a rho => .inl rho | z => .inr z
    let m : (z : Whole.Hash) → Apart (Whole.Hash.Ans C.L) (e z) → z.Ans C.L := fun | .a _ => id | .o _ => id
    refine Eq.trans ?_ (tl.tables.1 _ _ β _ (Apart (Whole.Hash.Ans C.L)) (Whole.Hash.law C.L)
      (laws (fun _ => unif Mat) (Whole.Hash.law C.L)) e m p
      (fun a b h => by cases a <;> cases b <;> simp_all [e]) fun z => by cases z <;> exact PMF.map_id _)
    congr 2; funext z; cases z <;> rfl
  · rcases c with (y | rho) | _
    · exact ⟨.o y, Whole.shown C false y, rfl⟩
    · exact (k rho rfl).elim
    · cases h
  · rcases c with z | ⟨x, k⟩
    · exact (h rfl).elim
    · exact (back _).symm ▸ leftB C (few_host fit x s)
end Rime.Estimates.Repair.Wide.Slot
