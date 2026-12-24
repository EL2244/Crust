import Rime.Mldsa87.Proof.HashBytes.WidePlan
import Rime.Mldsa87.Proof.KeyGeneration.CountGame
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Wide.Slot
open Classical Function Shared.Games Common Rime.Mldsa87.Keygen
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {β Z : Type} {V : Z → Type}
def isA : Ora T → Bool | .a _ => true | _ => false
def sortedB (L : ℕ) : (z : Whole.Hash) → Prog (Key ⊕ Whole.Hash) (Apart (Whole.Hash.Ans L)) (z.Ans L)
  | .a rho => .ask (.inl rho) .ret | .o y => .ask (.inr (.o y)) .ret
theorem back (p : Prog Z V β) : raise (lower p) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem few_first (c) : Law.Calls isA (raise ((game T c).first ())) (work G w) := by
  refine (back _).symm ▸ Cost.any (Cost.le (cost_bind (cost_sample _) fun x => cost_bind (cost_each fun i =>
    cost_ite (show Cost (H (T := T) (.identity (x i))).run 1 from cost_H _) (cost_pure _)) fun _ => cost_pure _) ?_) _
  have := n_le (G := G); simp only [work, Nat.max_zero]; nlinarith
theorem few_host (fit : Fit T C' ld w) (x s) : Law.Calls isA (answer (T := T) x s) (work G w) :=
  ((cost_answer fit x s).le (by simp only [work]; omega)).any _
theorem via_fips (q : Prog Bytes (fun _ => Out) β) : Law.Calls (isA (T := T)) (q.via fun y => (call (Ora.f y) : X T Out)) 0 := by
  induction q with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask y k ih => exact ⟨le_rfl, fun o => ih o⟩
theorem few_last {l : Whole.Last T} (e : Whole.Ending l) (f s) : Law.Calls isA (raise (l f s)) (work G w) := by
  obtain ⟨v, hl, -, -⟩ := e
  rw [hl]
  unfold Whole.found
  cases s.description with
  | none => exact calls_le (m := 0) (calls_pure _) (fun o => by cases o with | none => trivial | some g => exact via_fips _) (Nat.zero_le _)
  | some p =>
    have := n_le (G := G)
    refine calls_le (m := 0) (Cost.any (cost_check p f.recoveryData) _) (fun g => ?_) (by simp only [work]; nlinarith)
    cases g with
    | none => trivial
    | some g => exact via_fips _
theorem leftB (C : Whole.Coding T) {p : X T β} {n : ℕ} (h : Law.Calls isA p n) :
    Law.Calls Sum.isLeft ((p.via C.text).via (sortedB C.L)) n := by
  rw [via_via]
  exact one_mul n ▸ calls_via h fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem slotting (tl : Tools) : Slotting := fun G T C' ld w l fit e C whole => by
  refine ⟨sortedB C.L, fun | .o _ => inferInstanceAs (Countable (B C.L)) | .a _ => inferInstanceAs (Countable Mat),
      ⟨(⟨0, fun _ => none, none, [], [], [], fun _ => T.empty, []⟩ : State T)⟩, fun z => by cases z <;> exact (bind_pure _).symm,
      fun β p => ?_, fun rho s => ⟨id, rfl, fun _ => rfl⟩, fun c s k h => ?_, (back _).symm ▸ leftB C (few_first .weak),
      fun c s h => ?_, fun a s => (back _).symm ▸ leftB C (few_last e a s)⟩
  · let e : Whole.Hash → Key ⊕ Whole.Hash := fun | .a rho => .inl rho | z => .inr z
    let m : (z : Whole.Hash) → Apart (Whole.Hash.Ans C.L) (e z) → z.Ans C.L := fun | .a _ => id | .o _ => id
    refine Eq.trans ?_ (tl.tables.1 _ _ β _ (Apart (Whole.Hash.Ans C.L)) (Whole.Hash.law C.L)
      (laws (fun _ => unif Mat) (Whole.Hash.law C.L)) e m p
      (fun a b h => by cases a <;> cases b <;> simp_all [e]) fun z => by cases z <;> exact PMF.map_id _)
    congr 2; funext z; cases z <;> rfl
  · rcases c with (y | rho) | _
    · exact ⟨.o y, Whole.shown C whole y, rfl⟩
    · exact (k rho rfl).elim
    · cases h
  · rcases c with z | ⟨x, k⟩
    · exact (h rfl).elim
    · exact (back _).symm ▸ leftB C (few_host fit x s)
end Rime.Mldsa87.Wide.Slot
