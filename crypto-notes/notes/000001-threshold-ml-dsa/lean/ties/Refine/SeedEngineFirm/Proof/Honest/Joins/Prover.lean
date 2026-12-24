import Refine.SeedEngineFirm.Statement.HonestJoins
import Refine.SeedEngineFirm.Proof.Honest.Account.Own
/-! # A prover with rows that are zero refuses only in a level -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Joins
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book Six)
open Account
variable {α β : Type} {p : Abort → Prop}

/-- Each refusal of a step keeps p, from each place of its stream on if it reads one. -/
def Only (p : Abort → Prop) (x : Tried α) : Prop := ∀ e, x.run = some (.error e) → p e
def OnlyOn (p : Abort → Prop) (x : StateT ℕ Tried α) : Prop := ∀ k, Only p (x.run k)
theorem Only.bind {x : Tried α} {f : α → Tried β} (h : Only p x) (hf : ∀ a, x.run = some (.ok a) → Only p (f a)) : Only p (x >>= f) := fun e q => by
  rw [ExceptT.run_bind] at q
  rcases c : x.run with _ | a | a <;> rw [c] at q
  · cases q
  · cases q; exact h _ c
  · exact hf a c e q
theorem only_pure (a : α) : Only p (pure a) := nofun
theorem Only.map {x : Tried α} (f : α → β) (h : Only p x) : Only p (f <$> x) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ _ => only_pure _
theorem only_lift (o : Option α) : Only p (ExceptT.lift o) := by cases o <;> nofun
theorem only_fold {f : α → β → Tried α} {l : List β} (h : l ≠ [] → ∀ a b, Only p (f a b)) (a : α) : Only p (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact only_pure _
  | cons b l ih => exact (h nofun a b).bind fun a _ => ih (fun _ => h nofun) a
theorem OnlyOn.bind {x : StateT ℕ Tried α} {f : α → StateT ℕ Tried β} (h : OnlyOn p x) (hf : ∀ a, OnlyOn p (f a)) : OnlyOn p (x >>= f) :=
  fun k => (h k).bind fun a _ => hf a.1 a.2
theorem onlyOn_lifted {o : ℕ → Option α} {f : α → StateT ℕ Tried β} (hf : ∀ a, OnlyOn p (f a)) :
    OnlyOn p (do let z ← (o (← get) : Option _); f z) := fun k => by
  show Only p ((liftM (o k) >>= f : StateT ℕ Tried β).run k)
  cases o k
  exacts [nofun, hf _ k]
theorem only_turns {β γ : Type → Type} {f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → StateT ℕ Tried (γ R)}
    (hf : ∀ {R : Type} [CommRing R] (C : Checks R) i y, OnlyOn p (f C i y)) (x) : Only p ((inTurn f x).run' 0) :=
  Only.map _ (((hf _ _ _).bind fun _ => (hf _ _ _).bind fun _ => (hf _ _ _).bind fun _ => (hf _ _ _).bind fun _ =>
    (hf _ _ _).bind fun _ => (hf _ _ _).bind fun _ _ => only_pure _) 0)
theorem only_folded (h : p .Test) (s l kept g c) : Only p (folded s l kept g c) := only_turns (fun C i y => by
  split
  · refine onlyOn_lifted fun z => OnlyOn.bind (fun _ => nofun) fun _ => ?_
    split
    exacts [fun _ _ e => by cases e; exact h, fun _ => nofun]
  · exact fun _ => nofun) c
theorem only_deltas (s x shadow g f c) : Only p (deltas s x shadow g f c) := Only.map _ (only_turns (fun C i y => by
  split
  exacts [onlyOn_lifted fun z => OnlyOn.bind (fun _ => nofun) fun _ _ => nofun, fun _ => nofun]) c)

theorem prover_sends : ProverSends := fun aes k kid case own shadow s e ⟨o, cl, o', c', shape, zero⟩ a1 a2 a3 a4 a5 a6 a7 => by
  have same := same_of o o' cl c' shape
  have hs := shaped a1
  have test (h : List.range s.levels ≠ []) : (Abort.Test = .Test ∧ 0 < s.levels) := ⟨rfl, by simpa [Nat.pos_iff_ne_zero] using h⟩
  revert e
  show Only (fun e => e = .Test ∧ 0 < s.levels) _
  unfold proved
  rw [a1, Option.filter_some_pos (by exact decide_eq_true ⟨a2, a3, a4, a5, shape.1, a6, a7⟩)]
  refine Only.bind nofun ?_
  rintro _ ⟨⟩
  dsimp only
  rw [if_neg (not_not.2 zero)]
  refine (only_lift _).bind fun first _ => (only_fold (fun h _ _ => (only_folded (test h) _ _ _ _ _).bind fun _ _ => only_pure _) _).bind fun u h7 => ?_
  refine Only.bind ?_ fun _ _ => only_pure _
  have parts := sent_parts same o hs aes k own.j (statementOf kid case shadow)
  generalize maskOf aes k own.j (statementOf kid case shadow) s.asks = μ at *
  obtain ⟨S, z, s0, s1, s2, rfl⟩ := seq_ok (g := fun l u => coins (l < s.blocks[·]!.length) true (nextDigest u.2.1 (levelBytes s μ l u.1)))
    (F := fun l u z => (two (fun C i p z => if l < s.blocks[i]!.length then
      p.next C (s.blocks[i]!)[l]! false (C.values (vecsOf (valuesAt s l) u.1)[i]!) z else p) u.1 z,
      nextDigest u.2.1 (levelBytes s μ l u.1), u.2.2 ++ levelBytes s μ l u.1)) (fun u l => by rw [folded_eq, ← map_eq_pure_bind, Functor.map_map]; rfl) h7
  have back := parts_back (parts fun l => (S l).1) (by simp) []
  have out (n : ℕ) : (S n).2.2 = inputBytes (own.book.add shadow.book) μ ++ ((List.range n).map fun l => levelBytes s μ l (S l).1).flatten := by
    induction n with
    | zero => rw [s0]; exact (List.append_nil _).symm
    | succ n ih => rw [s1, List.range_succ, List.map_append, List.flatten_append, ← List.append_assoc, ← ih]; simp
  have all : (inputBytes (own.book.add shadow.book) μ :: (List.range (s.levels + 1)).map fun l => bytesOf (sentAt s μ l) (S l).1).flatten ++ [] =
      (S s.levels).2.2 ++ bytesOf (lastOf s) (S s.levels).1 := by
    rw [List.range_succ, List.map_append, List.map_congr_left fun l hl => sent_level (List.mem_range.1 hl) _, List.map_singleton, sent_last]
    simp only [out, List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil, List.append_assoc]
  show Only _ (tailOf kid case shadow s ((S s.levels).2.2 ++ bytesOf (lastOf s) (S s.levels).1))
  unfold tailOf
  dsimp only
  rw [← all, back.1, back.2.2]
  exact Only.bind nofun fun _ _ => (only_lift _).bind fun _ _ => (only_fold (fun h _ _ => only_folded (test h) _ _ _ _ _) _).bind fun _ _ =>
    (only_deltas _ _ _ _ _ _).bind fun _ _ => only_pure _

end Refine.SeedEngineFirm.Honest.Joins
