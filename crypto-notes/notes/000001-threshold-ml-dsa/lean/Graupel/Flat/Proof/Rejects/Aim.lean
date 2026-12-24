import Graupel.Flat.Proof.Rejects.Via
import Graupel.Proof.SignCoreAim
/-! # Flat Graupel: early attempts as a caller of the game on attempts -/
noncomputable section
namespace Graupel.Flat.Signer.Rejecting
open Classical Function Common Common.Hop Graupel.Proof Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Cover Yields drawing ballsOf pick_ok values)
open Graupel.Rejection (Answer Request attemptsHost idealBlock WideEnough)
open Graupel.Proof.Hops.Core (avg_bind')
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood
variable {Q β : Type} {R : Q → Type} (C : Caps) (a : Answer) (G : Given)

instance countable : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance
abbrev Below := List PlainBlock × List (ℕ × Fin 7)
/-- The replies of the game on attempts. -/
def answers (x : Rejection.Call) (s : Below) : PMF (x.Reply × Below) :=
  fixed (fun _ => ()) (attemptsHost C.blocks C.tries a x s)
theorem answers_new (nb s) : answers C a (.inl nb) s = if s.1.length + nb < C.blocks then
    (each (nb + 1) fun _ => idealBlock).map fun b => ((), s.1 ++ List.ofFn b, s.2) else pure ((), s) := by
  simp only [answers, attemptsHost]; split_ifs <;> rfl
theorem answers_aim {x : Request} {s : Below} {b} (h : s.1[x.no]? = some b)
    (ok : (x.no, x.k) ∉ s.2 ∧ s.2.length < C.tries ∧ GoodChallenge x.c ∧ WideEnough x.dev) : answers C a (.inr x) s =
    (a b x.k x.c x.dev x.u).map fun v => (some v, s.1, (x.no, x.k) :: s.2) := by
  simp only [answers, attemptsHost, h, if_pos ok]; rfl
/-- The early steps, where the game below keeps the blocks and answers each attempt with a pick. -/
def aiming : Code (Two Rejection.Call.Reply Inner.Ans) Inner.Ans Unit (Fin 8) (Fin 8 → Seed) Try Cover :=
  soon C G (fun z => call (Sum.inr z))
    (fun nb n s => if n + nb < C.blocks then .draw (unif (Fin 8 → Seed)) fun ids =>
      .ask (.inl (.inl nb)) fun _ => .ret (some (ids, List.replicate (nb + 1) (), s)) else pure none)
    fun x _ c u => .ask (.inl (.inr ⟨x.no, x.k, c, x.dev, u⟩)) fun v => .ret (v.getD (0, none))
/-- The state with the blocks struck out. -/
def strip (t : Tries PlainBlock Try) : Tries Unit Try := ⟨t.blocks.map fun _ => (), t.used, t.stage, t.freed⟩
structure Joined (s : Tries PlainBlock Try × Cover) (u : (Tries Unit Try × Cover) × Below) : Prop where
  (tries : u.1.1 = strip s.1) (set : u.1.2 = s.2) (blocks : u.2.1 = s.1.blocks) (sub : u.2.2.Sublist s.1.used)
variable (g : (z : Inner) → z.Ans)
abbrev under {δ : Type} (t : Below) (p : Prog (Rejection.Call ⊕ Inner) (Two Rejection.Call.Reply Inner.Ans) δ) : PMF (δ × Below) :=
  fixed g (p.serve (drawing (answers C a)) t)
theorem under_map {α β : Type} (t) (f : α → β) (p) :
    under C a g t (f <$> p) = (under C a g t p).map fun r => (f r.1, r.2) :=
  (congrArg (fixed g) (Law.serve_bind p _ t)).trans (fixed_bind ..)
theorem under_via {α : Type} (t) (p : Prog Inner Inner.Ans α) :
    under C a g t (p.via fun z => call (Sum.inr z)) = (fixed g p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z f ih => exact ih _
/-- A step that makes no call below. -/
theorem under_same {α γ γ' : Type} (t) {p : Prog Inner Inner.Ans α} {p'} (h : p.via (fun z => call (Sum.inr z)) = p')
    {f : α → γ} {f' : α → γ'} {F : γ → ℝ≥0∞} {F' : γ' × Below → ℝ≥0∞} (e : ∀ r, F (f r) = F' (f' r, t)) :
    avg (fixed g (f <$> p)) F = avg (under C a g t (f' <$> p')) F' := by
  rw [← h, fixed_map, under_map, under_via, Hops.Core.avg_map, Hops.Core.avg_map, Hops.Core.avg_map]
  exact congrArg _ (funext e)
def seen (set : Cover) (y : Bytes) : Out := (set y).getD (g (.inl (.H y)))
theorem yields_pick {X δ : Type} {ev : Prog Q R δ → X} {up : (z : Inner) → Prog Q R z.Ans}
    (h : ∀ z, Yields ev (up z) (g z)) (set o) : Yields ev (firstPick (read up set) o)
      ((firstGood (ballsOf (seen g set) o)).map fun j => (fun i => o j (i.castLE (by decide)), ballsOf (seen g set) o j)) :=
  (Yields.each fun j => Yields.map _ (by unfold read seen; cases set (take 48 (o j)); exacts [h _, .pure _])).bind (.pure _)
theorem under_fixes {x : Fix} {t : Below} {b} (h : t.1[x.no]? = some b) (new : (x.no, x.k) ∉ t.2) (room : t.2.length < C.tries)
    (set) (F : Vec 6 Fq × Try → ℝ≥0∞) (F' : (Vec 6 Fq × Try) × Below → ℝ≥0∞)
    (e : ∀ r, F r = F' (r, t) ∧ F r = F' (r, t.1, (x.no, x.k) :: t.2)) :
    avg (fixed g ((shooting C a G).fixes x b set)) F = avg (under C a g t ((aiming C G).fixes x () set)) F' := by
  refine (avg_bind' ..).trans ((congrArg _ (funext fun gk => ?_)).trans (avg_bind' ..).symm)
  refine (avg_bind' ..).trans ((congrArg _ (funext fun o => ?_)).trans (avg_bind' ..).symm)
  refine (congrArg (avg · F) (yields_pick g (Yields.call g) set o _)).trans (Eq.trans ?_ (congrArg (avg · F')
    (yields_pick (ev := under C a g t) g (fun _ _ => rfl) set o _)).symm)
  cases p : firstGood (ballsOf (seen g set) o) with
  | none => exact (avg_bind' ..).trans ((congrArg _ (funext fun w => (avg_pure ..).trans ((e _).1.trans (avg_pure ..).symm))).trans
      (avg_bind' ..).symm)
  | some j =>
    refine Eq.trans ?_ (avg_bind' ..).symm
    have ok := pick_ok p
    generalize ballsOf (seen g set) o = c at ok ⊢
    rw [answers_aim C a (x := ⟨x.no, x.k, c j, x.dev, x.shift G gk⟩) h ⟨new, room, ok, x.wide⟩, Hops.Core.avg_map]
    refine (avg_bind' ..).trans (congrArg _ (funext fun v => (avg_bind' ..).trans ?_))
    exact (congrArg _ (funext fun w => (avg_pure ..).trans ((e _).2.trans (avg_pure ..).symm))).trans (avg_bind' ..).symm
end Graupel.Flat.Signer.Rejecting
