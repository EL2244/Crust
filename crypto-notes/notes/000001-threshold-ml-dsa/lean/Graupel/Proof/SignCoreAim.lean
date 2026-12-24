import Graupel.Proof.SignCoreBare
import Graupel.Proof.SignCoreSwap
import Graupel.Proof.SignTableVia
open Common.Hop Graupel.Proof.Hops Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_bind')
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) (shot : E.Shot) (k : Holder)

abbrev Below := List E.Block × List (ℕ × Fin 7)
def answers (x : Rejection.Call) (s : Below E) : PMF (x.Reply × Below E) := fixed (fun _ => ()) (raise ((completes C E shot).host x s))
theorem completes_eq (B) : (completes C E shot).chance B = (val (answers C E shot) (fun b _ => indB b) (B ()) ([], [])).toReal := by
  refine (chance_bare ..).trans (congrArg _ ((avg_pure ..).trans (congrArg (val · _ _ _) ?_)))
  exact funext fun x => funext fun s => congrArg _ (raise_lower _).symm
theorem answers_new (nb s) : answers C E shot (.inl nb) s = if s.1.length + nb < C.blocks then
    (each (nb + 1) fun _ => E.dist).map fun b => ((), s.1 ++ List.ofFn b, s.2) else pure ((), s) := by
  refine congrArg _ (raise_lower _) |>.trans ?_
  dsimp only; split_ifs <;> rfl
theorem answers_aim {x : Request} {s : Below E} {b} (h : s.1[x.no]? = some b)
    (ok : (x.no, x.k) ∉ s.2 ∧ s.2.length < C.tries ∧ GoodChallenge x.c ∧ WideEnough x.dev) : answers C E shot (.inr x) s =
    (shot b x.k x.c x.dev x.u).map fun v => (some v, s.1, (x.no, x.k) :: s.2) := by
  refine congrArg _ (raise_lower _) |>.trans ?_
  simp only [h, if_pos ok]; rfl
def aiming : Code (Two Rejection.Call.Reply Inner.Ans) Inner.Ans Unit (Fin 8) Unit Cover :=
  soon C (fun z => call (Sum.inr z))
    (fun nb n s => if n + nb < C.blocks then .ask (.inl (.inl nb)) fun _ => .ret (some ((), List.replicate (nb + 1) (), s))
      else pure none)
    (fun x _ c => .ask (.inl (.inr ⟨x.no, x.k, c, x.dev, x.u⟩)) fun v => .ret (v.getD (0, none))) k.pk.A k.T
def environment (p : Prog (Call Inner (Fin 8)) InReply Output) : Prog Rejection.Call Rejection.Call.Reply Bool :=
  aside Inner.dist (run (aiming C k) C k.pk ((aiming C k).forges k.pk) p (.start, fun _ => none))
def fired (p : Prog (Call Inner (Fin 8)) InReply Output) : ℝ≥0∞ := lazy Inner.dist
  (run (shooting C E shot k) C k.pk ((shooting C E shot k).forges k.pk) p (.start, fun _ => none)) (fun _ => none) true
structure Joined (s : Tries E.Block × Cover) (u : (Tries Unit × Cover) × Below E) : Prop where
  (blocks : s.1.blocks = u.2.1) (count : u.1.1.blocks.length = u.2.1.length) (used : s.1.used = u.1.1.used)
  (stage : s.1.stage = u.1.1.stage) (mus : s.1.mus = u.1.1.mus) (set : s.2 = u.1.2) (sub : u.2.2.Sublist s.1.used)
variable (g : (z : Inner) → z.Ans)
abbrev under {δ : Type} (t : Below E) (p : Prog (Rejection.Call ⊕ Inner) (Two Rejection.Call.Reply Inner.Ans) δ) : PMF (δ × Below E) :=
  fixed g (p.serve (drawing (answers C E shot)) t)
theorem under_read {δ : Type} (t set y) :
    Yields (under (δ := δ) C E shot g t) (read (fun z => call (Sum.inr z)) set y) (seen g set y) :=
  yields_read (fun _ _ => rfl) set y
theorem under_map {α β : Type} (t) (f : α → β) (p) :
    under C E shot g t (f <$> p) = (under C E shot g t p).map fun r => (f r.1, r.2) :=
  (congrArg (fixed g) (Law.serve_bind p _ t)).trans (fixed_bind ..)
theorem under_via {α : Type} (t) (p : Prog Inner Inner.Ans α) :
    under C E shot g t (p.via fun z => call (Sum.inr z)) = (fixed g p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z f ih => exact ih _
theorem via_unlocked {Q : Type} {R : Q → Type} (up : (z : Inner) → Prog Q R z.Ans) (hid) (x : Close) (h) :
    (unlocked C call hid x h).via up = unlocked C up hid x h := by
  simp only [unlocked, Hop.via_bind, Hop.via_map, Table.via_sample]
  refine congrArg _ (funext fun sd => congrArg _ (funext fun y => congrArg _ ?_))
  split_ifs
  exacts [rfl, (Hop.via_map ..).trans (congrArg _ (Table.via_call ..))]
theorem via_reading {Q : Type} {R : Q → Type} (up : (z : Inner) → Prog Q R z.Ans) (set z) :
    (reading call set z).via up = reading up set z := by
  rcases z with (y | _) | z
  · change (read call set y).via up = read up set y
    unfold read; cases set y; exacts [Table.via_call .., rfl]
  all_goals exact Table.via_call ..
theorem under_opens {x : Open} {t : Below E} {b} (h : t.1[x.no]? = some b) (new : (x.no, x.k) ∉ t.2) (room : t.2.length < C.tries)
    (mu set) (F : Vec 6 Fq × Option Held × Cover → ℝ≥0∞) (F' : (Vec 6 Fq × Option Held × Cover) × Below E → ℝ≥0∞)
    (e : ∀ r, F r = F' (r, t) ∧ F r = F' (r, t.1, (x.no, x.k) :: t.2)) :
    avg (fixed g ((shooting C E shot k).opens x mu b set)) F = avg (under C E shot g t ((aiming C k).opens x mu () set)) F' := by
  rw [fixed_shooting, avg_bind']
  refine Eq.trans (congrArg _ (funext fun o => ?_)) (avg_bind' ..).symm
  refine Eq.trans ?_ (congrArg (avg · F') (yields_balls (under_read C E shot g t set) o _)).symm
  rw [Core.avg_map, after]
  cases p : firstGood (ballsOf (seen g set) o) with
  | none => exact (Core.avg_map ..).trans ((congrArg _ (funext fun w => (e _).1.trans (avg_pure ..).symm)).trans
      (avg_bind' ..).symm)
  | some j =>
    refine Eq.trans ?_ (avg_bind' ..).symm
    have ok := pick_ok p
    generalize ballsOf (seen g set) o = c at ok ⊢
    rw [answers_aim C E shot (x := ⟨x.no, x.k, c j, x.dev, x.u⟩) h ⟨new, room, ok, x.wide⟩, Core.avg_map]
    refine (avg_bind' ..).trans (congrArg _ (funext fun v => (Core.avg_map ..).trans ?_))
    exact (congrArg _ (funext fun w => (e _).2.trans (avg_pure ..).symm)).trans (avg_bind' ..).symm
end Graupel.Proof.Sign
