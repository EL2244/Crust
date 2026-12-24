import Graupel.Proof.LastMessage.EndDefs
open Common.Hop Graupel.Proof Graupel.Proof.Sign
/-! # Graupel: the simulator's code under a route of its calls, and its laws at a fixed table -/
noncomputable section
namespace Graupel.LastMessage.End
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Sign.Table (routed)
open Graupel.Proof.Sign.SetAt (look)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps) (E : Engine) (up : (z : Sign.Inner) → Prog Q R z.Ans)
  (r : (x : Q) → Prog Q' R' (R x))

theorem via_read (set y) : (Sign.read up set y).via r = Sign.read (fun z => (up z).via r) set y := by unfold Sign.read; cases set y <;> rfl
theorem via_unlocked (x h) : (unlocked C up true x h).via r = unlocked C (fun z => (up z).via r) true x h := by
  simp only [unlocked, Hop.via_bind, Hop.via_map, Table.via_sample]
  refine congrArg _ (funext fun sd => congrArg _ (funext fun y => congrArg _ ?_))
  split_ifs
  exacts [rfl, Hop.via_map ..]
theorem via_writing (k x mu b set) :
    ((writing C E up k).opens x mu b set).via r = (writing C E (fun z => (up z).via r) k).opens x mu b set := by
  simp only [soon, Hop.via_bind, Hop.via_pure, Table.via_sample, balls, Table.via_each, Hop.via_map, via_read]
  refine congrArg _ (funext fun o => congrArg _ (funext fun c => congrArg (· >>= _) ?_))
  cases firstGood c <;> rfl
theorem via_unwritten (k x mu set w) :
    (unwritten E up k x mu set w).via r = unwritten E (fun z => (up z).via r) k x mu set w := by
  simp only [unwritten, Hop.via_bind, Hop.via_pure, balls, Table.via_each, Hop.via_map, via_read]
  refine congrArg _ (funext fun o => congrArg _ (funext fun c => congrArg (· >>= _) ?_))
  cases firstGood c <;> rfl
theorem routed_sparing (k : Sign.Plain) : routed r (sparing C E up k) = sparing C E (fun z => (up z).via r) k := by
  have o (x mu b set) : ((sparing C E up k).opens x mu b set).via r = (sparing C E (fun z => (up z).via r) k).opens x mu b set := by
    rw [sparing_opens, sparing_opens]
    refine congrArg (Prog.draw _) (funext fun d => ?_)
    cases d
    · exact congrArg (Prog.draw _) (funext fun w => via_unwritten E up r k x mu set w)
    · exact via_writing C E up r k x mu b set
  have e (c : Code R' Inner.Ans E.Block (Fin 8) Unit Cover) : c = ⟨c.ora, c.hash, c.more, c.split, c.opens, c.closes⟩ := rfl
  rw [e (sparing C E _ k), routed]
  congr 1
  · funext set z
    rcases z with (y | _) | z
    exacts [via_read up r set y, rfl, rfl]
  · funext set y; exact via_read up r set y
  · funext nb n s; show (fresh C E nb n s).via r = fresh C E nb n s; unfold fresh; split <;> rfl
  · funext x mu b set; exact o x mu b set
  · funext x h; exact via_unlocked C up r x h
theorem call_via : (fun z : Sign.Inner => (call z : Prog Sign.Inner Inner.Ans z.Ans).via up) = up := funext fun _ => Table.via_call ..

/-! ## Laws -/
theorem fixed_through {g : (x : Q) → R x} {G : (z : Sign.Inner) → z.Ans} (h : ∀ z, fixed g (up z) = .pure (G z))
    (p : Prog Sign.Inner Inner.Ans α) : fixed g (p.via up) = fixed G p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind ..).trans ((congrArg (PMF.bind · _) (h z)).trans ((PMF.pure_bind ..).trans (ih _)))
variable (G : (z : Sign.Inner) → z.Ans) (k : Sign.Plain)
theorem fixed_reading (T : Cover) (z) : fixed G (reading call T z) = .pure (look G T z) := by
  rcases z with (y | _) | _
  exacts [(yields_vis G T y).fixed, rfl, rfl]
theorem seen_look (s : Covers) : seen (look G s.2) s.1 = seen G (vis s) := funext fun y => (seen_vis G s y).symm
theorem fixed_writing (x mu b set) : fixed G ((writing C E call k).opens x mu b set) = values.bind fun o =>
    (after k.pk.A k.T o (ballsOf (seen G set) o) (outcome E k x b true)).map fun r =>
      (r.1, r.2, set.put (x.cells k.pk.A mu r.1) o) := by
  refine congrArg _ (funext fun o => (yields_balls (yields_vis G set) _ _).trans ((fixed_map ..).trans (congrArg _ ?_)))
  unfold after
  cases firstGood (ballsOf (seen G set) o) <;> rfl
/-- What an attempt that was rejected in advance keeps. -/
def rejecting (o : Fin 16 → Out) (c : Fin 16 → Challenge) : PMF (Option Held) :=
  (firstGood c).elim (.pure none) fun j => E.P0.map fun l => some (Sign.kept o j (l, none))
theorem fixed_unwritten (x mu set w) : fixed G (unwritten E call k x mu set w) =
    let o j := G (.inl (.h (x.cells k.pk.A mu w j)))
    (rejecting E o (ballsOf (seen G set) o)).map (w, ·, erase set (x.cells k.pk.A mu w)) := by
  refine (Yields.each (α := Out) (fun j => Yields.call G (.inl (.h (x.cells k.pk.A mu w j)))) _).trans
    ((yields_balls (yields_vis G set) _ _).trans ((fixed_map ..).trans (congrArg _ ?_)))
  unfold rejecting
  generalize firstGood _ = j
  cases j <;> rfl
theorem after_rejecting (x b o c) : after k.pk.A k.T o c (outcome E k x b false) =
    (unif (Vec 6 Fq)).bind fun w => (rejecting E o c).map (w, ·) := by
  unfold after rejecting
  cases firstGood c with
  | none => simp only [Option.elim, PMF.pure_map]; exact (PMF.bind_pure_comp _ _).symm
  | some j =>
    refine (PMF.bind_map ..).trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun w => ?_)))
    exact (PMF.map_comp _ E.P0 (w, ·)).symm
end Graupel.LastMessage.End
