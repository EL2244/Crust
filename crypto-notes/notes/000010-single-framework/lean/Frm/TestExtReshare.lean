import Frm.TestProg
import Frm.KeyEager
import Frm.KeyFlag
/-! Resharing tests for tags, the mask, the source with more holders of the key, the parties' code and the simulator. -/
namespace Frm.Test.Reshare
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Key

def cor (i : Nat) : Bool := i == 7 || i == 9
def nw (i : Nat) : Bool := 5 ≤ i && i ≤ 7
/-- The parties 3 and 4 hold the key 13, party i holds the other records below i, and the adversary sees the number of reads. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if (if q.2 = 0 then q.1 = 3 ∨ q.1 = 4 else q.2 < q.1) then some (q.2 + 1, 10 * q.2 + 13) else none, t + 1),
    fun t _ => .pure (t, t)⟩

/-- A check passes if every member is corrupt or has sent this message. -/
theorem tags_run : Says (tags (M := Nat) cor)
    [hon (.inr ([3, 4, 9], 1)) false, hon (.inl (3, 1)) true, hon (.inr ([3, 4, 9], 1)) false, hon (.inl (4, 2)) true, hon (.inr ([3, 4, 9], 1)) false,
     hon (.inl (4, 1)) true, hon (.inr ([3, 4, 9], 1)) true, hon (.inr ([3, 4], 2)) false, adv () [(4, 1), (4, 2), (3, 1)]] := by
  steps [tags, cor]

/-- The mask goes to the parties named and has one value, whether it is drawn at the first read or at the start. Record g + 1 is record g
of the source. -/
theorem mask_run :
    let l := script [.inl (3, 0), .inr (.inl 3), .inr (.inl 4), .inl (3, 0), .inl (3, 1), .inl (3, 3), .inl (3, 4), .inl (4, 0), .inl (5, 0), .inr (.inr ())]
    let want (G : List (Option (Nat × Int) ⊕ Unit ⊕ Nat) → Rat) := (unif [1, 2]).E fun x => G [.inl none, .inr (.inl ()), .inr (.inl ()),
      .inl (some (99, x)), .inl (some (1, 13)), .inl (some (3, 33)), .inl none, .inl (some (99, x)), .inl none, .inr (.inr 3)]
    (∀ G, (l.out ((masked (unif [1, 2]) 99).on src).sys).E G = want G) ∧ ∀ G, (l.out (eager (unif [1, 2]) 99 src).sys).E G = want G := by
  constructor <;> unfolds [masked, eager, src]

/-- A new party holds the key once it is given after an old party read it. Behind the flag only a touch that succeeded lets a gift pass. -/
theorem moved_run : Says ((moved nw).on drift)
    [adv (.inl (.give 5)) (.inl none), hon (0, 0) none, adv (.inl (.touch 0)) (.inl none), adv (.inl (.touch 5)) (.inl none), hon (3, 0) (some (2, 2)),
     hon (5, 0) none, adv (.inl (.give 5)) (.inl none), adv (.inl (.give 6)) (.inl none), hon (0, 0) none, hon (5, 0) (some (2, 2)), hon (7, 0) none,
     adv (.inl (.touch 4)) (.inl (some 2)), hon (5, 1) (some (6, 15)), hon (5, 1) (some (7, 16)), hon (6, 0) (some (2, 2)), adv (.inr ()) (.inr 7)] ∧
    Says ((flagged Nat Nat Unit Nat).on ((moved nw).on drift))
      [hon (3, 0) (some (0, 0)), adv (.inl (.touch 0)) (.inl none), adv (.inl (.give 5)) (.inl none), hon (5, 0) none,
       adv (.inl (.touch 3)) (.inl (some 0)), hon (5, 0) none, adv (.inl (.touch 0)) (.inl none), adv (.inr ()) (.inr 4), adv (.inl (.give 5)) (.inl none),
       adv (.inl (.give 6)) (.inl none), hon (5, 0) (some (0, 0)), hon (6, 0) (some (0, 0))] := by
  constructor <;> steps [moved, flagged, Simu.on, nw, drift, read1, Cache.keep]

def neg : Code Int Int Int := ⟨(- ·), (- ·), fun a b r => by show -(a + r * b) = -a + r * -b; grind, Int.neg_neg⟩

/-- A code is linear and has an inverse, and a distribution is stable under subtraction from each value only if it is uniform. -/
theorem code_sides : (∀ e : Code Int Int Int, e.enc 1 ≠ e.enc 2 ∧ e.enc 7 = e.enc 1 + 2 * e.enc 3) ∧ sub Int (7 : Int) 3 = 4 ∧
    Flip (Fin 2) (unif [0, (1 : Fin 2)]) ∧ ¬ Flip (Fin 2) (.pure (0 : Fin 2)) := by
  refine ⟨fun e => ⟨fun h => ?_, e.lin 1 3 2⟩, rfl, fun a G => ?_, fun h => absurd (h 1 fun x => ind (x == 0)) (by decide +kernel)⟩
  · cases (e.dec_enc 1).symm.trans ((congrArg e.dec h).trans (e.dec_enc 2))
  · have : ∀ a : Fin 2, (sub (Fin 2) a 0 = 0 ∧ sub (Fin 2) a 1 = 1) ∨ (sub (Fin 2) a 0 = 1 ∧ sub (Fin 2) a 1 = 0) := by decide +kernel
    rcases this a with h | h <;> simp only [E, unif, List.map, lsum, h] <;> grind

abbrev Rq := Req Nat Nat Int Int
abbrev Low := Req Nat (RL Nat Nat Int Int) Int Int
def one (W : List Nat) (a : Nat) : Rq := ⟨0, W, [a], (· a)⟩
def two (W : List Nat) (a b : Nat) (G : List Nat := []) : Rq := ⟨0, W, a :: b :: G, fun v => v a + 2 * v b⟩
/-- The request for key minus mask, negated, and the request r as it is made below on the records G. -/
def diff (W : List Nat) : Low := ⟨none, W, [1, 0], fun v => -(v 1 + -1 * v 0)⟩
def low (r : Rq) (a b : Nat) : Low := ⟨some r, r.W, [a, b], fun v => v a + 2 * v b⟩
private theorem lin_one (a : Nat) : Lin Int [a] fun v : Nat → Int => v a := ⟨fun _ _ _ => rfl, fun _ _ h => h a (by simp)⟩
private theorem lin_two (a b : Nat) (G : List Nat) : Lin Int (a :: b :: G) fun v : Nat → Int => v a + 2 * v b :=
  ⟨fun x y r => by show x a + r * y a + 2 * (x b + r * y b) = x a + 2 * x b + r * (y a + 2 * y b); grind,
    fun x y h => by rw [h a (by simp), h b (by simp)]⟩
private theorem lin_not : ¬ Lin Int [1] fun _ : Nat → Int => (1 : Int) := fun h => absurd (h.lin (fun _ => 0) (fun _ => 0) 1) (by decide)

abbrev Line := (BH Nat Nat Int Int ⊕ OutA Nat Nat Nat Int Int Unit) × Option (BB Nat Int ⊕ OutC Nat Nat Nat Int Int Nat)
abbrev does (i : Nat) (x : RAct Nat Nat Int) (b : Bool) : Line := adv (.inl (i, x)) (.inl b)
abbrev lets (i : Nat) (r : Low) (b : Bool := true) : Line := adv (.inr (.inl (.inl (.allow i r)))) (.inr (.inl (.inl (.bit b))))
abbrev logs (l : List (Nat × Low × Int)) : Line := adv (.inr (.inl (.inl .log))) (.inr (.inl (.inl (.log l))))
abbrev holds (i : Nat) : Line := adv (.inr (.inl (.inr (.inl i)))) (.inr (.inl (.inr (.inl ()))))
abbrev reads (t : Nat) : Line := adv (.inr (.inl (.inr (.inr ())))) (.inr (.inl (.inr (.inr t))))
/-- The parties with the mask 4 answer as the list says, and so does the simulator that draws the difference 9. -/
def Alike (l : List Line) : Prop :=
  Says (withResh neg cor nw (3 ≤ ·.length) ((box ⟨cor, (3 ≤ ·.length), fun _ _ => True, 0⟩).on ((masked (.pure 4) 99).on src))) l ∧
  Says ((simResh neg (.pure 9) cor nw (3 ≤ ·.length) Unit Nat).on ((box (linBox Int cor (3 ≤ ·.length))).on ((moved nw).on src))) l
local macro "both" : tactic => `(tactic| (constructor <;> steps [withResh, reshare, who, above, step, tags, masked, moved, simResh, simStep, RS.sync,
  ent, mv, Simu.on, linBox, rq, tr, up, at0, shiftBy, sub, Mod.smul, pubOf, loadAll, neg, one, two, diff, low, cor, nw, src, box, read1, readAll, Cache.keep,
  Cache.val, BSt.Asked, lin_one, lin_two, lin_not]))

/-- Only an honest old member of an allowed set that holds key and mask deals. -/
theorem deal_run : Alike
    [does 3 (.deal [3, 4, 9]) false, holds 3, holds 4, holds 2, holds 5, holds 9, reads 1, does 9 (.deal [3, 4, 9]) false,
     does 5 (.deal [3, 4, 5]) false, does 3 (.deal [3, 4]) false, does 3 (.deal [2, 4, 9]) false, reads 1, does 2 (.deal [2, 4, 9]) false,
     does 3 (.deal [3, 4, 9]) true, does 3 (.tell [3, 4, 9]) false, lets 3 (diff [3, 4, 9]) false, does 4 (.deal [3, 4, 9]) true,
     lets 9 (diff [3, 4, 9]) false, lets 3 (diff [3, 4, 9]), logs [(4, diff [3, 4, 9], -9), (3, diff [3, 4, 9], -9)], reads 4] := by both

/-- A new party takes the difference once, if it holds the mask and all honest members of an allowed set told the same values. -/
theorem take_run : Alike
    [holds 3, holds 4, holds 6, holds 7, does 3 (.deal [3, 4, 9]) true, does 4 (.deal [3, 4, 9]) true, lets 3 (diff [3, 4, 9]), lets 4 (diff [3, 4, 9]),
     does 3 (.tell [3, 4, 9]) true, does 6 (.take [3, 4, 9] 1 9) false, does 4 (.tell [3, 4, 9]) true,
     adv (.inr (.inr ())) (.inr (.inr [(4, [3, 4, 9], 1, 9), (3, [3, 4, 9], 1, 9)])), does 5 (.take [3, 4, 9] 1 9) false, holds 5,
     does 5 (.take [3, 4, 9] 1 8) false, does 3 (.take [3, 4, 9] 1 9) false, does 7 (.take [3, 4, 9] 1 9) false, does 5 (.take [9] 1 9) false,
     hon (.info 5 0) (.pub none), does 5 (.take [3, 4, 9] 1 9) true, does 6 (.take [3, 4, 9] 1 9) true, does 5 (.take [3, 4, 9] 1 9) false,
     hon (.info 5 0) (.pub (some 1)), reads 4] := by both

/-- A new party opens maps of the key on the mask and adds the share of the difference, so old and new parties get the same value. -/
theorem use_run :
    let r := two [5, 7, 9] 0 2
    let r' := two [3, 7, 9] 0 2
    let s := two [5, 7, 9] 1 2
    Alike [holds 3, holds 5, does 3 (.deal [3, 7, 9]) true, lets 3 (diff [3, 7, 9]), does 3 (.tell [3, 7, 9]) true, does 5 (.take [3, 7, 9] 1 9) true,
      hon (.opn 5 r) (.bit true), logs [(5, low r 0 3, 70), (3, diff [3, 7, 9], -9)], hon (.opn 3 r') (.bit true), hon (.opn 5 s) (.bit true),
      hon (.get 5 r) (.val none), lets 5 (low r 0 3), lets 3 (low r' 1 3), lets 5 (low s 2 3), hon (.get 5 r) (.val (some 79)),
      hon (.get 3 r') (.val (some 79)), hon (.get 5 s) (.val (some 89)),
      logs [(5, low s 2 3, 89), (3, low r' 1 3, 79), (5, low r 0 3, 70), (3, diff [3, 7, 9], -9)]] := by both

/-- Before it has the key a new party reads the other records only, and requests that the box refuses read nothing. -/
theorem early_run : Alike
    [holds 6, hon (.info 3 0) (.pub (some 1)), hon (.info 3 1) (.pub (some 2)), hon (.info 6 1) (.pub (some 2)), hon (.info 6 0) (.pub none), reads 3,
     hon (.opn 7 (two [6, 7, 9] 1 0)) (.bit false), hon (.opn 5 (two [6, 7, 9] 1 0)) (.bit false), hon (.opn 6 (two [6, 7] 1 0)) (.bit false),
     hon (.opn 6 ⟨0, [6, 7, 9], [1], fun _ => 1⟩) (.bit false), hon (.opn 6 (two [6, 7, 9] 0 1)) (.bit false), reads 3,
     hon (.opn 6 (two [6, 7, 9] 1 0)) (.bit false), reads 4, hon (.opn 6 (two [6, 7, 9] 6 1 [0])) (.bit false), reads 5,
     hon (.opn 6 (two [6, 7, 9] 1 2 [0])) (.bit false), reads 7,
     hon (.opn 6 (one [6, 7, 9] 1)) (.bit true)] := by both

/-- A request is in the log at the first look of the adversary. -/
theorem first_log : Alike [hon (.opn 3 (two [3, 7, 9] 1 2)) (.bit true), logs [(3, low (two [3, 7, 9] 1 2) 2 3, 89)]] := by both

/-- It gives every party the value 1 of any request, and public data to all parties but 4. -/
def giver : Res (BH Nat (RL Nat Nat Int Int) Int Int) (BB Nat Int) Unit Unit :=
  ⟨Unit, .pure (), fun _ q => .pure (match q with | .info i _ => .pub (if i = 4 then none else some 2) | _ => .val (some 1), ()), fun _ _ => .pure ((), ())⟩
/-- A deal counts only if the layer confirms it, and only an old party that has the public data of the key tells the difference. -/
theorem tell_run : Says (withResh neg cor nw (fun _ => True) giver)
    [adv (.inl (3, .deal [3])) (.inl false), adv (.inl (5, .tell [3])) (.inl false), adv (.inl (4, .tell [3])) (.inl false), adv (.inl (3, .tell [3])) (.inl true),
     adv (.inr (.inr ())) (.inr (.inr [(3, [3], 2, -1)]))] := by
  steps [withResh, reshare, step, tags, pubOf, neg, giver, cor, nw]

end Frm.Test.Reshare
