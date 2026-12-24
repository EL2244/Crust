import Common.Hops.Proof.On
import Common.Tools.Prog
import Rime.Estimates.Repair.Proof.MovePlan
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low answer₁ seeded)
variable {G : Setting} {T : Signer G}
abbrev Z3 (T : Signer G) := Spot G ⊕ (Ora T ⊕ Cell G)
abbrev V3 (T : Signer G) : Z3 T → Type := Two Spot.Ans (Below T)
def law3 : (z : Z3 T) → PMF (V3 T z) := laws Spot.law (laws Ora.law Cell.law)
def openHost : (x : Still.Call T) → Still.State T → Low T (x.Reply × Still.State T)
  | .spare n o q, t => pure (t.spared True n o q, t)
  | x, t => answer₁ x t
theorem openHost_spare (n : ℕ) (o : Option ℕ) (q : Party G) (t : Still.State T) :
    openHost (.spare n o q) t = pure (t.spared True n o q, t) := rfl
theorem openHost_other {x : Still.Call T} (h : ∀ n o q, x ≠ .spare n o q) (t : Still.State T) : openHost x t = answer₁ x t := by
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
def seedFirst (T : Signer G) (c : Win) : Low T ((Party G → Option G.W.identity.VK) × Still.State T) := raise ((seeded T c).first ())
def seedLast (T : Signer G) (c : Win) (a : Forgery G) (s : Still.State T) : Low T Bool := raise ((seeded T c).last a s)
theorem opened_eq (T : Signer G) (c : Win) : opened T c = Game.on (laws Ora.law Cell.law) (seedFirst T c) openHost (seedLast T c) := by
  unfold seedFirst seedLast
  simp only [opened, seeded, Game.on, raise_lower]
  congr 1
  funext x s; cases x <;> rfl
abbrev down : (y : Still.Call T ⊕ Spot G) → Still.State T → Prog (Z3 T) (V3 T) (Two Still.Call.Reply Spot.Ans y × Still.State T) :=
  Hop.under Spot.Ans openHost
variable [M : Caps]
def flat (lv : ℕ) (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on law3 (second (seedFirst T c) >>= fun y =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((moves lv T).first y.1).serve down y.2)
    (Law.nest (moves lv T).host down)
    fun a s => ((moves lv T).last a s.1).serve down s.2 >>= fun r => second (seedLast T c r.1 r.2)
theorem flat_chance (lv : ℕ) (T : Signer G) (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (flat lv T c).chance A = (opened T c).chance ((moves lv T).run A) := by
  rw [opened_eq]; exact (comp_on ..).symm

variable {lv : ℕ}
theorem host_eq (x : Call T) (s : Over G) (t : Still.State T) : Law.nest (moves lv T).host down x (s, t) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (if s.lost then (·, s) <$> refused x else act lv x s).serve down t := rfl
theorem host_live {s : Over G} (h : s.lost = false) (x : Call T) (t : Still.State T) :
    Law.nest (moves lv T).host down x (s, t) = (fun r => (r.1.1, r.1.2, r.2)) <$> (act lv x s).serve down t := by
  rw [host_eq, if_neg (by simp [h])]
theorem host_lost {s : Over G} (h : s.lost = true) (x : Call T) (t : Still.State T) :
    Law.nest (moves lv T).host down x (s, t) = (fun r => (r.1.1, r.1.2, r.2)) <$> ((·, s) <$> refused x).serve down t := by
  rw [host_eq, if_pos h]
theorem last_serve (a : Forgery G) (s : Over G) (t : Still.State T) : ((moves lv T).last a s).serve down t =
    pure (if s.lost then { a with ctx := List.replicate 256 0 } else a, t) := rfl
omit M in
theorem below_serve (x : Still.Call T) (t : Still.State T) : (below x : Mid T _).serve down t = second (openHost x t) :=
  bind_pure (second (openHost x t))
omit M in
theorem side_serve (z : Spot G) (t : Still.State T) :
    (side z : Mid T _).serve down t = (·, t) <$> (call (Sum.inl z) : Prog (Z3 T) (V3 T) _) := rfl
end Rime.Estimates.Repair.Moves
