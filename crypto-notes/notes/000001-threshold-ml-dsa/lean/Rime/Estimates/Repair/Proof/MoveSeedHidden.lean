import Rime.Estimates.Repair.Proof.MoveSeedGame
import Rime.Estimates.Repair.Proof.MoveWrapBase
noncomputable section
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (SeedUse Cell Below)
variable {G : Setting} {T : Signer G}

inductive Use (G : Setting) | seed (x : SeedUse) | mend (gid : Dig) (x : Mend G)
abbrev Use.Ans (G : Setting) : Use G → Type | seed x => x.Ans G | mend _ x => x.Ans
def Use.law : (u : Use G) → PMF (u.Ans G) | seed x => x.law G | mend _ x => x.law
def Use.pt (k : Key) : Use G → Point G | seed x => x.pt G k | mend gid x => .mend k gid x
def Free : Ora T → Prop | .h (.identity _) | .h (.run ..) | .h (.mac ..) | .h (.box ..) | .h (.mend ..) => False | _ => True
abbrev Rest (T : Signer G) := {z : Ora T // Free z}
def parted {Z : Type} {V : Z → Type} (f : Key → (u : Use G) → Prog Z V (u.Ans G)) (e : (z : Rest T) → Prog Z V z.1.Ans) :
    (z : Ora T) → Prog Z V z.Ans
  | .h (.identity k) => f k (.seed .host) | .h (.run k V r) => f k (.seed (.run V r))
  | .h (.mac k gid j x) => f k (.seed (.mac gid j x)) | .h (.box k m) => f k (.seed (.box m))
  | .h (.mend k gid x) => f k (.mend gid x)
  | .h (.description a) => e ⟨.h (.description a), trivial⟩
  | .h (.other a) => e ⟨.h (.other a), trivial⟩
  | .h (.draw a b c) => e ⟨.h (.draw a b c), trivial⟩
  | .h (.entry a) => e ⟨.h (.entry a), trivial⟩
  | .h (.round a b c d) => e ⟨.h (.round a b c d), trivial⟩
  | .h (.view a b c d) => e ⟨.h (.view a b c d), trivial⟩
  | .h (.pair a b c d y) => e ⟨.h (.pair a b c d y), trivial⟩
  | .h (.pad a) => e ⟨.h (.pad a), trivial⟩
  | .h (.tag a b) => e ⟨.h (.tag a b), trivial⟩
  | .h (.give a) => e ⟨.h (.give a), trivial⟩
  | .h (.group a b c) => e ⟨.h (.group a b c), trivial⟩
  | .h (.publicValues a) => e ⟨.h (.publicValues a), trivial⟩
  | .h (.certify a b c) => e ⟨.h (.certify a b c), trivial⟩
  | .h (.piece a b c) => e ⟨.h (.piece a b c), trivial⟩
  | .h (.pieceKey a b c) => e ⟨.h (.pieceKey a b c), trivial⟩
  | .h (.dealDraw a b) => e ⟨.h (.dealDraw a b), trivial⟩
  | .h (.coin a b c) => e ⟨.h (.coin a b c), trivial⟩
  | .h (.dealDigest a b c d) => e ⟨.h (.dealDigest a b c d), trivial⟩
  | .h (.rho a b) => e ⟨.h (.rho a b), trivial⟩
  | .h (.image a b c) => e ⟨.h (.image a b c), trivial⟩
  | .h (.partyKey a b c) => e ⟨.h (.partyKey a b c), trivial⟩
  | .h (.wrap a b c d y) => e ⟨.h (.wrap a b c d y), trivial⟩
  | .a x => e ⟨.a x, trivial⟩ | .s x => e ⟨.s x, trivial⟩ | .f x => e ⟨.f x, trivial⟩

variable [M : Caps]
abbrev Hand (G : Setting) := Party G ⊕ Fin M.devices
def Hand.home : Hand G → Home G | .inl i => .inl i | .inr k => .inr k.1
def hand : Home G → Option (Hand G) | .inl i => some (.inl i) | .inr k => if h : k < M.devices then some (.inr ⟨k, h⟩) else none
def own3 : (a : Hand G) → (u : Use G) → Prog (Z3 T) (V3 T) (u.Ans G)
  | .inl i, .seed x => call (Sum.inr (Sum.inr (Cell.seed i x)))
  | .inr k, .seed x => call (Sum.inl (Spot.fresh k.1 x))
  | a, .mend gid x => call (Sum.inl (Spot.mend a.home gid x))
omit M in
def base3 (z : Ora T) : Prog (Z3 T) (V3 T) z.Ans := call (Sum.inr (Sum.inl z))
omit M in
def zero3 : (u : Use G) → Prog (Z3 T) (V3 T) (u.Ans G)
  | .seed .host => base3 (.h (.identity 0)) | .seed (.run V r) => base3 (.h (.run 0 V r))
  | .seed (.mac gid j x) => base3 (.h (.mac 0 gid j x)) | .seed (.box m) => base3 (.h (.box 0 m))
  | .mend gid x => base3 (.h (.mend 0 gid x))
def route3 (h : Home G) : (z : Ora T) → Prog (Z3 T) (V3 T) z.Ans :=
  match hand h with
  | some a => parted (fun _ u => own3 a u) fun z => base3 z.1
  | none => parted (fun _ u => zero3 u) fun z => base3 z.1

omit M in
def ending (T : Signer G) (c : Win) (f : Forgery G) (s : State T) : X T Bool := s.description.elim (pure false) fun p => do
  (← (check p f.recoveryData).run).elim (pure false) fun g =>
    verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first f.second
theorem game_last (c : Win) (f : Forgery G) (s : State T) : (game T c).last f s = Hop.lower (ending T c f s) := rfl
def prep (x : Call T) (s : State T) : State T := match x with | .ora _ => s | _ => seat zero s
def start₀ (vk : Party G → Option G.W.identity.VK) : State T :=
  ⟨0, vk, none, [], [], [], fun _ => T.empty, [], 0, [], [], [], [], 0⟩
def hidden (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on law3
    (do let xi ← each G.n fun i => if Honest i then some <$> route3 (T := T) (.inl i) (.h (.identity 0)) else pure none
        let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
        pure (vk, start₀ vk))
    (fun x s => (answer x (prep x s)).via (if x.isOra then base3 else route3 (homeOf s x)))
    fun f s => (ending T c f s).via base3
def Opens : Prop := ∀ G (T : Signer G) c (A : Attacker T), (∀ x, Countable (T.A x)) →
  (hidden T c).chance A = (flat 0 T c).chance A
end Rime.Estimates.Repair.Moves.Seed
