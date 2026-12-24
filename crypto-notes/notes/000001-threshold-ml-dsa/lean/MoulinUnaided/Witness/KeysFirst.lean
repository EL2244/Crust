import MoulinUnaided.Statement.KeysFirst
import MoulinUnaided.Witness.ActivePlay
import MoulinUnaided.Witness.Crossed
/-! # The game with tools that read the keys can be played -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.KeysFirst.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools AtCaps)
open OneKey.Played (G₃ trio caps limits Codes relay forger)
open Active.Played (handing)
open Crossed.Witness (fourSlots)

/-- **The relay of `ActivePlay` reaches a signature and its forger wins, each with a positive chance, under any tools that read the keys**, if the KEM
fails with a chance below one half. -/
def Passes : Prop := ∀ (K₀ X X' : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (T : Publics κ σ → Tools G₃)
  (num : Publics κ σ → _) msg
  (party : Fin σ.U → Fin 3) (tag : Publics κ σ → X → X') F₀ (Ψ : Storing T) a b, (∀ e, Codes (T e) (num e)) → party (σ.host a) = 1 → party (σ.host b) = 0 →
  κ.failure < 1 / 2 → 0 < chance (P := plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e))
    (fun e => Active.game (Active.board caps (T e) limits 4).delivered (handing a b (relay (T e) (num e) msg))) (.random IdealSigner.Oracle.law) ∧
  0 < forgery party tag F₀ Ψ fun e => handing a b (forger (T e) (num e) msg)
/-- **The premises can be met by tools whose hash changes with the key of each host.** The KEM of this witness has two public keys and hides nothing,
and its hash reads the keys alone, so all inputs under one list collide. -/
def Meets : Prop := trio.Ok {2} ∧ AtCaps caps trio limits 4 8 256 512 512 ∧
  ∃ (κ : Capsule (Octets 32)) (σ : Slots) (party : Fin σ.U → Fin 3) (a b : Fin σ.n) (T : Publics κ σ → Tools G₃) (num : _) (_ : Storing T),
    Injective party ∧ (∀ u, trio.card (party u) ∉ ({2} : Finset ℕ)) ∧ party (σ.host a) = 1 ∧ party (σ.host b) = 0 ∧ σ.n ≤ 2 ^ 38 ∧
    κ.failure ≤ 1 / 2 ^ 174 ∧ Crossed.Spread κ (1 / 2 ^ 240) ∧ (∃ k ∈ κ.keygen.support, ∃ k' ∈ κ.keygen.support, k.1 ≠ k'.1) ∧
    (∀ y, Injective fun e => (T e).hash y) ∧ ∀ e, Codes (T e) num ∧
      ∀ X msg, Active.Bounded (handing (κ := κ) (X := X) a b (forger (T e) num msg)) 8 32 256 512 512 2
/-- One session of the parties 0 and 1, for any keys. -/
@[reducible] def pair (E : Type) : Plans E := ⟨Unit, Unit, Fin 2, Unit, fun _ => Unit, fun _ _ => some ((), false), id, fun _ => (0, 1), fun _ => id⟩
/-- The network asks host 1 for its half of the ciphertext of slot 1 under two labels, and it wins if the halves agree. -/
def twoLabels {K₀ K Y : Type} (κ : Capsule K₀) (e : Publics κ fourSlots) : Crossed.Reader ((pair _).at e) κ fourSlots Empty (fun _ => Unit) Bool K Y :=
  .ask (.inl (.inr (.inl (.send (1 : Fin 4))))) fun c => .ask (.inl (.inr (.inl (.half (1 : Fin 2) c true)))) fun k =>
    .ask (.inl (.inr (.inl (.half (1 : Fin 2) c false)))) fun k' => .ret (k = k')
/-- **Control.** If the keys enter two labels as one, the real game is won surely and the game with cut sides only by a guess. The other terms are
not bounded here. -/
def Merged : Prop := ∀ (K₀ K X Y : Type) (κ : Capsule K₀) [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] F₀ (F : K → X ⊕ Unit → Y × K) hashed,
  let tag (_ : Publics κ fourSlots) (_ : Bool) := ()
  chance (P := pair _) tag id F₀ F hashed (twoLabels κ) .closed = 1 ∧
    Env.closed.Pr (ideal (P := pair _) (Y := Y) tag id F₀ (twoLabels κ)) ≤ 1 / Fintype.card K
end MoulinUnaided.KeysFirst.Played
