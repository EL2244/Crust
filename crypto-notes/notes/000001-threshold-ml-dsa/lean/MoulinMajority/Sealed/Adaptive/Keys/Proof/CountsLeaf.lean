import MoulinMajority.Sealed.Adaptive.Keys.Proof.Plan
/-! # Calls under keys that falls have shown -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup}

/-- The private oracles that a shown key, draw or secret leads to. -/
def Leaf : Cell G → Prop | .key .. | .echo .. | .mark .. | .drawn .. | .nonce .. | .secret .. | .seeds .. | .beside .. => True | _ => False
theorem vault_leaf {m : Type → Type 1} [Monad m] (k : Vault G) {rd : (c : Cell G) → m c.Ans} {rest : (x : Point G) → m x.Ans}
    (P : (γ : Type) → m γ → Prop) (h : ∀ c, Leaf c → P _ (rd c)) (x) (h' : P _ (rest x)) : P _ (k.ask rd rest x) := by
  unfold Vault.ask
  split
  · split
    · split
      exacts [h (.key ..) trivial, h (.echo ..) trivial, h (.mark ..) trivial]
    · exact h'
  · cases k.fallen.find? _
    exacts [h', h (.drawn ..) trivial]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.nonce ..) trivial, h (.beside _ _ (.nonce ..)) trivial]]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.secret ..) trivial, h (.beside _ _ (.secret ..)) trivial]]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.seeds ..) trivial, h (.beside _ _ (.seeds ..)) trivial]]
  · exact h'
/-- The private oracles that are uniform. -/
def Even : Extra G → Prop | .given .. => False | _ => True
section
variable {m : Type → Type 1} [Monad m] (s : Chest G) {rd : (c : Cell G) → m c.Ans} {rx : (c : Extra G) → m c.Ans} (P : (γ : Type) → m γ → Prop)
  (h : ∀ c, Leaf c → P _ (rd c)) (h' : ∀ c, Even c → P _ (rx c)) (ret : ∀ γ a, P γ (pure a))
include h h' in
theorem own_leaf (hid o u) : P _ (s.own rd rx hid o u) := by
  cases u
  exacts [by rw [Chest.own]; split; exacts [h (.key ..) trivial, h' (.run ..) trivial], h' (.echo ..) trivial, h' (.mark ..) trivial]
include h' in
omit [Monad m] in
theorem read_leaf (x) : P _ (Chest.read rx x) := by
  obtain ⟨k | n, y⟩ := x
  exacts [h' (.base (.half k y)) trivial, h' (.table n y) trivial]
include h h' ret in
theorem chest_leaf (hid) {rest : (x : Point G) → m x.Ans} (x) (k : P _ (rest x)) : P _ (s.ask rd rx hid rest x) := by
  refine vault_leaf s.vault P (fun c l => ?_) x ?_
  · cases c with
    | key rid p => exact own_leaf s P h h' hid none (.run rid p)
    | echo => exact h' (.echo ..) trivial
    | mark => exact h' (.mark ..) trivial
    | _ => exact h _ l
  · split
    · cases s.opened.find? _
      exacts [k, own_leaf s P h h' ..]
    · cases s.flows.lookup _
      exacts [k, ret _ _]
    · exact k
include h' ret in
theorem more_leaf (x) : P _ (s.more rx x) := by
  cases x with
  | cts => exact h' (.base (.cts _)) trivial
  | half => exact read_leaf P h' _
  | coins =>
    rw [Chest.more]; cases s.vault.draws.find? _
    exacts [h' (.base (.coins ..)) trivial, by dsimp only [Option.elim]; split; exacts [h' (.coins ..) trivial, h' (.beside _ _ (.coins ..)) trivial]]
  | wide =>
    rw [Chest.more]; cases s.wides.lookup _
    exacts [h' (.base (.wide _)) trivial, ret _ _]
end
end MoulinMajority.Adaptive.Sealed.Keys
