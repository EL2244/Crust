import MoulinHelped.Sealed.OnBytes.Keys.Statement
import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresStatement
/-! # Helped Moulin, key generation on bytes: the late pad, the premises at 2^59 steps, and a share that is named -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sessions (pairOf)
open Moulin.Engine (nth)

/-- Under equal keys, both ends of a pair read one late pad, and a named key serves as a spare key of its value. The lower party reads the pad at the point at which the deposit reads its pad on a context that equals the
identifier, and the other direction is the point of no context. The input of Hash that gives an identifier gives no context. Among 128 machines at 2^59 steps, the term for collisions of Hash is at most 2^-256 at 2^128 classical calls, and 2^-119 at 2^128 calls
of each kind in 2^32 layers. -/
def LatePad : Prop := ∀ (G : Setup) (i j : Party G) (s s' : Party G → Dig) (h h' rid r : Dig),
  (s j = s' i → Wish.real i s h (.flow j none rid true) = Wish.real j s' h' (.flow i none rid false)) ∧
  (∀ κ out, Wish.real i s h (.flow j κ rid out) = (keyOf i s j κ >>= fun k => Wish.real i (fun _ => k) h (.flow j none rid out))) ∧
  (i < j → (∀ o, (fun u : PairStreams => u .online) <$> fixed o (Wish.real i s h (.flow j none rid true)) = PMF.pure (o (.inl (.inl (.inr (.keyed (s j) (.pad rid (pairOf i j)))))))) ∧
    (∀ o, fixed o (Want.real i s h (.deposit r rid {i, j})) = PMF.pure (nth (o (.inr (.keyed (s j) (.pad rid (pairOf i j))))))) ∧ ∀ a b, (j, i) ≠ pairOf a b) ∧
  (∀ (N : Setting G Unit) parts row f, N.input (.hash (.rid parts row)) = some f → (∀ x y, N.input (.hash (.deposit x y)) ≠ some f) ∧
    (∀ th fast ts msg, N.input (.hash (.opening th fast ts msg)) ≠ some f) ∧ ∀ v z, N.input (.hash (.context v z)) ≠ some f) ∧
  (G.n = 128 → (Gains.counted (2 ^ 128 + 4 * 2 ^ 59)).collide 1 (own G (2 ^ 59 + 128)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 256 ∧
    ((Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 128)).under (· + 1) (4 * 2 ^ 59)).collide 1 (own G (2 ^ 59 + 128)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 119)
/-- Among 128 members with T = 64 and 63 corrupt, the premises hold at 2^59 - 128 steps, where the terms for runs lie between 2^-103 and 2^-102. They fail at 2^59 steps in each set-up with a machine. -/
def AtLastStep : Prop := (∃ G : Setup, G.n = 128 ∧ #(G.members 0) = 128 ∧ G.threshold 0 = 64 ∧ G.f 0 = 63 ∧ #G.corrupt = 63 ∧ G.maxKeys = 2 ^ 23 ∧
    Fits G (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * (2 ^ 59 - 128)) (2 ^ 59 - 128 + G.n) ∧ 1 / 2 ^ 103 ≤ checkError G ∧ checkError G ≤ 1 / 2 ^ 102) ∧
  ∀ (G : Setup) n, 0 < G.n → ¬ Fits G n (2 ^ 59 + G.n)
/-- After at most 96 fixed bids at chosen tables, a named share modulo q wins the goal on secrets, within the premises on counts and with no credit for a ciphertext with two secrets. -/
def SecretWon : Prop := ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : List (Party G × Bid)) (i : Party G) (k : KeyInfo) (v : _), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  Fits G (2 ^ 128 + 4 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧ l.length ≤ 96 ∧
  ∃ y ∈ (fixed (tableAt g f e 0) ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => sending T K l)).support,
    ¬ RealKem.Twice K T.wire (asRead y.2) ∧ fixed (tableAt g f e 0) ((RealKem.exposed T.wire (.modQ i k v) (RealKem.plain (asRead y.2))).via (T.oracle (fun _ => []) [])) = .pure True
end MoulinHelped.Sealed.OnBytes.Keys.Making
