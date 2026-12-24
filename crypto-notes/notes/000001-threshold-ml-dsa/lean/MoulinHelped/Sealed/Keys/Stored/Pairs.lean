import MoulinHelped.Sealed.Keys.Stored.Statement
import MoulinHelped.Sealed.Keys.Witness
/-! # Stored shares of helped Moulin under the sealed layer: from names to pair keys, and a control on names

`Keys/Stored/Statement` bounds the chance that two holders of one sharing hold two names of their pair key. Here, on each path and with no budget, two honest machines
that hold one name form one key from it, since each has made the ciphertext that it sent. `Keys/Stored/More` joins the two claims to equal pair keys among the honest holders
of one sharing, and shows that a key once formed stays. A control shows that the event on names can be reached: at chosen oracles, a network changes the ciphertexts that it hands over, all
tests pass, and the holders store under two names.

Limits. The claim on keys reads the ideal KEM, which never fails. It compares the two keys as they are formed one after the other at the end of a path, and it does not say
that a key is hidden. In the control all names hold one ciphertext as sent, and the change reads no sender, so it hits all partners of a member. In the proof all halves of pair keys are 0, so both ends still hold one key, and no run shows two keys. The control has the limits of `Keys/Stored/Control`, covers key generation alone, and does not reach the
half of the event on membership. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup} (W : Wire G)

/-- The key that machine i forms toward j from the name h, at the table o and the state z of the KEM. -/
def formed (o : (z : Oracle G) → Oracle.Ans G z) (g : Config (layered W)) (i j : Party G) (h : Handle G) (z : Vault G) : PMF (Dig × Vault G) :=
  fixed o ((keyOf i (g.state i).1.1 j (some h)).serve ((layered W).link g.log.Corrupt i) z)
/-- On each path, two machines whose records hold one name toward each other form one key from it. -/
def SameKey : Prop := ∀ (G : Setup) (W : Wire G) (α : Type) (o : (z : Oracle G) → Oracle.Ans G z) (A : Threshold.Adversary (layered W) α), G.Ok →
  ∀ y ∈ (fixed o ((model W).play G.corrupt A)).support, ∀ i j h, i ≠ j → (∃ r ∈ (y.2.state i).2.records, r.2.2 j = some h) →
    (∃ r ∈ (y.2.state j).2.records, r.2.2 i = some h) → ∀ u ∈ (formed W o y.2 i j h y.2.shared).support, ∀ u' ∈ (formed W o y.2 j i h u.2).support, u.1 = u'.1

/-- Rounds 1 and 2, where the network hands party i the ciphertext f i c in place of c. -/
def meetWith (f : Party G → Ct → Ct) (p : ℕ) (t : Task G) : Net W (Dig × (Party G → Said G)) := do
  let s := everyone t
  let y ← toEach W s fun _ => .start p t (0, 0)
  let u (i : Party G) : Dig := match (y i).word with | .nonce u => u | _ => 0
  let c (i j : Party G) : Ct := f i (((((mates j t).sort (· ≤ ·)).zip (y j).cts).lookup i).getD 0)
  let list ← each G.n fun i => (.ask (.oracle (.inr (.cts (only (mates i t) (c i))))) .ret : Net W Dig)
  pure (← hashed W (.view (← hashed W (.rid t (only s u))) {} (only s list)), ← toEach W s fun i => .give p (.greet u (c i) list))
/-- Committee 0 makes a key on the handed ciphertexts. -/
def swapping (dec : Bytes → Inner G) (N : ℕ) (f : Party G → Ct → Ct) : Net W Unit := do
  let _ ← meetWith W f 0 (.keygen 0) >>= roundsOn W dec 0 (.keygen 0) (N + 1) >>= roundOn W dec 0 (.keygen 0) true >>= roundsOn W dec 0 (.keygen 0) 5
/-- The network meets the premises of the bounds with at most M moves of any kind (the c of this clause is a test on moves). The run ends within the budget and the caps, and each member holds a share. Each record lies at a member, and its name toward another member holds the ciphertext c as
sent and f i c as taken. The event on names holds exactly if the network changed the ciphertext for some member, and then the goal has a chance above 0. -/
def Swaps : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (N : ℕ) (k : KeyInfo) (c : Ct),
  G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ 1 < #(G.members 0) ∧ (∃ M ≤ 2 ^ 64, Room G M ∧ ∀ f c, Law.Calls c (swapping W dec N f) M) ∧ ∀ f, let changed := ∃ i ∈ G.members 0, f i c ≠ c
    (changed → 0 < risk W unpaired fun _ => swapping W dec N f) ∧ ∀ o', Akin o o' →
    ∃ y ∈ (fixed o' ((model W).play G.corrupt fun _ => swapping W dec N f)).support, Budget y.2.log ∧ Capped y.2.log ∧
      (∀ i ∈ G.members 0, ∃ v, (i, k, v) ∈ kept y.2) ∧ (∀ i, ∀ r ∈ (y.2.state i).2.records, i ∈ G.members r.1.committee ∧ r.1 = k ∧
        ∀ j ∈ G.members 0, j ≠ i → ∃ h ∈ r.2.2 j, h.from i j = c ∧ h.from j i = f i c) ∧ fixed o' (unpaired () y.2) = .pure changed
end MoulinHelped.Sealed.Keys
