import MoulinHelped.Sealed.Keys.Stored.Pairs
/-! # Stored shares of helped Moulin under the sealed layer: both events at once, no cap, and what stays

The two events of `Keys/Stored/Statement` together cost the terms of the layer once. So all shares that honest machines stored under one key generation lie at members and fit one key, at that bound.
The caps on identifiers leave the goal once they reach the steps and the corrupt machines together, and the term for each key is then charged for each step. Records only grow,
and they match the steps that stored, one by one. Outside the event on names the honest holders of one sharing form one pair key, and a key once formed stays.

*Figures*, at 256 machines and 2^128 classical calls. With caps just above the steps, the bound is at most 2^-91 at 2^54 steps (2^-90 for 2^128 calls in superposition in 2^32 layers with 2^64
classical calls) and 2^-81 at 2^64 steps, the most that the premises allow. With 2^23 keys it is at most 2^-110 at 2^64 steps, where the term 2^17 M^2 / 2^256 for equal coins and
ciphertexts leads. The limits of `Keys/Stored/Statement` and `Keys/Stored/Pairs` hold. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
variable {G : Setup} {W : Wire G}

/-- Either event within the budget, and within the caps if cap is set. -/
def broken (cap : Bool) : Goal (layered W) Unit := fun _ g => do
  pure (((← (kept g).torn.via fun z => .ask (.inl (.inl z)) .ret) ∨ Unpaired g) ∧ Budget g.log ∧ (cap → Capped g.log))
/-- The terms of the game and the added term of the layer. -/
def charge (v : Gains) (G : Setup) (M : ℕ) : ℝ := G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146 + addedTerm v G (own G M) M
/-- Both events at once, against classical and against quantum adversaries. -/
def Joint : Prop := ∀ (G : Setup) (W : Wire G) M, Room G M → M ≤ 2 ^ 64 →
  (∀ n A, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → risk W (broken true) A ≤ charge (.counted n) G M) ∧
  ∀ n d h (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Unit), A.Caps Threshold.Move.isOracle 1 n d h →
    Sends Threshold.Move.isOracle A.shadow M → √(risk W (broken true) A.shadow) ≤ √(charge (.quantum n d h) G M) + rootTerm (.quantum n d h) G (own G M) M
/-- The caps leave the goal once they reach the steps and the corrupt machines together. -/
def Uncapped : Prop := ∀ (G : Setup) (W : Wire G) M A, Sends Threshold.Move.isOracle A M → #G.corrupt + M ≤ G.maxKeys → #G.corrupt + M ≤ G.maxReshares →
  risk W (broken false) A ≤ risk W (broken true) A
/-- The two claims joined: the bound with no cap in the goal. -/
def NoCap : Prop := ∀ (G : Setup) (W : Wire G) M, Room G M → M ≤ 2 ^ 64 → G.n + M ≤ G.maxKeys → G.n + M ≤ G.maxReshares →
  (∀ n A, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → risk W (broken false) A ≤ charge (.counted n) G M) ∧
  ∀ n d h (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Unit), A.Caps Threshold.Move.isOracle 1 n d h →
    Sends Threshold.Move.isOracle A.shadow M → √(risk W (broken false) A.shadow) ≤ √(charge (.quantum n d h) G M) + rootTerm (.quantum n d h) G (own G M) M
/-- The figures of the header. -/
def MoreFigures : Prop := let c := Gains.counted (2 ^ 128); let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  let free (G : Setup) (M : ℕ) := G.n = 256 ∧ Room G M ∧ G.n + M ≤ G.maxKeys ∧ G.n + M ≤ G.maxReshares
  (∃ G, free G (2 ^ 54) ∧ charge c G (2 ^ 54) ≤ 1 / 2 ^ 91 ∧ (√(charge v G (2 ^ 54)) + rootTerm v G (own G (2 ^ 54)) (2 ^ 54)) ^ 2 ≤ 1 / 2 ^ 90) ∧
  (∃ G, free G (2 ^ 64) ∧ charge c G (2 ^ 64) ≤ 1 / 2 ^ 81) ∧ ∃ G : Setup, G.n = 256 ∧ G.maxKeys = 2 ^ 23 ∧ G.n + 2 ^ 64 ≤ G.maxReshares ∧ Room G (2 ^ 64) ∧ charge c G (2 ^ 64) ≤ 1 / 2 ^ 110
/-- The model has no erasure. A move leaves the records of each machine in place. On each path the public parts of the records of a machine are those under which its steps stored, in order. -/
def Grows : Prop := ∀ (G : Setup) (W : Wire G) (o : (z : Oracle G) → Oracle.Ans G z),
  (∀ x g, ∀ y ∈ (fixed o ((model W).answer x g)).support, ∀ i, (g.state i).2.records <+: (y.2.state i).2.records) ∧
  ∀ (α : Type) (A : Threshold.Adversary (layered W) α), ∀ y ∈ (fixed o ((model W).play G.corrupt A)).support, ∀ i, (y.2.state i).2.records.map (·.1) =
    y.2.log.events.reverse.filterMap fun | .step j _ _ z _ => if j = i then z.stored else none | _ => none
/-- On each path outside the event on names, two honest holders of one sharing hold one name and form one key from it. -/
def Paired : Prop := ∀ (G : Setup) (W : Wire G) (α : Type) (o : (z : Oracle G) → Oracle.Ans G z) (A : Threshold.Adversary (layered W) α), G.Ok →
  ∀ y ∈ (fixed o ((model W).play G.corrupt A)).support, ¬ Unpaired y.2 → ∀ i j, j ≠ i → ¬ y.2.log.Corrupt i → ¬ y.2.log.Corrupt j →
    ∀ r ∈ (y.2.state i).2.records, ∀ r' ∈ (y.2.state j).2.records, r'.1 = r.1 → ∃ h, r.2.2 j = some h ∧ r'.2.2 i = some h ∧
      ∀ u ∈ (formed W o y.2 i j h y.2.shared).support, ∀ u' ∈ (formed W o y.2 j i h u.2).support, u.1 = u'.1
/-- The later state z' of the KEM keeps who made each ciphertext and each secret that z holds. -/
def Vault.Before (z z' : Vault G) : Prop := z.knows ⊆ z'.knows ∧ ∀ x k, z.secrets.lookup x = some k → z'.secrets.lookup x = some k
/-- Each call of the KEM leads to a later state. A key that machine i formed from a name whose ciphertext it made is formed again at each later state, by i, and by j if
j made its ciphertext. -/
def KeyStays : Prop := ∀ (G : Setup) (W : Wire G) (o : (z : Oracle G) → Oracle.Ans G z),
  (∀ c (x : Kem G) z, ∀ y ∈ (fixed o (x.serve c z)).support, z.Before y.2) ∧
  ∀ (g g' : Config (layered W)) i j h z z', i ≠ j → (some i, j, h.from i j) ∈ z.knows → ∀ u ∈ (formed W o g i j h z).support, u.2.Before z' →
    (∀ u' ∈ (formed W o g' i j h z').support, u'.1 = u.1) ∧ ((some j, i, h.from j i) ∈ z'.knows → ∀ u' ∈ (formed W o g' j i h z').support, u'.1 = u.1)
/-- A state later than a later one is later, and any code of a machine and any moves lead to a later state. On each path a machine has made its ciphertext in each name
that its records and its processes hold, and each ciphertext that a process has sent to a partner. With `KeyStays` this gives one key for each two uses of a stored name on one
path, a join that is not stated. -/
def Later : Prop := ∀ (G : Setup) (W : Wire G) (α : Type) (o : (z : Oracle G) → Oracle.Ans G z),
  (∀ a b c : Vault G, a.Before b → b.Before c → a.Before c) ∧
  (∀ bad i (p : Real G α) z, ∀ y ∈ (fixed o (p.serve ((layered W).link bad i) z)).support, z.Before y.2) ∧
  (∀ (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) g, ∀ y ∈ (fixed o (p.serve (model W).answer g)).support, g.shared.Before y.2.shared) ∧
  ∀ A : Threshold.Adversary (layered W) α, G.Ok → ∀ y ∈ (fixed o ((model W).play G.corrupt A)).support, ∀ i j, (∀ h,
    (∃ r ∈ (y.2.state i).2.records, r.2.2 j = some h) ∨ (∃ p, ∃ a ∈ (y.2.state i).2.procs p, a.ring j = some h) → (some i, j, h.from i j) ∈ y.2.shared.knows) ∧
    ∀ p, ∀ a ∈ (y.2.state i).2.procs p, j ∈ mates i a.proc.t → (some i, j, a.sent j) ∈ y.2.shared.knows
end MoulinHelped.Sealed.Keys
