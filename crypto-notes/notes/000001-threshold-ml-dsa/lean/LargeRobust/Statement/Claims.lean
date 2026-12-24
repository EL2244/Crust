import LargeRobust.Statement.Steps

/-! # Robust Frazil for large groups: votes, and the theorem over the steps after the message

**Model.** As in LargeTables/Statement/Claims: classical oracles, a uniform matrix, static corruption, exact noise, one key and no copied state. Batches,
Commit, the sums of the three steps, votes and shown keys are ideal, as Steps says. So the claims cover Lemma 3 of proofs/tables-large-robust.md, but for a true P in (d), and the part of its Theorem 5 that reads the hops with
burns. They do not cover its Lemmas 2 and 4. Wire/Translator joins the steps after Commit to messages. The bound here leaves out the terms of ML-KEM, keys and repairs, n_cl
times forgery of ML-DSA-87, and, with F as an oracle at 2^128 calls, up to 2^-125 (Theorem 5 there), 2^-120.8 and 2^-126 (proofs/frazil-large.md). The last three
lie above 2^-127.3, and under the floor from 2^45 attempts on. Streams from AES add about 2^-29 to 2^-19 over 2^64 batches of 68 attempts among 100 holders,
counted as work, with kits, repairs and key generation left out. A message is *new* if no list on it is complete. No claim says that honest holders answer or
sign.

**The forger** is that of LargeTables, around the adversary with its book and an *adapter*, which it runs once. The adapter draws the coin and the value of
burnt items itself if they have not shown, and from then on it asks the vault below for no coin, number or verdict on such a list. It asks for a verdict once,
and answers bits, responses and tests of
points from what has shown. The remarks on costs and counts there hold here too, and the operations of the rings, for a finite E, and equality on views and votes are taken as cheap. -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal bits smoothFactor)
open MoulinTables (Name Item)
open LargeTables (Profile Listing Long loss)
variable {p : Profile} {W : Wires p} (C C' : Finset p.Party) (Q : ℕ)

/-! ## Lemma 3 of proofs/tables-large-robust.md -/
variable (W) in
/-- The premises: a profile and rings in bounds, and a set C⁺ ⊇ C of f holders. -/
structure Bounded : Prop where (ok : W.Ok) (sub : C ⊆ C') (card : #C' = p.f)
/-- Each end of a run beside the true vault, under any function for the hash, meets Φ. -/
def Always (Φ : ∀ {p : Profile} {W : Wires p}, Finset p.Party → Finset p.Party → Key → Book W → Vault W → Prop) : Prop :=
  ∀ (p : Profile) (W : Wires p) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary W α) (H : Bytes → Out) (key : Key), Bounded W C C' →
    ∀ e ∈ (fixed H ((around C C' Q A).serve (keeper key) {})).support, Φ C C' key e.1.2 e.2
/-- N - f holders have voted so, or are corrupt. -/
def Book.Quorum (B : Book W) (w : Vote W) : Prop := ∃ G, B.Counts C G (p.N - p.f) w
/-- The lists share an item. -/
def Shares (l l' : Listing p) : Prop := ∃ y ∈ LargeTables.Listing.all l, y ∈ LargeTables.Listing.all l'
/-- The list is complete, all honest members have sent Number on d₂ with the true coin, and P has the true value in the slot and the true point at each holder. -/
def Book.True (key : Key) (B : Book W) (V : Vault W) (v : View W) : Prop := (∃ r ∈ B.records v.list.coin, r.list = v.list) ∧ B.Agreed C v.second ∧
  v.toss = some (V.base.coins v.list.coin) ∧ ∃ c ∈ v.chal, ∃ P ∈ v.poly, P.eval W.slot = V.value key v.attempt v.kit c ∧
    ∀ j, P.eval (W.pts.x j) = W.pts.fill W.slot C' (V.value key v.attempt v.kit c) 0 j
/-- **(a)** For an item at most one view gets N - f votes under burn, and then no other list on this item is complete. -/
def OneBurn : Prop := Always fun C _ _ B _ => ∀ v, B.Quorum C (.burn v) → (∀ v', B.Quorum C (.burn v') → Shares v.list v'.list → v' = v) ∧
  ∀ n, ∀ r ∈ B.records n, Shares v.list r.list → r.list = v.list
/-- **(b)** If a view of d₂ does, Release is never complete on this list. No other claim of this file reads this, and the proof of Wire.Translates does. It is
the reason for the ideal test of ξ'_j. -/
def NoRelease : Prop := Always fun C _ _ B _ => ∀ v, B.Quorum C (.burn v) → v.poly = none → ∀ u, u.list = v.list → u.poly ≠ none → ¬ B.Agreed C u
/-- **(c)** If a view of d₃ does, it is true. The ideal test of ξ_j gives a complete Number on the true coin, or (D2), so the claim adds that the case of (D2)
gives no exception and that the value and the points of P are true. -/
def TrueBurn : Prop := Always fun C C' key B V => ∀ v, B.Quorum C (.burn v) → v.poly ≠ none → B.True C C' key V v
/-- **(d)** An honest holder sends (E4) or (Z2) only on a list whose Number is complete on the true coin, for its challenge, and whose true number passes. For (Z2)
the ideal test of ξ'_j gives the pass. -/
def OnlyPasses : Prop := Always fun {_ W} C _ key B V => ∀ v ∈ B.released, (∃ r ∈ B.records v.list.coin, r.list = v.list) ∧ B.Agreed C v.second ∧
  v.toss = some (V.base.coins v.list.coin) ∧ ∃ c ∈ v.chal, V.Bit v.kit (W.tr (V.value key v.attempt v.kit c))
/-- On each path of a run, a point on P is tested only after the value for this attempt, kit and challenge has shown, and a kit shows a value for one pair only. -/
def Tested {α : Type} : Code W α → (Name → Option (Name × Chal)) → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Tested (k b) s
  | .ask (.inr (.number a κ c _)) k, s => (∀ y ∈ s κ, y = (a, c)) ∧ ∀ r, Tested (k r) (update s κ (some (a, c)))
  | .ask (.inr (.onP _ a κ c ..)) k, s => s κ = some (a, c) ∧ ∀ r, Tested (k r) s
  | .ask _ k, s => ∀ r, Tested (k r) s
/-- **The last sentence of (c),** where a complete Number shows the value also on a false coin, and one number for each kit, whatever the replies are. -/
def TestsShown : Prop := ∀ (p : Profile) (W : Wires p) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary W α), Bounded W C C' →
  Tested (around C C' Q A) fun _ => none

/-! ## The forger -/
variable (W) in
/-- What the adapter keeps: the coins and values that have shown, and the verdicts. -/
structure Link where
  (coins : Name → Option p.Toss := fun _ => none) (values : Name → Option W.F := fun _ => none) (verdicts : Name → Option (Option (Vec 5 Fq)) := fun _ => none)
/-- The verdict, which is asked for once. -/
def Link.verdict (s : Link W) (a κ : Name) (c : Chal) (D : Long) : LargeTables.Code p (Option (Vec 5 Fq) × Link W) := (s.verdicts a).elim
  ((fun z : Option (Vec 5 Fq) => (z, { s with verdicts := update s.verdicts a (some z) })) <$> LargeTables.vault (.verdict a κ c D)) fun z => pure (z, s)
def adapt : (x : Bytes ⊕ Ask W) → Link W → LargeTables.Code p (Two (fun _ => Out) Ask.Reply x × Link W)
  | .inl x, s => (·, s) <$> LargeTables.hash x
  | .inr .key, s => (·, s) <$> LargeTables.vault .key | .inr (.nonce a), s => (·, s) <$> LargeTables.vault (.nonce a)
  | .inr (.kit κ), s => (·, s) <$> LargeTables.vault (.kit κ) | .inr (.coin n), s => (·, s) <$> LargeTables.vault (.coin n)
  | .inr (.commit a G y), s => (·, s) <$> LargeTables.vault (.commit a G y) | .inr (.plus κ l i), s => (·, s) <$> LargeTables.vault (.plus κ l i)
  | .inr (.complete l), s => (s.coins l.coin).elim
      ((fun κ : p.Toss => (κ, { s with coins := update s.coins l.coin (some κ) })) <$> LargeTables.vault (.complete l)) fun κ => pure (κ, s)
  | .inr (.toss n), s => (s.coins n).elim ((fun κ => (κ, { s with coins := update s.coins n (some κ) })) <$> sample (unif p.Toss)) fun κ => pure (κ, s)
  | .inr (.number a κ c done), s => (s.values κ).elim (do
      let y ← sample (unif W.F)
      let y ← if done then withTrace y <$> LargeTables.vault (.number a κ c) else pure y
      pure (y, { s with values := update s.values κ (some y) })) fun y => pure (y, s)
  | .inr (.verdict a κ c D), s => s.verdict a κ c D
  | .inr (.bit a κ c D), s => (fun r => (r.1 ≠ none, r.2)) <$> s.verdict a κ c D
  | .inr (.response a _), s => pure ((s.verdicts a).join.getD 0, s)
  | .inr (.onP j _ κ _ G P), s => pure (P.eval (W.pts.x j) = W.pts.fill W.slot G ((s.values κ).getD 0) 0 j, s)
  | .inr (.onB j a _ _ G R), s => pure (R.eval (W.ptsE.x j) = W.ptsE.fill W.slotE G (if (s.verdicts a).join ≠ none then 1 else 0) 0 j, s)
/-- The key-only forger. -/
def forger (A : Adversary W (Bytes × Sig)) (k : Public) : P (Bytes × Sig) :=
  toNma (LargeTables.bare p) ((·.1.1) <$> (around C C' Q A).serve adapt {}) k

/-! ## The theorem -/
/-- The adversary makes at most h calls of the hash and m other calls, and at most g of these are calls of H₊ or requests of Number. -/
def Adversary.Calls {α : Type} (A : Adversary W α) (h m g : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧ Law.Calls Sum.isRight A m ∧
  Law.Calls (fun | .inr (.plus ..) | .inr (.number ..) => true | _ => false) A g
def endTerm (A : Adversary W (Bytes × Sig)) (h m : ℕ) : ℝ := World.rom.nma65 true (forger C C' Q A) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **The bound of LargeTables.Unforgeable holds with burns, disputes and the long release,** and so do its numbers. The loss does not change. -/
def Unforgeable : Prop := ∀ (p : Profile) (W : Wires p) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary W (Bytes × Sig)) (h m g : ℕ) (a : ℝ),
  Bounded W C C' → Q ≤ 2 ^ 65 → A.Calls h m g →
  Pr (game C C' Q A) ≤ p.floor Q h m g + smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * endTerm C C' Q A h m ^ (1 - 1 / 256 : ℝ) ∧
  Pr (game C C' Q A) ≤ p.floor Q h m g + 2 ^ (0.19 + a / 256) * max (endTerm C C' Q A h m) (bits a)
/-- The forger calls the hash at most h + 544 m times, and the bound in numbers ends in the lattice problems, at written solvers that run the forger once. -/
def ToLattices : Prop := ∀ (p : Profile) (W : Wires p) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary W (Bytes × Sig)) (h m g : ℕ) (a : ℝ),
  Bounded W C C' → Q ≤ 2 ^ 65 → A.Calls h m g → (∀ k, Law.Calls (fun _ => true) (forger C C' Q A k) (h + 544 * m)) ∧
  Pr (game C C' Q A) ≤ p.floor Q h m g + 2 ^ (0.19 + a / 256) * max (MoulinTables.latticeTerm (forger C C' Q A) h m) (bits a)

end LargeRobust
