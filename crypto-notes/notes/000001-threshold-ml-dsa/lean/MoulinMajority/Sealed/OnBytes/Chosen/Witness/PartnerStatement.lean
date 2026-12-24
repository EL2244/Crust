import MoulinMajority.Sealed.OnBytes.Chosen.Statement
/-! # The steps toward a corrupt partner

The machines of `Chosen/Process` branch on the set of corrupt parties, which no real party knows. The first four claims test this branch: the word of the start, the ciphertext, the name of the key and the key. Two
more say that the test on labels refuses nothing, and count the calls behind the relay. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof

/-- At each table of answers, the start shows for each partner the ciphertext that the answer to send gives, and keeps the task, this answer and the bytes of the committee. -/
def StartShows : Prop := ∀ (G : Setup) (W : Wire G) (a : (x : Wish G) → x.Ans) (d : Desk G) i p ρ s parts y v, d.holds W (.keygen ρ) parts = some v →
  d.procs p = none ∧ (Task.keygen (G := G) ρ).Ok ∧ i ∈ everyone (.keygen ρ) → parts.getD 3 [] = List.ofFn (a (.cohort y) : Dig) →
  let r := Hop.eval a (d.step i W (.inr (.start p (.keygen ρ) s parts y))); let l := (mates i (.keygen ρ)).sort (· ≤ ·)
  r.1.cts = (l.map fun j => (W.sealed y j (a (.send s ⟨.keygen ρ, parts, W.keyIn y j⟩ j))).1) ∧
  ∃ z ∈ r.2.procs p, z.proc.t = .keygen ρ ∧ z.about = y ∧ z.proc.parts = parts ∧ ∀ j ∈ l, z.sent j = a (.send s ⟨.keygen ρ, parts, W.keyIn y j⟩ j)
/-- The first reply leaves the process live on its task, and names the key toward each partner by the hash in the task, the kept secret and the two ciphertexts. -/
def GreetNames : Prop := ∀ (G : Setup) (W : Wire G) (a : (x : Wish G) → x.Ans) (z : Seat G) i nonces cts (list : Listing G) own,
  list i = a (.cts ⟨only (mates i z.proc.t) cts, i, z.proc.t, own⟩) → nonces i = z.proc.nonce →
  ∃ w b, Hop.eval a (z.greet i W nonces cts list own) = some (w, b, none) ∧ b.proc.live = z.proc.live ∧ b.proc.t = z.proc.t ∧ ∀ j ∈ mates i z.proc.t,
    let x := W.sealed z.about j (z.sent j); let cx := z.proc.parts.getD 3 []
    b.ring j = some (if i < j then ((cx, x.2), x.1, cts j) else ((cx, x.2), cts j, x.1))
/-- The ciphertext that the answer to send gives for a member, honest or not, is encapsulation under the listed key, on the coins of the task and this key. -/
def OneSend : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (i j : Party G) spare hedge s t parts (y : Bytes) (b : RealKem.Purse G) (o : (z : Oracle G) → Oracle.Ans G z),
  j ∈ G.members T.home → T.Takes b.pk K i y →
  (fun r => ((T.wire K).sealed y j r.1).1) <$> fixed o ((Wish.real i spare hedge (.send s ⟨t, parts, keyAt y j⟩ j)).serve (RealKem.Purse.use K i) b) =
    .pure (RealKem.encaps K (keyAt y j) (o (.inr (.coins (o (.inl (.inr (.secret (o (.inl (.inr (.draw hedge s)))) i (s.1 % 2 ^ 64))))) ⟨t, parts, keyAt y j⟩ i j)))).1
/-- A corrupt member that lists the key of its own seed u forms the pair key of honest i from u, the ciphertext that i sent and its own encapsulation, and both
halves are values of PRF at the inputs of specs/moulin-majority-bytes.md. -/
def CorruptPair : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem), (∀ i j : Party G, i ≠ j → j ∈ G.corrupt → ∀ s (b : RealKem.Purse G) (u : Dig) (m m' : Short) (cx y : Bytes),
    keyAt y j = (K.gen u).1 → ∀ o : (z : Oracle G) → Oracle.Ans G z,
    let x := (T.wire K).sealed y j (pad m); let c := RealKem.encaps K (K.gen b.seed).1 m'
    let h : Handle G := if i < j then ((cx, x.2), x.1, c.1) else ((cx, x.2), c.1, x.1)
    RealKem.decaps K u x.1 = (RealKem.encaps K (K.gen u).1 m).2 → RealKem.decaps K b.seed c.1 = c.2 →
    Prod.fst <$> fixed o ((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b) =
      .pure fun n => (o (.inr (.half (RealKem.decaps K u x.1) i j h.bare)) : Dig) n ^^^ (o (.inr (.half c.2 j i h.bare)) : Dig) n) ∧
  ∀ pk k (a b : Party G) (h : Handle G), a ∈ G.members T.home → b ∈ G.members T.home → h.1.1.length = 64 →
    T.input pk (.half k a b h.bare) = some (.prf (List.ofFn k) (label "pair") (encode [part a, part b, h.1.1, List.ofFn h.2.1, List.ofFn h.2.2]))
/-- Bytes that a party takes let runs start: the strings in the labels differ. -/
def TakesLabels : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (pk : Party G → Bytes) i y, G.Ok → T.Takes pk K i y → T.Labelled pk
/-- The counts of the reduction for forgeries, and of the two solvers for the plain goal, behind the relay. -/
def JoinedCounts : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (n M S : ℕ) (A : Threshold.Adversary (onBytes T K G) Claim), G.Ok →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let B := (relay T K G _).run A
  (∀ i, Law.Calls Move.isOra ((RealKem.unlayer K (T.wire K)).run B i) (n + 4 * M + own G (M + G.n))) ∧ Common.Sends Move.isOra ((RealKem.unlayer K (T.wire K)).run B) (moves (M + G.n)) ∧
  ∀ named pk, Law.Calls (· matches .enc _) ((RealKem.solver K named (T.wire K) forged).run B pk) (2 ^ 8 * S) ∧
    Law.Calls (· matches .dec ..) ((RealKem.solver K named (T.wire K) forged).run B pk) (2 ^ 3 * (M + G.n) * (G.n + 2 ^ 8))
end MoulinMajority.Sealed.OnBytes.Chosen.Making
