import MoulinHelped.Sealed.OnBytes.ChosenMoves.Statement
/-! # Helped Moulin: the steps toward a corrupt partner

The machines of `ChosenMoves/Process` branch on the set of corrupt parties, which no real party knows. The first four claims test this branch: the word of the start, the name of the key, the ciphertext and the key. One
more counts the calls behind the relay. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof

/-- At each table of answers, a start shows for each partner the ciphertext that the answer to send gives, and keeps this answer, the task, its nonce and the bytes of the committees, in a live process at depth 0. -/
def StartShows : Prop := ∀ (G : Setup) (W : Wire G) (a : (x : Wish G) → x.Ans) (d : Desk G) i p t s parts y v, d.holds i W t parts = some v →
  d.procs p = none ∧ t.Ok ∧ i ∈ everyone t → Hop.eval a (admits t y parts) = true →
  let r := Hop.eval a (d.step i W (.inr (.start p t s parts y))); let l := placed t (mates i t); let c (j : Party G) : Ct := a (.send s ⟨bare t, parts, W.keyIn (listing t y j) j⟩ j)
  r.1.cts = (l.map fun j => (W.sealed (listing t y j) j (c j)).1) ∧ ∃ z ∈ r.2.procs p, z.about = y ∧ z.proc.parts = parts ∧ (z.proc.t = t ∧ r.1.word = .nonce z.proc.nonce ∧ z.proc.live ∧ z.proc.depth = 0) ∧ ∀ j ∈ l, z.sent j = c j
/-- The first reply names the key toward each partner by the hash of the committee or of the task, the kept secret, the two committees and the two ciphertexts. The process stays as live as it was, on its task, and has begun its run. -/
def GreetNames : Prop := ∀ (G : Setup) (W : Wire G) (a : (x : Wish G) → x.Ans) (z : Seat G) i nonces cts (list : Listing G) own,
  list i = a (.cts ⟨only (mates i z.proc.t) cts, i, z.proc.t, own⟩) → nonces i = z.proc.nonce →
  ∃ w b, Hop.eval a (z.greet i W nonces cts list own) = some (w, b, none) ∧ (b.proc.live = z.proc.live ∧ b.proc.t = z.proc.t ∧ b.proc.memory.batch.isSome) ∧ ∀ j ∈ mates i z.proc.t,
    let t := z.proc.t; let x := W.sealed (listing t z.about j) j (z.sent j); let n : Made := ⟨Hop.eval a (contextOf t z.proc.parts), x.2, t.committee, target t⟩
    b.ring j = some (if i < j then (n, x.1, cts j) else (n, cts j, x.1))
/-- The ciphertext that the answer to send gives for a member of a committee that the bytes list, honest or not, is encapsulation under the listed key, on the coins of the task and this key. -/
def OneSend : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (i j : Party G) spare hedge s t parts (y : Bytes) ρ (b : RealKem.Purse G) (o : (z : Oracle G) → Oracle.Ans G z),
  j ∈ G.members ρ → Lists b.pk y ρ →
  (fun r => ((wire K G).sealed y j r.1).1) <$> fixed o ((Wish.real i spare hedge (.send s ⟨t, parts, keyAt y j⟩ j)).serve (RealKem.Purse.use K i) b) =
    .pure (RealKem.encaps K (keyAt y j) (o (.inr (.coins (o (.inl (.inr (.secret (o (.inl (.inr (.draw hedge s)))) i (s.1 % 2 ^ 64))))) ⟨t, parts, keyAt y j⟩ i j)))).1
/-- A corrupt party that lists the key of its own seed u forms the pair key of honest i from u, the ciphertext that i sent and its own encapsulation, and both
halves are values of PRF at the inputs of specs/moulin-majority-bytes.md, in key generation and in a resharing. -/
def CorruptPair : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem), (∀ i j : Party G, i ≠ j → j ∈ G.corrupt → ∀ s (b : RealKem.Purse G) (u : Dig) (m m' : Short) (n : Made) (y : Bytes),
    keyAt y j = (K.gen u).1 → ∀ o : (z : Oracle G) → Oracle.Ans G z,
    let x := (wire K G).sealed y j (pad m); let c := RealKem.encaps K (K.gen b.seed).1 m'
    let h : Handle G := if i < j then ({ n with own := x.2 }, x.1, c.1) else ({ n with own := x.2 }, c.1, x.1)
    RealKem.decaps K u x.1 = (RealKem.encaps K (K.gen u).1 m).2 → RealKem.decaps K b.seed c.1 = c.2 →
    Prod.fst <$> fixed o ((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b) =
      .pure fun k => (o (.inr (.half (RealKem.decaps K u x.1) i j h.bare)) : Dig) k ^^^ (o (.inr (.half c.2 j i h.bare)) : Dig) k) ∧
  ∀ pk (top : Made → Bytes) k (a b : Party G) (h : Handle G), let m := h.bare.1; let R := G.members m.new
    a ∈ G.members m.old ∪ R → b ∈ G.members m.old ∪ R → (G.members m.old).Nonempty → R.Nonempty → m.cx.length = 62 → (top m).length = 2 →
    further pk top (.half k a b h.bare) = some (.prf (List.ofFn k) (label "pair") (encode (if m.old = m.new then [le 1 (G.point a), le 1 (G.point b), top m ++ m.cx, List.ofFn h.2.1, List.ofFn h.2.2] else
      let y := if (a < b ↔ number R a < number R b) then h.2 else h.2.swap; [le 2 (number R a), le 2 (number R b), top m ++ m.cx, List.ofFn y.1, List.ofFn y.2])))
/-- The counts of the reduction for forgeries, and of the two solvers for the plain goal, behind the relay. -/
def JoinedCounts : Prop := ∀ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (n M S : ℕ) (A : Threshold.Adversary (onBytes K G) Claim), G.Ok →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let B := (relay T K G _).run A
  (∀ i, Law.Calls Move.isOra ((RealKem.unlayer K (wire K G)).run B i) (n + 5 * M + own G (M + G.n))) ∧ Common.Sends Move.isOra ((RealKem.unlayer K (wire K G)).run B) (moves (M + G.n)) ∧
  ∀ named pk, Law.Calls (· matches .enc _) ((RealKem.solver K named (wire K G) forged).run B pk) (2 ^ 8 * S) ∧
    Law.Calls (· matches .dec ..) ((RealKem.solver K named (wire K G) forged).run B pk) (2 ^ 3 * (M + G.n) * (G.n + 2 ^ 8))
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
