import Freshet.Dealing.Witness.Committee
import ShortLived.Witness.Sure
/-! # Freshet, the preparation: a coordinator as a program

The coordinator here is an adversary of the preparation's game, so its moves depend on the replies alone. It leads the honest
parties of one session through the preparation (`prepare`), the two votes of a view (`votes`) and the vouches (`vouches`). It
corrupts nothing in the run: the corrupt parties stay silent, and the deal counts the honest parties. It takes the entries of
the table, with their `w₁`, as a parameter, and never asks for `give`, `spares`, `openMasters`, `columns` or `decode`.

* `OutlineExists`: a plan for such a run exists in each valid setting with room for its lots, and so at each committee.
* `CoordinatorRuns`: in each valid setting, all honest parties form one vector for each key and send a finalize vote.
* `ResponseAssembles`: the shares under the pads of these votes give the response `z = y + c s₁` of the summed lots.
* `KnownKeyWins`, a control: if key lots are 0, a forger wins the game through an honest vouch, with no forged identity key,
  and the reduction `toViews` carries the win to the views game. With no vouch the same forger loses (`NoVouchLoses`).
* `FinalizationPasses`: if key lots and nonce lots are 0, the finalization that the coordinator forms from the votes passes
  the verifier's tests with its card. At real widths this is the design's theorem on progress, which is not claimed.

`Witness.TwoSessions` runs the coordinator in two sessions, and shows that its finalizations lose the views game unless both
sessions hold one key.
No claim puts the settings with lots 0 under the premises of the one-signer bound (`Signer.Fit`). So each win that is shown
under all premises of either form of the joined bound uses forged or guessed identity keys (`Witness.Wins`). -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function
open ShortLived.Witness (zeroSig)

variable {G : Setting}
/-! ## The program -/
/-- Code of the adversary. -/
abbrev Code (G : Setting) := Prog (Move G) Move.Reply
/-- One request to each party in turn. A corrupt party gives no reply. -/
def askAll (κ : Fin G.U) (x : Ask G) : Code G (Party G → Option x.Value) := each G.N fun l => call (Move.ask κ l x)
/-- The same, with the replies dropped. -/
def tellAll (κ : Fin G.U) (x : Ask G) : Code G Unit := (fun _ => ()) <$> askAll κ x
/-- A call of an oracle. -/
def oracle (z : Point G) (d : z.Ans) : Code G z.Ans := (fun o : Option z.Ans => o.getD d) <$> call (Move.call z)
def hashH (x : Bytes) : Code G Out := oracle (.h x) 0
/-- The outline of a plan: a well-formed plan on a well-formed deal that counts the honest parties. -/
def Outline (π : Plan G) : Prop := π.Ok ∧ π.deal.Ok ∧ π.deal.counted = G.Cᶜ
/-- The outline with the digests, scores and sums of bodies that the dealers sent. -/
def fill (π : Plan G) (o : Party G → Option (DealOut G)) : Plan G :=
  { π with
    deal := { π.deal with
      hd := fun i => ((o i).map fun x => (x.hd, x.scores)).getD 0, cm := fun i => ((o i).map fun x => x.cm).getD 0 }
    sum := fun k => ∑ i, ((o (π.place (.inl k) i).1).map fun x => (x.bodies (π.place (.inl k) i).2).1).getD 0 }
/-- The value at `z` of the polynomial over `F_q` through the honest parties' values. -/
def through {M : Type} [AddCommGroup M] [Module Fq M] (y : Party G → M) (z : Fq) : M :=
  ∑ l ∈ G.Cᶜ, Locks.lag (fun j : Party G => ((j.val + 1 : ℕ) : Fq)) G.Cᶜ l z • y l
abbrev Entries (G : Setting) := Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))
/-- **The preparation.** Dealers deal and parties take. They echo the deal and the plan, and send their shares of the openings
of the key lots, which the coordinator interpolates and sends back. They form the keys and the table. The coordinator
computes the key vectors and `tab` by its own calls. -/
def prepare (κ : Fin G.U) (π₀ : Plan G) (entries : Entries G) : Code G ((Fin G.K → Vec 6 Fq) × Dig) := do
  let o ← askAll κ .deal
  let _ ← each G.N fun i => tellAll κ (.take i)
  let π := fill π₀ o
  tellAll κ (.echoDeal π.deal)
  tellAll κ (.echoPlan π)
  let sh ← askAll κ .openKeys
  let ops : Fin G.K → Fin G.D → Op := fun k i => through (fun l => ((sh l).map fun x => x k i).getD 0) 0
  let _ ← each G.K fun k => tellAll κ (.key k (ops k))
  tellAll κ (.table entries [])
  let pads ← each G.K fun k => each G.D fun i => (fun y : Dig × RangeKeys.Cover G.toSetting => y.2.1) <$>
    oracle (.commit (κ, π.place (.inl k) i) (ops k i)) 0
  let t := fun k => π.sum k - ∑ i, pads k i
  let pd ← oracle (.tab κ π t) 0
  let tab ← oracle (.g (.table (List.ofFn pd ++ []) (G.ents κ entries))) 0
  pure (t, tab)
/-- The polynomial at `X = 0` of a lock, from the rows that the honest parties showed. -/
def opened (row : Party G → G.F → G.F) : Row G :=
  epsilon fun φ => ∀ y, Locks.evalRow φ y = ∑ b ∈ G.Cᶜ, Locks.lag G.x G.Cᶜ b 0 * row b y
/-- **The two votes** on block `M` in view `v`. The notarization lists the honest parties with their checks. -/
def votes (κ : Fin G.U) (v : Fin G.V) (M : Bytes) : Code G (Row G × (Party G → Option (Views.Vote3 G.views))) := do
  let n ← askAll κ (.notarize v M)
  let φ := opened fun b y => ((n b).map fun x => x.row y).getD 0
  let w ← askAll κ (.finalize v M φ G.Cᶜ fun j => ((n j).map fun x => x.chk).getD 0)
  pure (φ, w)
/-- The five ring elements at the slots of packed shares. -/
def atSlots (z : Party G → Share G) : Vec 5 Fq := fun idx =>
  if h : idx.divNat.val / G.ν < G.views.Gp then
    through (fun l => z l (finProdFinEquiv (⟨_, h⟩, idx.modNat))) (-((idx.divNat.val % G.ν + 1 : ℕ) : Fq))
  else 0
/-- The hints that mark where the high bits of `A z - c t₁ 2^d` differ from `w₁`. -/
def hints (pk : PK) (z : Vec 5 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) : Vec 6 Bool := fun i =>
  decide (highBits (pk.A.app z - scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i ≠ w1 i)
/-- **The finalization.** The coordinator opens the second lock, takes the pads off the shares, interpolates the response and
adds the hints that lead to `w₁`. -/
def assemble (pk : PK) (tab : Dig) (M : Bytes) (w1 : Vec 6 (ZMod 16)) (φ : Row G)
    (w : Party G → Option (Views.Vote3 G.views)) : Code G (Core.Salt × Sig) := do
  let dig ← oracle (.g (.digest (List.ofFn tab ++ M))) 0
  let salt ← oracle (.g (.salt dig φ)) 0
  let c ← challengeOf hashH (← digest hashH pk (Core.formatted salt M)) w1
  let ψ := opened fun b y => ((w b).map fun x => x.row y).getD 0
  let pads ← each (β := Share G) G.N fun j => oracle (.g (.pad dig j (Locks.evalRow ψ (G.x j)))) 0
  let z := atSlots fun j => ((w j).map fun x => x.ct).getD 0 - pads j
  pure (salt, ⟨c.1, z, hints pk z c.2 w1⟩)
/-- **The vouches.** Each party vouches for key `k` and signs the string `m`, and `bad` stands where no signature comes. -/
def vouches (κ : Fin G.U) (k : Fin G.K) (m : Bytes) (bad : G.Γ.Sig) : Code G (Party G → G.Γ.Sig) := do
  tellAll κ (.vouch k)
  let σ ← each (β := Option G.Γ.Sig) G.N fun l => call (Move.sign l m)
  pure fun l => (σ l).getD bad
/-- **The coordinator.** It prepares, takes both votes on `M` in view `v`, and outputs the finalization with a card of the
parties `who`. -/
def coordinator (κ : Fin G.U) (π₀ : Plan G) (entries : Entries G) (v : Fin G.V) (M : Bytes) (who : Fin G.D ↪ Party G)
    (bad : G.Γ.Sig) : Adversary G := fun i => do
  let r ← prepare κ π₀ entries
  let pk := PK.of i.1 (r.1 (keyOf v))
  let terms := List.ofFn r.2 ++ G.terms κ (keyOf v)
  let x ← votes κ v M
  let y ← assemble pk r.2 M (((entries v).map Prod.snd).getD 0) x.1 x.2
  let σ ← vouches κ (keyOf v) (G.str pk terms) bad
  pure ⟨pk, terms, who, fun n => σ (who n), M, y.1, y.2⟩
/-- **The forger under a known key.** It prepares with an empty table, asks for no vote, signs `M` as under the key vector 0, and
outputs this signature with a card for key `k`. -/
def knownForger (κ : Fin G.U) (π₀ : Plan G) (k : Fin G.K) (M : Bytes) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig) :
    Adversary G := fun i => do
  let r ← prepare κ π₀ fun _ => none
  let pk := PK.of i.1 (r.1 k)
  let terms := List.ofFn r.2 ++ G.terms κ k
  let sig ← zeroSig hashH i.1 (Core.formatted 0 M)
  let σ ← vouches κ k (G.str pk terms) bad
  pure ⟨pk, terms, who, fun n => σ (who n), M, 0, sig⟩

/-- The same forger with the requests for vouches left out. -/
def unvouched (κ : Fin G.U) (π₀ : Plan G) (k : Fin G.K) (M : Bytes) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig) :
    Adversary G := fun i => do
  let r ← prepare κ π₀ fun _ => none
  let pk := PK.of i.1 (r.1 k)
  let terms := List.ofFn r.2 ++ G.terms κ k
  let sig ← zeroSig hashH i.1 (Core.formatted 0 M)
  let σ ← each (β := Option G.Γ.Sig) G.N fun l => call (Move.sign l (G.str pk terms))
  pure ⟨pk, terms, who, fun n => (σ (who n)).getD bad, M, 0, sig⟩

/-! ## Identity schemes -/
section Schemes
variable (Γ : SigScheme Bytes fun _ => Out)
/-- Each signature that the signer gives passes, for every hash function. -/
def Correct : Prop := ∀ H : Bytes → Out, ∀ k ∈ (fixed H Γ.keygen).support, ∀ m s,
  some s ∈ (fixed H (Γ.sign k.2 m)).support → fixed H (Γ.verify k.1 m s) = .pure True
/-- The signer never gives up. -/
def Answers : Prop := ∀ (H : Bytes → Out) sk m, none ∉ (fixed H (Γ.sign sk m)).support
/-- The signature `bad` never passes. -/
def Rejects (bad : Γ.Sig) : Prop := ∀ (H : Bytes → Out) pk m, fixed H (Γ.verify pk m bad) = .pure False
end Schemes
/-- A scheme for the controls. The public key is the hash of 32 secret bytes, and a signature shows these bytes. So a
signature needs the signer, or a guess of a preimage, until the first one is shown. -/
def preimage : SigScheme Bytes fun _ => Out where
  PK := Bytes
  SK := Fin 32 → Fin 256
  Sig := Option (Fin 32 → Fin 256)
  keygen := do let x ← sample (unif (Fin 32 → Fin 256)); pure (take 32 (← call (List.ofFn x)), x)
  sign x _ := pure (some (some x))
  verify pk _ σ := σ.elim (pure False) fun x => do pure (take 32 (← call (List.ofFn x)) = pk)
/-- The design with one session of one key, key lots that are 0 and that scheme for identity keys. -/
def known : Setting := { design 1 1 [] (fun _ => 0) with
  share := .pure 0, Γ := preimage
  shape := fun a => if a.val < keyLots 1 then fun _ => 0 else RangeKeys.Sampler.shapeOf row8.y1 row8.y2 }
/-- The same with nonce lots that are 0 too. -/
def zero : Setting := { known with nonce := .pure 0, shape := fun _ _ => 0 }

/-! ## Claims -/
/-- **An outline exists** in each valid setting with a key lot for each key and room for at least one nonce lot, and it supplies
a nonce. So at each committee in the form of a chain, an outline, a table with an entry for some view and a block of
that view exist. -/
def OutlineExists : Prop :=
  (∀ G : Setting, G.Valid → G.K ≤ G.ks → 1 ≤ G.ny → G.ks + G.ny ≤ G.Λ → ∃ π : Plan G, Outline π ∧ 1 ≤ π.size) ∧
  ∀ (N : ℕ) (C : Finset (Fin N)) (U K : ℕ) (pre : Bytes), 4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → 1 ≤ K →
    let G := committee N C U K pre 1 (fun _ => 0)
    ∀ κ, ∃ (π : Plan G) (entries : Entries G) (v : Fin G.V) (M : Bytes),
      Outline π ∧ π.Entries entries ∧ (entries v).isSome ∧ G.view M = G.global κ v

/-- **The coordinator leads all honest parties to finalize votes.** In each valid setting, for each outline, each table that
passes the parties' test with an entry for view `v`, and each block of that view, for sure: all honest parties hold one vector
for each key, the output's key is that of the view, each honest party vouched for it and sent a finalize vote on the block,
and so the output is no forgery. The counts of moves are stated. -/
def CoordinatorRuns : Prop := ∀ (G : Setting), G.Valid → ∀ (κ : Fin G.U) (π : Plan G) (entries : Entries G) (v : Fin G.V)
  (M : Bytes) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), Outline π → π.Entries entries → (entries v).isSome →
  G.view M = G.global κ v →
  let 𝒜 := coordinator κ π entries v M who bad
  (∀ i, (𝒜 i).Calls Move.isHash (G.K * G.D + G.N + 8)) ∧
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) (G.N * (G.N + G.K + 9))) ∧
  chance 𝒜 (fun e => (∃ t : Fin G.K → Vec 6 Fq, e.F.pk = PK.of e.a (t (keyOf v)) ∧ ∀ l ∉ G.C,
    (∀ k, (e.s.proc κ l).keys k = some (t k)) ∧ (l, G.str e.F.pk e.F.terms) ∈ e.s.vouched ∧ (e.s.proc κ l).v3 v = some M) ∧
    e.s.finalizers e.a e.F.pk e.F.M = G.Cᶜ ∧ ¬ e.Forged) = 1

/-- The short vector of the lot at a place, under fixed values of the oracles. -/
def lotAt (g : Oracles G) (κ : Fin G.U) (e : Party G × Lot G) : Pair :=
  G.shape e.2 (g (.draw (κ, e) ((g (.coins κ e.1)).seed e.2).1)).1
/-- **The shares give the response.** Under any values of the oracles, the key of the coordinator's output is `A s₁ + s₂` for
the sum `s` of the key's lots, `c~` is the commitment hash of the salted block at the entry's `w₁`, and the response is the
sum of the rotated lots of the entry's nonce plus `c s₁`, modulo `q`. -/
def ResponseAssembles : Prop := ∀ (G : Setting), G.Valid → G.views.Valid → ∀ (κ : Fin G.U) (π : Plan G) (entries : Entries G)
  (v n : Fin G.V) (w1 : Vec 6 (ZMod 16)) (M : Bytes) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), Outline π →
  π.Entries entries → entries v = some (n, w1) → G.view M = G.global κ v →
  ∀ g : Oracles G, ∀ e ∈ (fixed g (game (coordinator κ π entries v M who bad))).support,
  let s := ∑ i, lotAt g κ (π.place (.inl (keyOf v)) i)
  let H := fun x => g (.h x)
  e.F.pk = PK.of e.a (image e.a.2 s) ∧
  e.F.sig.ct = take 48 (H (ShortLived.Witness.muAt H e.F.pk (Core.formatted e.F.salt M) ++ w1Encode w1)) ∧
  e.F.sig.z = modq (∑ i, rot (π.rot n i) (lotAt g κ (π.place (.inr n) i)).1 + scale (sampleInBall (H e.F.sig.ct)) s.1)

/-- **A known key is forged through an honest vouch.** Take a valid setting whose key lots are 0, an outline, a card that lists
all corrupt parties and so one honest party, a block that the key's terms cover, and a correct identity scheme with a
signature that never passes. Then no solver `toEuf` wins at `knownForger`, and with chance 1 it forges or an honest place of the
card holds the rejected signature `bad`; with a scheme that always answers, it forges for sure. ML-DSA-65 on ideal draws is a correct scheme that rejects some signature, and this control
states no chance of a win for it. In `known`, which meets `Setting.Fit`, the signer never gives up, so the
forger wins for sure with 14 calls and 825 other moves, and `toViews` wins the views game but for `2^-200`. -/
def KnownKeyWins : Prop :=
  (∀ (G : Setting), G.Valid → G.share = .pure 0 → ∀ (κ : Fin G.U) (π : Plan G) (k : Fin G.K) (M : Bytes)
    (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), Outline π → (∀ j ∈ G.C, j ∈ Set.range who) →
    (∀ tab : Dig, G.covers (List.ofFn tab ++ G.terms κ k) (G.view M)) → Correct G.Γ → Rejects G.Γ bad →
    let 𝒜 := knownForger κ π k M who bad
    (∀ i, (𝒜 i).Calls Move.isHash (G.K * G.D + 5)) ∧ (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) (G.N * (G.N + G.K + 7))) ∧
    forged 𝒜 = 0 ∧ chance 𝒜 (fun e => e.Forged ∨ ∃ n, who n ∉ G.C ∧ e.F.vouches n = bad) = 1 ∧
    (Answers G.Γ → chance 𝒜 Ending.Forged = 1)) ∧
  (Correct (World.rom.mldsa false Stock.key 1000 55) ∧
    Rejects (World.rom.mldsa false Stock.key 1000 55) (⟨[], 0, fun _ => false⟩ : Sig)) ∧
  known.Fit ∧ known.SchemeCalls 1 ∧ ∃ κ π k M who bad, let 𝒜 : Adversary known := knownForger κ π k M who bad
    (∀ i, (𝒜 i).Calls Move.isHash 14) ∧ (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) 825) ∧
    chance 𝒜 Ending.Forged = 1 ∧ forged 𝒜 = 0 ∧ 1 - 1 / 2 ^ 200 ≤ Views.chance known.views Views.fewFinal (toViews 𝒜)

/-- **With no vouch the same forger loses.** Honest keys sign no string of a vouch that their party did not make, so the card
fails at its honest party. -/
def NoVouchLoses : Prop := ∀ (G : Setting), G.Valid → ∀ (κ : Fin G.U) (π : Plan G) (k : Fin G.K) (M : Bytes)
  (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), Outline π → Rejects G.Γ bad →
  chance (unvouched κ π k M who bad) Ending.Forged = 0

/-- **A finalization from honest votes passes.** In `zero`, which meets `Setting.Fit`, the coordinator's output passes all tests
of the verifier for sure, with the finalize votes of all 17 honest parties behind it. -/
def FinalizationPasses : Prop := zero.Fit ∧ ∃ κ π entries v M who bad,
  chance (G := zero) (coordinator κ π entries v M who bad) (fun e => e.ok ∧ #(e.s.finalizers e.a e.F.pk e.F.M) = 17) = 1
end Freshet.Dealing.Witness.Coordinator
