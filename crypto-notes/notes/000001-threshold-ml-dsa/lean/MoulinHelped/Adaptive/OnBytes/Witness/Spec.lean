import MoulinHelped.Adaptive.OnBytes.Witness.Low
import MoulinHelped.Witness.OnBytes.Kit
/-! # Witnesses for the game on bytes with falls

These claims show that the premises of the bounds can be met at real sizes, that a fall is served and shows what the host holds, that the public
functions give the host's keys from the bytes of its source, that a key generation runs on bytes to its end and a fall then shows a share, and that the
game can be won. Two tests have a control: the bound of f falls, and the term for ML-KEM.

Limits. Both setups have T = N, so they admit no helper and never have f = T - 1. The KEM of the paths is a toy whose ciphertext holds its secret. The one long path is a key generation of three hosts, at a table where all
tags are 0. No path runs a batch, a signing session, a phase of four rounds, a deposit or a resharing, and none has a fallen party
that goes on speaking. So a wire that stalled each batch would leave all claims true, and no claim says that this wire is the static one before a fall.
`Pads` has facts by definition on what is new for helped Moulin. No claim recomputes a party's
messages from what its fall shows. The keys are recomputed on one short run of the safe, and the owners of keys are followed for the first reply alone:
that the stored keys of a batch cover its peers is not claimed. The control on f + 1 falls joins two falls from one state and lifts no rule of the game. -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.ByteMove.Wit (plainKem)
variable {G : Setup} {α : Type}

/-! ## The premises -/
/-- Two committees of 128 places at threshold 128 with f = 63, the largest bound that 2 f + 1 ≤ 128 allows, with the largest caps of the claims. -/
def twice : Setup := ⟨256, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 128, fun _ => .c32, fun _ => 63⟩
/-- 128 hosts, each with one place in each committee, all ordered pairs of hosts, and 2^23 ciphertexts for a pair. -/
def twiceKit : Kit twice := ⟨plainKem, fun j => ⟨j.val % 128, (Nat.mod_lt _ (by decide)).trans (by decide)⟩, {p | p.1.val < 128 ∧ p.2.val < 128}, 2 ^ 23⟩
/-- The hosts of l fall in turn. It tells which falls were served. -/
def fallAll (l : List (Party G)) : Prog (ByteMove G) ByteMove.Reply (List Bool) := l.mapM fun h => (·.isSome) <$> call (ByteMove.fall h)
/-- At 128 hosts with two places each, an adversary that lets 64 hosts fall meets the premises of the bounds at each count from 64 up to 2^72 moves and
up to 2^256 calls. Its first 63 falls are served, each in both committees, and the last is refused. The failed and repeated ciphertexts of the toy KEM
cost at most 2^-180. -/
def Premises : Prop := #twiceKit.pairs = 2 ^ 14 ∧ placeTerms twiceKit ≤ 1 / 2 ^ 180 ∧ ∀ (l : List (Party twice)) (o : Win), l.Nodup → l.length = 64 →
  (∀ h ∈ l, h.val < 128) → (∀ n ≤ 2 ^ 256, ∀ M ∈ Icc 64 (2 ^ 72), Fits twiceKit (fun _ => (fun _ => o) <$> fallAll l) n M) ∧
  ∀ g pk s, (pk, s) ∈ (fixed g (raise ((Γ twiceKit).first ()))).support → ∃ s' : St twiceKit,
    fixed g (raise ((fallAll l).serve (Γ twiceKit).host s)) = .pure (List.replicate 63 true ++ [false], s') ∧ #s'.wire.fallen = 126 ∧ s'.steps.fallen = s'.wire.fallen

/-! ## A fall -/
/-- The wire and the steps agree on the places that have fallen, and these are whole hosts. -/
def Agree {k : Kit G} (s : St k) : Prop := s.steps.fallen = s.wire.fallen ∧ ∀ j ∈ s.wire.fallen, k.host j ∈ s.wire.fallen
/-- A host falls while each committee bears its places. The reply holds the seed of its key, the bytes of its source, its pair keys, run keys and seeds,
and the points and shares of each place. All its places have fallen, their links and runs have ended, and the stored shares stay. -/
def Served : Prop := ∀ (G : Setup) (k : Kit G) g (s : St k) h, Agree s → s.safe.sources.all (·.coin.isSome) → k.host h = h → h ∉ s.wire.fallen →
  G.Bears (s.wire.fallen ∪ k.places h) → ∃ (y : Exposed G) (s' : St k), fixed g (raise ((Γ k).host (.fall h) s)) = .pure (some y, s') ∧
    y.1 = ⟨s.ring.seeds h, coinsOf s.safe.sources h, ownedBy s.safe.pairs s.safe.pairsOf h, ownedBy s.safe.names s.safe.namesOf h⟩ ∧
    (∀ j, j ∈ y.2.map (·.1) ↔ k.host j = h) ∧ (∀ x ∈ y.2, (∀ key v, (key, v) ∈ x.2.2 ↔ (x.1, key, v) ∈ s.steps.s.stored) ∧
      x.2.1 = (s.steps.s.runs.filter (·.party = x.1)).map (·.own)) ∧
    Agree s' ∧ s'.wire.fallen = s.wire.fallen ∪ k.places h ∧ (∀ l ∈ s'.wire.links, k.host l.party = h → l.isOpen = false) ∧
    (∀ a ∈ s'.steps.w.runs, k.host a.party = h → a.wait = none) ∧ (∀ a ∈ s'.steps.s.runs, k.host a.party = h → a.wait = none) ∧
    s'.steps.s.stored = s.steps.s.stored
/-- A fall of a party that is no host, of a host that has fallen, or past the bound of a committee is refused and changes nothing. -/
def Refused : Prop := ∀ (G : Setup) (k : Kit G) g (s : St k) h, k.host h ≠ h ∨ h ∈ s.wire.fallen ∨ ¬ G.Bears (s.wire.fallen ∪ k.places h) →
  fixed g (raise ((Γ k).host (.fall h) s)) = .pure (none, s)
/-- In a resharing, a first reply whose ciphertext from a standing peer is not the one that this peer sent gives no keys and no message. -/
def ChangedEnds : Prop := ∀ (G : Setup) (k : Kit G) (l : Link G) (x : Cut G) (w : Wires G) f j ct, l.task.receivers ≠ ∅ → ((f, j), ct) ∈ x.ps → j ∉ w.fallen →
  (¬ ∃ b ∈ x.peerLink w j, b.parts = l.parts ∧ (b.sent l.party).1 = ct) → ∀ w', Leaves (fun r => r.1 = none) (l.keyed k x w w')
/-- A first reply passes that step if each ciphertext is well formed, and comes from a fallen peer or is the one that its peer sent. -/
def UnchangedPasses : Prop := ∀ (G : Setup) (k : Kit G) (l : Link G) (x : Cut G) (w : Wires G), (∀ y ∈ x.ps, k.K.ct y.2 ∧
  (y.1.2 ∈ w.fallen ∨ ∃ b ∈ x.peerLink w y.1.2, b.parts = l.parts ∧ (b.sent l.party).1 = y.2)) → ∀ w', Leaves (fun r => r.1.isSome) (l.keyed k x w w')

/-! ## The keys follow from the coins -/
/-- The safe over ML-KEM, as in the game. -/
abbrev Under (k : Kit G) := (safe k true).comp (ring k false)
/-- Host h calls its source, encapsulates to host h', draws a seed, makes a pair key with the ciphertext ct and a run key under it, and falls. -/
def oneRun (h h' : Party G) (ct : Bytes) (x y z : List Bytes) : Prog (SecretCall G) SecretCall.Reply (Option (Bytes × Leak)) := do
  call (SecretCall.source h)
  let some e ← call (SecretCall.enc (.inl h')) | pure none
  let _ ← call (SecretCall.seed (G := G)); let n ← call (SecretCall.pair h ct e.2 x y); let _ ← call (SecretCall.run (G := G) n z)
  (fun u => some (e.1, u)) <$> call (SecretCall.fall h [] [])
/-- At each table and on each draw, the fall shows one call of the source, and G on its bytes gives the coins of the ciphertext and the seed. The PRF under
the secret of these coins and under the secret that the shown seed decapsulates gives the pair key, and the PRF under that key gives the run key. -/
def KeysFromCoins : Prop := ∀ (G : Setup) (k : Kit G) (g : (z : (Under k).Z) → (Under k).V z) h h' ct x y z pk s, (h, h') ∈ k.pairs → k.host h' = h' → 0 < k.r →
  (pk, s) ∈ (fixed g (raise ((Under k).first ()))).support → ∀ r ∈ (fixed g (raise ((oneRun h h' ct x y z).serve (Under k).host s))).support,
    ∃ sent u c, r.1 = some (sent, u) ∧ u.coins = [(c, [], 0)] ∧ pk h = (k.K.gen u.seed).1 ∧
      let a : Stream := g (.inl (.inl (.g (label "source") (encode [c, [], le 8 0])))); let e := k.K.enc (pk h') ((a.read 0 32).getD · 0)
      let F (key : MoulinMajority.Coins) (y : List Bytes) : Stream := g (.inr (.inl (List.ofFn key), encode y))
      let pair := xor64 (F e.2 x) (F (k.K.dec (k.K.gen u.seed).2 ct) y)
      sent = e.1 ∧ u.pairs = [pair] ∧ u.names = [a.read 32 64, Stream.read (g (.inl (.inl (.prf pair (label "run") (encode z))))) 0 64]

/-- Each pair key and each name has an entry for its owner. -/
def Listed (s : Safe G) : Prop := s.pairsOf.length = s.pairs.length ∧ s.namesOf.length = s.names.length
/-- A fall of host h would show the entry at place n of the list l with the owners o. -/
def ShownAt (l : List Bytes) (o : List (Option (Party G))) (h : Party G) (n : ℕ) : Prop := ∃ b ∈ l[n]?, b ∈ ownedBy l o h
/-- At the first reply of a link, each pair key that the party makes from a ciphertext is among those that a fall of its host shows, and so is each run key
under a pair key that was listed under this host. The code of the wire runs on the vault, the steps, the safe and ML-KEM of the game. -/
def KeysOwned : Prop := ∀ (G : Setup) (k : Kit G) (l : Link G) (x : Cut G) (w w' : Wires G) (m : (Mid G).σ × (Lows k).σ), Listed m.2.1 →
  Leaves (fun r => ∀ l' ∈ r.1.1, let s : Safe G := r.2.2.1; let h := k.host l.party
    (∀ y ∈ x.ps, ShownAt s.pairs s.pairsOf h (l'.keys y.1.2)) ∧ ∀ j ∈ l.task.partners l.party,
      j ∈ x.ps.map (·.1.2) ∨ m.2.1.pairsOf[l.keys j]? = some (some h) → ShownAt s.names s.namesOf h (l'.runs j)) ((l.keyed k x w w').serve (handler k) m)
/-- The pair keys and names of s stand in s' at the same places, with the same owners. -/
def Stays (s s' : Safe G) : Prop := s.pairs <+: s'.pairs ∧ s.names <+: s'.names ∧ s.pairsOf <+: s'.pairsOf ∧ s.namesOf <+: s'.namesOf
/-- Each state that the game reaches meets the premises on states of Served and KeysOwned, and each committee bears its fallen places. No move erases a pair
key or a name or changes its owner. -/
def OnEachPath : Prop := ∀ (G : Setup) (k : Kit G) g, (∀ pk s, Reached k g pk s → Agree s ∧ s.safe.sources.all (·.coin.isSome) ∧ Listed s.safe ∧
  G.Bears s.wire.fallen) ∧ ∀ s l s', Path k g s l s' → Stays s.safe s'.safe

/-! ## The term for ML-KEM is needed -/
/-- One encapsulation from g to h. The caller reads the secret from the ciphertext, and tests if the PRF under it agrees with the sender's value. -/
def peek (g h : Party G) : Prog (RingCall G) RingCall.Reply Bool := do
  let some e ← call (RingCall.enc g h none) | pure false
  let u ← call (RingCall.mine (G := G) e.2 e.1); let v ← call (RingCall.ask (G := G) (e.1.take 32) e.1); pure (decide (u.read 0 64 = v.read 0 64))
/-- With the toy KEM this test passes for sure on real keys and with chance at most 2^-512 on private tables, and the solver for the pair has an advantage of at least
1 - 2^-256. So the step for ML-KEM is false without the advantage. -/
def KemTermNeeded : Prop := ∀ (G : Setup) (k : Kit G) g h, k.K = plainKem → (g, h) ∈ k.pairs → k.host h = h → 0 < k.r → let B := fun _ => peek g h
  (ring k false).chance B = 1 ∧ (ring k true).chance B ≤ 1 / 2 ^ 512 ∧ 1 - 1 / 2 ^ 256 ≤ ManyKeys.cca k.K Unit k.r ((toKem k (g, h)).run B)

/-- For an adversary that lets the hosts of a fixed list fall and gives a fixed output, as that of Premises does, the advantage of each solver against ML-KEM is 0, with any KEM. -/
def FallsAloneCostNothing : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → Box.X Bool) (l : List (Party G)) (o : α) p,
  advantageAt k last (fun _ => (fun _ => o) <$> fallAll l) p = 0

/-! ## A key generation on bytes, and falls after it -/
/-- Three hosts make a key on bytes, and each stores its share. From there each host can fall. The fall shows its points after the commit point and its share,
and a second fall is refused. The value that the shares of two such falls give at the
point of the third host wins while nobody has fallen and after one fall. The control is weak: the claim does not tie the winning place to the third host,
and it allows equal shares. -/
def FallAfterKey : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s : St k) (key : KeyInfo) (v : Party G → Vals),
  k.Ok ∧ G.n = 3 ∧ (∀ M ≤ 2 ^ 72, Sized G (moves k M)) ∧ Fair k g ∧ ReachedIn k g pk 128 s ∧ s.wire.fallen = ∅ ∧ (∀ j, (j, key, v j) ∈ s.steps.s.stored) ∧
  (∀ h, ∃ y s', Answers k g s (.fall h) (some y) s' ∧ (∃ x ∈ y.2, x.1 = h ∧ x.2.1 ≠ [] ∧ (key, v h) ∈ x.2.2) ∧
    (∀ h', Answers k g s' (.fall h') none s') ∧ h ∈ s'.steps.fallen ∧
    ∀ i j, i ≠ j → h ≠ j → i ≠ h → let x := through G.point {i, h} v (G.point j)
      ∃ no, ∀ z ∈ [s.steps, s'.steps], fixed (oraTab k g) (stock true false (.shareModP no (both fun n => (x n).1)) z) = .pure true)
/-- The adversary that makes the moves xs, whatever the replies, and outputs o. -/
def script (o : α) : List (ByteMove G) → Prog (ByteMove G) ByteMove.Reply α
  | [] => .ret o
  | x :: xs => .ask x fun _ => script o xs
/-- An adversary whose last move is a fall meets the premises of the bounds and wins with a chance above 0. In the proof three hosts make a key, one
falls, and the output is a guess of the share of another. -/
def CanBeWon : Prop := ∃ (G : Setup) (k : Kit G) (xs : List (ByteMove G)) (h : Party G) (o : Win), let A : ByteAdversary G Win := fun _ => script o (xs ++ [.fall h])
  (∀ n ∈ Icc (2 ^ 8) (2 ^ 256), ∀ M ∈ Icc (2 ^ 8) (2 ^ 72), Fits k A n M) ∧
  0 < (onBytes k fun o z => (· && decide (h ∈ z.fallen)) <$> stock true false o z).chance A
end MoulinHelped.Adaptive.OnBytes.Witness
