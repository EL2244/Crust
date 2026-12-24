import MoulinMajority.Sealed.Adaptive.Keys.Witness
/-! # A key moves to a new committee under the sealed layer, across falls

The network of `Keys/Witness` makes a key in committee 0 and then moves it to committee 1. The new parties and the old ones send each other new ciphertexts, and the old parties keep
the stored names of their keys. At most f machines of each committee fall, each before a turn of either run, and the network runs them on what their falls showed.

*Limits.* The witness chooses the oracles for the key generation as `Keys/Witness` does, so it bounds no chance from below, beyond 0, and the limits of that file on its run hold here. The streams of the key
generation are the same under all pair keys. No claim says that a new share differs from the key. For the resharing the table is free, but for an
identifier other than that of the key generation. All members of committee 0 take part, fallen machines keep to their code, no process is copied, and no ciphertext is changed. The network is given
the public part of the key. The run ends when the new parties have stored and sealed their message of round 7, and no batch follows. Nobody erases, so the old shares stay in the
stores. The steps and falls of the network are counted, and its calls of oracles are not. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Common Common.Threshold
open Moulin.Proof.Box (Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} (W : Gear G) (dec : Bytes → Inner G) (N : ℕ) (key : KeyInfo)

/-- All members of committee 0 move the key to committee 1. -/
abbrev handed (G : Setup) (key : KeyInfo) : Task G := .reshare (G.members 0) key 1
/-- Turn m of the resharing, which is process 1. Turn 0 starts it, turns 1 to 5 give the replies to all parties, and in turn 6 the new parties take the reply on which they store. -/
def handTurn (m : ℕ) (x : Dig × Words G) : Net W (Dig × Words G) := let t := handed G key
  if m = 0 then (0, ·) <$> toEach W (everyone t) fun _ => .start 1 t (0, 0) else if m = 1 then greeting W 1 t x.2 (sentTo t x.2) else if m ≤ 5 then roundOn W dec 1 t false x else do
    let z ← replyOn W dec t (everyone t) false x
    pure (z.1, ← toEach W t.receivers fun i => .give 1 (z.2 i))
/-- The key generation and the first m turns of the resharing, where machine i falls before turn T i of all turns. -/
def handTurns (T : Party G → Option ℕ) : ℕ → Net W (Dig × Words G)
  | 0 => turns W dec N T (N + 5)
  | m + 1 => do let x ← handTurns T m; let _ ← each G.n fun i => if T i = some (N + 5 + m) then discard (fall W i) else pure (); handTurn W dec key m x
/-- A key generation and a resharing across falls. -/
def moving (T : Party G → Option ℕ) : Net W Unit := discard ((handTurns W dec N key T 7).serve (acting W) fun _ => none)
/-- Committees 0 and 1 have members, and the caps allow a key generation and a resharing. -/
def Twice (G : Setup) : Prop := Ready G ∧ (G.members 1).Nonempty ∧ 0 < G.maxReshares
/-- No resharing has the identifier 0. -/
def Apart (o : Tables G) : Prop := ∀ S key ρ u, o (.inl (.inr (.hash (.rid (.reshare S key ρ) u)))) ≠ (0 : Dig)
/-- Each ciphertext of the resharing decapsulates to its secret. -/
def UnfailingAgain (o : Tables G) (h x : Party G → Dig) : Prop := ∀ i j, let y := encaps W (publicKeys W x j) (coinsAt o (h i) (0, 0) (handed G key) i j); decaps W (x j) y.1 = y.2
variable {W}
/-- The run z ends within the budget and the caps. The new sharing key' keeps the number, the seed and the vector t of the key. Each old party that stands keeps its share, and each new party
that stands has stored one share. The shares are points of the polynomials c and c', of the degrees of their committees, with one value at 0. Two new parties that stand hold one key under the name
that they stored, and the name is of the resharing. The machines of the schedule have fallen, and no others. Each fall inside the resharing showed a live process of it, unless an old party had
ended, and the fall of a new party showed no share. -/
structure Handed (o : Tables G) (T : Party G → Option ℕ) (s : Pair) (key' : KeyInfo) (c c' : ℕ → Vals) (z : Config (layered W)) : Prop where
  budget : Budget z.log ∧ Capped z.log ∧ Stored z.log key ∧ Stored z.log key' ∧ ∀ msg, ¬ Excused z.log key' msg
  secret : key.committee = 0 ∧ key'.committee = 1 ∧ (key'.keyNo, key'.rho, key'.t) = (key.keyNo, key.rho, key.t) ∧ Finds (o (.inl (.inl (.a key.rho)))) key.t s ∧
    c 0 = keyAndGram (G.params 0).row s ∧ c' 0 = c 0
  old : ∀ i ∈ G.members 0 \ fallen z.log, ∃ κ, (z.state i).2.records = [(key, curve (G.f 0) c (G.point i), κ)]
  new : ∀ i ∈ G.members 1 \ fallen z.log, ∃ κ, (z.state i).2.records = [(key', curve (G.f 1) c' (G.point i), κ)] ∧ ∀ j ∈ (G.members 1 \ fallen z.log).erase i,
    ∃ e k, κ j = some e ∧ e.1 = handed G key ∧ pairKey W o i (z.state i).1 j e = .pure k ∧ pairKey W o j (z.state j).1 i e = .pure k
  fell : ∀ i, (z.log.Corrupt i ↔ ∃ n ∈ T i, n < N + 12) ∧ ∀ n ∈ T i, N + 6 ≤ n → n < N + 12 → (i ∈ G.members 1 → (z.state i).2.records = []) ∧
    (i ∈ G.members 1 ∨ i ∈ G.members 0 ∧ n ≤ N + 10 → ∃ a ∈ (z.state i).2.procs 1, a.proc.t = handed G key ∧ a.proc.live ∧ a.proc.depth + (N + 6) = n)
/-- Take any two committees, table for H, key that passes the key test and streams B. For some streams T that are moved from B the network makes this key and moves it, whichever f machines of each committee fall and before whatever turns. This holds
for each KEM and code that decodes, for all seeds, hedges and spare keys, and at all tables that are chosen as above and under which no ciphertext fails. The network makes at most 84 steps and
falls for each machine, and starts at most two key runs at each. -/
def HandsAcrossFalls : Prop := ∀ G, Twice G → ∀ g s B, InRange s → bits (G.params 0).row s = (true, true) → ∃ (T : Table G) (N : ℕ) (key : _) (c : _), Moved B T ∧
  ∀ (W : Gear G) dec, Undoes W dec → (∀ F, Paced (fun _ => moving W dec N key F) (84 * G.n) univ.offDiag 2) ∧
    ∀ o K h x F, Chosen g T o → Apart o → Unfailing W o h x → UnfailingAgain W key o h x → G.Bears {i | (F i).isSome} →
      ∃ key' c' z, ((), z) ∈ outcomes o (moving W dec N key F) (opening W K h x) ∧ Handed N key o F s key' c c' z
/-- Two committees of 64 machines at threshold 64, so that f = 31, with the largest caps of the claims. -/
def halves : Setup := ⟨128, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, fun j => j.val / 64, fun j => j.val % 64 + 1, fun _ => 64, fun _ => .c32⟩
/-- This setup has two such committees and meets the premises of the claims, under a KEM that never fails. For all choices of H and of the streams there is such a table. -/
def HandsMet : Prop := Twice halves ∧ halves.f 0 = 31 ∧ halves.f 1 = 31 ∧ (∀ (G : Setup) g (T : Table G), ∃ o, Chosen g T o ∧ Apart o) ∧
  ∃ (W : Gear halves) (dec : _), Fits W (2 ^ 128) (2 ^ 56) ∧ Undoes W dec ∧ ∀ o h x key, Unfailing W o h x ∧ UnfailingAgain W key o h x
end MoulinMajority.Adaptive.Sealed.Keys.Witness
