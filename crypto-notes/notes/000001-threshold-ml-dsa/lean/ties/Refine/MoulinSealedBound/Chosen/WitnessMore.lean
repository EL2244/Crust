import Refine.MoulinSealedBound.Chosen.Statement
/-! # The new powers of the attacker on the code, and the test of the caller

The code starts on each committee that the game on bytes takes, on different bytes at two members, and after a stored share. The premises hold at full size, with a start at each honest member. Three
controls show who refuses: the code answers a start on a false key of an honest member, which the caller alone refuses, and the code itself refuses a key of full length that fails the test, and equal keys. -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (Tables Rest upper slice Laid Formed part)

/-- On each committee that the game on bytes takes, the code of an honest member starts key generation on some short task, at all tables, seeds, hedges, periods and draws, and at each state of the machine with the process free. -/
def StartsAll : Prop := ∀ (G : Setup) (T : Site) (X : Tables) (seeds : Party G → Dig) hedge j (y : Bytes) (d : Bench G) p period v, Suits T G X.K → j ∈ G.members T.home \ G.corrupt →
  T.Takes (fun j => (X.K.gen (seeds j)).1) X.K j y → d.procs p = none → ∃ task w u, part task 1 = [1] ∧ Brief (G := G) (.inr (.open p task period v y)) ∧
    step T X (fun j => (X.K.gen (seeds j)).1) j (seeds j) hedge d (.inr (.open p task period v y)) = some w ∧ w.1.word = .nonce u
/-- Two honest members start on different bytes under one directory. -/
def Split : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (seeds : Party G → Dig) (i j : Party G), Suits T G K ∧ i ≠ j ∧ i ∉ G.corrupt ∧ j ∉ G.corrupt ∧
  ∀ r d hedge, let X := tablesOf K r d; let pk j := (X.K.gen (seeds j)).1
    ∃ a b t t', a ≠ b ∧ (∃ y w u, step T X pk i (seeds i) hedge {} (.inr (.open 0 t 0 0 a)) = some (y, w) ∧ y.word = .nonce u) ∧
      ∃ y w u, step T X pk j (seeds j) hedge {} (.inr (.open 0 t' 0 0 b)) = some (y, w) ∧ y.word = .nonce u
/-- A start of key generation does not read the stored shares, so a machine that holds a share starts on a second description as a new one does. -/
def Again : Prop := ∀ (G : Setup) (T : Site) (X : Tables) pk i seed hedge (d : Bench G) l p task period u about, part task 1 = [1] →
  opens T X pk i seed hedge { d with shares := l } p task period u about = (opens T X pk i seed hedge d p task period u about).map fun z => (z.1, { z.2 with shares := l })
/-- The premises of the quantum bounds hold among 128 members with threshold 86 and 42 corrupt, for 2^23 keys, 2^128 calls in 2^32 layers and 2^58 steps. For some seeds each member takes bytes
that list for each corrupt member another key than that of its seed. -/
def AtFullSize : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem), G.n = 128 ∧ G.members T.home = univ ∧ G.threshold T.home = 86 ∧ #G.corrupt = 42 ∧
  G.maxKeys = 2 ^ 23 ∧ Suits T G K ∧ Fits G (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * 2 ^ 58) (2 ^ 58 + G.n) ∧ ∃ (seeds : Party G → Dig) (y : Bytes),
    (∀ j ∈ G.corrupt, keyAt y j ≠ (K.gen (seeds j)).1) ∧ ∀ i, T.Takes (fun j => (K.gen (seeds j)).1) K i y
/-- Control: at an honest member, on bytes of the right form with a false key of another honest member, the first call answers with a nonce where the directory holds the listed keys, and the same call is
refused under the true keys. So the test of the caller alone refuses. -/
def Answers : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (seeds : Party G → Dig) (i : Party G) (y : Bytes), Suits T G K ∧
  i ∈ G.members T.home \ G.corrupt ∧ Formed (G.threshold T.home) #(G.members T.home) y ∧ (∃ j ∈ G.members T.home \ G.corrupt, j ≠ i ∧ keyAt y j ≠ (K.gen (seeds j)).1) ∧
  ∀ r d hedge, let X := tablesOf K r d
    ∃ task w u, task.length < 2 ^ 60 ∧ opens T X (keyAt y) i (seeds i) hedge {} 0 task 0 0 y = some w ∧ w.1.word = .nonce u ∧
      opens T X (fun j => (K.gen (seeds j)).1) i (seeds i) hedge {} 0 task 0 0 y = some ({}, {})
/-- Control: on approved bytes of the right form with distinct keys, of which one fails the test, each start is refused. So this refusal is the code's. -/
def RefusedByCode : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (seeds : Party G → Dig) (i : Party G) (y : Bytes), Suits T G K ∧ i ∈ G.members T.home \ G.corrupt ∧
  (∃ j ∈ G.members T.home ∩ G.corrupt, (keyAt y j).length = 1568 ∧ ¬ K.key (keyAt y j)) ∧ ∀ r d hedge (task : Bytes), task.length < 2 ^ 60 → part task 1 = [1] → let X := tablesOf K r d; let pk j := (X.K.gen (seeds j)).1
    Approved T pk y ∧ Formed (G.threshold T.home) #(G.members T.home) y ∧ opens T X pk i (seeds i) hedge {} 0 task 0 0 y = some ({}, {})
/-- Control: Committee::read refuses approved bytes with two equal keys, and such bytes exist with a copy of an honest member's key at a corrupt place. -/
def CopyRefused : Prop := (∀ (G : Setup) (T : Site) (X : Tables) (seeds : Party G → Dig) i (y : Bytes), Suits T G X.K → i ∈ G.members T.home → Approved T (fun j => (X.K.gen (seeds j)).1) y →
    y.length < 2 ^ 60 → ¬ Set.InjOn (keyAt (G := G) y) (G.members T.home) → letI := X.ext; committee.Committee.read (slice y) = .ok none) ∧
  (System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (seeds : Party G → Dig) (y : Bytes), Suits T G K ∧ Approved T (fun j => (K.gen (seeds j)).1) y ∧
    y.length = 99 + 1568 * #(G.members T.home) ∧ y.take 3 = T.header G ∧ ∃ j ∈ G.members T.home ∩ G.corrupt, ∃ k ∈ G.members T.home \ G.corrupt, keyAt y j = keyAt y k)
end Refine.MoulinSealedBound.Chosen
