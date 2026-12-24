import MoulinMajority.Algorithms.Statement
/-! # The solvers behind any layer in front of the wire

Other claims set a layer of their own between the adversary and the game on bytes. Let that layer answer a call of an oracle by a
routine that reads named data and weighs c, make at most v own calls and m messages below in each other step, and have uniform
private oracles and answers of bounded size. Then each solver below is a named circuit behind it, with 2 c(2) calls for each quantum
call and c(2) for each classical one. A claim that uses this shows these facts for its layer, as `Refine/MoulinMajority/Solvers` does for the relay of the code.
Work is not counted, in the layer too, and no cap on the relay's entries is claimed behind it. The header of
`Algorithms/Statement.lean` says what the circuits assume and which steps need care. -/
open MoulinMajority.Approvals MoulinMajority.Clean MoulinMajority.ManyKeys MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.Algorithms
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.OnBytes (End Play tested meeting probed)
open Common (Layer Sends)
open Common.Hop (Flat)
open Moulin.Proof.Box (X)
open Moulin.Proof.Chain (Written)
open MoulinMajority.UniformRelay
variable {G : Setup} {α β I' Q' T : Type} {R' : Q' → Type}

/-- Behind each such layer U, the solver F has the distribution of the run of U and L, which is a reduction. -/
def BehindFronts (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β) (o' : Q' → Bool)
    (F : ByteAdversary G α → I' → Prog Q' R' β) (data : L.σ → T) (fits : T → Prop) (w : ℕ) : Prop :=
  ∀ (I Q γ S : Type) (R : Q → Type) (o : Q → Bool) (U : Layer I R γ (Party G → Bytes) (ByteMove.Reply (G := G)) α)
    (front : U.σ → S) ok c v m more, Hop.ShapedAbove U o ByteMove.isOra front ok c v m 1 False → Hop.Uniform U.ν more → Hop.Small o R →
    (∀ A i, Quantum.Same (F (U.run A) i) ((U.comp L).run A i)) ∧ ∃ ans, Hop.Reduction (U.comp L) o o' (U.comp L).run
      (fun s => (front s.1, data s.2)) (fun d => ok d.1 ∧ fits d.2) ans (more ++ kinds) (c 2) (2 * v + (m + 1) * w) (2 * c 2)
/-- The solvers of `OnTheWire`. -/
def WireBehindFronts : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → let C := G.caps; let w := 2 ^ 40 + (2 ^ 30 + 1) * 4522;
  (∀ κ all, BehindFronts ((UniformRelay.reducer k Win).comp (KeyOnly.forging G all κ)) (fun _ => true)
      (fun A => KeyOnly.forger C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    BehindFronts ((UniformRelay.reducer k Win).comp (KeyOnly.finding G all κ)) (fun _ => true)
      (fun A => KeyOnly.finder C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  (∀ κ, BehindFronts ((UniformRelay.reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) (fun _ => false)
      (fun A => (toMLWE C).run (Clean.inner G κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    BehindFronts ((UniformRelay.reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) (fun _ => true)
      (fun A => (toSelfTarget C).run (Clean.inner G κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  ∀ (α : Type) (last : α → State G → X Bool), (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
    BehindFronts ((above k last).comp ((safe k false).comp (toMany k))) (fun _ => false)
      (fun A => (toMany k).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) (2 ^ 40)
/-- The solvers of `OverLightSimulator`. -/
def LightBehindFronts : Prop := ∀ (G : Setup) (k : Kit G) κ, k.Ok → let C := G.caps; let w := 2 ^ 40 + (2 ^ 30 + 1) * 4522
  (∀ all, BehindFronts ((UniformRelay.reducer k Win).comp (LightSimulator.forging G all κ)) (fun _ => true)
      (fun A => KeyOnly.forger C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    BehindFronts ((UniformRelay.reducer k Win).comp (LightSimulator.finding G all κ)) (fun _ => true)
      (fun A => KeyOnly.finder C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  BehindFronts ((UniformRelay.reducer k Win).comp (LightSimulator.deciding G κ)) (fun _ => false) (fun A => (toMLWE C).run (Clean.inner G κ (reduced (k := k) A)))
    (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
  BehindFronts ((UniformRelay.reducer k Win).comp (LightSimulator.solving G κ)) (fun _ => true) (fun A => (toSelfTarget C).run (Clean.inner G κ (reduced (k := k) A)))
    (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w
/-- The solver against ML-KEM for one key and one ciphertext. -/
def OneKeyBehindFronts : Prop := ∀ (G : Setup) (k : Kit G) (m : ℕ) (h : Party G) (α : Type) (last : α → State G → X Bool), k.Ok →
  (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
  BehindFronts ((above k last).comp ((safe k false).comp (toKem k m h))) (fun _ => false)
    (fun A => (toKem k m h).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) (2 ^ 40)

/-- On the wire, and behind each such layer U, the solver F is the run of layers whose own calls are linear in the messages. -/
def GrowsBehindFronts (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β) (F : ByteAdversary G α → I' → Prog Q' R' β) : Prop :=
  (∃ ans, Hop.Growing L ByteMove.isOra (fun _ => false) F (fun _ => ()) (fun _ _ => True) ans kinds 2 (fun N => 2 ^ 40 * (N + 2)) 4) ∧
  ∀ (I Q γ S : Type) (R : Q → Type) (o : Q → Bool) (U : Layer I R γ (Party G → Bytes) (ByteMove.Reply (G := G)) α)
    (front : U.σ → S) ok c v m more, Hop.ShapedAbove U o ByteMove.isOra front ok c v m 1 False → Hop.Uniform U.ν more → Hop.Small o R →
    ∃ ans, Hop.Growing (U.comp L) o (fun _ => false) (fun A => F (U.run A)) (fun s => front s.1) (fun _ => ok) ans (more ++ kinds) (c 2)
      (fun N => (2 * v + (m + 1) * 2 ^ 40) * (N + 2)) (2 * c 2)
/-- At most 2,048 calls and one call for each report of a stored share. -/
def PerReport (last : α → State G → X Bool) : Prop := ∀ a s, Law.Calls (fun _ => true) (last a s) (2048 + s.reports.length)
/-- The solvers against ML-KEM whose last step makes one call for each report, as the test of key consistency does. -/
def StoredShares : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → PerReport (inconsistent (G := G)) ∧
  ∀ (α : Type) (last : α → State G → X Bool), PerReport last →
    GrowsBehindFronts ((above k last).comp ((safe k false).comp (toMany k))) (fun A => (toMany k).run ((safe k false).run ((above k last).run A))) ∧
    ∀ m h, GrowsBehindFronts ((above k last).comp ((safe k false).comp (toKem k m h)))
      (fun A => (toKem k m h).run ((safe k false).run ((above k last).run A)))
end MoulinMajority.Algorithms
