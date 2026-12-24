import Refine.Nunatak.Statement.JoinedBound
/-!
# Equal digests of a run, and the collision game of the hash

Agreed joins the claim on the private bind, which the public one calls on its list, to Apart: two calls of bind in key generation that give one digest took the same roles, identity
keys and broadcasts of round 0, or the bytes that they hashed are a collision. A generation and an import give one digest by a
collision alone. Two imports agree on the keys and broadcasts in the same way, but their digest does not name the dealt key
(Witness/Late). Agreed feeds no bound: it takes one list of outside calls for both calls of bind, and no game plays an import or
a second list of keys.

Finds takes the term for a clash in Statement.KeygenBound, JoinedBound, JoinedLate and JoinedLateLink to the collision game of the
hash, read at 64 bytes. finder plays the run once, with the honest code of all instances and, in the joined bounds, the batches,
signing and the engine's oracles. It then searches all pairs of the hashed inputs, of which n runs give 2 n (by hand), for two that differ and have one value,
which is 2^43 hashes of 4,843 bytes and the keys at n = 2^20 runs. It wins at a constant digest (Witness/Finder). The hash is one fixed function, so the term has content only through this written
finder, and no claim gives it a number. At IsDesign it is SHA3-512, and at a birthday price, which is a heuristic, three such
terms stay under 2^-197 at 2^157 bytes of work. The same call is a random table at the names of runs, and no term pays for keeping
the two apart. The model's number for a random oracle (Nunatak.Whole.Bound.Rare) does not reach the code, since the
outside calls read the digest from a fixed function.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Collision
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (padLength Coded code padName linkMac Takes)
open Linked (Outside Identity Keyed)
open Engine.Keygen.Bind (Note byFunction)

/-- The three broadcasts of round 0 that a Bound holds. -/
def heardBy (y : nunatak.keygen.Bound) (p : Party) : Bytes := bytes ((y.state.heard.val[0]!).val[p.val]!).val
/-- Two strings with one hash. -/
def Collide (H : Hashes) (a b : Bytes) : Prop := a ≠ b ∧ H.sha a = H.sha b
/-- **One digest, one run.** -/
def Agreed : Prop := Words64 → ∀ [nunatak.Ext] (H : Hashes), Runs H → ∀ own own' x x' st st' (keys keys' : Identity) z z' y y',
  (∀ p, (identityKeys keys p).length < 2 ^ 30 ∧ (identityKeys keys' p).length < 2 ^ 30) →
  nunatak.keygen.Keygen.bind x keys z = ok (.Ok y) → nunatak.keygen.Keygen.bind x' keys' z' = ok (.Ok y') → y.1.digest = y'.1.digest →
  let clash (b b' : ℕ) := Collide H (runInput b (identityKeys keys) (heardBy y.1)) (runInput b' (identityKeys keys') (heardBy y'.1))
  let same := identityKeys keys = identityKeys keys' ∧ heardBy y.1 = heardBy y'.1
  (Holds H own x st → Holds H own' x' st' → st.roles = st'.roles ∧ same ∨ clash (roleByte st.roles) (roleByte st'.roles)) ∧
  (∀ K, Holds H own x st → HoldsImport H own' K x' st' → clash (roleByte st.roles) 0) ∧
  ∀ K K', HoldsImport H own K x st → HoldsImport H own' K' x' st' → same ∨ clash 0 0

variable {B : Hashes} {Yb α : Type} [Fintype Yb] [Nonempty Yb] (h : Coded) (c : Party) (keys : Identity)
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field)
/-- The inputs of all digests. -/
def inputs (N : List (Note (kem B))) : List Bytes :=
  N.flatMap fun n => (List.finRange 3).filterMap fun i => (n.digest i).map fun _ => Bound.hashed B keys n i
variable (B) in
/-- The first two strings of the list that differ and have one hash, or two empty strings. -/
def pick (l : List Bytes) : Bytes × Bytes :=
  ((l ×ˢ l).find? fun y => y.1 ≠ y.2 ∧ read64 (B.sha y.1) = read64 (B.sha y.2)).getD ([], [])
/-- **The finder of collisions**, on a run P of the model. -/
def finder (P : Engine.Keygen.Bind.Adversary field (kem B) Yb α) : Prog (Call field (kem B)) Call.Reply (Bytes × Bytes) :=
  ((fun y => pick B (inputs keys (y.2.map (·.note)))) <$> Engine.Keygen.Bind.play (X := Empty) (RX := fun e => e.elim) c (code h)
    (padName B) (linkMac B) F expandA (byFunction (Bound.digest B keys)) P).via fun
    | .inl x => call x
    | .inr e => e.elim
/-- Its chance in the collision game. -/
def found (P : Engine.Keygen.Bind.Adversary field (kem B) Yb α) : ℝ :=
  collision (Env.random Call.law) (fun x => pure (read64 (B.sha x))) (finder h c keys F P)
/-- **A clash is a collision that finder outputs.** In the model's runs that the joined bounds name, the binding is the finder's
chance and n² / 2^255. In key generation on the code, a clash has at most the finder's chance. -/
def Finds : Prop :=
  (∀ (h : Coded) (B : Hashes) (F : Joined.Prf B) (c : Party) (keys : Identity) (P : Joined.Bound.Named B) (n : ℕ),
    Joined.Bound.binding c keys F h n P = found h c keys F P + n ^ 2 / 2 ^ 255) ∧
  (Words64 → ∀ (h : Coded) (B : Hashes) (C : Outside B) (Yb α : Type) [Fintype Yb] [Nonempty Yb]
    (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (keys : Identity) (A : Bound.Adversary B Yb α),
    Takes B → Game.Expands B F → Keyed keys →
    Bound.chance c C F keys (fun _ => Bound.Clash B keys) A ≤ found h c keys F (Bound.toBind c A))

end Refine.Nunatak.Keygen.Collision
