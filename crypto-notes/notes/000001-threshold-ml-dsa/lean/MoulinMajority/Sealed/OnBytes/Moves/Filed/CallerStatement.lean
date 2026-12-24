import MoulinMajority.Sealed.OnBytes.Moves.Filed.Statement
/-! # A caller that starts new parties on valid key files

The caller stands between the adversary and the game of `Moves/Game`, which has no rule on the public part. It starts a new party only on a key file: the signature is valid under the public key of some stored share, which stands for the key that
the operators know, and the report holds the name in the task, and the public key and the hash of the committee that the network names. It approves a string under 255 only for a report that holds these parts of a stored share. The goals
hold the budget and the caps alone, and one ciphertext with two secrets or two values under one name count within them. The chance of each of the three goals is
then at most its chance under the rule of `Vetted/Statement` plus the chance of a false file of `Filed/Statement`. So the refusals of that rule follow from a
second bound on forgery and a collision: the file gives the name, the hash of the committee and the low bits of t.
*What stays ideal.* The caller reads the stores of all honest machines. From them it knows the keys, tests reports, and takes the two identifiers of the old sharing, which no file holds, with a committee of the same hash. The bound needs this supply:
on identifiers that the network names, the approvals of the new committee would excuse nothing, and a forgery is won (by hand). No claim derives the known key from the reports of a key generation. The caller compares keys, and no term pays for a comparison of their hashes (about 2^-257 each). A real caller reads its own store, file and approval alone, and approves its own reports after the byte of confirm.
That each start and approval of a real caller is one of this caller is a step by hand. The caller is not translated code. It reads the hashes of the committees once, and makes at most six calls for a message. Its work on its lists is not counted.
*The network can still void the claims for all keys.* Starts of key generation, copies and inputs pass with no test, so 8 steps end the budget at a committee of three with one corrupt member, and about 2^24 steps pass the cap (both by hand). A move needs no approval. No claim of this folder reads the byte after confirm.
*Sizes.* Two bounds of `Vetted/Statement` add, so each figure of `Moves/Statement` doubles. The key-only terms over 2^23 keys lead. By the linear rule for
lattice attacks, a heuristic that counts gates, they give 2^-34 at 2^128 classical calls, or 2^-10 with the relay, void from about 2^161 and 2^138 calls, and
2^-19 in depth 2^40 gates, void from about 2^146 and 2^123 calls. These figures take indexed tables and one pass over each stream, a form that is not written,
and `OnBytes/Moves/Statement` prices the relay and the reduction as written.
As written the relay alone, at over 2^47 steps for a call on a stream of a pair and one gate a step, voids these terms from about 2^132 such classical calls and
2^119 in superposition (2^109 and 2^91 at the core-SVP estimates), and the reduction, by its nested processes alone, from about 2^52 steps at the core-SVP estimate of
181.0 bits and 2^47 at 164.3 bits with a quantum sieve. The counts of steps take no call. At 2^128 calls the scans of its lists alone void these terms from about 2^24
steps, or 2^47 for one key (2^6 and 2^29 at the quantum price, for calls in superposition), with private oracles free. The search for coins gives 2^-67 (2^-33 in depth
2^32), or 2^-44 and 2^-10 at the work of the solvers (the last at the depth of the adversary, 2^-7 in the layers of the circuits that the tie names, and void if streams are filled in sequence), and repeats reach 2^-1.2 among 2^15 machines at the spread 2^-174.8. As written the relay costs each figure and void of the search for coins and of the lattice estimate at the work of the solvers, for calls that read a whole stream, about 6 more bits classically and 4 in superposition at one gate for each test of its lists, and 24 and 25 at one block, beside the bits for depth. Read as written, the tables of the private oracles void these terms at 2^59 starts from about 2^96 classical calls at new points at the core-SVP estimate, and from 2^85 at the quantum one (code/calc/moulin/majority-sealed-terms.py). The tie counts the two events also outside the
budget and
the caps. There they cost a third bound (`Parts`), so the figures
triple: 2^-33 for the key-only terms, 2^-66.4 for coins and 2^-0.6 for repeats (all by hand). `ties/Refine/MoulinSealedBound/Moves/Filed` carries the bounds to
the code at this price, behind the same caller.
The bounds in superposition apply in their forms by gains. This folder names no circuit for the forger, the finder or the solvers, and `Filed/Quantum` of that
tie does, for attackers on the code, on forgery under the key's own approvals and on secrets. `Witness/FileStatement` has a path with starts, an approval and an
answer to the bid for a file behind the caller. No path signs a file, and none starts on another part. `Witness/JoinStatement` has one start on a false file.
The search for coins leaves out the lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each
classical figure of the search loses 11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits
sooner (3.4 bits at the core-SVP estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In
depth 2^32 the search still leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up
to 2^8 times more challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Filed
open Classical Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (types)
variable {G : Setup} {α : Type} (T : Site) (K : MoulinMajority.Kem)

/-- A move of the game, the start of a new party on a key file under a known key, or the approval of a file on a report. -/
inductive Offer (G : Setup) | move (x : Threshold.Move (onBytes T K G))
  | join (i : Party G) (run p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) (key known : KeyInfo) (report : Bytes) (σ : Sig)
  | approve (i : Party G) (run : ℕ) (r : Request (types G Unit)) (report : Bytes)
variable {T K}
abbrev Offer.Reply : Offer T K G → Type | .move x => x.Reply | _ => Option (Said G × List (Note (types G Unit)))
def Offer.isOracle : Offer T K G → Bool | .move x => x.isOracle | _ => false
def Offer.starts : Offer T K G → Bool | .move x => keyStart x | .join .. => true | _ => false
/-- The hashes of the committees, the stored names and keys, the approved strings with their reports, and the first file on which a party started on another part. -/
structure Notes where (cx : ℕ → Bytes) (seen : List (Bytes × KeyInfo) := []) (filed : List (Bytes × Bytes) := []) (bad : Option Filing := none)
def Holds (cx : ℕ → Bytes) (report : Bytes) (z : Bytes × KeyInfo) : Prop :=
  ∃ version old, report = encode [cx z.2.committee, z.1, List.ofFn z.2.rho, pack [(true, 1536)] (ofQ (Moulin.Engine.nth z.2.t)), version, old]
abbrev Moving (T : Site) (K : MoulinMajority.Kem) (G : Setup) := Prog (Threshold.Move (onBytes T K G)) Threshold.Move.Reply
def stepping (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Bid) (s : Notes) : Moving T K G (Option (Said G × List (Note (types G Unit))) × Notes) :=
  .ask (.step i run x) fun y => .ret (y, { s with seen := (y.bind fun z => z.1.stored.map (z.1.name, ·)).toList ++ s.seen })
def asking {β : Type} (p : Octets G β) : Moving T K G β := p.via fun z => .ask (.oracle z) .ret
/-- The start on the file f, which has passed the tests. -/
def starting (halts : Bool) (i : Party G) (run : ℕ) (bid : KeyInfo → Bid) (z : Bytes × KeyInfo) (f : Filing) (s : Notes) : Moving T K G (Option (Said G × List (Note (types G Unit))) × Notes) :=
  match if z ∈ s.seen then some z else s.seen.find? (Holds s.cx f.report ·) with
  | some y => stepping i run (.inr (bid y.2)) s
  | none => let s := { s with bad := s.bad.or (some f) }; if halts then pure (none, s) else stepping i run (.inr (bid z.2)) s
/-- The caller. With halts, it takes no step from the first start on another part on. -/
def serve (halts : Bool) : (x : Offer T K G) → Notes → Moving T K G (x.Reply × Notes)
  | .move (.oracle z), s => .ask (.oracle z) fun y => .ret (y, s)
  | .move (.step i run x), s => if halts ∧ s.bad.isSome ∨ (joining x).isSome ∨ ∃ r, x = .inl (.sign r) ∧ r.msg.take 1 = [255] then pure (none, s) else stepping i run x s
  | .move x, s => .ask x fun y => .ret (y, s)
  | .approve i run r report, s => do
    let u : Dig ← asking (fn (hashIn "holds" [report]))
    if ¬ (halts ∧ s.bad.isSome) ∧ Brief [report] ∧ r.msg = 255 :: List.ofFn u ∧ ∃ z ∈ s.seen, Holds s.cx report z then
      stepping i run (.inl (.sign r)) { s with filed := (r.msg, report) :: s.filed } else pure (none, s)
  | .join i run p task period seed key known report σ, s => do
    let u : Dig ← asking (fn (hashIn "holds" [report])); let m := 255 :: List.ofFn u; let name := ((decodeParts task).getD []).getD 5 []
    let v ← asking ((onBytes T K G).verify ([], ()) (known.rho, high known.t) m σ)
    if ¬ (halts ∧ s.bad.isSome) ∧ v ∧ Brief [report] ∧ (∃ z ∈ s.seen, z.2 = known) ∧ Holds s.cx report (name, key) then
      starting halts i run (.open p task period seed <| some ·) (name, key) ⟨known, report, (s.filed.lookup m).getD report, u, σ, s.cx⟩ s else pure (none, s)
abbrev Client (T : Site) (K : MoulinMajority.Kem) (G : Setup) (α : Type) := Start T K G → Prog (Offer T K G) Offer.Reply α
/-- The caller reads the public keys and hashes the committees. -/
def opening : Moving T K G Notes := do let pk ← each G.n fun j => .ask (.ideal none j) fun y => .ret (y.getD []); (fun cx => { cx := cx }) <$> asking (T.cohorts pk)
/-- The adversary behind the caller, and the one that halts and gives the file. -/
def behind (B : Client T K G α) : Threshold.Adversary (onBytes T K G) α := fun y => opening >>= fun s => Prod.fst <$> (B y).serve (serve false) s
def halting (blank : Filing) (B : Client T K G α) : Threshold.Adversary (onBytes T K G) Filing := fun y => opening >>= fun s => (·.2.bad.getD blank) <$> (B y).serve (serve true) s
variable (T K) in
/-- The chance of a goal in the game with no rule on the public part, or of one ciphertext with two secrets or two values under one name within the budget and the caps. -/
def gain (win : Goal (layered (wire G)) α) (A : Threshold.Adversary (onBytes T K G) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => let c := RealKem.plain (asRead g); (· ∨ (RealKem.Twice K (wire G) (asRead g) ∨ Split g) ∧ Budget c.log ∧ Caps c.log) <$> (win a c).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) A
/-- Outside the budget and the caps these two events cost a third bound, on any goal of the game with trust in the goal. -/
def Parts : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win win' : Goal (layered (wire G)) α) A, reach T K win A ≤ gain T K win A + reach T K win' A
/-- The three goals with no clause on trust. -/
def Closes : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (blank : Filing), G.Ok → (∀ ρ, 0 < G.threshold ρ) →
  let file {α : Type} (B : Client T K G α) := (vetting T K G).adv (.random (Octet.law G)) G.corrupt (falseFile Reports Caps) (halting blank B)
  (∀ B, gain T K forgedFree (behind B) ≤ attain T K forgedFree (behind B) + file B ∧ gain T K forgedHereFree (behind B) ≤ attain T K forgedHereFree (behind B) + file B) ∧
  ∀ B, gain T K exposedFree (behind B) ≤ attain T K exposedFree (behind B) + file B
/-- So the trust costs one more forgery and a collision, where v bounds the gains of the adversary that halts. -/
def Derives : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (blank : Filing) (v : Gains) (M : ℕ), G.Ok → (∀ ρ, 0 < G.threshold ρ) →
  let fit {α : Type} (B : Client T K G α) := v.Bounds Threshold.Move.isOracle (halting blank B) ∧ Sends Threshold.Move.isOracle (halting blank B) M
  let e {α : Type} (B : Client T K G α) := attain T K forgedHereFree (claiming (halting blank B)) + v.collide 1 (M + 4) (1 / 2 ^ 512)
  (∀ B, fit B → gain T K forgedFree (behind B) ≤ attain T K forgedFree (behind B) + e B ∧ gain T K forgedHereFree (behind B) ≤ attain T K forgedHereFree (behind B) + e B) ∧
  ∀ B, fit B → gain T K exposedFree (behind B) ≤ attain T K exposedFree (behind B) + e B
/-- The caller answers a call by one call. Both adversaries keep the starts, send one more message for each machine, and make one more classical call for each machine and six for each message. -/
def Counts : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (blank : Filing) (B : Client T K G α) n d h M S, Sends Offer.isOracle B M → (∀ y, Law.Calls Offer.starts (B y) S) →
  let o := Threshold.Move.isOracle (S := onBytes T K G); let v := Gains.quantum n d h; let v' := Gains.quantum n d (h + (6 * M + G.n))
  (∀ halts, Law.Pointwise Offer.isOracle o 1 (serve (T := T) (K := K) (G := G) halts)) ∧ (Paced (behind B) (M + G.n) S ∧ Paced (halting blank B) (M + G.n) S) ∧
  ((∀ y, Law.Calls Offer.isOracle (B y) n) → (∀ y, Law.Calls o (behind B y) (n + 6 * M + G.n)) ∧ ∀ y, Law.Calls o (halting blank B y) (n + 6 * M + G.n)) ∧
  (v.Bounds Offer.isOracle B → v'.Bounds o (behind B) ∧ v'.Bounds o (halting blank B)) ∧ (v.Back Offer.isOracle B → v'.Back o (behind B) ∧ v'.Back o (halting blank B))
variable (T K) in
/-- The bound of Vetted/Statement on forgery, with a further term. -/
def forging (win : Goal (layered (wire G)) Claim) (extra : ℝ) (n M S : ℕ) (A : Threshold.Adversary (onBytes T K G) Claim) : ℝ :=
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((vet T K G _).run A)
  loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) + extra +
    RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) win m S B + byteTerm K G (.counted n) M
/-- The whole bounds against a classical adversary with n calls. -/
def Bounded : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (blank : Filing) n M S, let n' := n + 6 * M + G.n; let M' := M + G.n
  RealKem.Sized K → Even K → T.Codes G → (∀ ρ, 0 < G.threshold ρ) → Fits G (n' + 4 * M' + G.n) (M' + G.n) →
  let fit {α : Type} (B : Client T K G α) := Sends Offer.isOracle B M ∧ (∀ y, Law.Calls Offer.starts (B y) S) ∧ ∀ y, Law.Calls Offer.isOracle (B y) n
  let e {α : Type} (B : Client T K G α) := forging T K forgedHere (checkError G + G.maxKeys / 2 ^ 146) n' M' S (claiming (halting blank B)) + (Gains.counted n').collide 1 (M' + 4) (1 / 2 ^ 512)
  (∀ B, fit B → gain T K forgedFree (behind B) ≤ forging T K forged 0 n' M' S (behind B) + e B ∧
    gain T K forgedHereFree (behind B) ≤ forging T K forgedHere (checkError G + G.maxKeys / 2 ^ 146) n' M' S (behind B) + e B) ∧
  ∀ B pre, fit B → let m := M' + G.n; let B' := (relay T K G _).run ((vet T K G _).run (behind B))
    gain T K exposedFree (behind B) ≤ loss G (fun κ => resigned G ((RealKem.exposing K (wire G)).run B') pre κ + fixedPoint (n' + 4 * M' + G.n + own G m) (moves m)) +
      RealKem.addedTerm' (.counted (n' + 4 * M' + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) (RealKem.exposed (wire G)) m S B' + byteTerm K G (.counted n') M' + e B
end MoulinMajority.Sealed.OnBytes.Moves.Making.Filed
