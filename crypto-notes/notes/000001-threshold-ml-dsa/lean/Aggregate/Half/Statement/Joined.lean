import Aggregate.Half.Statement.Lattices
import Fips204.Proof.Derived.Tables

/-!
# The half aggregate with SHAKE256 as a random oracle

The bounds on the half aggregate hold at each hash (`Shake`). Here the adversary calls SHAKE256 as an oracle. Each forger
of these bounds is then one program that calls the oracle, so the mean of its chance over the oracle is bounded by MLWE
and SelfTargetMSIS. Addresses and the list's name keep the fixed SHAKE256. By the digest, the terms on ring-LWE stay at each hash
here, and `AveragedByDigest` gives their mean as the advantage of one solver.
-/

noncomputable section
namespace Aggregate.Half
open Common Common.Ladder MeasureTheory Aggregate.Form
open Fips204 (real Bound Long xofOf world tables irregular loss)
open Aggregate.Flat (addr)

/-- The hash that reads the table `T` for SHAKE256. -/
def shakeAt (T : Bytes → Long) : Shake := ⟨xofOf T real.G, rfl⟩
/-- Calls of SHAKE256, requests to sign and corruptions, among `U` honest keys, with their answers. -/
abbrev Ask (U : ℕ) := Bytes ⊕ (Fin U × Bytes) ⊕ Fin U
@[inherit_doc Ask]
abbrev Answer (U : ℕ) : Ask U → Type := Two (fun _ => Long) (Two (fun _ => Option Loose) fun _ => Bytes)
/-- An adversary that makes these calls, and calls the proof's hash. -/
abbrev Asker (U : ℕ) (E : Type) :=
  (Fin U → Bytes) → E → Prog (Ask U ⊕ system.In) (Two (Answer U) fun _ => system.Out) (Shown × system.Pf)
variable {U : ℕ} {Place : Type} {D : DigestScheme Place} {b : Bound}
/-- Its calls when the table is `T`. -/
def route (T : Bytes → Long) (F : Form (relaxedAt (xofOf T real.G) b) D) : (c : Ask U ⊕ system.In) →
    Prog (F.Call U ⊕ system.In) (Two Call.Answer fun _ => system.Out) (Two (Answer U) (fun _ => system.Out) c)
  | .inl (.inl y) => pure (T y)
  | .inl (.inr (.inl r)) => call (Sum.inl (Call.sign r.1 r.2))
  | .inl (.inr (.inr u)) => call (Sum.inl (Call.corrupt u))
  | .inr c => call (Sum.inr c)
/-- At most `qH` calls of SHAKE256 and `qS` requests, and submissions with at most 1,024 signers. -/
def Asker.Counts {E : Type} (A : Asker U E) (qH qS : ℕ) : Prop := ∀ pk t,
  (A pk t).Calls (· matches .inl (.inl _)) qH ∧ (A pk t).Calls (· matches .inl (.inr (.inl _))) qS ∧
    Leaves (fun y => y.1.signers.card ≤ 1024) (A pk t)
/-- The same for an adversary that reads the streams by calls. -/
abbrev Looker (U : ℕ) (D : DigestScheme Place) := (Fin U → Bytes) → Prog ((Ask U ⊕ Place) ⊕ system.In)
  (Two (Two (Answer U) fun _ => D.Entry) fun _ => system.Out) (Shown × system.Pf)
@[inherit_doc Looker]
def routeOn (T : Bytes → Long) (F : Form (relaxedAt (xofOf T real.G) b) D) : (c : (Ask U ⊕ Place) ⊕ system.In) →
    Prog ((F.Call U ⊕ Place) ⊕ system.In) (Two (Two Call.Answer fun _ => D.Entry) fun _ => system.Out)
      (Two (Two (Answer U) fun _ => D.Entry) (fun _ => system.Out) c)
  | .inl (.inl (.inl y)) => pure (T y)
  | .inl (.inl (.inr (.inl r))) => call (Sum.inl (Sum.inl (Call.sign r.1 r.2)))
  | .inl (.inl (.inr (.inr u))) => call (Sum.inl (Sum.inl (Call.corrupt u)))
  | .inl (.inr β) => call (Sum.inl (Sum.inr β))
  | .inr c => call (Sum.inr c)
@[inherit_doc Looker]
def Looker.Counts (A : Looker U D) (qH qS : ℕ) : Prop := ∀ pk,
  (A pk).Calls (· matches .inl (.inl (.inl _))) qH ∧ (A pk).Calls (· matches .inl (.inl (.inr (.inl _)))) qS ∧
    Leaves (fun y => y.1.signers.card ≤ 1024) (A pk)
/-! ## The forgers as programs on the oracle -/
section Programs
open Classical Function Finset Digest.Family Aggregate.Iop Fips204.Derived
variable {Q α : Type} {R : Q → Type} [Fintype Place]
/-- The four values that the check reads for each listed signer, and the table that holds them. -/
def points (x : Shown) : List ℕ → LongProg (List (Bytes × Long))
  | [] => pure []
  | i :: l => call (x.key i) >>= fun a => call (first a 64 ++ x.message i) >>= fun c => call (first c 64 ++ x.w₁ i) >>= fun d =>
      call (first d 48) >>= fun e => points x l >>= fun L => pure ((x.key i, a) :: (first a 64 ++ x.message i, c) ::
        (first c 64 ++ x.w₁ i, d) :: (first d 48, e) :: L)
@[inherit_doc points]
def tableOf (L : List (Bytes × Long)) (y : Bytes) : Long := (L.lookup y).getD 0
/-- The verifier and the extractor on the log of the proof's hash, at the hash `S`. -/
abbrev Seen : Type := system.In → Option system.Out
@[inherit_doc Seen]
def closing (v : Prog system.In (fun _ => system.Out) Prop) (e : Seen → α) (log : Seen) : Prog Q R (Prop × α) :=
  v.serve system.oracle log >>= fun r => pure (r.1, e r.2)
@[inherit_doc Seen]
def finish (S : Shake) (y : Flat.Table × Shown) (π : List Word) (log : Seen) : Prog Q R (Prop × (ℕ → Digits flatRing)) :=
  closing ((@system S).verify y π) (fun l => (@system S).extract l y π) log
/-- The parts in which the two forms differ, and the form that they give at each hash. -/
structure Shape (D : DigestScheme Place) where
  admitted : D.Table → Shown → Prop
  matrices : D.Table → Shown → Flat.Table
  place : Shown → Bytes × Bytes → Place
  cover : Shown → Bytes × Bytes → Finset Place
  digest : Shown → (ℕ → Digits flatRing) → Bytes × Bytes → D.Value
  unpack : Bytes → Bytes → D.Digits → Loose
variable (P : Shape D)
@[inherit_doc Shape]
def Shape.form (S : Shake) (b : Bound) : Form (relaxedAt S.X b) D where
  Stmt := Flat.Table × Shown
  Sub := Shown
  List' := Empty
  Salt := Unit
  proof := @system S
  hashed _ := False
  admitted T _ x := P.admitted T x
  stmt T _ x := (P.matrices T x, x)
  asserts x := x.pairs
  place := P.place
  cover := P.cover
  digest := P.digest
  unpack := P.unpack
@[inherit_doc Shape]
def digestShape (b : Bound) : Shape tagged := ⟨fun T x => (byDigest b).admitted T [] x, fun T x => ((byDigest b).stmt T () x).1,
  (byDigest b).place, (byDigest b).cover, (byDigest b).digest, (byDigest b).unpack⟩
@[inherit_doc Shape]
def plainShape (b : Bound) (M : Flat.Table) : Shape (noDigest Loose) :=
  ⟨fun _ _ => True, fun _ _ => M, fun _ _ => (), fun _ _ => {()}, (byExtraction b M).digest, fun _ _ s => s⟩
/-- The machine, with its calls of SHAKE256 left open. -/
def asking (A : Asker U D.Table) (pk : Fin U → Bytes) (t : D.Table) :
    Prog (Ask U) (Answer U) (Shown × Prop × (ℕ → Digits flatRing)) :=
  (A pk t).serve (keeps fun _ => unif system.Out) (fun _ => none) >>= fun r =>
    ((points r.1.1 (r.1.1.signers.sort (· ≤ ·))).via fun y => call (R := Answer U) (.inl y)) >>= fun L =>
      finish (shakeAt (tableOf L)) (P.matrices t r.1.1, r.1.1) r.1.2 r.2 >>= fun f => pure (r.1.1, f)
/-- Key generation, signing and the honest parties, with the reads of SHAKE256 as calls. Requests under key `u` go to the
signer. -/
abbrev Asked := Prog (Bytes ⊕ Bytes) (Two (fun _ => Long) fun _ => Option Loose)
@[inherit_doc Asked]
def keyH (b : Bound) : LongProg (Bytes × Bytes) :=
  sample (unif (Fin 32 → Fin 256)) >>= fun xi => (·.getD ([], [])) <$> keyGenP real.G b call call (List.ofFn xi)
@[inherit_doc Asked]
def signH (b : Bound) (sk m : Bytes) : LongProg (Option Loose) :=
  sample (unif (Fin 32 → Fin 256)) >>= fun r => Option.map (·, 0) <$> signP real.G b call call sk m (List.ofFn r)
@[inherit_doc Asked]
abbrev up (p : LongProg α) : Asked α := p.via fun y => call (Sum.inl y)
@[inherit_doc Asked]
abbrev Kept (U : ℕ) := List (Fin U × Bytes) × List (Fin U)
@[inherit_doc Asked]
def hostH (b : Bound) (keys : Fin U → Bytes × Bytes) (u : Fin U) : (c : Ask U) → Kept U → Asked (Answer U c × Kept U)
  | .inl y, s => (·, s) <$> call (Sum.inl y)
  | .inr (.inl r), s => (·, r :: s.1, s.2) <$> if r.1 = u then call (Sum.inr r.2) else up (signH b (keys r.1).2 r.2)
  | .inr (.inr i), s => pure ((keys i).2, s.1, i :: s.2)
variable (aim : (Fin U → Bytes) → Place) (u : Fin U)
/-- The forgery that `Form.forger` takes from a run. It does not read the hash `S`. At `digestShape` it takes addresses from the fixed SHAKE256. -/
def out (S : Shake) (b : Bound) (pk : Fin U → Bytes) (K : D.Trapdoor) (t : D.Table)
    (r : (Shown × Prop × (ℕ → Digits flatRing)) × Kept U) : Bytes × Loose :=
  (Run.target (F := P.form S b) aim (· = u) ⟨r.1.1, r.1.2.1 ∧ P.admitted t r.1.1, r.1.2.2, ⟨r.2.1, r.2.2, []⟩⟩ pk).elim
    ([], [], 0) fun y => (y.2.2, Form.decoded (F := P.form S b) K t r.1.1 r.1.2.2 y.2)
/-- `Form.forger` as a program on the oracle. -/
def caller (b : Bound) (A : Asker U D.Table) : Caller := fun pk =>
  each U (fun _ => up (keyH b)) >>= fun made => let keys := update made u (pk, (made u).2)
    sample D.world >>= fun z => let t := D.shift (aim fun i => (keys i).1) z.2
      out P aim u inferInstance b (fun i => (keys i).1) z.1 t <$> (asking P A (fun i => (keys i).1) t).serve (hostH b keys u) ([], [])
variable (W : Lazy.Pointwise D) (names : Shown → List Place)
/-- `Lazy.forger` as a program on the oracle. -/
abbrev AskedOn := Prog ((Bytes ⊕ Bytes) ⊕ Place) (Two (Two (fun _ => Long) fun _ => Option Loose) fun _ => W.Coins)
@[inherit_doc AskedOn]
abbrev lift (p : Asked α) : AskedOn W α := p.via fun c => call (Sum.inl c)
@[inherit_doc AskedOn]
def hostOn (b : Bound) (keys : Fin U → Bytes × Bytes) (read : Place → AskedOn W D.Entry) : (c : Ask U ⊕ Place) → Kept U →
    AskedOn W (Two (Answer U) (fun _ => D.Entry) c × Kept U)
  | .inl c, s => lift W (hostH b keys u c s)
  | .inr β, s => (·, s) <$> read β
@[inherit_doc AskedOn]
def forgingH (b : Bound) (A : Looker U D) (pk : Bytes) (k : W.Secret) : AskedOn W (Bytes × Loose) :=
  lift W (each U fun _ => up (keyH b)) >>= fun made => let keys := update made u (pk, (made u).2)
    let read (β : Place) : AskedOn W D.Entry := (fun c => W.at (aim fun i => (keys i).1) β (W.make k c)) <$> call (Sum.inr β)
    ((A fun i => (keys i).1).serve (keeps fun _ => unif system.Out) fun _ => none).serve (hostOn u W b keys read) ([], []) >>= fun r =>
      Lazy.look read (names r.1.1.1) >>= fun t => lift W (up (points r.1.1.1 (r.1.1.1.signers.sort (· ≤ ·)))) >>= fun L =>
        finish (shakeAt (tableOf L)) (P.matrices t r.1.1.1, r.1.1.1) r.1.1.2 r.1.2 >>= fun f =>
          pure (out P aim u inferInstance b (fun i => (keys i).1) (W.trapdoor k) t ((r.1.1.1, f), r.2))
@[inherit_doc AskedOn]
def callerOn (b : Bound) (A : Looker U D) : Caller := fun pk =>
  sample (unif W.Secret) >>= fun k => aside (fun _ => unif W.Coins) (forgingH P aim u W names b A pk k)
end Programs

/-! ## The claim -/
variable (b) in
/-- The forgers `f T` are the program `B` on the oracle, with `q` calls of the oracle and `qS` requests. The chance of `f T` is a measurable
function of `T`, and `FromLattices` bounds its mean. -/
def Reduces (q qS : ℕ) (B : Caller) (f : ∀ T, (relaxedAt (xofOf T real.G) b).Forger (Bytes × Loose)) : Prop :=
  (∀ T pk, Quantum.Same (f T pk) ((B pk).via fun | .inl y => pure (T y) | .inr m => call (Sum.inr m))) ∧
  (∀ k, (B k).Calls (·.isLeft) q ∧ (B k).Calls (·.isRight) qS) ∧
  let uf T := ENNReal.ofReal ((relaxedAt (xofOf T real.G) b).euf .closed (f T))
  let W := world real.G b; let F := simulated real.G b B
  Measurable uf ∧ (∫⁻ T, uf T ∂tables).toReal ≤ W.mlwe65 (Relaxed.toMlwe W F) + W.stmsis65 (Relaxed.toStmsis W F) +
    (stockLoss b.tries q qS - 1 / 2 ^ 395 + irregular real.G b) + loss real.G b (q + 4) qS b.tries
/-- **The join,** for the forgers of `Bounds` and `OnDemand` at each honest key. Beside the adversary's calls, a forger makes
keys, signs under the other keys and reads four values for each signer. The claim counts calls alone. -/
def Joined : Prop := ∀ (b : Bound) (U qH qS : ℕ) (u : Fin U), b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 →
  let q := qH + 13 * U + (7 * b.tries + 2) * qS + 4096
  (∀ A : Asker U tagged.Table, A.Counts qH qS → Reduces b q qS (caller (digestShape b) (fun pk => addr (pk u)) u b A) fun T =>
    let F := @byDigest (shakeAt T) b
    forger (Adversary.machine (F := F) fun pk t _ => (A pk t).via (route T F)) (fun pk => addr (pk u)) (· = u) u) ∧
  (∀ matrices (A : Asker U (Unit → Unit)), A.Counts qH qS →
    Reduces b q qS (caller (plainShape b matrices) (fun _ => ()) u b A) fun T => let F := @byExtraction (shakeAt T) b matrices
    forger (Adversary.machine (F := F) fun pk t _ => (A pk t).via (route T F)) (fun _ => ()) (· = u) u) ∧
  ∀ A : Looker U tagged, A.Counts qH qS → Reduces b q qS
    (callerOn (digestShape b) (fun pk => addr (pk u)) u planted (fun x => x.places) b A) fun T => let F := @byDigest (shakeAt T) b
    Lazy.forger (F := F) planted (fun x : Shown => x.places) (fun pk _ => (A pk).via (routeOn T F))
      (fun pk => addr (pk u)) (· = u) u
/-- **The bound by extraction, in one model.** The adversary's advantage lies under a measurable function of the oracle,
whose mean is at most the proof's error and the lattice terms of each honest key. -/
def Averaged : Prop := ∀ (b : Bound) (U qH qS n : ℕ), b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 →
  ∀ matrices (A : Asker U (Unit → Unit)), A.Counts qH qS → (∀ pk t, (A pk t).Calls (·.isRight) n) →
  let q := qH + 13 * U + (7 * b.tries + 2) * qS + 4096
  let W := world real.G b; let F u := simulated real.G b (caller (plainShape b matrices) (fun _ => ()) u b A)
  ∃ g, Measurable g ∧ (∀ T, let F := @byExtraction (shakeAt T) b matrices
      ENNReal.ofReal (advantage (Adversary.machine (F := F) fun pk t _ => (A pk t).via (route T F))) ≤ g T) ∧
    ∫⁻ T, g T ∂tables ≤ ENNReal.ofReal (Flat3.error n + ∑ u, (W.mlwe65 (Relaxed.toMlwe W (F u)) +
      W.stmsis65 (Relaxed.toStmsis W (F u)) + (stockLoss b.tries q qS - 1 / 2 ^ 395 + irregular real.G b) +
        loss real.G b (q + 4) qS b.tries))

end Aggregate.Half
