import RangeKeys.Witness.SteadyStatement
import RangeKeys.Statement.HashedPlain
/-! # Names that are digests: a run signs, and the guards are needed

The controls name their programs, but for the one on terms, which is an equation on the output of any program. The named ones are
won where a guard is dropped. The control on the digest in a vouch has no contrast: no claim bounds the chance of vouches for another
list in the true game. `Reaches`
follows `Lists.Reaches`, where the program is only said to exist. `Signs` and `Lives` name the honest network. No run gives a rate. -/
noncomputable section
namespace RangeKeys.Hashed.Play
open Common ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {B : Book G} {X : Full.Dealing G}

/-- The end of a run: the output, the verifier's verdict and the last state. -/
structure Last (B : Book G) where (f : Forgery B) (ok : Prop) (s : State B)
/-- A verifier's tests on the output, with the digest of its list. -/
abbrev Test (B : Book G) := Rho × Mat → (Fin B.n → G.Γ.PK) → Forgery B → Dig → P Prop
/-- The game at the matrix `a`, with the tests `test`. -/
def lastOf (test : Test B) (a : Rho × Mat) (𝒜 : Adversary B X) : Code B X (Last B) := do
  let k ← each B.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  let d : Dig ← call (Sum.inr (Name.list (.inl y.1.L)))
  pure ⟨y.1, ← onH (test a (fun j => (k j).1) y.1 d), y.2⟩
/-- The chance that the end meets `E`. -/
def odds (test : Test B) (E : Rho × Mat → Last B → Prop) (𝒜 : Adversary B X) : ℝ :=
  (lazy Point.law (do let a ← sample (unif (Rho × Mat)); E a <$> lastOf test a 𝒜 : Code B X Prop) (fun _ => none) True).toReal
def Wins (a : Rho × Mat) (e : Last B) : Prop := (e.ok ∧ #(e.s.held a e.f) < e.f.sigs.length) ∨ e.s.clash
/-- The verifier's tests but for the one on the list. -/
def trusting : Test B := fun a pub f d => do
  let card ← each G.D fun i => (f.L.1 (f.who i)).elim (pure True) fun j => G.Γ.verify (pub j) (B.str d f.pk f.terms) (f.vouches i)
  let ok ← f.sigs.mapM (accepts call 55 f.pk f.msg)
  pure ((∀ i, card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧ ∀ b ∈ ok, b)
/-- With the true tests these odds are the chance of the game. -/
def Agrees : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (𝒜 : Adversary B X), odds passes Wins 𝒜 = chance 𝒜

/-! ## Controls -/
/-- It names the key 0 on the list `L`, puts `σ` in the card and signs with `z = 0`. -/
def stranger (L : Members B) (who : Fin G.D ↪ Party G) (σ : Fin G.D → G.Γ.Sig) : Adversary B X := fun i => do
  let pk : PK := ⟨i.1.1, i.1.2, 0⟩
  let mu ← digest (fun x => (call (Move.hash x) : Prog (Move B X) Move.Reply Out)) pk []
  let o : Out ← call (Move.hash (mu ++ w1Encode 0))
  pure ⟨L, [], pk, who, σ, [], [⟨take 48 o, 0, 0⟩]⟩
/-- The vouch `σ` passes under no key. -/
def Fails (σ : G.Γ.Sig) : Prop := ∀ (H : Bytes → Out) k m, fixed H (G.Γ.verify k m σ) = .pure False
/-- **The card is needed.** Under identity keys that take the vouch `σ` for each string, this program wins for sure on a sound list, by
three calls of `H` and no move. It never wins if `σ` passes under no key. -/
def Unbound : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (L : Members B) who (σ : G.Γ.Sig),
  let 𝒜 : Adversary B X := stranger L who fun _ => σ
  Asks 𝒜 0 1 ∧ (∀ i, Law.Calls Move.isHash (𝒜 i) 3) ∧
  (L.Sound → (∀ k m, G.Γ.verify k m σ = pure True) → chance 𝒜 = 1) ∧ (Fails σ → chance 𝒜 = 0)
/-- It first asks the honest identities of the card to vouch for the key 0 on the list `x`, outside any session. -/
def borrower (L : Members B) (x : Members B ⊕ Bytes) (who : Fin G.D ↪ Party G) (σ₀ : G.Γ.Sig) : Adversary B X := fun i => do
  let σ : Fin G.D → Option G.Γ.Sig ← each G.D fun k =>
    (L.1 (who k)).elim (pure none) fun j => call (Move.other j x ⟨i.1.1, i.1.2, 0⟩ [])
  stranger L who (fun k => (σ k).getD σ₀) i
/-- **A sound list and the digest in the vouch are needed.** Let identity keys always sign. On each unsound list the program wins for
sure against a verifier that does not test the list, and never against the true one. On a sound list it wins for sure by vouches for
a list of another size, if a vouch drops the digest of its list. Vouches for the sound list itself are refused, so with these it
never wins. -/
def Borrowed : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (L : Members B) who (σ₀ : G.Γ.Sig),
  (∀ H, SignsUnder G H) → let 𝒜 (x) : Adversary B X := borrower L x who σ₀
  (¬ L.Sound → odds trusting Wins (𝒜 (.inl L)) = 1 ∧ chance (𝒜 (.inl L)) = 0) ∧
  (L.Sound → ((∀ d d', B.str d = B.str d') → ∀ y, chance (𝒜 (.inr y)) = 1) ∧ (Fails σ₀ → chance (𝒜 (.inl L)) = 0))
/-- The keys of `Witness.steady` meet both premises on identity keys: they always sign, and some vouch passes under no key. -/
def SteadyMeets : Prop := ∀ G : Setting, G.Γ = Witness.steady → (∀ H, SignsUnder G H) ∧ ∃ σ : G.Γ.Sig, Fails σ
/-- The openings that meet `p`. -/
def opens (p : Start B → Prop) : Move B X → Bool | .open x => p x | _ => false
/-- The output with other terms. -/
def retermed (terms : Bytes) (𝒜 : Adversary B X) : Adversary B X := fun i => (fun f => { f with terms := terms }) <$> 𝒜 i
/-- **The terms in the vouch are needed.** If a vouch drops them, each accepted signature is a forgery under terms on which no session
was opened. -/
def TermsNeeded : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G),
  (∀ d pk terms terms', B.str d pk terms = B.str d pk terms') → ∀ (terms : Bytes) (𝒜 : Adversary B X),
  (∀ i, (𝒜 i).Calls (opens (·.2.1 = terms)) 0) →
  chance (retermed terms 𝒜) = odds passes (fun _ e => (e.ok ∧ e.f.sigs ≠ []) ∨ e.s.clash) 𝒜
/-- It opens two sessions. -/
def twice (x x' : Start B) (f : Forgery B) : Adversary B X := fun _ => do
  call (Move.open x); call (Move.open x'); pure f
/-- **Two sessions can get one name.** Two openings on one list, with other terms or further bytes, win with the chance `2^-512` and no
signature. So a term for collisions must stand in each bound. -/
def Clashes : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (L : Members B) (y y' : Bytes × Bytes) (f : Forgery B),
  L.Sound → 0 < B.most → y ≠ y' → f.sigs = [] → chance (twice (X := X) (L, y) (L, y') f) = 1 / 2 ^ 512

/-! ## A run under a name -/
/-- Fixed functions for the five hashes, and fixed coins. -/
abbrev Functions (B : Book G) (X : Full.Dealing G) := (z : Point B X) → z.Ans
/-- The name of a session under these functions. -/
def nameAt (g : Functions B X) (x : Start B) : Fin G.U := B.index (g (.inr (.session (g (.inr (.list (.inl x.1))), x.2))))
/-- The name as a caller of the two hashes computes it. -/
def nameOf (x : Start B) : Prog (Move B X) Move.Reply (Fin G.U) := do
  let d : Dig ← call (Move.name (.list (.inl x.1))); B.index <$> call (Move.name (.session (d, x.2)))
/-- An opening returns nothing, and two calls give the name under which the session stands. -/
def Opens : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (x : Start B), x.1.Sound → 0 < B.most →
  ∀ (g : Functions B X) a sk, ∀ r ∈ (fixed g (((call (Move.open x) >>= fun _ => nameOf x).serve (host a) .empty).via (below sk))).support,
    r.1 = nameAt g x ∧ r.2.opened r.1 = some x ∧ ¬ r.2.clash
/-- Each place of the card got a vouch for the key in session `κ`, and each honest place answered at the index `v`. -/
def Served (κ : Fin G.U) (v : ℕ) (e : Last B) : Prop := (∀ i, ∃ r ∈ e.s.signed, r.origin = some (κ, e.f.who i) ∧ r.pk = e.f.pk) ∧
  ∀ l ∉ e.f.L.bad, ((e.s.steps (B.inner κ e.f.L.bad)).1.proc κ l).known v ≠ none
open Progress Witness in
/-- **A whole run**, under the premises of `Progress.Reaches` for the steps under the session's name. A program opens this session
alone, runs key generation and one request, has `D` honest places vouch, and ends in a card and a signature that the verifier takes.
Its index is the one held request, so this is no win. -/
def Reaches : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (x : Start B), 1 ≤ G.N → G.N ≤ 128 → x.1.Sound → 0 < B.most →
  ∀ (g : Functions B X) (a : Rho × Mat), let κ := nameAt g x; let L := B.inner κ x.1.bad; let g' := seen (fun z => g (.inl z)) L
  ∀ (π : Plan L.on) (v : ℕ) (msg mu ct : Bytes) (c : Fin 256 → ℤ),
  SignsUnder G (fun y => g (.inl (.h y))) → Progress.Sound g' a κ π none → Progress.Sound g' a κ π (some v) →
  (∀ i ∈ π.deal.counted, i ∉ x.1.bad → ∀ b, π.deal.cm i b = (cover g' a κ (i, b)).1) →
  π.sum = ∑ i, (cover g' a κ (π.place none i)).2.1 → v < π.size → (v + 1) * 2402 ≤ G.B →
  let s := total g' κ π none; let y := total g' κ π (some v); let W := dec (rounded g' a κ π v)
  let z := modq (y.1 + scale c s.1) + modq (Nilas.unit (pick G.R a.2 W))
  let h := Nilas.hintsFor (a.2.app z - scale c (scaleUp (high (image a.2 s)))) (steered G.R a.2 W)
  Gives g' (digest hash (PK.of a (image a.2 s)) msg) mu → Gives g' (challengeOf hash mu (steered G.R a.2 W)) (ct, c) →
  size (centred (noise a.2 c s y W)) < 261888 → size (centred z) < 524288 - 196 → weight h ≤ 55 →
  ∃ 𝒜 : Adversary B X, (∀ i, (𝒜 i).Calls (opens (· ≠ x)) 0) ∧ ∀ e ∈ (fixed g (lastOf passes a 𝒜)).support,
    e.ok ∧ e.f.L = x.1 ∧ e.f.terms = x.2.1 ∧ (∀ i, e.f.who i ∉ x.1.bad) ∧ e.f.pk = PK.of a (image a.2 s) ∧ e.f.msg = msg ∧
      e.f.sigs = [⟨ct, z, h⟩] ∧ e.s.held a e.f = {(κ, v)} ∧ ¬ Wins a e ∧ Served κ v e
/-- The coordinator's choices and calls in session `κ` with the corrupt places `S`. -/
abbrev jobAt (j : Drive.Job G) (κ : Fin G.U) (S : Finset (Party G)) : Drive.Job (B.inner κ S).on := ⟨j.key, j.kept, j.r, j.P, j.K, j.v, j.msg⟩
def deskMove (κ : Fin G.U) (S : Finset (Party G)) : (x : Drive.Call (B.inner κ S).on) → Prog (Move B X) Move.Reply x.Reply
  | .hash y => call (Move.hash y) | .commit e op => call (Move.commit (κ, e) op)
  | .ask l x => Option.join <$> call (Move.turn κ S (.ask l x))
/-- The honest network opens the session, computes its name, runs the coordinator and has the key dealers vouch. If a party refuses, it
outputs no signature. -/
def network (x : Start B) (j : Drive.Job G) (σ₀ : G.Γ.Sig) : Adversary B X := fun i => do
  let κ ← call (Move.open x) >>= fun _ => nameOf x
  (← (Drive.drive i.1 (jobAt j κ x.1.bad)).run.via (deskMove κ x.1.bad)).elim (pure ⟨x.1, x.2.1, .of i.1 0, j.K, fun _ => σ₀, j.msg, []⟩)
    fun y => do
      let o : Fin G.D → Option G.Γ.Sig ← each G.D fun k => call (Move.vouch κ (j.K k) y.1)
      pure ⟨x.1, x.2.1, y.1, j.K, fun k => (o k).getD σ₀, j.msg, [y.2]⟩
/-- The verifier accepts. The key is that of the summed key lots, the signature is the one of an honest run, its index is the one held
request, the places of the card vouched in this session, and each honest place has charged the signature's challenge at this index. -/
def Done (g : Functions B X) (a : Rho × Mat) (x : Start B) (j : Drive.Job G) (e : Last B) : Prop :=
  let κ := nameAt g x; let L := B.inner κ x.1.bad; let g' := seen (fun z => g (.inl z)) L; let σ := (jobAt j κ x.1.bad).sig g' a κ
  e.ok ∧ e.f.L = x.1 ∧ e.f.terms = x.2.1 ∧ (∀ i, e.f.who i ∉ x.1.bad) ∧ e.f.pk = PK.of a (image a.2 ((jobAt j κ x.1.bad).secret g' κ)) ∧
    e.f.msg = j.msg ∧ e.f.sigs = [σ] ∧ e.s.held a e.f = {(κ, j.v)} ∧ Served κ j.v e ∧
    Drive.Charged (G := L.on) κ (fun y => g (.inl (.h y))) (e.s.steps L).1 j.v σ ∧ ¬ Wins a e
/-- **The honest network signs**, under all fixed functions and coins with a quiet session. -/
def Signs : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (x : Start B), 1 ≤ G.N → G.N ≤ 128 → x.1.Sound → 0 < B.most →
  ∀ (g : Functions B X) a j σ₀, let κ := nameAt g x; (jobAt (B := B) j κ x.1.bad).Ok → SignsUnder G (fun y => g (.inl (.h y))) →
  (jobAt j κ x.1.bad).Quiet (seen (fun z => g (.inl z)) (B.inner κ x.1.bad)) a κ →
  ∀ e ∈ (fixed g (lastOf passes a (network x j σ₀))).support, Done g a x j e
/-- Fix any matrix, any functions but that for the draws of lots, and any key `s` with values -1, 0 and 1. Then there are draws that sum to
this key, under which the network ends in `Done` for sure, and so with positive chance on random oracles. -/
def Lives (B : Book G) (X : Full.Dealing G) (x : Start B) (msg : Bytes) : Prop := ∃ j : Drive.Job G, j.msg = msg ∧
  ∀ a (g₀ : Functions B X) (s : Pair) σ₀, size s.1 ≤ 1 → size s.2 ≤ 1 → let 𝒜 : Adversary B X := network x j σ₀
  ∃ g : Functions B X, (∀ z, (∀ e σ, z ≠ .inl (.draw e σ)) → g z = g₀ z) ∧ (let κ := nameAt g x
    (jobAt j κ x.1.bad).secret (seen (fun z => g (.inl z)) (B.inner κ x.1.bad)) κ = s) ∧
    (∀ e ∈ (fixed g (lastOf passes a 𝒜)).support, Done g a x j e) ∧ 0 < odds passes (fun a' e => a' = a ∧ Done g a x j e) 𝒜
open Witness in
/-- **The honest network signs at the rows.** At each row, with ML-DSA-65 keys whose signer never gives up, the specification's sampler and a
vouch that is a prefix, the digest, the key and the terms, the premises of the bounds hold, and `Lives` holds on each sound list, for
all terms and messages. The nonce of the proof is 0 but for one coefficient, so no hint is set, and the claim gives no rate. -/
def RunAtRows : Prop := ∀ (N U L : ℕ) (C : Finset (Fin N)) (pre : Bytes), ∀ w ∈ rows, 1 ≤ N → N ≤ 128 → #C = (N - 1) / 3 →
  1 ≤ L → L ≤ w.cap → let G := steadily N U L C w pre
  ∀ (n most reps : ℕ) (index : Dig ≃ Fin U) code, 0 < most → Injective code →
  let B : Book G := ⟨n, most, index, fun d pk terms => pre ++ List.ofFn d ++ pk.encode ++ terms, code⟩
  let X := Sampler.dealing G w reps
  G.OnRow w ∧ X.Fit ∧ (∃ E, B.Fit E 2006) ∧ (N - (N - 1) / 3 ≤ n → ∃ l : Members B, l.Sound) ∧
  ∀ x : Start B, x.1.Sound → ∀ msg, Lives B X x msg
open Witness in
/-- The same run at the plain encodings. Now let a vouch drop the terms. The honest network opens no session on other terms, which is
the premise of `TermsNeeded`. It still signs with positive chance. With other terms in its output it wins as often as it is
accepted, and so with positive chance. No clause says that it loses under the true vouch. -/
def PlainRun : Prop := ∀ (N L : ℕ) (C : Finset (Fin N)) (pre : Bytes), ∀ w ∈ rows, 1 ≤ N → N ≤ 128 → #C = (N - 1) / 3 →
  1 ≤ L → L ≤ w.cap → let G := steadily N 1 L C w pre
  ∀ n most reps : ℕ, 0 < most → let B := Plain.book G n most pre; let X := Sampler.dealing (Plain.setting G) w reps
  Plain.Sized G 2006 ∧ G.OnRow w ∧ ∀ x : Start B, x.1.Sound → ∀ msg, Lives B X x msg ∧
    let B' := { B with str := fun d pk _ => Plain.vouch pre d pk [] }
    ∃ j, j.msg = msg ∧ ∀ σ₀, ∀ terms ≠ x.2.1, let 𝒜 : Adversary B' X := network x j σ₀
      (∀ i, (𝒜 i).Calls (opens (·.2.1 = terms)) 0) ∧
      0 < odds passes (fun a e => e.ok ∧ e.f.sigs.length = 1 ∧ ¬ Wins a e ∧ ∃ κ v, Served κ v e) 𝒜 ∧
      chance (retermed terms 𝒜) = odds passes (fun _ e => (e.ok ∧ e.f.sigs ≠ []) ∨ e.s.clash) 𝒜 ∧ 0 < chance (retermed terms 𝒜)
/-- The premises of the bounds with numbers hold together with ML-DSA-65 for identity keys, at each row and size: `2^20`
identities, `2^40` sessions, `2^64` moves, two signatures and `2^128` calls of the adversary stay under `t = 2^130`, where the price of names
is at most `2^-123`. -/
def Sized : Prop := ∀ (N L : ℕ) (C : Finset (Fin N)) (pre : Bytes), ∀ w ∈ rows, 1 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → L ≤ w.cap →
  let G := Witness.committee N (2 ^ 512) L C w pre
  ∃ (B : Book G) (E : _), B.Fit E 2002 ∧ G.OnRow w ∧ Nonempty (Cut G) ∧ B.n = 2 ^ 20 ∧ B.most = 2 ^ 40 ∧ (∃ l : Members B, l.Sound) ∧
    2 * 2 ^ 128 + B.more 2002 (2 ^ 64) 2 ≤ 2 ^ 130 ∧ ((2 : ℝ) ^ 130) ^ 2 * 2 ^ N / 2 ^ 511 ≤ 1 / 2 ^ 123
end RangeKeys.Hashed.Play
