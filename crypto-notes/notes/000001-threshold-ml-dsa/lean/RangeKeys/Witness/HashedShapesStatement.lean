import RangeKeys.Witness.HashedStatement
import RangeKeys.Statement.HashedShapes
/-! # Digests and shapes: the premises can be met, a run signs at each shape, and the card is needed

The run is fixed for given functions and coins, as in `RangeKeys.Witness.HashedStatement`, and gives no rate for honest signatures. -/
noncomputable section
namespace RangeKeys.HashedShapes.Play
open Common ShortLived RangeKeys.Lists RangeKeys.Hashed Classical Finset Function
open Shapes (Shape Kinds)
open Hashed.Play (Functions nameAt Fails)
variable {G : Setting} {B : Book G} {Z : Kinds}

/-- The end of a run: the output, the verifier's verdict and the last state. -/
structure Last (B : Book G) where (f : Hashed.Forgery B) (ok : Prop) (s : State B)
/-- The game at the matrix `a`. -/
def lastOf (a : Rho × Mat) (𝒜 : Adversary B Z) : Code B (Z.dealing G) (Last B) := do
  let k ← each B.n fun _ => Hashed.onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (Hashed.below fun j => (k j).2)
  let d : Dig ← call (Sum.inr (Name.list (.inl y.1.L)))
  pure ⟨y.1, ← Hashed.onH (Hashed.passes a (fun j => (k j).1) y.1 d), y.2⟩
/-- The chance that the end meets `E`. -/
def odds (E : Rho × Mat → Last B → Prop) (𝒜 : Adversary B Z) : ℝ := (lazy Hashed.Point.law
  (do let a ← sample (unif (Rho × Mat)); E a <$> lastOf a 𝒜 : Code B (Z.dealing G) Prop) (fun _ => none) True).toReal
def Wins (a : Rho × Mat) (e : Last B) : Prop := (e.ok ∧ #(e.s.held a e.f) < e.f.sigs.length) ∨ e.s.clash

/-- It names the key 0 on the list `L`, puts `σ` in the card and signs with `z = 0`. -/
def stranger (L : Members B) (who : Fin G.D ↪ Party G) (σ : G.Γ.Sig) : Adversary B Z := fun i => do
  let pk : PK := ⟨i.1.1, i.1.2, 0⟩
  let mu ← digest (fun x => (call (Move.hash x) : Prog (Move B Z) Move.Reply Out)) pk []
  let o : Out ← call (Move.hash (mu ++ w1Encode 0))
  pure ⟨L, [], pk, who, fun _ => σ, [], [⟨take 48 o, 0, 0⟩]⟩
/-- **The card is needed.** These odds are the chance of the game. Under identity keys that take the vouch `σ` for each string, the
program wins for sure on a sound list, by three calls of `H` and no move. It never wins if `σ` passes under no key. -/
def Unbound : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds), (∀ 𝒜 : Adversary B Z, odds Wins 𝒜 = chance 𝒜) ∧
  ∀ (L : Members B) who (σ : G.Γ.Sig), let 𝒜 : Adversary B Z := stranger L who σ
  Asks 𝒜 0 1 ∧ (∀ i, Law.Calls Move.isHash (𝒜 i) 3) ∧
  (L.Sound → (∀ k m, G.Γ.verify k m σ = pure True) → chance 𝒜 = 1) ∧ (Fails σ → chance 𝒜 = 0)

/-- What the steps of session `κ` read from fixed functions, at the corrupt places `S` and the shape `T`. -/
def seen (g : Functions B (Z.dealing G)) (κ : Fin G.U) (S : Finset (Party G)) (T : Shape (bare G)) : Witness.Oracles (small B κ S T)
  | .h x => g (.inl (.h x)) | .g e op => g (.inl (.g (e.1, e.2.1, T.number e.2.2) op))
  | .coins e => let e' : Label (bare G) := (e.1, e.2.1, T.number e.2.2); let y := g (.inl (.draw e' (g (.inl (.seed e'))).1))
      ⟨(Z.dealing (small B κ S T)).shape e.2.2 y.1, y.2, g (.inl (.coef e'))⟩
/-- Each place of the card got a vouch for the key in session `κ`, and each honest place answered at the index `v`, at the shape `T`. -/
def Served (κ : Fin G.U) (T : Shape (bare G)) (v : ℕ) (e : Last B) : Prop :=
  (∀ i, ∃ r ∈ e.s.signed, r.origin = some (κ, e.f.who i) ∧ r.pk = e.f.pk) ∧
  ∀ l ∉ e.f.L.bad, ((e.s.steps κ e.f.L.bad T).1.proc κ l).known v ≠ none
open Progress Witness in
/-- **A whole run at any shape** with the key lots of `G`, under the premises of `Progress.Reaches` for the steps at that shape. A program opens
the session, names its shape, runs key generation and one request, has `D` honest places vouch, and ends in a card and a signature
that the verifier takes. Its index is the one held request, so this is no win. -/
def Reaches : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds) (x : Start B) (T : Shape (bare G)), 1 ≤ G.N → G.N ≤ 128 → x.1.Sound →
  0 < B.most → T.ks = G.ks → ∀ (g : Functions B (Z.dealing G)) (a : Rho × Mat), let κ := nameAt g x; let g' := seen g κ x.1.bad T
  ∀ (π : Plan (small B κ x.1.bad T)) (v : ℕ) (msg mu ct : Bytes) (c : Fin 256 → ℤ),
  SignsUnder G (fun y => g (.inl (.h y))) → Progress.Sound g' a κ π none → Progress.Sound g' a κ π (some v) →
  (∀ i ∈ π.deal.counted, i ∉ x.1.bad → ∀ b, π.deal.cm i b = (cover g' a κ (i, b)).1) →
  π.sum = ∑ i, (cover g' a κ (π.place none i)).2.1 → v < π.size → (v + 1) * 2402 ≤ G.B →
  let s := total g' κ π none; let y := total g' κ π (some v); let W := dec (rounded g' a κ π v)
  let z := modq (y.1 + scale c s.1) + modq (Nilas.unit (pick G.R a.2 W))
  let h := Nilas.hintsFor (a.2.app z - scale c (scaleUp (high (image a.2 s)))) (steered G.R a.2 W)
  Gives g' (digest hash (PK.of a (image a.2 s)) msg) mu → Gives g' (challengeOf hash mu (steered G.R a.2 W)) (ct, c) →
  size (centred (noise a.2 c s y W)) < 261888 → size (centred z) < 524288 - 196 → weight h ≤ 55 →
  ∃ 𝒜 : Adversary B Z, ∀ e ∈ (fixed g (lastOf a 𝒜)).support,
    e.ok ∧ e.f.L = x.1 ∧ e.f.terms = x.2.1 ∧ (∀ i, e.f.who i ∉ x.1.bad) ∧ e.f.pk = PK.of a (image a.2 s) ∧ e.f.msg = msg ∧
      e.f.sigs = [⟨ct, z, h⟩] ∧ e.s.opened κ = some x ∧ e.s.form κ = some T ∧ e.s.held a e.f = {(κ, v)} ∧ ¬ Wins a e ∧
      Served κ T v e
/-- The setting with the shape `T`, in which the coordinator makes its choices, and these choices in session `κ`. -/
abbrev shaped (T : Shape (bare G)) : Setting := { G with L := T.L, Λ := T.Λ, ks := T.ks, ny := T.ny }
abbrev jobAt {T : Shape (bare G)} (j : Drive.Job (shaped T)) (κ : Fin G.U) (S : Finset (Party G)) : Drive.Job (small B κ S T) :=
  ⟨j.key, j.kept, j.r, j.P, j.K, j.v, j.msg⟩
def deskMove (κ : Fin G.U) (S : Finset (Party G)) (T : Shape (bare G)) : (x : Drive.Call (small B κ S T)) → Prog (Move B Z) Move.Reply x.Reply
  | .hash y => call (Move.hash y) | .commit e op => call (Move.commit (κ, e.1, T.number e.2) op)
  | .ask l x => Option.join <$> call (Move.turn κ S T (.ask l x))
/-- The network of `Hashed.Play.network`, which also names the shape. -/
def network (x : Start B) (T : Shape (bare G)) (j : Drive.Job (shaped T)) (σ₀ : G.Γ.Sig) : Adversary B Z := fun i => do
  let κ ← (do
    call (Move.open x)
    let d : Dig ← call (Move.name (.list (.inl x.1))); let n : Dig ← call (Move.name (.session (d, x.2)))
    call (Move.shape (B.index n) T); pure (B.index n))
  (← (Drive.drive i.1 (jobAt j κ x.1.bad)).run.via (deskMove κ x.1.bad T)).elim (pure ⟨x.1, x.2.1, .of i.1 0, j.K, fun _ => σ₀, j.msg, []⟩)
    fun y => do
      let o : Fin G.D → Option G.Γ.Sig ← each G.D fun k => call (Move.vouch κ (j.K k) y.1)
      pure ⟨x.1, x.2.1, y.1, j.K, fun k => (o k).getD σ₀, j.msg, [y.2]⟩
/-- The end of `Hashed.Play.Done`, at the shape `T`. -/
def Done (g : Functions B (Z.dealing G)) (a : Rho × Mat) (x : Start B) {T : Shape (bare G)} (j : Drive.Job (shaped T)) (e : Last B) : Prop :=
  let κ := nameAt g x; let g' := seen g κ x.1.bad T; let σ := (jobAt j κ x.1.bad).sig g' a κ
  e.ok ∧ e.f.L = x.1 ∧ e.f.terms = x.2.1 ∧ (∀ i, e.f.who i ∉ x.1.bad) ∧ e.f.pk = PK.of a (image a.2 ((jobAt j κ x.1.bad).secret g' κ)) ∧
    e.f.msg = j.msg ∧ e.f.sigs = [σ] ∧ e.s.form κ = some T ∧ e.s.held a e.f = {(κ, j.v)} ∧ Served κ T j.v e ∧
    Drive.Charged (G := small B κ x.1.bad T) κ (fun y => g (.inl (.h y))) (e.s.steps κ x.1.bad T).1 j.v σ ∧ ¬ Wins a e
/-- **The honest network signs at each shape** with the key lots of `G`, under all fixed functions and coins with a quiet session. -/
def Signs : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds) (x : Start B) (T : Shape (bare G)), 1 ≤ G.N → G.N ≤ 128 → x.1.Sound →
  0 < B.most → T.ks = G.ks → ∀ (g : Functions B (Z.dealing G)) a j σ₀, let κ := nameAt g x; (jobAt (B := B) j κ x.1.bad).Ok →
  SignsUnder G (fun y => g (.inl (.h y))) → (jobAt j κ x.1.bad).Quiet (seen g κ x.1.bad T) a κ →
  ∀ e ∈ (fixed g (lastOf a (network x T j σ₀))).support, Done g a x j e
/-- The claim of `Hashed.Play.Lives`, at the shape `T`. -/
def Lives (B : Book G) (Z : Kinds) (x : Start B) (T : Shape (bare G)) (msg : Bytes) : Prop := ∃ j : Drive.Job (shaped T), j.msg = msg ∧
  ∀ a (g₀ : Functions B (Z.dealing G)) (s : Pair) σ₀, size s.1 ≤ 1 → size s.2 ≤ 1 → let 𝒜 : Adversary B Z := network x T j σ₀
  ∃ g : Functions B (Z.dealing G), (∀ z, (∀ e σ, z ≠ .inl (.draw e σ)) → g z = g₀ z) ∧ (let κ := nameAt g x
    (jobAt j κ x.1.bad).secret (seen g κ x.1.bad T) κ = s) ∧
    (∀ e ∈ (fixed g (lastOf a 𝒜)).support, Done g a x j e) ∧ 0 < odds (fun a' e => a' = a ∧ Done g a x j e) 𝒜
open Witness in
/-- **The honest network signs at the rows, at each shape.** The setting is that of `Hashed.Play.RunAtRows`, and a shape with its 16 key lots
exists. At each such shape `Lives` holds on each sound list, for all terms and messages. The claim gives no rate. -/
def RunAtRows : Prop := ∀ (N U L : ℕ) (C : Finset (Fin N)) (pre : Bytes), ∀ w ∈ rows, 1 ≤ N → N ≤ 128 → #C = (N - 1) / 3 →
  1 ≤ L → L ≤ w.cap → let G := steadily N U L C w pre
  ∀ (n most reps : ℕ) (index : Dig ≃ Fin U) code, 0 < most → Injective code →
  let B : Book G := ⟨n, most, index, fun d pk terms => pre ++ List.ofFn d ++ pk.encode ++ terms, code⟩
  let Z : Kinds := ⟨reps, Sampler.Blocks, Sampler.shapeOf w.s1 w.s2, Sampler.shapeOf w.y1 w.y2⟩
  G.OnRow w ∧ (Z.dealing G).Fit ∧ (∃ E, B.Fit E 2006) ∧ (∃ T : Shape (bare G), T.ks = 16) ∧
  ∀ T : Shape (bare G), T.ks = 16 → ∀ x : Start B, x.1.Sound → ∀ msg, Lives B Z x T msg
/-- At 128 parties on the row for up to 67 signers, with ML-DSA-65 for identity keys, `2^512` names and 1,024 identities, the premises of
both claims with numbers hold under the largest shape with 16 key lots (553 nonces, 1,225 lots). That shape and one of 207 lots are both
taken. The largest shape costs more than `2^25` counted calls a move. -/
def Met : Prop := ∀ C : Finset (Fin 128), #C = 42 →
  let row : Row := ⟨67, [1, 7], [1, 3], [1, 7, 49, 346], [1, 7, 49, 85], 12, 27100, 553, 48537⟩
  let G : Setting := { Witness.committee 128 (2 ^ 512) 553 C row [] with Λ := 1225 }
  ∃ (B : Book G) (Z : Kinds) (E : _), B.Fit E 2002 ∧ (Z.dealing G).Fit ∧ G.OnRow row ∧ Nonempty (Cut G) ∧ B.most = 2 ^ 40 ∧
    B.n = 1024 ∧ (∃ l : Members B, l.Sound) ∧ 2 * 2 ^ 128 + B.more 2002 (2 ^ 90) 2 ≤ 2 ^ 130 ∧
    2 ^ 95 + 2 ^ 90 + B.more 2002 (2 ^ 64) 2 + 30000 * (B.most + 1) ≤ 2 ^ 96 ∧ 2 ^ 25 * 2 ^ 64 ≤ B.more 2002 (2 ^ 64) 2 ∧
    ∃ T T' : Shape (bare G), T.L = 423 ∧ T.Λ = 207 ∧ T'.L = 553 ∧ T'.Λ = 1225 ∧
      ∀ κ, Forms.set (fun _ => none) κ T κ = some T ∧ Forms.set (fun _ => none) κ T' κ = some T'
end RangeKeys.HashedShapes.Play
