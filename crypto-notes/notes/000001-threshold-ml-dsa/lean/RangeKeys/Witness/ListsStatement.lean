import RangeKeys.Witness.Statement
import RangeKeys.Statement.Lists
import RangeKeys.Witness.DriveStatement
/-! # Lists chosen during the game: the premises can be met, a run signs, and some guards are needed -/
noncomputable section
namespace RangeKeys.Lists
open Common ShortLived Classical Finset Function
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G}

/-- For each committee with a set of `f` places and ML-DSA-65 identity keys, a pool of any size meets the premises, if a vouch
is a prefix, the key and a one-to-one code of list and terms. Such a code exists, and so does a sound list once the pool
has `N - f` identities. -/
def Met : Prop := ∀ (N U L : ℕ) (C : Finset (Fin N)) (pre : Bytes), ∀ w ∈ rows, 1 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → ∀ n : ℕ,
  let G := Witness.committee N U L C w pre
  (∀ code : (Fin N → Option (Fin n)) × Bytes × Bytes → Bytes, Injective code → ∀ most named,
    ∃ E, (⟨n, most, named, fun l pk => pre ++ pk.encode ++ code l⟩ : Pool G).Fit E 2002) ∧
  (∃ code : (Fin N → Option (Fin n)) × Bytes × Bytes → Bytes, Injective code) ∧
  ∀ Y : Pool G, N - (N - 1) / 3 ≤ Y.n → ∃ l : Listing Y, l.Sound

/-- The chance that the output passes `test` and the end meets `E`. -/
def odds (test : Rho × Mat → (Fin Y.n → G.Γ.PK) → Forgery Y → P Prop) (E : Rho × Mat → Forgery Y → State Y → Prop)
    (𝒜 : Adversary Y X) : ℝ := (lazy Full.Point.law (do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  let ok ← onH (test a (fun j => (k j).1) y.1)
  pure (ok ∧ E a y.1 y.2) : Full.Code G X Prop) (fun _ => none) True).toReal
def Wins (a : Rho × Mat) (f : Forgery Y) (s : State Y) : Prop := #(s.held a f) < f.sigs.length
/-- The chance that the verifier accepts some signature. -/
def accepted (𝒜 : Adversary Y X) : ℝ := odds passes (fun _ f _ => f.sigs ≠ []) 𝒜
/-- The verifier's tests but for the one on the list. -/
def trusting (a : Rho × Mat) (pub : Fin Y.n → G.Γ.PK) (f : Forgery Y) : P Prop := do
  let card ← each G.D fun i => (f.L.1 (f.who i)).elim (pure True) fun j => G.Γ.verify (pub j) (Y.str f.L f.pk) (f.vouches i)
  let ok ← f.sigs.mapM (accepts call 55 f.pk f.msg)
  pure ((∀ i, card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧ ∀ b ∈ ok, b)
/-- A verifier that takes an unsound list is forged for with certainty, by three calls of `H`. -/
def Unsound : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G), 1 ≤ G.N → Nonempty G.Γ.Sig →
  (∀ 𝒜 : Adversary Y X, odds passes Wins 𝒜 = chance 𝒜) ∧
  ∃ 𝒜 : Adversary Y X, Asks 𝒜 0 1 ∧ (∀ i, Law.Calls Move.isHash (𝒜 i) 3) ∧ odds trusting Wins 𝒜 = 1
/-- The output with other terms. -/
def retermed (terms : Bytes) (𝒜 : Adversary Y X) : Adversary Y X := fun i =>
  (fun f => { f with L := (f.L.1, f.L.2.1, terms) }) <$> 𝒜 i
def Move.opensOn (terms : Bytes) : Move Y X → Bool | .open _ l => l.2.2 = terms | _ => false
/-- If a vouch drops the terms, each accepted signature is a forgery under terms on which no session was opened. -/
def TermsNeeded : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G),
  (∀ who rest terms terms', Y.str (who, rest, terms) = Y.str (who, rest, terms')) → ∀ (terms : Bytes) (𝒜 : Adversary Y X),
  (∀ i, (𝒜 i).Calls (Move.opensOn terms) 0) → chance (retermed terms 𝒜) = accepted 𝒜
def Move.releases : Move Y X → Bool | .turn _ _ (.ask _ (.open _)) | .turn _ _ (.ask _ (.answer ..)) => true | _ => false
/-- Echoes alone are no hold. If no party is asked to open or to answer, each accepted signature is a forgery, though all
parties may have echoed a request on the message. Under identity keys that bind, such a signature is the event that the
bound prices, so no run shows it. `Unbound` shows it under keys that bind nothing. -/
def EchoesAlone : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G),
  (∀ 𝒜 : Adversary Y X, (∀ i, (𝒜 i).Calls Move.releases 0) → chance 𝒜 = accepted 𝒜) ∧
  ∀ (a : Rho × Mat) (f : Forgery Y) (κ : Fin G.U) (t : Vec 6 Fq), 0 < G.L → 0 < G.N → Nonempty (Plan f.L.on) → f.pk = PK.of a t →
    ∃ s : State Y, (κ, 0) ∈ (s.steps f.L).1.heldOn a f.pk f.msg ∧ s.held a f = ∅

/-! ## A run on a list -/
/-- Fixed functions for the three hashes, and fixed coins. -/
abbrev Fixed (G : Setting) (X : Full.Dealing G) := (z : Full.Point G X) → z.Ans
/-- What the steps on the list `L` read from them. -/
def seen (g : Fixed G X) (L : Listing Y) : Witness.Oracles L.on
  | .h x => g (.h x) | .g e op => g (.g e op)
  | .coins e => let y := g (.draw e (g (.seed e)).1); ⟨X.shape e.2.2 y.1, y.2, g (.coef e)⟩
/-- Under the function `H` each identity key signs each string, and the signature passes. This fails for a signer that may give
up. `RangeKeys.Witness.SteadyStatement` has ML-DSA-65 keys that meet it. -/
def SignsUnder (G : Setting) (H : Bytes → Out) : Prop := ∀ k ∈ (fixed H G.Γ.keygen).support, ∀ m,
  ∀ o ∈ (fixed H (G.Γ.sign k.2 m)).support, ∃ σ, o = some σ ∧ fixed H (G.Γ.verify k.1 m σ) = .pure True
/-- The name `κ` can be opened, and a vouch for its list names its key. -/
def CanOpen (Y : Pool G) (κ : Fin G.U) : Prop := (1 ≤ G.N ∧ G.N ≤ 128) ∧ Listing.Sound (Y := Y) (Y.named κ) ∧ 0 < Y.most ∧
  ∀ pk pk', Y.str (Y.named κ) pk = Y.str (Y.named κ) pk' → pk.encode = pk'.encode
/-- The game at the matrix `a`: the output, the verifier's verdict and the last state. -/
def lastOf (a : Rho × Mat) (𝒜 : Adversary Y X) : Full.Code G X (Forgery Y × Prop × State Y) := do
  let k ← each Y.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  pure (y.1, ← onH (passes a (fun j => (k j).1) y.1), y.2)
open Progress Witness in
/-- **A whole run on a list**, under the premises of `Progress.Reaches` for the steps on that list. A program opens the name alone, runs
key generation and one request, has `D` honest identities sign the vouch, and ends in a card and a signature that the verifier
takes. The index counts as held, so this is no win. -/
def Reaches : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) (κ : Fin G.U), CanOpen Y κ →
  let L : Listing Y := Y.named κ
  ∀ (g : Fixed G X) (a : Rho × Mat) (π : Plan L.on) (v : ℕ) (msg mu ct : Bytes) (c : Fin 256 → ℤ), let g' := seen g L
  SignsUnder G (fun x => g (.h x)) → Progress.Sound g' a κ π none → Progress.Sound g' a κ π (some v) →
  (∀ i ∈ π.deal.counted, i ∉ L.bad → ∀ b, π.deal.cm i b = (cover g' a κ (i, b)).1) →
  π.sum = ∑ i, (cover g' a κ (π.place none i)).2.1 → v < π.size → (v + 1) * 2402 ≤ G.B →
  let s := total g' κ π none; let y := total g' κ π (some v); let W := dec (rounded g' a κ π v)
  let z := modq (y.1 + scale c s.1) + modq (Nilas.unit (pick G.R a.2 W))
  let h := Nilas.hintsFor (a.2.app z - scale c (scaleUp (high (image a.2 s)))) (steered G.R a.2 W)
  Gives g' (digest hash (PK.of a (image a.2 s)) msg) mu → Gives g' (challengeOf hash mu (steered G.R a.2 W)) (ct, c) →
  size (centred (noise a.2 c s y W)) < 261888 → size (centred z) < 524288 - 196 → weight h ≤ 55 →
  ∃ 𝒜 : Adversary Y X, (∀ terms ≠ L.2.2, ∀ i, (𝒜 i).Calls (Move.opensOn terms) 0) ∧
    ∀ e ∈ (fixed g (lastOf a 𝒜)).support, e.2.1 ∧ e.1.L = L ∧ e.1.pk = PK.of a (image a.2 s) ∧ e.1.msg = msg ∧
      e.1.sigs = [⟨ct, z, h⟩] ∧ (κ, v) ∈ e.2.2.held a e.1 ∧ ¬ Wins a e.1 e.2.2
/-- The coordinator's calls as moves in session `κ` on the list `L`. -/
def deskMove (L : Listing Y) (κ : Fin G.U) : (x : Drive.Call L.on) → Prog (Move Y X) Move.Reply x.Reply
  | .hash y => call (Move.hash y) | .commit e op => call (Move.commit (κ, e) op)
  | .ask l x => Option.join <$> call (Move.turn L κ (.ask l x))
/-- The honest network opens the name, runs the coordinator and has the identities of the key dealers sign the vouch. If a party
refuses, it outputs no signature. -/
def network (κ : Fin G.U) (j : Drive.Job (Listing.on (Y := Y) (Y.named κ))) (σ₀ : G.Γ.Sig) : Adversary Y X := fun i => do
  let L : Listing Y := Y.named κ
  call (Move.open κ L)
  (← (Drive.drive i.1 j).run.via (deskMove L κ)).elim (pure ⟨L, .of i.1 0, j.K, fun _ => σ₀, j.msg, []⟩) fun y => do
    let o : Fin G.D → Option G.Γ.Sig ← each G.D fun k => (L.1 (j.K k)).elim (pure none) fun id => call (Move.sign id (Y.str L y.1))
    pure ⟨L, y.1, j.K, fun k => (o k).getD σ₀, j.msg, [y.2]⟩
/-- The key is that of the summed key lots, the signature is the one of an honest run, its index is the one held request, and each
honest party has charged its challenge there. -/
def Done (g : Fixed G X) (a : Rho × Mat) (κ : Fin G.U) (j : Drive.Job (Listing.on (Y := Y) (Y.named κ))) (f : Forgery Y) (s : State Y) : Prop :=
  let L : Listing Y := Y.named κ; let σ := j.sig (seen g L) a κ
  f.L = L ∧ f.pk = PK.of a (image a.2 (j.secret (seen g L) κ)) ∧ f.msg = j.msg ∧ f.sigs = [σ] ∧ s.held a f = {(κ, j.v)} ∧
    Drive.Charged (G := L.on) κ (fun x => g (.h x)) (s.steps L).1 j.v σ ∧ ¬ Wins a f s
/-- **The honest network signs.** Under all fixed functions and coins with a quiet session, it ends for sure in a card and a signature
that the verifier takes. -/
def Signs : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) (κ : Fin G.U), CanOpen Y κ → ∀ (g : Fixed G X) a j σ₀, j.Ok →
  SignsUnder G (fun x => g (.h x)) → j.Quiet (seen g (Y.named κ)) a κ →
  ∀ e ∈ (fixed g (lastOf a (network κ j σ₀))).support, e.2.1 ∧ Done g a κ j e.1 e.2.2
/-- The premises of a run with short vectors 0: the sampler can give 0, one nonce fits, and identity keys sign under some `H`. -/
def Quiet (Y : Pool G) (X : Full.Dealing G) (κ : Fin G.U) : Prop := CanOpen Y κ ∧ (∀ a, ∃ b, X.shape a b = 0) ∧ 0 < G.L ∧ 0 < G.ny ∧
  2402 ≤ G.B ∧ (∃ d : Deal G, d.Ok) ∧ ∃ H, SignsUnder G H
/-- On random oracles such a run has a positive chance. If a vouch drops the terms, the same run under other terms wins with
a positive chance, as a guess of a vouch would (`TermsNeeded` is the control). The premises can be met, with four parties and a vouch that drops the terms. -/
def Lively : Prop := (∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) (κ : Fin G.U), Quiet Y X κ → ∀ msg, ∃ 𝒜 : Adversary Y X,
    0 < odds passes (fun a f s => f.msg = msg ∧ f.sigs ≠ [] ∧ ¬ Wins a f s) 𝒜 ∧ 0 < accepted 𝒜 ∧
    ((∀ who rest terms terms', Y.str (who, rest, terms) = Y.str (who, rest, terms')) →
      ∀ terms ≠ (Y.named κ).2.2, 0 < chance (retermed terms 𝒜))) ∧
  ∃ (G : Setting) (Y : Pool G) (X : Full.Dealing G) (κ : Fin G.U), G.N = 4 ∧ X.Fit ∧ Quiet Y X κ ∧
    ∀ who rest terms terms', Y.str (who, rest, terms) = Y.str (who, rest, terms')
/-- Under identity keys that bind nothing, a signature on a sound list is accepted for sure with no opening and no answer. -/
def Unbound : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) (L : Listing Y), 1 ≤ G.N → L.Sound →
  Nonempty G.Γ.Sig → (∀ k m σ, G.Γ.verify k m σ = pure True) →
  ∃ 𝒜 : Adversary Y X, (∀ i, (𝒜 i).Calls Move.releases 0) ∧ accepted 𝒜 = 1 ∧ chance 𝒜 = 1
end RangeKeys.Lists
