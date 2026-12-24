import Rime.Mldsa87.Model.AdaptiveGame
import Rime.Mldsa87.Witness.GameControlsStatement
/-! # Rime at ML-DSA-87 under adaptive corruption: witnesses and controls

Stronger says that the adaptive game is no weaker than the static one. Lost and Late are controls: with T corruptions
an adversary wins at the rows with N = T + 1, on typed oracles, if the primitives work and the pieces pass their
checks (Late but for the chance that two identity keys are equal), and toy primitives meet these premises at 2 of 3.
The other claims say what a corruption shows: the seed, each byte string that the party's code drew, and its runs and
processes. -/
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive Rime.Mldsa87.MaskedForm.Witness.Controls
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α : Type} {Φ : Face (signer ρ W)}

/-- It corrupts the listed parties and drops what they show. -/
def takeAll : List (Fin ρ.n) → Prog (Φ.O ⊕ Act ρ W) (Adaptive.Replies Φ) Unit
  | [] => .ret ()
  | j :: l => .ask (.inr (.corrupt j)) fun _ => takeAll l
/-- A call of the static game, made in the adaptive game. -/
def pass : (y : Φ.O ⊕ Move ρ W) → Prog (Φ.O ⊕ Act ρ W) (Adaptive.Replies Φ) (Model.Replies Φ y)
  | .inl o => .ask (.inl o) .ret
  | .inr y => .ask (.inr (.move y)) .ret
/-- It corrupts the world's corrupt set at the start, and then runs the static adversary B on the identity keys of the
other parties. -/
def seize (B : Model.Player Φ α) : Adaptive.Player Φ α := fun vk =>
  takeAll W.C.toList >>= fun _ => (B fun j => if j ∈ W.C then none else vk j).via pass
/-- On a steady face, with fewer than c parties in the corrupt set, a static adversary wins the adaptive game under seize
at least as often as the static game. -/
def Stronger : Prop := ∀ (ρ : Row) (W : World ρ.n) (Φ : Face (signer ρ W)) x c k least weak (B : Model.Player Φ (Output ρ W)),
  Φ.Steady → #W.C < c → Model.chance x Φ k least weak B ≤ Adaptive.chance Φ x c k least weak (seize B)

/-- The adversary winner of Controls.Seized, cut at qH calls, under seize. In Lost it corrupts all parties but h. -/
def robber (k : Counts) (D : PieceSet (setting ρ W)) (d : Output ρ W) : Adaptive.Player (typed (signer ρ W)) (Output ρ W) :=
  seize (capped k d (winner D d))
/-- A control. At the rows with N = T + 1, on typed oracles and with no checks on zero outputs, robber wins surely once T
corruptions are allowed, if the primitives work, the pieces pass their checks, h is the last party and the counts
allow one run and 2^12 calls. -/
def Lost : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ W : World ρ.n, Works W → Passes W → (∀ j, j ≤ W.h) →
  W.C = univ.erase W.h → ∀ D : PieceSet (setting ρ W), W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 1 ≤ k.qRun → 1 ≤ k.qG → 2 ^ 12 ≤ k.qH →
  Adaptive.chance (typed (signer ρ W)) ⟨false, e⟩ (ρ.t + 1) k least weak (robber k D d) = 1
/-- At a row 2 of 3, some world and adversary reach this sure win. -/
def Reached : Prop := ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ (W : World ρ.n) (k : Counts) (A : Adaptive.Player (typed (signer ρ W)) (Output ρ W)),
  ∀ least weak e, Adaptive.chance (typed (signer ρ W)) ⟨false, e⟩ 3 k least weak A = 1

section
open Rime.Mldsa87.MaskedForm.Witness.Controls
/-- The steps of Controls.seized after the description is named, for the description p and the values y from which the
other parties' identity keys derive. -/
def rest (D : PieceSet (setting ρ W)) (p : Description (setting ρ W)) (y : Fin ρ.n → Key) : Play ρ W (Output ρ W) := do
  let h := W.h
  let some (.one m₁) ← go (.start h) | throw false
  let pid ← run false (H (.description p))
  let e₁ ← run false (each ρ.n fun j => do
    pure (⟨0, ← H (.coin pid j 0), ← (above j).mapM fun k => H (.dealDigest pid j k (zeros (W := W) j k))⟩ : FirstEntry))
  let e₁ := update e₁ h m₁
  let some (.two m₂) ← go (.deliver 0 (.one e₁)) | throw false
  let vw₁ ← run false (view pid 1 fun j => .one (e₁ j)); let m : SecondEntry (setting ρ W) := ⟨m₂.1.ek, 0⟩
  let e₂ ← run false (each ρ.n fun j => do
    pure (m, ← signed y j "round" (← H (.round vw₁ 2 (number (G := setting ρ W) j) (← H (.entry (.two m)))))))
  let e₂ := update e₂ h m₂
  let some (.three m₃ _) ← go (.deliver 0 (.two e₂)) | throw false
  let vw₂ ← run false (view vw₁ 2 fun j => .two (e₂ j).1)
  let (rho, sid) ← run false (H (.rho vw₁ fun j => (e₂ j).1.coin)); let A ← run false (expandA rho)
  let E ← run true (pieces sid)
  let im (C : PieceSet (setting ρ W)) : Vec 8 Fq :=
    if h ∉ C.1 then image A (E C) else if C = D then -∑ C' : PieceSet (setting ρ W) with h ∉ C'.1, image A (E C') else 0
  let e₃ ← run false (each ρ.n (third m₂.1.ek vw₂ sid im))
  let some (.four op) ← go (.deliver 0 (.three (update (fun j => (e₃ j).1) h m₃) fun j => (e₃ j).2)) | throw false
  let some (.certification vw₄ pub last) ← go (.deliver 0 (.four (update (fun j => if dealtBy (G := setting ρ W) j = [] then none else some 0) h op))) | throw false
  let gid ← run false (do H (.group pid vw₄ (← H (.publicValues pub))))
  let seals ← run false (each ρ.n fun j => do
    let b : Box := (.replicate (32 * secretLength (G := setting ρ W) j) 0, 0)
    pure (b, ← signed y j "certify" (← H (.certify gid (number (G := setting ρ W) j) b))))
  let f (z : Bytes) : Y (signer ρ W) Out := OptionT.lift (call (Ora.f z))
  let ct ← run false (do pure (take 64 (← f ((← digest f ⟨rho, A, 0⟩ (format [] [])) ++ w1Encode 0))))
  pure ⟨⟨vw₄, pub, update seals h last⟩, [], [], epsilon fun z => Strong.sigDecode z = some ⟨ct, 0, fun _ => false⟩⟩
end
/-- It corrupts the listed parties and keeps their seeds. -/
def takeSeeds : List (Fin ρ.n) → Prog (Φ.O ⊕ Act ρ W) (Adaptive.Replies Φ) (Fin ρ.n → Key)
  | [] => .ret fun _ => 0
  | j :: l => .ask (.inr (.corrupt j)) fun z => (update · j z.seed) <$> takeSeeds l
/-- The play rest as a program in the static game. After a stop the output is d. -/
def after (D : PieceSet (setting ρ W)) (d : Output ρ W) (p : Description (setting ρ W)) (y : Fin ρ.n → Key) :
    Prog ((typed (signer ρ W)).O ⊕ Move ρ W) (Model.Replies (typed (signer ρ W))) (Output ρ W) :=
  (·.toOption.getD d) <$> (rest D p y).run
/-- It names the description with the identity keys that the game shows, then corrupts the world's corrupt set, derives
these parties' keys from their seeds, and plays them. -/
def late (D : PieceSet (setting ρ W)) (d : Output ρ W) : Adaptive.Player (typed (signer ρ W)) (Output ρ W) := fun vk =>
  if h : ∀ j, (vk j).isSome then
    let p : Description (setting ρ W) := ⟨[], fun j => (vk j).get (h j)⟩
    .ask (.inr (.move (.name p))) fun _ => takeSeeds W.C.toList >>= fun seed =>
      each ρ.n (fun j => .ask (.inl (.h (.identity (seed j)))) fun y : Key => .ret y) >>= fun y => (after D d p y).via pass
  else .ret d
/-- The chance that two parties have one identity key. -/
def clash (W : World ρ.n) : ℝ :=
  (lazy Ora.law ((fun y => decide (¬ Injective y.1)) <$> opening (W := W)) (fun _ => none) true).toReal
/-- A control with corruptions after the naming. Under the premises of Lost but the count of calls, late wins with a
chance of at least 1 - clash. -/
def Late : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ W : World ρ.n, Works W → Passes W → (∀ j, j ≤ W.h) →
  W.C = univ.erase W.h → ∀ D : PieceSet (setting ρ W), W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 1 ≤ k.qRun → 1 ≤ k.qG →
  1 - clash W ≤ Adaptive.chance (typed (signer ρ W)) ⟨false, e⟩ (ρ.t + 1) k least weak (late D d)
/-- If key generation gives distinct public keys for distinct inputs, clash is at most N² / 2^255 for N parties. -/
def Apart : Prop := ∀ (ρ : Row) (W : World ρ.n), Injective (fun y => (W.identity.gen y).1) → clash W ≤ ρ.n ^ 2 / 2 ^ 255
/-- At a row 2 of 3, some world reaches this win with a chance of at least 1 - 9 / 2^255. -/
def LateReached : Prop := ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ (W : World ρ.n) (k : Counts) (D : PieceSet (setting ρ W)) (d : Output ρ W),
  ∀ least weak e, 1 - 9 / 2 ^ 255 ≤ Adaptive.chance (typed (signer ρ W)) ⟨false, e⟩ 3 k least weak (late D d)

/-- coin gives the bytes of a byte string. -/
def Coins : Prop := ∀ n (b : B n), coin b = b.bytes
/-- Each draw of the program is a byte string. -/
def OnBytes {Q β : Type} {R : Q → Type} : Prog Q R β → Prop
  | .ret _ => True
  | .draw (β := γ) _ k => (∃ n, γ = B n) ∧ ∀ b, OnBytes (k b)
  | .ask _ k => ∀ r, OnBytes (k r)
/-- Each program that the adaptive game runs under drawn draws byte strings alone. -/
def Bytewise : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Tests) (p : Description (setting ρ W)) (seed : Key) (j : Fin ρ.n),
  OnBytes (round1 p seed j).run ∧ (∀ a r, OnBytes (Model.round x p seed j a r).run) ∧
  (∀ r, OnBytes (recover (T := signer ρ W) p seed j r).run) ∧
  (∀ gid, OnBytes (sample (unif Key) >>= fun rnd => (Model.identitySign (W := W) seed "ack" gid rnd).run)) ∧
  ∀ (g : Group (setting ρ W)) (a : Held (setting ρ W)) y s, OnBytes ((Model.session g a.toShare y s).via (a.answer (T := signer ρ W)))
/-- Round 1 with the digest pid of the description and its 32 fresh bytes r given. -/
def round1With (p : Description (setting ρ W)) (seed : Key) (i : Fin ρ.n) (pid : Dig) (r : Key) : Y (signer ρ W) (Model.Message ρ W × Run (setting ρ W)) := do
  let run ← H (.run seed pid r)
  let rs ← H (.draw run pid .role)
  let e : FirstEntry := ⟨← H (.draw run pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one run rs e)
/-- Round 1 draws r and notes its bytes alone. A start followed by a corruption shows these bytes first. -/
def Shown : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Tests) (p : Description (setting ρ W)) (j : Fin ρ.n),
  (∀ seed, drawn (round1 p seed j).run = .ask (.h (.description p)) fun pid => .draw (unif Key) fun r =>
    (·, [r.bytes]) <$> (round1With p seed j pid r).run) ∧
  ∀ s : Adaptive.State ρ W, s.1.description = some p → j ∉ s.2.bad →
    (fun z => z.1.coins) <$> (Adaptive.answer x (.move (.start j)) s >>= fun o => Adaptive.answer x (.corrupt j) o.2) =
      (fun o => o.2 ++ s.2.past j) <$> drawn (round1 p (s.1.seed j) j).run

/-- A corruption shows the seed, the drawn bytes, and exactly the party's runs and processes with what they keep. It
changes the corrupt set alone. -/
def Holds : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Tests) (s : Adaptive.State ρ W) (i : Fin ρ.n), ∃ z : Secret ρ W,
  Adaptive.answer x (.corrupt i) s = pure (z, s.1, ⟨insert i s.2.bad, s.2.past⟩) ∧ z.seed = s.1.seed i ∧ z.coins = s.2.past i ∧
  (∀ m a, (m, a) ∈ z.runs ↔ s.1.runs[m]? = some (i, a)) ∧
  ∀ m g a k, (m, g, a, k) ∈ z.procs ↔ s.1.processes[m]? = some (g, a) ∧ a.i = i ∧ k = s.1.kept m
/-- The move y runs the code p for the party j: the corrupt set stays, and the drawn bytes of j alone grow, by the draws
of p. -/
def Adds (x : Tests) (y : Move ρ W) (s : Adaptive.State ρ W) (j : Fin ρ.n) {β : Type} (p : X (signer ρ W) β) : Prop :=
  (·.2.2) <$> Adaptive.answer x (.move y) s = (fun o => ⟨s.2.bad, update s.2.past j (o.2 ++ s.2.past j)⟩) <$> drawn p
/-- The move y keeps the corrupt set and the drawn bytes. -/
def Idle (x : Tests) (y : Move ρ W) (s : Adaptive.State ρ W) : Prop := (·.2.2) <$> Adaptive.answer x (.move y) s = pure s.2
/-- Each move that runs code of an honest party notes its draws, and each other move notes nothing. -/
def Noted : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Tests) (s : Adaptive.State ρ W),
  (∀ j ∉ s.2.bad, (∀ gid, Adds x (.ack j gid) s j (sample (unif Key) >>= fun rnd => (Model.identitySign (s.1.seed j) "ack" gid rnd).run)) ∧
    (∀ m y g a, s.1.processes[m]? = some (g, a) → a.i = j →
      Adds x (.request m y) s j ((Model.session g a.toShare y (s.1.kept m)).via (a.answer (T := signer ρ W)))) ∧
    ∀ p, s.1.description = some p → Adds x (.start j) s j (round1 p (s.1.seed j) j).run ∧
      (∀ r, Adds x (.recover j r) s j (recover p (s.1.seed j) j r).run) ∧
      ∀ m r a, s.1.runs[m]? = some (j, some a) → Adds x (.deliver m r) s j (Model.round x p (s.1.seed j) j a r).run) ∧
  (∀ p, Idle x (.name p) s) ∧
  (s.1.description = none → (∀ j, Idle x (.start j) s) ∧ (∀ m r, Idle x (.deliver m r) s) ∧ ∀ j r, Idle x (.recover j r) s) ∧
  (∀ m r, (∀ j a, s.1.runs[m]? ≠ some (j, some a)) → Idle x (.deliver m r) s) ∧
  (∀ m y, s.1.processes[m]? = none → Idle x (.request m y) s) ∧
  ∀ j ∈ s.2.bad, Idle x (.start j) s ∧ (∀ r, Idle x (.recover j r) s) ∧ (∀ gid, Idle x (.ack j gid) s) ∧
    (∀ m r a, s.1.runs[m]? = some (j, a) → Idle x (.deliver m r) s) ∧
    ∀ m y g a, s.1.processes[m]? = some (g, a) → a.i = j → Idle x (.request m y) s
/-- An honest party's acknowledgement has the law of the one that an adversary computes from the seed that a corruption
shows. -/
def Played : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Tests) (s : Adaptive.State ρ W) (j : Fin ρ.n) (gid : Dig), j ∉ s.2.bad →
  (·.1) <$> Adaptive.answer x (.move (.ack j gid)) s =
    Adaptive.answer x (.corrupt j) s >>= fun z => sample (unif Key) >>= fun rnd => (Model.identitySign z.1.seed "ack" gid rnd).run
/-- The witnesses and controls together. -/
def Claims : Prop := Stronger ∧ Lost ∧ Reached ∧ Late ∧ Apart ∧ LateReached ∧ Coins ∧ Bytewise ∧ Shown ∧ Holds ∧ Noted ∧ Played
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
