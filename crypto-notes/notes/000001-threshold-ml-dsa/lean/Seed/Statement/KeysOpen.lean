import Seed.Statement.KeysSim
import Seed.Statement.PhaseDigests
/-! # The keys phase with a real KEM and real digests beside a sealed message, on tails that the caller hands in

A middle step of Seed.Statement.EpochReal. The game is that of Seed.Statement.PhaseDigests, but the caller names what
the session left, and one view, by a call. The phase's calls, random oracles among them, are answered from then on. The
sender seals one message to the true key of the named view and reads no root. If more than f parties are left out or
exposed when the phase goes on, no further round runs and no key is served.

If the tails have degree f, the game is close to that of Seed.Statement.KeysSim with the tail shown, for a written-out
adversary. No secrecy follows from this file, since the caller knows the tail: EpochReal swaps it for a hidden one. A
root that becomes final beside at most f corrupt or left-out parties is that of the list that the true values give, up
to the same bound. Nothing is claimed beside more, and no leaf is bound. Signatures and the chain stay ideal, Spread is
a premise (proofs/varve-padding.md, Lemma 5, for ML-KEM), no KEM is tied to ML-KEM, the reductions draw their tables whole, and adversaries are classical.
Parties, simulator and reductions run the frame's maps at no counted cost: the maps that give the list, the simulator's
solver and cover, checks, orders, places of extraction, decoders, the root, the expansion of the matrix and the schemes.
So the terms for IND-CCA have content only where these are cheap. At N = 128, f = 42, 2^64 calls, 2^20 rounds, 32-byte
seeds and 48-byte digests there are fewer than 2^19.5 links and Collide is near 2^-226. With γ near 2^-249 and the
failure rate of ML-KEM-1024, the other added terms but the advantages are near 2^-155. -/
noncomputable section
namespace Seed.KeysOpen
open Classical Finset Common Seed.Keys Seed.Phase Seed.Phase.Real Seed.KeysSim
variable {K G Col I Root R C Lb Bs Sd Cn EK DK Ct α : Type} {k f : ℕ} [Fintype Bs] [Fintype EK] [Fintype Ct]
  (w : Frame (kinds Zp Bs EK Ct f) K G Col I Root R k f C) (Hs : Type) (kem : Kem Sd Cn EK DK Ct K)

abbrev base := w.game (∅, 0, ∅)
variable (Sd Cn) in
/-- The phase's draws. -/
abbrev Tables := Secrets Zp Bs Sd Cn EK f × Dealt w.keys × Hashes w.keys Hs
variable {w Hs} in
/-- The host on the draws d, with what the session left. -/
def hostAt (d : Tables Sd Cn w Hs) (θ : Left R) : Host Zp (τ w.keys Hs) :=
  dHost (w := w.game θ) kem d.1 d.2.1 d.2.2
variable (Lb) in
inductive Call | begin (θ : Left R) (u : R) | play (x : DCall w.keys Hs) | seal (x : Timelock.Call Lb C)
variable {w Hs} (Sd Cn) in
abbrev Call.Reply : Call Lb w Hs → Type | .begin .. => Unit | .play x => Option (x.Reply Sd Cn) | .seal x => x.Reply
variable (Lb) in
structure State where
  named : Option (Left R × R) := none
  keys : Scene Zp (τ w.keys Hs) := .start ∅
  held : Timelock.Held Lb := none
/-- An act of the phase. No round runs once it has gone on with more than f parties left out or exposed. -/
def act {τ : Types} (g : Host Zp τ) (σ : Scene Zp τ) : (a : Act Zp τ) → a.Reply × Scene Zp τ
  | .round j y => if σ.secret = some none then (none, σ) else (g.reply σ (.round j y), g.step σ (.round j y))
  | a => (g.reply σ a, g.step σ a)
variable {w Hs}
/-- The answers to calls that change no state. The call secret is not answered. -/
def look (d : Tables Sd Cn w Hs) (g : Host Zp (τ w.keys Hs)) (σ : Scene Zp (τ w.keys Hs)) :
    (x : DCall w.keys Hs) → Option (x.Reply Sd Cn)
  | .act _ => none | .peek .secret => none | .peek a => some (a.answer d.1 d.2.1 (g.Read σ) none)
  | .hash a => some (d.2.2.1 a) | .hashStream δ b i j c => some (d.2.2.2.1 δ b i j c)
  | .hashWeigh δ b i y => some (d.2.2.2.2 δ b i y)
def serve (d : Tables Sd Cn w Hs × Sealed Lb C) : (x : Call Lb w Hs) → State Lb w Hs → x.Reply Sd Cn × State Lb w Hs
  | .begin θ u, σ => ((), if σ.named = none then { σ with named := some (θ, u), keys := .start θ.1 } else σ)
  | .play x, σ => match σ.named with
    | none => (none, σ)
    | some (θ, _) => match x with
      | .act a => let o := act (hostAt kem d.1 θ) σ.keys a; (some o.1, { σ with keys := o.2 })
      | x => (look d.1 (hostAt kem d.1 θ) σ.keys x, σ)
  | .seal x, σ => let a := sealAt w.kem d.2 (σ.named.bind fun n => σ.keys.secret.join.map (valsOf · n.2)) σ.held x
    (a.1, { σ with held := a.2 })

variable [Fintype R] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C]
  [Fintype Lb] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]
instance : Fintype (Tables Sd Cn w Hs × Sealed Lb C) := .ofFinite _
abbrev Adversary (w : Frame (kinds Zp Bs EK Ct f) K G Col I Root R k f C) (Hs Sd Cn Lb α : Type) :=
  Prog (Call Lb w Hs) (Call.Reply Sd Cn) α
def play (𝒜 : Adversary w Hs Sd Cn Lb α) (E : α → Tables Sd Cn w Hs × Sealed Lb C → State Lb w Hs → Prop) : ℝ :=
  chance (serve kem) {} 𝒜 E
/-- The tails that were handed in are not of degree f. -/
def Loose (σ : State Lb w Hs) : Prop := ∃ n ∈ σ.named, ¬ Low f n.1.2.1
def FalseKeys (d : Tables Sd Cn w Hs) (σ : State Lb w Hs) : Prop := ∃ n ∈ σ.named, (hostAt kem d n.1).FalseRoot σ.keys

/-! ## From the game to its simulator -/
variable (w) in
/-- The frame with the secrets x. -/
abbrev fixed (x : Secrets Zp Bs Sd Cn EK f) : Frame (kinds Zp Bs EK Ct f) K G Col I Root R k f C :=
  { w with keys := (fixedGame kem x (base w)).toCore }
variable (x : Secrets Zp Bs Sd Cn EK f)
def ask (T : Tails R) (c : (fixed w kem x).keys.Call) : (fixed w kem x).Adversary Lb (Option c.Reply) :=
  call (Frame.Call.keys T c)
variable (Lb) in
/-- A call on objects, passed on with the tails T as Seed.Phase.Real.lower passes it. -/
def lowerAt (T : Tails R) : (u : KCall w.keys) → (fixed w kem x).Adversary Lb (u.Reply Sd Cn)
  | .act (.corrupt j) => (fun _ => ()) <$> ask kem x T (.corrupt j)
  | .act (.erase j) => (fun _ => ()) <$> ask kem x T (.erase j)
  | .act (.round j y) => Option.join <$> ask kem x T (.round j y)
  | .act (.fix t) => (fun _ => ()) <$> ask kem x T (.fix t)
  | .peek (.dealt r i s) => (·.join.getD 0) <$> ask kem x T (.coins r i s)
  | .peek (.keySeed a) => pure (x.2.1 a) | .peek (.coins a) => pure (x.2.2 a)
  | .peek (.seed n i) => (·.join.map fun _ => x.1 n i) <$> ask kem x T (.coins (n, fun _ => none) i (x.1 n i))
  | .peek .secret => pure none
  | .hashStream r b i j c => (·.join.getD 0) <$> ask kem x T (.hashStream r b i j c)
  | .hashWeigh r b i d => (·.getD (choice ‹_›)) <$> ask kem x T (.hashWeigh r b i d)
variable (c : Code w.keys Hs) (e : Hashes w.keys Hs)
variable (Lb) in
/-- A call on digests, with the inputs L hashed so far. -/
def downAt (T : Tails R) (u : DCall w.keys Hs) (L : Finset (In w.keys Hs)) :
    (fixed w kem x).Adversary Lb (Option (u.Reply Sd Cn) × Finset (In w.keys Hs)) :=
  if u matches .peek .secret then pure (none, L) else
    (fun a => (some a.1, a.2)) <$> (handle c e u L).via (lowerAt Lb kem x T)
/-- One call, with the tails that were handed in and the inputs hashed so far. -/
def downHost : (u : Call Lb w Hs) → Option (Tails R) × Finset (In w.keys Hs) →
    (fixed w kem x).Adversary Lb (u.Reply Sd Cn × Option (Tails R) × Finset (In w.keys Hs))
  | .begin θ v, s => (fun _ => ((), s.1 <|> some θ.2.1, s.2)) <$> call (Frame.Call.begin θ.1 θ.2.2 v)
  | .play u, (some T, L) => (fun a => (a.1, some T, a.2)) <$> downAt Lb kem x c e T u L
  | .play _, s => pure (none, s)
  | .seal u, s => (·, s) <$> call (Frame.Call.seal u)
def down (𝒜 : Adversary w Hs Sd Cn Lb α) : (fixed w kem x).Adversary Lb α :=
  Prod.fst <$> 𝒜.serve (downHost kem x c e) (none, {.part none, .slice none})

/-! ## The reduction for a link -/
variable (Sd Cn) in
def askD (u : DCall w.keys Hs) : DAdversary w.keys Hs Sd Cn (u.Reply Sd Cn) := call u
/-- How the rest of the game, with the sender's draws s and the view v, is played by calls to the phase. The state holds
the challenge and the phase's secret, which is read once digits are posted. -/
def restAt (s : Sealed Lb C) (v : R) : (u : Call Lb w Hs) → Timelock.Held Lb × Option (Option (KeyV R → Zp)) →
    DAdversary w.keys Hs Sd Cn (u.Reply Sd Cn × Timelock.Held Lb × Option (Option (KeyV R → Zp)))
  | .begin .., t => pure ((), t)
  | .play (.peek .secret), t => pure (none, t)
  | .play (.act (.round j y)), t => if t.2 = some none then pure (some none, t) else do
      let a : Option (Option (Post Zp (τ w.keys Hs))) ← askD Sd Cn (.act (.round j y))
      if t.2 = none ∧ ∃ o ∈ a.join, o.2.1.step = .digits then
        (fun b => (some a, t.1, some b)) <$> askD Sd Cn (.peek .secret) else pure (some a, t)
  | .play u, t => (fun a => (some a, t)) <$> askD Sd Cn u
  | .seal u, t => let a := sealAt w.kem s (t.2.join.map (valsOf · v)) t.1 u; pure (a.1, a.2, t.2)
def rest (s : Sealed Lb C) (v : R) (𝒜 : Adversary w Hs Sd Cn Lb α) (h : Timelock.Held Lb) :
    DAdversary w.keys Hs Sd Cn α := Prod.fst <$> 𝒜.serve (restAt s v) (h, none)
/-- Plays the game up to the call begin, and then goes on with g. If this call does not come, it gives b. -/
def upTo {Q β : Type} {Rp : Q → Type} (s : Sealed Lb C) (b : β)
    (g : Left R → R → Adversary w Hs Sd Cn Lb α → Timelock.Held Lb → Prog Q Rp β) :
    Adversary w Hs Sd Cn Lb α → Timelock.Held Lb → Prog Q Rp β
  | .ret _, _ => .ret b
  | .draw q t, h => .draw q fun a => upTo s b g (t a) h
  | .ask (.begin θ v) t, h => g θ v (t ()) h
  | .ask (.play _) t, h => upTo s b g (t none) h
  | .ask (.seal u) t, h => upTo s b g (t (sealAt w.kem s none h u).1) (sealAt w.kem s none h u).2
/-- The reduction draws the sender's values, and from the call begin on it is that of Seed.Statement.PhaseKem. -/
def toCca (l : Link Zp f) (𝒜 : Adversary w Hs Sd Cn Lb α) (ek : EK) (y : Ct × K) : Prog Ct (fun _ => K) Bool := do
  let s ← sample (unif (Sealed Lb C))
  upTo s false (fun θ v 𝒜 h => Real.toCca (w := w.game θ) kem l (toObjects c (rest s v 𝒜 h)) ek y) 𝒜 none

/-! ## The claims -/
/-- The terms Collide, Hit, Fail and Guess for q calls to the phase with n rounds among them. -/
def added (N q n : ℕ) (γ : ℝ) (𝒜 : Adversary w Hs Sd Cn Lb α) : ℝ := collide Hs N (2 * q) n +
  ∑ l ∈ links w.keys, (|kem.cca (toCca kem c l 𝒜) true - kem.cca (toCca kem c l 𝒜) false| + kem.fails +
    2 * (2 * q + 2 * (N + 1) ^ 2 * n) / Fintype.card K) + 4 * q / Fintype.card Bs + 2 * q * γ
instance : Fintype (Secrets Zp Bs Sd Cn EK f × Hashes w.keys Hs) := .ofFinite _
/-- The mean chance in the simulated game. -/
def simulated (𝒜 : Adversary w Hs Sd Cn Lb α) (D : α → Bool → Prop) : ℝ :=
  (∑ y : Secrets Zp Bs Sd Cn EK f × Hashes w.keys Hs, Frame.play false (down kem y.1 c y.2 𝒜) D) /
    Fintype.card (Secrets Zp Bs Sd Cn EK f × Hashes w.keys Hs)
variable (w Hs Lb)
def Claim : Prop := ∀ N B η γ (c : Code w.keys Hs), w.Ok N B η → Spread kem γ →
  ∀ (α : Type) (𝒜 : Adversary w Hs Sd Cn Lb α) (q n l : ℕ), 𝒜.Calls (· matches .play _) q →
    𝒜.Calls (· matches .play (.act (.round ..))) n → 𝒜.Calls (· matches .play (.hashWeigh ..)) l →
      let t := Game.split N B η l n + added kem c N q n γ 𝒜 + play kem 𝒜 fun _ _ σ => Loose σ
      ((∀ j ek y, (toCca kem c j 𝒜 ek y).Calls (fun _ => true) (N * n)) ∧
        ∀ x e m, 𝒜.Calls (fun _ => true) m → (down kem x c e 𝒜).Calls (fun _ => true) m) ∧
      play kem 𝒜 (fun _ d σ => FalseKeys kem d.1 σ) ≤ t ∧
      ∀ D : α → Bool → Prop, |play kem 𝒜 (fun a d _ => D a d.2.2.1) - simulated kem c 𝒜 D| ≤ t
end Seed.KeysOpen
