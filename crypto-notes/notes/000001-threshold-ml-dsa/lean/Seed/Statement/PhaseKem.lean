import Seed.Statement.PhaseReal
/-! # The keys phase with a real KEM

The game of Seed.Statement.PhaseReal on objects, with the secrets drawn: a seed for each party and batch, and random
oracles that give, from a seed, a key seed and the coins of each ciphertext. All oracles answer every call, and no
round is refused. Posts show public keys and ciphertexts, and a seed is shown once its party is exposed or has posted
it. Signatures, digests, the chain and the expansion of the phase's seed into batch seeds stay ideal, the root binds no
leaf, and no oracle is shared with the session. The secrecy of a sealed message is not claimed here. Adversaries are
classical.

For each draw of the secrets, lower turns an adversary into one of Seed.Statement.Phase. The two games differ by the
terms Hit, Fail and Guess: for each link (a batch, a maker and a receiver) the advantage of a written-out reduction
against IND-CCA security, a failure rate and guesses of a key, and then guesses of seeds and of keys of ciphertexts
that nobody made. So the claims of that file carry over. Corrupt parties may search for seeds whose ciphertext fails in
a replay. This jams the replay, which the claims on blame leave out and no other claim reads. It needs a failing pair of
a key seed and coins, among about q^2 pairs for q calls. The reduction draws its tables whole, and
Seed.Statement.LazyPhaseKem shows that its answers read few cells. For ML-KEM the premise Spread holds at γ = 2^-249 for all but 2^-211 of the functions G
(proofs/varve-padding.md, Lemma 5). At N = 128 and f = 42 there are fewer than 2^19.5 links. With 2^64 calls, 2^20 rounds,
32-byte seeds and keys and the failure rate of ML-KEM-1024, the added terms but the advantages are below 2^-155, and
the bound on a jam is below 2^-46. -/
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct]

/-- The machine holds a key seed and the coins of a ciphertext as their addresses. -/
abbrev KeyAt (F Bs : Type) (f : ℕ) := Name F f × F × Bs
abbrev CoinAt (F Bs EK : Type) (f : ℕ) := (Name F f × (F → Option EK)) × F × Bs × F
abbrev kinds (F Bs EK Ct : Type) (f : ℕ) [Fintype Bs] [Fintype EK] [Fintype Ct] : Kinds :=
  { Bs := Bs, Sd := KeyAt F Bs f, Cn := CoinAt F Bs EK f, EK := EK, DK := KeyAt F Bs f, Ct := Ct }
abbrev Keyed (F Bs EK Ct K : Type) (f : ℕ) := Kem (KeyAt F Bs f) (CoinAt F Bs EK f) EK (KeyAt F Bs f) Ct K
/-- The batch seeds, and the oracles for key seeds and for coins. -/
abbrev Secrets (F Bs Sd Cn EK : Type) (f : ℕ) :=
  (Name F f → F → Bs) × (KeyAt F Bs f → Sd) × (CoinAt F Bs EK f → Cn)
variable (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f)
def addressed : Keyed F Bs EK Ct K f := ⟨fun a => ((kem.keygen (x.2.1 a)).1, a), fun ek a => kem.encaps ek (x.2.2 a),
  fun a => kem.decaps (kem.keygen (x.2.1 a)).2⟩

variable (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f)
/-- A malformed dealing is named as one with no parts and with this response. -/
def mark (w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (i : F) (u : K) : Bool → F → Fin k → F :=
  (w.base.junk ((0, ∅), fun _ => none) i u).2.2.2
/-- The game w with these seeds and this KEM. Its own are not read. -/
def withKem (sd : Name F f → F → Bs) (κ : Keyed F Bs EK Ct K f) :
    Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f :=
  { w with seed := sd, kemSeed := fun n i s => (n, i, s), coins := fun r i s j => (r, i, s, j)
           base := { w.base with kem := κ, junk := fun r i u => (r, i, fun _ => none, mark w.toCore i u) } }
/-- The oracles for dealt values and blinding values, and those for streams and weights. -/
abbrev Dealt (w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) :=
  (w.τ.Run → F → Bs → I → F) × (w.τ.Run → F → Bs → Fin k → F)
abbrev Oracles (w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) :=
  Dealt w × (w.τ.Run → Bool → F → F → K → Point F w.τ) × (w.τ.Run → Bool → F → (F → w.τ.PartD) → G)
def envOf (sd : Name F f → F → Bs) (j : F) : Env F w.τ := ⟨j, (sd · j), if j ∈ w.holds then some (w.tail j) else none⟩
def host (sd : Name F f → F → Bs) (κ : Keyed F Bs EK Ct K f) (z : Oracles w.toCore) : Host F w.τ :=
  let u := withKem w sd κ
  ⟨u.plan, fun _ _ => ⟨u.kemSeed, u.coins, z.1.1, z.1.2, z.2.1, z.2.2⟩, envOf w sd, fun _ => True, w.first, w.limit,
    w.tail 0⟩

section
variable (w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f)
/-- The calls on seeds, and the call that gives the challenger the values of the batch that went on. -/
inductive Peek
  | dealt (r : w.τ.Run) (i : F) (s : Bs) | keySeed (a : KeyAt F Bs f) | coins (a : CoinAt F Bs EK f)
  | seed (n : Name F f) (i : F) | secret
inductive KCall
  | act (a : Act F w.τ) | peek (a : Peek w) | hashStream (r : w.τ.Run) (κ : Bool) (i j : F) (c : K)
  | hashWeigh (r : w.τ.Run) (κ : Bool) (i : F) (d : F → w.τ.PartD)
variable {w} (Sd Cn)
abbrev Peek.Reply : Peek w → Type
  | .dealt .. => (I → F) × (Fin k → F) | .keySeed _ => Sd | .coins _ => Cn | .seed .. => Option Bs
  | .secret => Option (V → F)
abbrev KCall.Reply : KCall w → Type
  | .act a => a.Reply | .peek a => a.Reply Sd Cn | .hashStream .. => Point F w.τ | .hashWeigh .. => G
variable {Sd Cn}
def Peek.answer (z : Dealt w) (read : Name F f → F → Prop) (secret : Option (V → F)) : (a : Peek w) → a.Reply Sd Cn
  | .dealt r i s => (z.1 r i s, z.2 r i s) | .keySeed a => x.2.1 a | .coins a => x.2.2 a
  | .seed n i => if read n i then some (x.1 n i) else none | .secret => secret
end
variable {w}
/-- The answer and the next state, with κ as the KEM. -/
def serveK (κ : Keyed F Bs EK Ct K f) (z : Oracles w.toCore) :
    (c : KCall w.toCore) → Scene F w.τ → c.Reply Sd Cn × Scene F w.τ
  | .act a, σ => ((host w x.1 κ z).reply σ a, (host w x.1 κ z).step σ a)
  | .peek a, σ => (a.answer x z.1 ((host w x.1 κ z).Read σ) σ.secret.join, σ)
  | .hashStream r b i j c, σ => (z.2.1 r b i j c, σ)
  | .hashWeigh r b i d, σ => (z.2.2 r b i d, σ)

variable [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
instance : Finite (Secrets F Bs Sd Cn EK f) := inferInstance
instance : Fintype (Secrets F Bs Sd Cn EK f) := .ofFinite _
section
variable {w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
instance : Finite (Dealt w) :=
  have : Finite w.τ.Run := inferInstance
  inferInstance
instance : Finite (Oracles w) :=
  have : Finite (Point F w.τ) := inferInstance
  have : Finite w.τ.PartD := inferInstance
  have : Finite w.τ.Run := inferInstance
  have : Finite (F → w.τ.PartD) := Pi.finite
  have : Finite ((F → w.τ.PartD) → G) := Pi.finite
  have : Finite (K → Point F w.τ) := Pi.finite
  have : Finite (w.τ.Run → Bool → F → F → K → Point F w.τ) := inferInstance
  have : Finite (w.τ.Run → Bool → F → (F → w.τ.PartD) → G) := inferInstance
  inferInstance
instance : Fintype (Secrets F Bs Sd Cn EK f × Oracles w) := .ofFinite _
instance : Nonempty (Secrets F Bs Sd Cn EK f) :=
  ⟨(fun _ _ => choice ‹_›, fun _ => choice ‹_›, fun _ => choice ‹_›)⟩
instance : Nonempty (Secrets F Bs Sd Cn EK f × Oracles w) :=
  ⟨(choice inferInstance, (0, 0), 0, fun _ _ _ _ => choice ‹_›)⟩
end
abbrev KAdversary (w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Sd Cn α : Type) :=
  Prog (KCall w) (KCall.Reply Sd Cn) α
def kPlay (𝒜 : KAdversary w.toCore Sd Cn α) (E : α → Host F w.τ → Scene F w.τ → Prop) : ℝ :=
  chance (fun y : Secrets F Bs Sd Cn EK f × Oracles w.toCore => serveK y.1 (addressed kem y.1) y.2)
    (.start w.first) 𝒜 fun a y σ => E a (host w y.1.1 (addressed kem y.1) y.2) σ

/-! ## The game of Seed.Statement.Phase on the drawn secrets -/
abbrev fixedGame (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) := withKem w x.1 (addressed kem x)
def ask (c : (fixedGame kem x w).Call) : (fixedGame kem x w).Adversary c.Reply := call c
/-- The adversary 𝒜 in that game. It answers calls on key seeds and coins from the secrets, and tells by a call
whether a seed was read. -/
def lower (𝒜 : KAdversary w.toCore Sd Cn α) : (fixedGame kem x w).Adversary α := 𝒜.via fun
  | .act (.corrupt j) => ask kem x (.corrupt j) | .act (.erase j) => ask kem x (.erase j)
  | .act (.round j y) => ask kem x (.round j y) | .act (.fix t) => ask kem x (.fix t)
  | .peek (.dealt r i s) => (·.getD 0) <$> ask kem x (.coins r i s)
  | .peek (.keySeed a) => pure (x.2.1 a) | .peek (.coins a) => pure (x.2.2 a)
  | .peek (.seed n i) => (·.map fun _ => x.1 n i) <$> ask kem x (.coins (n, fun _ => none) i (x.1 n i))
  | .peek .secret => ask kem x .secret
  | .hashStream r b i j c => (·.getD 0) <$> ask kem x (.hashStream r b i j c)
  | .hashWeigh r b i d => ask kem x (.hashWeigh r b i d)
/-- The chance that the output meets D in that game, with the phase itself (real) or its simulator. -/
def ideal (real : Bool) (𝒜 : KAdversary w.toCore Sd Cn α) (D : α → Prop) : ℝ :=
  (∑ x : Secrets F Bs Sd Cn EK f, (fixedGame kem x w).play real (lower kem x 𝒜) fun a _ _ => D a) /
    Fintype.card (Secrets F Bs Sd Cn EK f)

/-! ## The reduction -/
/-- A batch, a maker and another party as the receiver. -/
abbrev Link (F : Type) (f : ℕ) := Fin (f + 2) × F × F
def links (w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) : Finset (Link F f) :=
  {c | c.1.val ≤ f ∧ c.2.1 ∈ w.base.committee ∧ c.2.2 ∈ w.base.committee ∧ c.2.1 ≠ c.2.2}
variable (c : Link F f)
/-- The KEM with ek as the receiver's key in the batch, y as the maker's ciphertext and key under ek, and dec for other
ciphertexts to the receiver. -/
def planted (ek : EK) (y : Ct × K) (dec : Ct → K) : Keyed F Bs EK Ct K f :=
  let To (a : KeyAt F Bs f) := a.1.1 = c.1 ∧ a.2 = (c.2.2, x.1 a.1 c.2.2)
  ⟨fun a => (if To a then ek else (kem.keygen (x.2.1 a)).1, a),
    fun e a => if a.1.1.1 = c.1 ∧ a.2 = (c.2.1, x.1 a.1.1 c.2.1, c.2.2) ∧ e = ek then y else kem.encaps e (x.2.2 a),
    fun a d => if To a then (if d = y.1 then y.2 else dec d) else kem.decaps (kem.keygen (x.2.1 a)).2 d⟩
section
variable {w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
/-- Maker or receiver is exposed, or has shown its seed in the batch. -/
def Link.Open (σ : Scene F w.τ) : Prop := ∃ i ∈ ({c.2.1, c.2.2} : Finset F),
  i ∈ σ.exposed ∨ ∃ X s, (i, .name (c.1, X), .reveal s) ∈ σ.log
/-- The ciphertexts that a call hands to a receiver, and the shared key that it hands to H. -/
def KCall.ciphertexts : KCall w → List Ct
  | .act (.round _ y) => w.base.committee.toList.filterMap fun i => ((y.1 .deal i).bind (·.2.2.1)).map (·.1)
  | _ => []
def KCall.key : KCall w → Option K | .hashStream _ _ _ _ κ => some κ | _ => none
end
/-- The reduction for the link c plays the game for 𝒜 with the challenge planted there. It says true if 𝒜 hands the
challenge's key to H before the link opens. It asks for N decapsulations a round at most. -/
def toCca (𝒜 : KAdversary w.toCore Sd Cn α) (ek : EK) (y : Ct × K) : Prog Ct (fun _ => K) Bool := do
  let d ← sample (unif (Secrets F Bs Sd Cn EK f × Oracles w.toCore))
  let o ← 𝒜.serve (fun u (st : Scene F w.τ × Bool) => (fun ks : List (Ct × K) =>
      let r := serveK d.1 (planted kem d.1 c ek y fun t => ((ks.find? (·.1 = t)).map (·.2)).getD y.2) d.2 u st.1
      (r.1, r.2, st.2 || Decidable.decide (¬ c.Open st.1 ∧ u.key = some y.2))) <$>
    (u.ciphertexts.filter (· ≠ y.1)).mapM fun t => (fun κ => (t, κ)) <$> call t)
    (.start w.first, false)
  pure o.2.2

/-! ## The claims -/
/-- Under any key, at most a share γ of the coins gives a named shared key. -/
def Spread (γ : ℝ) : Prop := ∀ ek κ, share (fun m => (kem.encaps ek m).2 = κ) ≤ γ
/-- The added terms for q calls with n rounds among them. -/
def added (N q n : ℕ) (γ : ℝ) (𝒜 : KAdversary w.toCore Sd Cn α) : ℝ :=
  ∑ c ∈ links w.toCore, (|kem.cca (toCca kem c 𝒜) true - kem.cca (toCca kem c 𝒜) false| + kem.fails +
    2 * (q + 2 * (N + 1) ^ 2 * n) / Fintype.card K) + 2 * q / Fintype.card Bs + q * γ
variable (w)
def KClaim : Prop := ∀ N B η γ, w.Ok N B η → Spread kem γ → ∀ (α : Type) (𝒜 : KAdversary w.toCore Sd Cn α) (q n l : ℕ),
  𝒜.Calls (fun _ => true) q → 𝒜.Calls (· matches .act (.round ..)) n → 𝒜.Calls (· matches .hashWeigh ..) l →
    (∀ c ek y, (toCca kem c 𝒜 ek y).Calls (fun _ => true) (N * n)) ∧
    kPlay kem 𝒜 (fun _ g σ => g.Disorder σ) ≤ added kem N q n γ 𝒜 ∧
    kPlay kem 𝒜 (fun _ _ σ => σ.jammed) ≤ (q + (N + 1) * n) * (q + (N + 1) ^ 2 * n) * kem.fails ∧
    kPlay kem 𝒜 (fun _ g σ => g.FalseSquares σ ∨ g.FalseRoot σ) ≤ Game.split N B η l n + added kem N q n γ 𝒜 ∧
    ∀ D : α → Prop, |kPlay kem 𝒜 (fun a _ _ => D a) - ideal kem true 𝒜 D| ≤ added kem N q n γ 𝒜 ∧
      |kPlay kem 𝒜 (fun a _ _ => D a) - ideal kem false 𝒜 D| ≤ Game.split N B η l n + added kem N q n γ 𝒜
end Seed.Phase.Real
