import WiderHalves.Gate.Statement
/-! # Servers gated by approvals: witnesses and controls

The stock signer of ML-DSA-65 at one server meets the premises at the sizes of AtSizes, and there Adv_Π is at most EUF-CMA. On an
ideal signer an honest run passes the gate, tags of zeros are refused under one F, T corrupt approvers pass, and the game is won
when F is zero or one of three rules is dropped. No run here yields a signature or lets a server fall. -/
noncomputable section
namespace WiderHalves.Gate.Witness
open Classical Finset Common
variable {α : Type}
/-- No oracle beside FIPS 204's hash. -/
abbrev Bare : Empty → Type := fun _ => Unit
def bare : (z : Empty) → PMF (Bare z) := nofun

/-! ## The stock signer behind the gate -/
/-- Server a₀ holds a key of ML-DSA-65 and signs with at most L passes, once for each sid, which the request names. The other
servers hold nothing and are corrupt. -/
abbrev stock (m : ℕ) (a₀ : Fin m) (L : ℕ) : Signer Bare where
  m := m
  Pub := (Rho × Mat) × Vec 6 Fq
  State := ((Rho × Mat) × Pair) × List Dig
  Step := Empty
  Request := Msg × Dig
  Said := Option Sig
  Shown := Unit
  Reply := Bare
  corrupt := {a₀}ᶜ
  adaptive := False
  setup := do let a ← sample (unif (Rho × Mat)); let s ← sample Stock.key; pure ((a, shown false (image a.2 s)), (a, s), [])
  pk k := .of k.1 k.2
  step x := x.elim
  asks _ r s := pure (if r.2 ∈ s.2 then none else some r, s)
  acts _ r ok s := if ok then (·, s.1, r.2 :: s.2) <$> Stock.sign fips 55 L s.1.1 s.1.2 r.1.format else pure (none, s)
  falls _ s := ((), s)
section
variable {m : ℕ} (a₀ : Fin m) (L : ℕ)
/-- The forger's answers. It keeps the request that waits and the used values of sid, and sends each approved message to the
signing oracle. -/
def relay : (c : (stock m a₀ L).Call) → Option (Option (Msg × Dig)) × List Dig →
    Prog ((Bytes ⊕ Empty) ⊕ Bytes) (Two (Base Bare) fun _ => Option Sig) (c.Reply × Option (Option (Msg × Dig)) × List Dig)
  | .oracle z, s => (·, s) <$> call (Sum.inl z)
  | .step x, _ => x.elim
  | .ask a r, s => pure (if s.1.isNone ∧ a = a₀ then let y := if r.2 ∈ s.2 then none else some r; (y, some y, s.2) else (none, s))
  | .decide b, s => s.1.elim (pure (none, s)) fun y => (y.filter fun _ => b).elim (pure (some none, none, s.2)) fun r =>
      (fun σ => (some σ, none, r.2 :: s.2)) <$> call (Sum.inr r.1.format)
  | .fall _, s => pure (none, s)
def forger (B : (stock m a₀ L).Adversary (Msg × Sig)) : ((World.romWith bare).mldsa false Stock.key L 55).Forger (Bytes × Sig) :=
  fun k => (fun r => (r.1.1.format, r.1.2)) <$> (B k).serve (relay a₀ L) (none, [])
end
/-- For this signer Adv_Π is at most EUF-CMA of ML-DSA-65. -/
def StockBound : Prop := ∀ m (a₀ : Fin m) L B,
  (stock m a₀ L).chance bare (stock m a₀ L).unapproved B ≤ (World.romWith bare).euf65 false L (forger a₀ L B)
/-- The premises hold for each adversary with q oracle calls and n other moves. At two servers, of which one holds nothing
and is corrupt, 17 of 25 or 67 of 100 approvers, 814 passes, 2^128 calls and 2^64 moves, a win is at most as likely as EUF-CMA, at
most N terms of F and 2^-184, or 2^-178 if approvers may fall later. The terms of F lead: a search for a key has 2^-128 a term at
2^128 evaluations of F, which no count sees. -/
def AtSizes : Prop := ∀ m (a₀ : Fin m) L (G : Approvers) (A : Adversary (stock m a₀ L) G (Msg × Sig)) q n,
  (∀ i, (A i).Calls Move.isOracle q) → (∀ i, (A i).Calls (!·.isOracle) n) → let p := play (stock m a₀ L).unapproved A
  Law.Calls Sum.isLeft p (q + (4 * L + 6 + m + G.T) * n + 4) ∧ Law.Calls isTest p (G.T * n) ∧
  (m = 2 → L = 814 → (G.T, G.N) ∈ [(17, 25), (67, 100)] → q ≤ 2 ^ 128 → n ≤ 2 ^ 64 → #(known (stock m a₀ L) G)ᶜ ≤ G.N ∧
    let euf := (World.romWith bare).euf65 false L (forger a₀ L (reduction A))
    (¬ G.late → chance bare (stock m a₀ L).unapproved A ≤ euf +
      ∑ e ∈ (known _ G)ᶜ, advantage G.F (world _ G bare) (hybrid G.F (known _ G) p e) + 1 / 2 ^ 184) ∧
    chance bare (stock m a₀ L).unapproved A ≤ euf + ∑ e ∈ (known _ G)ᶜ, advantage G.F (world _ G bare) (guess G.F p e) + 1 / 2 ^ 178)

/-! ## An ideal signer -/
/-- Two servers, of which the second is corrupt. The first releases a message in a session once it is approved. -/
abbrev ideal : Signer Bare where
  m := 2
  Pub := Unit
  State := List (Msg × Dig)
  Step := Empty
  Request := Msg × Dig
  Said := Unit
  Shown := Unit
  Reply := Bare
  corrupt := {1}
  adaptive := False
  setup := pure ((), [])
  pk _ := ⟨0, 0, 0⟩
  step x := x.elim
  asks _ r s := pure (some r, s)
  acts _ r ok s := pure ((), if ok then r :: s else s)
  falls _ s := ((), s)
/-- The session y was released. -/
def released : ideal.Goal (Msg × Dig) := fun _ y s _ => pure fun _ => y ∈ s
/-- The session y was released and does not count as approved. -/
def stolen : ideal.Goal (Msg × Dig) := fun _ y s _ => pure fun approved => y ∈ s ∧ (0, y) ∉ approved
/-- Both goals are antitone, and in the game of this signer nothing is stolen. -/
def Ideal : Prop := released.Antitone ∧ stolen.Antitone ∧ ∀ B, ideal.chance bare stolen B = 0

/-- Three rules of the gate: μ in a tag, sid in a tag, and T approvers. -/
structure Rules where (mu sid size : Bool)
variable {G : Approvers} (ρ : Rules)
def inputBy (mu : Bytes) (sid : Dig) (e : Link ideal G) := input (if ρ.mu then mu else []) (if ρ.sid then sid else 0) e
/-- The gate's code under these rules. -/
def answerBy (pk : PK) : (x : Move ideal G) → Log ideal G → Acts ideal G (x.Reply × Log ideal G)
  | .tag i x sid, w => do
    let mu ← muOf pk x
    (·, { w with tagged := (i, x, sid) :: w.tagged }) <$> each _ fun a => do call (Ask.tags (.give (a, i) (← inputBy ρ mu sid (a, i))))
  | .request a r S t, w => do
    let y ← call (Ask.signer (.ask a r))
    let v : Fin G.N → Bool ← y.elim (pure fun _ => false) fun y => if ρ.size → #S = G.T then do
        let mu ← muOf pk y.1
        each _ fun i => if i ∈ S then do call (Ask.tags (.test (a, i) (← inputBy ρ mu y.2 (a, i)) (t i))) else pure false
      else pure fun _ => false
    (fun o => ((y, v, o), { w with asked := (y.map (a, ·)).toList ++ w.asked })) <$>
      call (Ask.signer (.decide (y.isSome ∧ (ρ.size → #S = G.T) ∧ ∀ i ∈ S, v i)))
  | x, w => answer pk x w
/-- The gated game under these rules. -/
def chanceBy (goal : ideal.Goal α) (A : Adversary ideal G α) : ℝ := (world ideal G bare).Pr <| keyed G.F do
  let (pub, s) ← up ideal.setup
  let ((o, w), g) ← (do
    let k ← each _ fun a => each _ fun i => if (a, i) ∈ known ideal G then some <$> call (Ask.tags (.shown (a, i))) else pure none
    (A (pub, k)).serve (answerBy ρ (ideal.pk pub)) ⟨[], [], G.corrupt.toList⟩ : Acts ideal G _).serve servers (ideal.first s)
  (· w.backed) <$> up (goal pub o g.state g.fallen)
/-- The network has the approvers of S tag y₀, and brings these tags to the first server with a request for y₁. -/
def replay (S : Finset (Fin G.N)) (y₀ y₁ : Msg × Dig) : Adversary ideal G (Msg × Dig) := fun _ => do
  let t ← each _ fun i => if i ∈ S then (· 0) <$> call (Move.tag i y₀.1 y₀.2) else pure 0
  let _ ← call (Move.request 0 y₁ S t)
  pure y₁
/-- The network sends one request, with tags of zeros. -/
def blind (S : Finset (Fin G.N)) (y : Msg × Dig) : Adversary ideal G (Msg × Dig) := fun _ => do
  let _ ← call (Move.request 0 y S 0)
  pure y
/-- The network makes the tags itself, under the keys k, and calls no approver. -/
def forge (S : Finset (Fin G.N)) (y : Msg × Dig) (k : Fin G.N → Key) : Prog (Move ideal G) Move.Reply (Msg × Dig) := do
  let mu ← digest (fun x => call (Move.oracle (.inl (.inl x)))) ⟨0, 0, 0⟩ y.1.format
  let t ← each _ fun i => (fun d => G.F (k i) (i + 1, d)) <$> call (Move.oracle (.inr (mu, y.2, 0, i)))
  let _ ← call (Move.request 0 y S t)
  pure y
/-- The same after the fall of the approvers of S. -/
def fell (S : Finset (Fin G.N)) (y : Msg × Dig) : Adversary ideal G (Msg × Dig) := fun _ => do
  forge S y (← each _ fun i => if i ∈ S then (·.elim 0 (· 0)) <$> call (Move.fallApprover i) else pure 0)
/-- With all three rules the game is the gated game. -/
def Unchanged : Prop := ∀ (G : Approvers) (α : Type) goal (A : Adversary ideal G α), chanceBy ⟨true, true, true⟩ goal A = chance bare goal A
/-- True tags of T approvers pass, for each F. -/
def Honest : Prop := ∀ (G : Approvers) S y, #S = G.T → chance bare released (replay (G := G) S y y) = 1
/-- The threshold at work. T approvers that are corrupt from the start, or that fall later, pass the gate with no tag from an
approver, for each F. If T ≥ 1 and F returns its key, tags of zeros pass with a chance of at most 2^-256. -/
def Threshold : Prop := ∀ (G : Approvers) S y, #S = G.T →
  (S ⊆ G.corrupt → chance bare released (fun i => forge (G := G) S y fun j => (i.2 0 j).getD 0) = 1) ∧
  (G.late → chance bare released (fell (G := G) S y) = 1) ∧
  (1 ≤ G.T → G.F = (fun k _ => k) → chance bare released (blind S y) ≤ 1 / 2 ^ 256)
/-- Beside fewer than T corrupt approvers a session is stolen for sure: under the zero F; with no μ in the tag, by tags on another
message; with no sid in the tag, by the tags of another session; and with no test on the number of approvers, by the true tags of
any set that stays under T together with the corrupt ones. -/
def Controls : Prop := ∀ G : Approvers, #G.corrupt < G.T → ∀ (S : Finset (Fin G.N)) (x x' : Msg) (s s' : Dig),
  (#S = G.T → (G.F = 0 → chance bare stolen (blind S (x, s)) = 1) ∧
    (x ≠ x' → chanceBy ⟨false, true, true⟩ stolen (replay S (x, s) (x', s)) = 1) ∧
    (s ≠ s' → chanceBy ⟨true, false, true⟩ stolen (replay S (x, s) (x, s')) = 1)) ∧
  (#(S ∪ G.corrupt) < G.T → chanceBy ⟨true, true, false⟩ stolen (replay S (x, s) (x, s)) = 1)
end WiderHalves.Gate.Witness
