import Ogive.Proof.Plan.ThreeScore
/-! # Three signers: the games between the real one and the core, and the steps -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front Real
variable {Γ : Setting}
variable (v : Way) (a : Rho × Mat) (x₀ : Option Pair)

/-- The answer to a call that passes the checks. -/
def step : (x : Op Γ) → Books Γ → Extra Γ → C Γ (Both Γ x.Reply)
  | .ora z, β, e => (fun y => (y, { β with asked := reads z y ++ β.asked }, e)) <$> open' z.answer
  | .deal rest, β, e => pure (x₀.map (Common.image a.2), { β with key := x₀.map fun x => (rest, Common.image a.2 x + Common.image a.2 ((model Γ).rest rest)) }, e)
  | .toss pid S J named, β, e => (fun toss : Hash => (toss, { β with
      pools := update β.pools pid (some ⟨S, 0, toss, J, 0, 0, 0, named⟩), base := update β.base pid β.tosses, tosses := β.tosses + J }, e)) <$> sec (.toss pid S J)
  | .commit i pid b K, β, e => (β.seat i pid).elim (pure (none, β, e)) fun P => commit v a.2 β e i P pid b K
  | .open i pid b K cm sum, β, e => (β.seat i pid).elim (pure (none, β, e)) fun P => «open» v a.2 β e i P pid b K cm sum
  | .take i pid b K sd, β, e => match β.seat i pid, β.opens (i, pid, b) with
    | some P, some o => take β e i P pid b K o sd | _, _ => pure (none, β, e)
  | .name r places, β, e => (·, β, e) <$> β.key.elim (pure ([], 0)) fun key => open' (naming (.of a key.2) r places)
  | .list i r places, β, e => match β.key, β.seat i r.pid with
    | some key, some P => list v a.2 β e i P (allOf key.1 x₀) key.2 (.of a key.2) r places | _, _ => pure (0, β, e)
  | .coin i d₁ c, β, e => (β.at i d₁).elim (pure (false, β, e)) fun (l, P) => coin β e i P l.pid d₁ c
  | .score i d₁ rq, β, e => match β.key, β.at i d₁ with
    | some key, some (l, P) => score v a.2 β e i P key.1 x₀ key.2 d₁ l rq | _, _ => pure (([], 0), β, e)
  | .release i d₁ n told, β, e => match β.key, β.at i d₁ with
    | some key, some (l, P) => release v a.2 β e i P key.1 x₀ d₁ l n told | _, _ => pure (0, β, e)
  | .shows i d₁ value, β, e => (β.at i d₁).elim (pure (false, β, e)) fun (l, P) => shows β e i P d₁ l value
/-- After a failed check the game stands still. -/
def answer (x : Op Γ) (β : Books Γ) (e : Extra Γ) : C Γ (Both Γ x.Reply) :=
  if e.odd ∨ e.lost then pure (junk x, β, e) else if Allowed β e v.level x then step v a x₀ x β e else pure (junk x, β, { e with lost := True })
/-- In the plain mode odd is a win, and a forgery needs a message of no opened list. In the other modes odd is a loss, and μ must be new. -/
def verdict (o : Forgery) (β : Books Γ) (e : Extra Γ) : C Γ Bool :=
  if e.odd then pure (v.mode = .plain) else if e.lost then pure false else β.key.elim (pure false) fun key => open' do
    let ok ← accepts fips 55 (.of a key.2) o.1 o.2; let mu ← digest fips (.of a key.2) o.1
    pure (decide (ok ∧ Checked (allOf key.1 x₀) ∧ if v.mode = .plain then Unopened' β o.1 else ¬ Signed β mu))
abbrev All (Γ : Setting) := (Rho × Mat) × Option Pair × Books Γ × Extra Γ × Written Γ
def start : L Γ ((Rho × Mat) × All Γ) := do
  let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, .start, .start, fun _ => none)
def host (x : Op Γ) (s : All Γ) : L Γ (x.Reply × All Γ) :=
  (fun y => (y.1.1, s.1, s.2.1, y.1.2.1, y.1.2.2, y.2)) <$> (answer v s.1 s.2.1 x s.2.2.1 s.2.2.2.1).serve (serveSec v.mode s.1.2) s.2.2.2.2
def final (o : Forgery) (s : All Γ) : L Γ Bool := Prod.fst <$> (verdict v s.1 s.2.1 o s.2.2.1 s.2.2.2.1).serve (serveSec v.mode s.1.2) s.2.2.2.2
variable (Γ) in
/-- The game of a way. -/
def vaultGame : Game (Rho × Mat) (Op.Reply (Γ := Γ)) Forgery := .on (Cell.law v.even) start (host v) (final v)

/-! ## The ways, in order -/
def plain (level : ℕ) : Way := ⟨.plain, false, level, false, false, false, false, false, false, false⟩
def late : Way := { plain 2 with mode := .late }
def even : Way := { late with even := true }
def halved : Way := { even with halves := true }
def keyed : Way := { halved with keys := true }
def tabled : Way := { keyed with tables := true }
def named : Way := { tabled with named := true }
def bare : Way := { named with bare := true }
def strung : Way := { bare with strings := true }
def parted : Way := { strung with mode := .split }
def direct (level : ℕ) : Way := { parted with direct := true, level := level }

/-! ## The steps -/
def isOra : Op Γ → Bool | .ora _ => true | _ => false
def isLight : Op Γ → Bool | .name .. | .coin .. => true | _ => false
/-- At most q calls of oracles, n calls of name and coin, and n other calls. -/
def Counts3 (B : Caller Γ) (q n : ℕ) : Prop :=
  ∀ a, Law.Calls isOra (B a) q ∧ Law.Calls isLight (B a) n ∧ Law.Calls (fun x => !isOra x && !isLight x) (B a) n
/-- The game of v is won no more often than that of v', by any caller. -/
def Hop (v v' : Way) : Prop := ∀ (Γ : Setting) (B : Caller Γ), (vaultGame Γ v).chance B ≤ (vaultGame Γ v').chance B
/-- The real game is the clerk on the plain vault (modules Three/Real). -/
def Splits : Prop := ∀ (Γ : Setting) (𝒜 : Adversary Γ), (game Unopened).chance 𝒜 ≤ (vaultGame Γ (plain 0)).chance (clerk 𝒜)
/-- The clerk keeps the order of steps, and its calls are counted (modules Three/Order). -/
def Orders : Prop := ∀ (Γ : Setting) (𝒜 : Adversary Γ), (vaultGame Γ (plain 0)).chance (clerk 𝒜) ≤ (vaultGame Γ (plain 1)).chance (clerk 𝒜) ∧
  ∀ q n, Counted 𝒜 q n → Counts3 (clerk 𝒜) q n
/-- Each Release spends the first attempt of its list (modules Three/Few). -/
def Fews : Prop := Hop (plain 1) (plain 2)
/-- Collisions, late preimages and hidden values (modules Three/Hide). -/
def Hides : Prop := ∀ (Γ : Setting) (B : Caller Γ) q n, Counts3 B q n →
  (vaultGame Γ (plain 2)).chance B ≤ (vaultGame Γ late).chance B + frontTerm (hashes q n)
/-- Shut masks and hidden common masks become uniform (modules Three/Even). -/
def Evens : Prop := ∀ (Γ : Setting) (B : Caller Γ),
  (vaultGame Γ late).chance B ≤ exp (maskLoss Γ) * (vaultGame Γ even).chance B ^ (1 - 1 / 2 ^ 24 : ℝ)
/-- Halves, then keys, then tables are uniform until the last honest party sends (modules Three/Halves, Keys, Rows). -/
def Halves : Prop := Hop even halved
def Keys : Prop := Hop halved keyed
def Rows : Prop := Hop keyed tabled
/-- Lemma 3 (b): closings and releases follow from the requests (modules Three/Names). -/
def Names : Prop := Hop tabled named
/-- Lemma 3 (a): a mask is read once, and a number E at one closing (modules Three/Bare). -/
def Bares : Prop := Hop named bare
/-- Commit sends uniform strings, and the draws of hidden groups are read in parts (modules Three/Strings, Parts). -/
def Strings : Prop := Hop bare strung
def Parts : Prop := Hop strung parted
/-- Verdicts are fixed at the opening (modules Three/Direct). -/
def Directs : Prop := Hop parted (direct 2)
/-- Lemma 3 (f): an attempt has one live place (modules Three/Marks). -/
def Marks : Prop := Hop (direct 2) (direct 3)
/-- The core under the vault (modules Three/Core). -/
def Ties : Prop := ∀ (Γ : Setting) (B : Caller Γ), (vaultGame Γ (direct 3)).chance B ≤ (Core.game (sampled Γ)).chance ((vault Γ).run B)
theorem frontStep_of (s : Splits) (o : Orders) (f : Fews) (h : Hides) (d : Evens) (e₁ : Halves) (e₂ : Keys) (t : Rows) (g : Names) (b : Bares)
    (i₁ : Strings) (i₂ : Parts) (j₁ : Directs) (j₂ : Marks) (k : Ties) : FrontStep := by
  intro Γ 𝒜 q n cnt
  have rest := (e₁ Γ (clerk 𝒜)).trans <| (e₂ Γ _).trans <| (t Γ _).trans <| (g Γ _).trans <| (b Γ _).trans <| (i₁ Γ _).trans <| (i₂ Γ _).trans <|
    (j₁ Γ _).trans <| (j₂ Γ _).trans (k Γ _)
  refine (s Γ 𝒜).trans <| (o Γ 𝒜).1.trans <| (f Γ _).trans <| (h Γ _ q n ((o Γ 𝒜).2 q n cnt)).trans ?_
  rw [add_comm]
  exact add_le_add_right ((d Γ _).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (Hop.chance_nonneg _ _) rest (by norm_num)) (exp_pos _).le)) _
end Ogive.Three.Proof
