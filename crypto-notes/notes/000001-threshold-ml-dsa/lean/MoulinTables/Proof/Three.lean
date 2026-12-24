import MoulinTables.Proof.Plan

/-! # The steps for three rounds -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor Good GoodMatrices)
open scoped ENNReal

/-- The form in three rounds, with `m` known pieces. -/
abbrev three (m : ℕ) : Form where
  row := .three
  Named₁ := Fin m → Fin 256 → Short
  Cover := Cover m
  Named₂ := Fin m → Fp
  Face := Face m
  M := Fp
  cover := ⟨⟨0, 0⟩⟩
  face := ⟨⟨0, 0⟩⟩
  coverLaw v := (⟨v, ·⟩) <$> unif (Fin 256 → Short)
  faceLaw v := (fun r => ⟨fun U => (v U, r.1 U), r.2⟩) <$> unif ((Fin m → Fp) × Dial)
  rate := passRate
  chance s x r φ c D :=
    let n : Nonce m := ⟨r, x, (fun i => (product x s i : Short)) - ∑ U, r.known U - r.reply, 0⟩
    let a := D - statistic s n c - ∑ U, (φ.known U).1 - widened φ.reply
    (do pure (← unif Fp, ← Row.three.coin) : PMF (Fp × ℕ × ℕ)).toOuterMeasure {y | (Kit.mk φ (a, y.1) y.2).Passes .three (index m D)}
  Small₁ _ _ := True
  Small₂ := Face.Small
  widest := widest m
variable {p : Profile}
abbrev Use₃ (p : Profile) := Use (three p.seeds) p
abbrev Seen₃ (p : Profile) := Seen (three p.seeds) p
/-- What a Commit names, as the late games read it. -/
def Split.moves (s : Split p) (C : Finset p.Party) (a : Name) : Moves where
  offset := (fun i => q * (∑ j ∈ p.wide a i \ C, s.base₁ j i).val / 2 ^ 17 + ∑ j ∈ p.wide a i \ C, s.move₁ j i,
    fun i => q * (∑ j ∈ p.narrow a i \ C, s.base₂ j i).val / 2 ^ 16 + ∑ j ∈ p.narrow a i \ C, s.move₂ j i)
  dev := (fun i => √(#(p.wide a i \ C)) * p.dev.1, fun i => √(#(p.narrow a i \ C)) * p.dev.2)
  fit := #C ≤ p.f ∧ s.Sums C a
/-- A call of the vault as a call of the late games. -/
def Ask.use : Ask p → Use₃ p
  | .key => .key | .nonce a v => .nonce a v | .kit κ v => .kit κ v | .coin n => .coin n | .commit a C s => .commit a (s.moves C a)
  | .plus κ l i => .plus κ l i | .complete l => .complete l | .mask a κ c => .mask a κ c | .verdict a κ c D => .verdict a κ c D
/-- The replies, in both directions. -/
def Ask.up : (x : Ask p) → x.Reply → x.use.Reply
  | .nonce _ v, e => ⟨v, e⟩ | .kit _ v, r => ⟨fun U => (v U, r.1 U), r.2⟩
  | .key, r | .coin _, r | .commit .., r | .plus .., r | .complete _, r | .mask .., r | .verdict .., r => r
def Ask.down : (x : Ask p) → x.use.Reply → x.Reply
  | .nonce .., r => r.reply | .kit .., φ => (fun U => (φ.known U).2, φ.reply)
  | .key, r | .coin _, r | .commit .., r | .plus .., r | .complete _, r | .mask .., r | .verdict .., r => r
def Ask.refuse (x : Ask p) : x.Reply := x.down x.use.refuse
abbrev Ask.Shown (x : Ask p) : Type := x.Reply × Writes
/-- A host of the late games, as a host of the vault's calls. -/
def through {τ : Type} (h : (x : Use₃ p) → τ → PMF (x.Shown × τ)) (x : Ask p) (s : τ) : PMF (x.Shown × τ) :=
  (fun r => ((x.down r.1.1, r.1.2), r.2)) <$> h x.use s

/-! ## The rules under a fixed hash -/
/-- The pick under the function `H`. -/
def pickAt (H : Bytes → Out) (k : Public) (msg : Bytes) (w : Moulin.Digits) (y : Plus) : Option Chal :=
  firstAdmitted fun j => sampleInBall (H (take 48 (H (take 64 (H (take 64 (H k.pk.encode) ++ msg)) ++ w1Encode (p.candidate k.1.2 w y j)))))
/-- The replies and drawn values that can occur: the key, the table of `H₊`, and picks by `H` on shifts that agree with the table. -/
def Seen.Gives (s : Seen₃ p) (H : Bytes → Out) (k : Public) : (x : Ask p) → x.Reply → Drawn → Prop
  | .key, r, _ => r = none ∨ r = some k
  | .plus κ l i, y, _ => ∀ y' ∈ s.shifts (κ, l, i), y = y'
  | .complete l, κ, o => o.length = l.positions.length ∧ ∀ i x d, l.positions[i]? = some x → o[i]? = some d →
      d.2 = pickAt (p := p) H k l.msg x.commit d.1 ∧ ∀ y' ∈ s.shifts (κ, l, i), d.1 = y'
  | _, _, _ => True
/-- Each call of the vault keeps the rules, under the function `H` and all replies that can occur. -/
def Keeps {α : Type} (Q : ℕ) (H : Bytes → Out) (k : Public) : Code p α → Seen₃ p → Prop
  | .ret _, _ => True
  | .draw _ f, s => ∀ b, Keeps Q H k (f b) s
  | .ask (.inl x) f, s => Keeps Q H k (f (H x)) s
  | .ask (.inr x) f, s => s.Rules Q x.use ∧ ∀ r o, s.Gives H k x r o → Keeps Q H k (f r) (s.note x.use (x.up r) o)
/-- The strong rules hold for the honest preparers. -/
def StrongUse : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary p α) H k, p.Ok → C ⊆ C' → #C' ≤ p.f →
  Keeps Q H k (around C C' Q A) {}

/-! ## The true vault as a signer of `Common/KeyOnly` -/
variable (N : Counts)
/-- The calls that open no attempt. The table of `H₊` is that of the record. -/
def plainAnswer (key : Key) (x : Ask p) (s : Seen₃ p × Vault p) : PMF (x.Reply × Seen₃ p × Vault p) :=
  (fun r => (r.1, s.1.note x.use (x.up r.1), r.2)) <$> Vault.answer key x { s.2 with shifts := s.1.shifts }
/-- One attempt for each position. -/
def openSteps (A : Mat) (l : Listing p) : List Position → Prog (KeyOnly.Ask Plus) KeyOnly.Ask.Ans (Option Drawn)
  | [] => pure (some [])
  | x :: rest => do
    match ← call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.attempt l.msg ((fun y => (List.ofFn (p.candidate A x.commit y), y)) <$> unif Plus)) with
    | none => pure none
    | some ((o : Opened), y) => do
      let c ← each 16 fun j => sampleInBall <$> call (R := KeyOnly.Ask.Ans)
        (KeyOnly.Ask.ball (S := Plus) fun i => ((o[j.val]?.map Prod.snd).getD 0 : Out) (i.castLE (by norm_num)))
      Option.map ((y, firstAdmitted c) :: ·) <$> openSteps A l rest
def ruledStep (key : Key) (x : Ask p) : Option (Seen₃ p × Vault p) → Prog (KeyOnly.Ask Plus) KeyOnly.Ask.Ans (x.Reply × Option (Seen₃ p × Vault p))
  | none => pure (x.refuse, none)
  | some s => if GoodKey key ∧ s.1.Allows N x.use then match x with
      | .complete l => let κ := s.2.coins l.coin
        if s.1.Guessed κ l then pure (κ, none) else
          (fun o => (κ, o.map fun o => (s.1.note (.complete l) κ o, s.2))) <$> openSteps key.1.2 l l.positions
      | x => (fun r => (r.1, some r.2)) <$> sample (plainAnswer key x s)
    else pure (x.refuse, none)
variable (p) in
abbrev ruled : Signer := { bare p with
  State := Option (Seen₃ p × Vault p), Side := Plus, key := ideal Stock.key, start := some ({}, {}), step := ruledStep N
  valid := fun s => ∃ t ∈ s, t.1.keyed }
def Counts.caps : Caps := ⟨16 * N.calls, 16, bits 500⟩

/-! ## The same with no oracle, and with the summed image drawn first -/
variable (ball : Seed → Out)
/-- A vault with the answers `h`, where a complete list gets fresh values. -/
def vaultAnswer (A : Mat) (h : (x : Ask p) → Seen₃ p × Vault p → PMF (x.Reply × Seen₃ p × Vault p)) :
    (x : Ask p) → Seen₃ p × Vault p → PMF (x.Shown × Option (Seen₃ p × Vault p))
  | .complete l, s => let κ := s.2.coins l.coin
    if s.1.Guessed κ l then pure ((κ, []), none) else
      (fun w => ((κ, w.1), some (s.1.note (.complete l) κ w.2, s.2))) <$> openAll ball A l l.positions
  | x, s => (fun r => ((r.1, []), some r.2)) <$> h x s
def vaultWith (A : Mat) (h : (x : Ask p) → Seen₃ p × Vault p → PMF (x.Reply × Seen₃ p × Vault p)) :=
  guarded (fun (x : Ask p) (s : Seen₃ p × Vault p) => s.1.Allows N x.use) (fun x => (x.refuse, [])) (vaultAnswer ball A h)
/-- Commit draws both sums uniformly, then the summed noise on its coset in two steps, and fixes `μ`. -/
def flatAnswer (key : Key) : (x : Ask p) → Seen₃ p × Vault p → PMF (x.Reply × Seen₃ p × Vault p)
  | .commit a C split, s => do
    let v := split.moves C a; let n := s.2.nonces a
    let e ← unif (Vec 5 Fq); let Ω ← unif (Vec 6 Fq)
    let y ← given (v.rest .three (← smoothed .three v.offset n.x)) (image key.1.2 · = Ω)
    let r := (e, Ω - key.1.2.app e)
    pure (r, s.1.note (.commit a v) r, { s.2 with nonces := update s.2.nonces a { n with mask := modq y.1 - e } })
  | x, s => plainAnswer key x s

/-- The rules never refuse, bad keys and matrices are paid for, and so is a guess of a coin. -/
def StepRuled : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → A.Calls h m → let N : Counts := ⟨Q, 32 * m + 1⟩
  Pr (game C C' Q A) ≤ bits 217 + bits 300 + 32 * m * bits 512 + Pr (gameAll (ruled p N) N.caps (Prod.fst <$> around C C' Q A))
/-- The attempts fit, and the steps are short. -/
def StepFresh : Prop := ∀ (p : Profile) (N : Counts), p.Ok → Fresh (ruled p N) N.caps (fun _ => True) ∧ Light (ruled p N) 272
/-- The signer on fresh values is the vault with no oracle, and it is never valid under a key that is not good. -/
def StepDetach : Prop := ∀ (p : Profile) (N : Counts) ball (key : Key), p.Ok →
  let real : Run Ask.Shown Prop := ⟨_, detached (ruled p N) N.caps ball key, (some ({}, {}), 0), fun r => r.1 ∧ (ruled p N).valid r.2.1⟩
  (GoodKey key → Bounded real (kept (vaultWith N ball key.1.2 (plainAnswer key)) ({}, {})) fun y => y) ∧ (¬ GoodKey key → ∀ D, real.odds D = 0)
/-- Hop 3 and the first factor of hop 6. -/
def StepFlat : Prop := ∀ (p : Profile) (N : Counts) ball (key : Key), p.Ok → GoodKey key →
  Bounded (kept (vaultWith (p := p) N ball key.1.2 (plainAnswer key)) ({}, {})) (kept (vaultWith N ball key.1.2 (flatAnswer key)) ({}, {}))
    fun y => smoothFactor ^ N.tries * y
/-- The late draws. It is exact. -/
def StepLate : Prop := ∀ (p : Profile) (N : Counts) ball (key : Key), GoodKey key →
  Bounded (kept (vaultWith (p := p) N ball key.1.2 (flatAnswer key)) ({}, {})) (kept (through (late N ball key.pub (keyed _ key.2))) {}) fun y => y
/-- A bound between two hosts of the late games holds for the vault's calls. -/
def StepThrough : Prop := ∀ (p : Profile) (τ τ' : Type) (h : (x : Use₃ p) → τ → PMF (x.Shown × τ)) (h' : (x : Use₃ p) → τ' → PMF (x.Shown × τ'))
  s s' (E : Prop × τ → Prop) (E' : Prop × τ' → Prop) Φ, Bounded ⟨_, h, s, E⟩ ⟨_, h', s', E'⟩ Φ →
  Bounded (R := Ask.Shown) ⟨_, through h, s, E⟩ ⟨_, through h', s', E'⟩ Φ
/-- The simulator for this form is that of the statement. -/
def StepSame : Prop := ∀ (p : Profile) ball (k : Public), Bounded (R := Ask.Shown (p := p)) ⟨_, through (blind ball k), {}, (·.1)⟩
  ⟨_, fun x s => fixed ball (simulate k x s), {}, (·.1)⟩ fun y => y
/-- The counts of calls around the adversary. -/
def StepCounts : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary p α) (h m : ℕ), A.Calls h m →
  Law.Calls Sum.isLeft (around C C' Q A) (h + 544 * m) ∧ Law.Calls (!Sum.isLeft ·) (around C C' Q A) (32 * m)
/-- The form meets its premises. -/
def ThreeOk : Prop := ∀ m, m + 1 ≤ mostSeeds → (three m).Ok

end MoulinTables
