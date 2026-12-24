import MoulinTables.Proof.Three
import MoulinTables.Statement.Two.Claims

/-! # The steps for two rounds

An attempt is a nonce with an empty kit of the same name, and Answer is a mask followed by a verdict. -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor Good)
open scoped ENNReal

/-- The attempt with the public part `φ`, the nonce `x` and the hidden pieces that fit the replies. -/
def fitted {r : Row} {m : ℕ} (s x : Pair) (φ : Cover r m) : Attempt r m :=
  ⟨φ, x, ((fun i => (product x s i : Ring r)) - ∑ U, (φ.known U).1 - φ.reply.1,
    (fun i : Fin 128 => (r.gain * gram s (i.castLE (by norm_num)) : Fp)) - ∑ U, (φ.known U).2.1 - φ.reply.2.1, 0), 0, 0, 0⟩
/-- The form in two rounds. -/
abbrev form (r : Row) (m p' : ℕ) : Form where
  row := r
  Named₁ := Fin m → Piece r m
  Cover := Cover r m
  Named₂ := Unit
  Face := Unit
  M := Fm m
  cover := ⟨⟨0, 0, 0⟩⟩
  coverLaw v := (fun y => ⟨v, y.1, y.2⟩) <$> unif ((Fin m → Piece r m) × Opened r)
  faceLaw _ := pure ()
  rate φ _ c v := φ.rate p' c v
  chance s x φ _ c v := (do pure (← unif (Piece r m), ← r.coin) : PMF (Piece r m × ℕ × ℕ)).toOuterMeasure
    {y | ((fitted s x φ).at c v y.1 y.2).Passes (arc r p' v)}
  Small₁ := Cover.Small
  Small₂ _ := True
  widest := widest r m p'
variable {p : Profile}
abbrev Profile.form (p : Profile) : Form := Two.form p.row p.seeds p.digit
abbrev Use₂ (p : Profile) := Use p.form p.toProfile
abbrev Seen₂ (p : Profile) := Seen p.form p.toProfile
/-- What a Commit names, as the late games read it. -/
def Split.moves (s : Split p) (C : Finset p.Party) (a : Name) : Moves where
  offset := (fun i => q * (∑ j ∈ p.wide a i \ C, s.base₁ j i).val / 2 ^ p.row.n + ∑ j ∈ p.wide a i \ C, s.move₁ j i,
    fun i => q * (∑ j ∈ p.narrow a i \ C, s.base₂ j i).val / 2 ^ (p.row.n - 1) + ∑ j ∈ p.narrow a i \ C, s.move₂ j i)
  dev := (fun i => √(#(p.wide a i \ C)) * p.dev.1, fun i => √(#(p.narrow a i \ C)) * p.dev.2)
  fit := #C ≤ p.f ∧ s.Sums C a
abbrev Ask.Shown (x : Ask p) : Type := x.Reply × Writes
/-- A call of the vault as a program of calls of the late games. -/
def Ask.prog : (x : Ask p) → Prog (Use₂ p) Use.Shown x.Shown :=
  let use (u : Use₂ p) : Prog (Use₂ p) Use.Shown u.Shown := call u
  fun
  | .key => use .key
  | .attempt a v => do let r ← use (.nonce a v); let φ ← use (.kit a ()); pure ((r.1.spread, r.1.reply), r.2 ++ φ.2)
  | .coin n => use (.coin n)
  | .commit a C s => use (.commit a (s.moves C a))
  | .plus κ l i => use (.plus κ l i)
  | .complete l => use (.complete l)
  | .answer a c => do let v ← use (.mask a a c); let z ← use (.verdict a a c v.1); pure ((v.1, z.1), v.2 ++ z.2)
def Ask.refuse : (x : Ask p) → x.Reply | .key => none | .attempt .. | .commit .. | .plus .. | .complete _ => 0 | .coin _ => () | .answer .. => (0, none)
/-- A host of the late games, as a host of the vault's calls. -/
def through {τ : Type} (h : (x : Use₂ p) → τ → PMF (x.Shown × τ)) (x : Ask p) (s : τ) : PMF (x.Shown × τ) := lawWith h x.prog s
/-- The record after a call. -/
def noteBoth (s : Seen₂ p) : (x : Ask p) → x.Reply → Drawn → Seen₂ p
  | .key, r, _ => s.note .key r
  | .attempt a v, r, _ => (s.note (.nonce a v) ⟨v, r.1, r.2⟩).note (.kit a ()) ()
  | .coin n, _, _ => s.note (.coin n) ()
  | .commit a C v, r, _ => s.note (.commit a (v.moves C a)) r
  | .plus κ l i, y, _ => s.note (.plus κ l i) y
  | .complete l, κ, o => s.note (.complete l) κ o
  | .answer a c, r, _ => (s.note (.mask a a c) r.1).note (.verdict a a c r.1) r.2
/-- The rules of use for the calls of this form. -/
def Rules (s : Seen₂ p) (Q : ℕ) : Ask p → Prop
  | .attempt a v => s.Rules Q (.nonce a v) ∧ s.Rules Q (.kit a ())
  | .coin n => s.Rules Q (.coin n)
  | .commit a C v => s.Rules Q (.commit a (v.moves C a))
  | .complete l => s.Rules Q (.complete l)
  | .answer a c => Fit c ∧ s.masks a = none ∧ ∃ e, s.At a a e e.asked ∧ e.passed = none ∧ e.picks[e.asked]? = some (some c)
  | _ => True
def Admits (s : Seen₂ p) (N : Counts) (x : Ask p) : Prop := Rules s N.tries x ∧ s.calls + 1 < N.calls

/-! ## The rules under a fixed hash -/
/-- The replies and drawn values that can occur: the key, the table of `H₊`, and picks by `H` on shifts that agree with the table. -/
def Gives (s : Seen₂ p) (H : Bytes → Out) (k : Public) : (x : Ask p) → x.Reply → Drawn → Prop
  | .key, r, _ => r = none ∨ r = some k
  | .plus κ l i, y, _ => ∀ y' ∈ s.shifts (κ, l, i), y = y'
  | .complete l, κ, o => o.length = l.positions.length ∧ ∀ i x d, l.positions[i]? = some x → o[i]? = some d →
      d.2 = pickAt (p := p.toProfile) H k l.msg x.commit d.1 ∧ ∀ y' ∈ s.shifts (κ, l, i), d.1 = y'
  | _, _, _ => True
/-- Each call of the vault keeps the rules, under the function `H` and all replies that can occur. -/
def Keeps {α : Type} (Q : ℕ) (H : Bytes → Out) (k : Public) : Code p α → Seen₂ p → Prop
  | .ret _, _ => True
  | .draw _ f, s => ∀ b, Keeps Q H k (f b) s
  | .ask (.inl x) f, s => Keeps Q H k (f (H x)) s
  | .ask (.inr x) f, s => Rules s Q x ∧ ∀ r o, Gives s H k x r o → Keeps Q H k (f r) (noteBoth s x r o)
/-- The strong rules hold for the honest preparers. -/
def StrongUse : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary p α) H k, p.Ok → C ⊆ C' → #C' ≤ p.f →
  Keeps Q H k (around C C' Q A) {}

/-! ## The true vault as a signer of `Common/KeyOnly` -/
variable (N : Counts)
/-- The calls that open no attempt. The table of `H₊` is that of the record. -/
def plainAnswer (key : Key) (x : Ask p) (s : Seen₂ p × Vault p) : PMF (x.Reply × Seen₂ p × Vault p) :=
  (fun r => (r.1, noteBoth s.1 x r.1 [], r.2)) <$> Vault.answer key x { s.2 with shifts := s.1.shifts }
def ruledStep (key : Key) (x : Ask p) : Option (Seen₂ p × Vault p) → Prog (KeyOnly.Ask Plus) KeyOnly.Ask.Ans (x.Reply × Option (Seen₂ p × Vault p))
  | none => pure (x.refuse, none)
  | some s => if GoodKey key ∧ Admits s.1 N x then match x with
      | .complete l => let κ := s.2.coins l.coin
        if s.1.Guessed κ l then pure (κ, none) else
          (fun o => (κ, o.map fun o => (s.1.note (.complete l) κ o, s.2))) <$> openSteps key.1.2 l l.positions
      | x => (fun r => (r.1, some r.2)) <$> sample (plainAnswer key x s)
    else pure (x.refuse, none)
variable (p) in
abbrev ruled : Signer := { bare p with
  State := Option (Seen₂ p × Vault p), Side := Plus, key := ideal Stock.key, start := some ({}, {}), step := ruledStep N
  valid := fun s => ∃ t ∈ s, t.1.keyed }

/-! ## The same with no oracle, and with the summed image drawn first -/
variable (ball : Seed → Out)
/-- A vault with the answers `h`, where a complete list gets fresh values. -/
def vaultAnswer (A : Mat) (h : (x : Ask p) → Seen₂ p × Vault p → PMF (x.Reply × Seen₂ p × Vault p)) :
    (x : Ask p) → Seen₂ p × Vault p → PMF (x.Shown × Option (Seen₂ p × Vault p))
  | .complete l, s => let κ := s.2.coins l.coin
    if s.1.Guessed κ l then pure ((κ, []), none) else
      (fun w => ((κ, w.1), some (s.1.note (.complete l) κ w.2, s.2))) <$> openAll ball A l l.positions
  | x, s => (fun r => ((r.1, []), some r.2)) <$> h x s
def vaultWith (A : Mat) (h : (x : Ask p) → Seen₂ p × Vault p → PMF (x.Reply × Seen₂ p × Vault p)) :=
  guarded (fun (x : Ask p) (s : Seen₂ p × Vault p) => Admits s.1 N x) (fun x => (x.refuse, [])) (vaultAnswer ball A h)
/-- Commit draws both sums uniformly, then the summed noise on its coset in two steps, and fixes `μ`. -/
def flatAnswer (key : Key) : (x : Ask p) → Seen₂ p × Vault p → PMF (x.Reply × Seen₂ p × Vault p)
  | .commit a C split, s => do
    let v := split.moves C a; let t := s.2.attempts a
    let e ← unif (Vec 5 Fq); let Ω ← unif (Vec 6 Fq)
    let y ← given (v.rest p.row (← smoothed p.row v.offset t.x)) (image key.1.2 · = Ω)
    let r := (e, Ω - key.1.2.app e)
    pure (r, s.1.note (.commit a v) r, { s.2 with attempts := update s.2.attempts a { t with mask := modq y.1 - e } })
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
def StepThrough : Prop := ∀ (p : Profile) (τ τ' : Type) (h : (x : Use₂ p) → τ → PMF (x.Shown × τ)) (h' : (x : Use₂ p) → τ' → PMF (x.Shown × τ'))
  s s' (E : Prop × τ → Prop) (E' : Prop × τ' → Prop) Φ, Bounded ⟨_, h, s, E⟩ ⟨_, h', s', E'⟩ Φ →
  Bounded (R := Ask.Shown) ⟨_, through h, s, E⟩ ⟨_, through h', s', E'⟩ Φ
/-- The simulator for this form is that of the statement. -/
def StepSame : Prop := ∀ (p : Profile) ball (k : Public), Bounded (R := Ask.Shown (p := p)) ⟨_, through (blind ball k), {}, (·.1)⟩
  ⟨_, fun x s => fixed ball (simulate k x s), {}, (·.1)⟩ fun y => y
/-- The counts of calls around the adversary. -/
def StepCounts : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary p α) (h m : ℕ), A.Calls h m →
  Law.Calls Sum.isLeft (around C C' Q A) (h + 544 * m) ∧ Law.Calls (!Sum.isLeft ·) (around C C' Q A) (16 * m)
/-- The form meets its premises. -/
def FormOk : Prop := ∀ r m p', Fits r m p' → (form r m p').Ok

end MoulinTables.Two
