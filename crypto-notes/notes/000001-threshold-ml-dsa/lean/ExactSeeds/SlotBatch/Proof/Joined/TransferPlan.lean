import ExactSeeds.SlotBatch.Statement.Played
import ExactSeeds.SlotBatch.Proof.Joined.WholePlan
/-! # From the game with many keys to the whole game: the world on fixed streams, and the steps -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash asks give Real real)
open SeedEngine.Setup.Setting (Serves)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) {α : Type}
/-- A stream for each label of key generation, and for each label under each key. -/
abbrev Raw₀ := (u : S.E.Use) → Y.Raw₀ u
abbrev Raw₁ := (x : Y.keying.Other) → Y.keying.Out x
instance : Fintype (Raw₀ Y) := inferInstance
instance : Fintype (Raw₁ Y) := inferInstance
/-- A call under a key, on the streams `g`. -/
def stored {Q : Type} {R : Q → Type} (g : Raw₁ Y) (kid : S.Kid) (key : G.H → G.Wires) (x : kid.J.Calls) (w : S.Stores) :
    Prog Q R (kid.J.Answers x × S.Stores) := onStore Y H ∅ kid (fun _ l => pure (g ⟨kid, l⟩)) key x w
/-- The program with the parties on these streams, as an environment of the engine for key generation. -/
def played (g : Raw₁ Y) (B : S.Caller α) (φ : S.Test α) : Prog S.E.Call (Call.Ans S.E) Prop := do
  let (a, m, w) ← B.serve (host call ∅ (stored Y H g)) (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
  pure (φ a m fun kid => (w kid).1)
/-- The engine for key generation in query form on the streams `g`, and its state after the admissions. -/
def asked (g : Raw₀ Y) : (c : S.E.Call) → S.E.Real × Tab (Hash.Ans S.E) → PMF (Call.Ans S.E c × S.E.Real × Tab (Hash.Ans S.E)) :=
  under (ro (Hash.law S.E)) fun c s => (asks S.X c s).via (give fun p u => Y.read₀ p u (g u))
def opened (S : Suite Γ G) : S.E.Real × Tab (Hash.Ans S.E) :=
  ({ Real.first (Classical.arbitrary _) with known := some fun _ => Classical.arbitrary _ }, fun _ => none)
/-- The chance of the test on uniform streams. -/
def onRaw (B : S.Caller α) (φ : S.Test α) : ℝ≥0∞ := mean (unif (Raw₀ Y)) fun g₀ => mean (unif (Raw₁ Y)) fun g₁ =>
  mean (lawWith (asked Y g₀) (played Y H g₁ B φ) (opened S)) fun r => ind r.1

/-- After the set-up and the admissions the parties read uniform streams. -/
def ToRaw : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (k : ℕ) (τ : P.Terms) (run : P.H → P.Id)
    (c₀ : W.κ.CT) (α : Type) (B : S.Caller α) (φ : S.Test α), P.Ok → Whole.Given Y ∅ k 0 0 → T.fits τ → Set.InjOn run (P.holders τ) →
  (onRaw Y H B φ).toReal - Fintype.card P.Slot * W.κ.failure ≤ meanChance H ∅ Y T W τ run c₀ B φ

/-- The values that a program reads from the streams under a key. -/
def batchValues (g : Raw₁ Y) (kid : S.Kid) (p : kid.J.E.Program) : kid.J.E.Answers := fun u => Y.read₁ _ p u (g ⟨kid, .inl u⟩)
def runValues (g : Raw₁ Y) (kid : S.Kid) : (u : Use G) → u.Ans := fun u => Y.read₂ u (g ⟨kid, .inr u⟩)
/-- The ask that names known streams takes the tables `κ`. -/
def renamed {J : Setup Γ G} (κ : J.E.Table × G.Streams) : (x : J.Calls) → J.Calls
  | .inr (.fix ..) => .inr (.fix (fun _ => κ.1) κ.2 0)
  | x => x
def renamedAns {J : Setup Γ G} (κ : J.E.Table × G.Streams) : (x : J.Calls) → J.Answers (renamed κ x) → J.Answers x
  | .inl _, a => a
  | .inr (.fix ..), a | .inr (.draw ..), a | .inr (.start ..), a | .inr (.join ..), a | .inr (.round ..), a | .inr (.verdict ..), a
  | .inr (.fail ..), a | .inr (.approve ..), a | .inr (.run ..), a | .inr (.approved ..), a | .inr (.reply ..), a
  | .inr (.closeRun ..), a | .inr (.closeAttempt ..), a | .inr (.drop ..), a | .inr (.restart ..), a => a
/-- The world under a key from the hidden tables `hid` on. -/
def first {J : Setup Γ G} (hid : J.E.Table × G.Streams) : J.World := ((.start J, fun _ => none, Real.first hid.1, fun _ => none), hid.2)
/-- Under one key, the parties in query form on streams answer as the world on tables, if the streams give the values of the tables
that honest parties read. -/
def OneKey : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (k : ℕ), Whole.Given Y ∅ k 0 0 →
  ∀ (g : Raw₁ Y) (kid : S.Kid) (hid κ : kid.J.E.Table × G.Streams),
  (∀ x z, kid.J.X.parse x = some z → SeedEngine.Setting.Answers.table (batchValues Y g kid z.prog) = hid.1.mix κ.1) →
  Use.table (runValues Y g kid) = hid.2.mix ∅ κ.2 →
  ∃ Rel : Store kid → kid.J.World → Prop, Rel (Stores.start kid) (first hid) ∧ (∀ u v, Rel u v → u.1.party = v.1.1.party) ∧
    ∀ key x (w : S.Stores) v, Rel (w kid) v →
      Coupled (fun r r' => renamedAns κ x r.1 = r'.1 ∧ Rel (r'.2 kid) r.2 ∧ ∀ kid', kid' ≠ kid → r'.2 kid' = w kid') 1 0
        (Setup.World.answer H ∅ kid.pk key (renamed κ x) v) (LowerBounds.Exact.law (stored Y H g kid key x w))
/-- A chance that holds on all known streams holds on uniform streams. -/
def FromRaw : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (k : ℕ) (α : Type)
    (B : S.Caller α) (φ : S.Test α) (c : ℝ), Whole.Given Y ∅ k 0 0 → φ.Blind → (∀ κ₀ κ, c ≤ keysChance H ∅ (onKnown κ₀ κ B) φ) →
  c ≤ (onRaw Y H B φ).toReal

theorem transfers_of (h₁ : ToRaw) (h₂ : FromRaw) : Transfers := by
  intro H E Γ G S Y P T W k τ run c₀ α B φ c ok fk fb fr reads fit inj blind all
  obtain rfl := fk.matrix
  have g : Whole.Given Y ∅ k 0 0 := ⟨fk, fb, fr, reads⟩
  exact (sub_le_sub_right (h₂ H Γ G S Y k α B φ c g blind all) _).trans (h₁ H Γ G S Y P T W k τ run c₀ α B φ ok g fit inj)
end ExactSeeds.SlotBatch.Joined.Proof.Transfer
