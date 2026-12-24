import MoulinCores.Witness.Engine.Signs.Games

/-! # Honest runs sign in the four games on the engine as specified

Each run goes from the messages of the set-up to a signature that the stock verifier accepts. No party is corrupt, the key comes from the ideal dealer of the
games, and the noise comes from the chains.

**Premises.** They are those of `Fits`. Beside the premises of the bounds they ask for room for one attempt and one test, a wide window, layouts that do not read
salts, strings from which each program reads back each message in full (strings of the specified length do not meet this), packed values that read as written,
coins that can miss the nodes, terms that fit and one run for each party. Pages alone must give each
value under a seed, which fits the form with Keccak only, and for each name of a set-up and all seeds the keys of pages must differ under some three names. In
the first kind the coordinator names a
tag key whose elements are zero, and on keys there are two or more holders.

**The last test.** A message counts as signed after the last Top, and beside random locks any response has a positive chance. So each claim also holds for each
fixed function in place of the oracles after the batches. But `H` and the key stay random, and the chance can come from either. Under a constant `H`, and under the
zero key, each short response verifies, so a guess also passes this test (`Signs/Guess`). These claims show that no guard blocks the run, and they do not tell a
right response from a guessed one. `Signs/Each` states the runs for each `H` and each key that fit.

**The coordinators.** Each batch holds one item. The calls of the coordinators are not counted, so they are not shown to keep to the counts that the bounds ask
of an adversary.

**The point.** One point shows each claim, so no rate follows. There `H` gives one value on all inputs, the chain keeps its digest, and the name of a request depends
on its program alone. The nonce, the masks, the dithers and all values of programs under seeds other than that of `C⁺` are zero, and the first parts of the noises
sum to zero, so the top is zero and the response is `c s₁`. In the first kind the tag keys are zero, and on keys also the blinds, screens and factors. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Finset Function Classical SeedEngine
open Frame.Supply (Port)
open SeedEngine.Setup.Setting (Hedging)
open SeedEngine.Specified (Dealing)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (K : F.Supply ∅ C') (X : F.Rules ∅ C')

/-- A game around the messages of a set-up has a positive chance, after each dealer and on each KEM whose bound `loss` on a failed set-up is under 1. The chance
can come from any draw that the game makes. -/
def Possible (τ : K.setup.Terms) (run : K.setup.H → K.setup.Id)
    (G : (B : Type) → (RB : B → Type) → Prog B RB Unit → Prog (K.Port B) (Port.Ans RB) Prop) : Prop :=
  (∀ D : Dealing K.setup, 0 < K.onDeal X D (G _ _ (dealing K D τ run))) ∧
  ∀ (W : K.setup.Wiring) (D : Hedging W), loss K D < 1 → 0 < K.onKem X D (G _ _ (relaying K D τ run))

/-- **In the game of `OnSpecified`.** -/
def InSecond : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') (c : p.Crew) write wrap lead back
  z N d a₀ τ run (ε : ℝ) (g : F.Dg) (msg : Bytes) o, Fits K X c write wrap lead back z N d a₀ τ run → F.tagged = false → F.rings.Ok ε →
  Possible K X τ run fun B RB pre => second signed d.draw N o (K.ports B RB) fun _ =>
    withMessage msg (coordinator K X c write wrap lead back a₀ pre run g msg)
/-- The oracles are random, or their function gives the tag key `χ` to all holders. -/
def Gives (χ : F.Weights) (o : Option ((z : Wire.First.Table F.rings) → z.Val)) : Prop := ∀ T ∈ o, T .tagKeys = fun _ => χ
/-- **In the game of `First.OnSpecified`.** -/
def InFirst : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C')
  (c : p.Crew) write wrap lead back z N d a₀ τ run (ε : ℝ) (χ : F.Weights) (g : F.Dg) (msg : Bytes) o, Fits K X c write wrap lead back z N d a₀ τ run →
  Run.First.Tagged panel X z.k → Wire.First.Ok F.rings panel ε → Run.First.Honest.Zero χ → Gives χ o →
  Possible K X τ run fun B RB pre => first panel signed d.draw N o (Run.First.Supplied.ports K B RB) fun _ =>
    withMessage msg (First.coordinator panel c K X write wrap lead back χ a₀ pre run g msg)
/-- **In the game of `OnKeys`,** for all labels, pieces, pads and digests. -/
def InSecondKeyed : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') (L : Run.Keyed.Later K) (c : p.Crew)
  write wrap lead back z N d a₀ τ run (ε : ℝ) (g : F.Dg) (msg : Bytes) o, Fits K X c write wrap lead back z N d a₀ τ run → F.tagged = false → F.rings.Ok ε →
  1 < p.N → Possible K X τ run fun _ _ pre => secondKeyed signed d.draw N o L fun _ =>
    withMessage msg (Keys.coordinator c K X write wrap lead back a₀ pre run g msg)
/-- **In the game of `First.OnKeys`,** for all labels, pads and digests. -/
def InFirstKeyed : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C')
  (L : Run.First.Keyed.Later K) (c : p.Crew) write wrap lead back z N d a₀ τ run (ε : ℝ) (χ : F.Weights) (g : F.Dg) (msg : Bytes) o,
  Fits K X c write wrap lead back z N d a₀ τ run → Run.First.Tagged panel X z.k → Wire.First.Ok F.rings panel ε → Run.First.Honest.Zero χ → Gives χ o →
  1 < p.N → Possible K X τ run fun _ _ pre => firstKeyed panel signed d.draw N o L fun _ =>
    withMessage msg (FirstKeys.coordinator panel c K X write wrap lead back χ a₀ pre run g msg)

theorem some_table {α : Type} (o : Option α) (a : α) : ∀ x ∈ o, x = o.getD a := by rintro x rfl; rfl
theorem Gives.table {χ : F.Weights} {o} (h : Gives χ o) : ∃ T : (z : Wire.First.Table F.rings) → z.Val, T .tagKeys = (fun _ => χ) ∧ ∀ T' ∈ o, T' = T := by
  cases o with
  | none => exact ⟨update (fun z => z.law.support_nonempty.some) .tagKeys fun _ => χ, update_self .., nofun⟩
  | some T => exact ⟨T, h T rfl, fun _ e => (Option.some.inj e).symm⟩
theorem inSecond_of (h : SignsSpecified) : InSecond := fun p F C' K X c write wrap lead back z N d a₀ τ run ε g msg o a b e =>
  have ho := some_table o fun z => z.law.support_nonempty.some
  let ⟨x, y⟩ := h p F C' K X c write wrap lead back z N d a₀ τ run ε g msg _ a b e
  ⟨fun D => (follows_second _ _ ho _ _).onDeal X (x D), fun W D l => (follows_second _ _ ho _ _).onKem X (y W D l)⟩
theorem inFirst_of (h : First.SignsSpecified) : InFirst := fun p F panel C' K X c write wrap lead back z N d a₀ τ run ε χ g msg _ a b e f t =>
  let ⟨T, hT, ho⟩ := t.table
  let ⟨x, y⟩ := h p F panel C' K X c write wrap lead back z N d a₀ τ run ε χ g msg T a b e f hT
  ⟨fun D => (follows_first _ _ _ ho _ _).onDeal X (x D), fun W D l => (follows_first _ _ _ ho _ _).onKem X (y W D l)⟩
theorem inSecondKeyed_of (h : Keys.SignsKeyed) : InSecondKeyed := fun p F C' K X L c write wrap lead back z N d a₀ τ run ε g msg o a b e f =>
  have ho := some_table o fun z => z.law.support_nonempty.some
  let ⟨x, y⟩ := h p F C' K X L c write wrap lead back z N d a₀ τ run ε g msg _ a b e f
  ⟨fun D => (follows_secondKeyed _ _ ho _ _ _).onDeal X (x D), fun W D l => (follows_secondKeyed _ _ ho _ _ _).onKem X (y W D l)⟩
theorem inFirstKeyed_of (h : FirstKeys.SignsKeyed) : InFirstKeyed := fun p F panel C' K X L c write wrap lead back z N d a₀ τ run ε χ g msg _ a b e f t i =>
  let ⟨T, hT, ho⟩ := t.table
  let ⟨x, y⟩ := h p F panel C' K X L c write wrap lead back z N d a₀ τ run ε χ g msg T a b e f hT i
  ⟨fun D => (follows_firstKeyed _ _ _ ho _ _ _).onDeal X (x D), fun W D l => (follows_firstKeyed _ _ _ ho _ _ _).onKem X (y W D l)⟩

end MoulinCores.Run.Signs
