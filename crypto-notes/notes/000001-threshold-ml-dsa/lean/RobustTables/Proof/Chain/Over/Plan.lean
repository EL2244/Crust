import RobustTables.Proof.Chain.Over.Defs

/-! # Batches with the run on own points: the steps -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type}

section
variable (X : Rules F C C') (N : ℕ) (code : F.Dg → Bytes) (g : Fns Y E) (sd : Side R C σ) (u : σ) (P : KeyShown → Player E R (Bytes × Sig))
/-- The chances of a win under fixed oracles. -/
def worthL : ℝ≥0∞ := mean (ideal Stock.key) fun key => mean (maskedKey key.2) fun w => mean (unif (F.Dg → Finset p.Party → F.Rounds)) fun υ =>
  mean (unif (F.Dg → F.Sources × F.Values)) fun t => chanceL g key (actL X N code g sd key υ) t u (P w)
def worthR : ℝ≥0∞ := mean (ideal Stock.key) fun key => mean (maskedKey key.2) fun w => chanceR g key (actR X N code g sd key) u (P w)
end

/-- **It suffices to compare the games under fixed oracles,** for each host of the oracles and tools of the run. -/
def Fixed : Prop := Chain.Always fun {p F Y C C'} E R _ _ X code N _ => ∀ (ν : Shares → PMF Pair) (P : KeyShown → Player E R (Bytes × Sig)),
  (∀ (g : Fns Y E) (σ : Type) (sd : Side R C σ) (u : σ), Shared g → mean (unif (Place F → Fin 256 → Short)) (fun ρ => worthL X N code (g.lay ρ) sd u P) ≤
    mean (unif (Place F → CoinKeys F.R × KitKeys F.R)) fun τ => worthR X N code (g.keyed τ) sd u P) →
  (E.ideal X.profile matching (lately X N code ν P) True).toReal ≤ Pr (shownGame C' N ν fun w => translate X code (P w))
/-- **The right side has its short form:** the layout changes no slot, and an honest party is cleared on what it has sent. -/
def Formed : Prop := Chain.Always fun {_ _ Y C _} E R _ _ X code N _ => ∀ (g : Fns Y E) (σ : Type) (sd : Side R C σ) (u : σ) (key : Key) (P : Player E R (Bytes × Sig)),
  chanceR g key (formBy code g sd key (right X N g key)) u P ≤ chanceR g key (actR X N code g sd key) u P
/-- **The secrets of items and the streams of the copy may be drawn first.** -/
def First : Prop := Chain.Always fun {_ F Y C _} E R _ _ X code N _ => ∀ (g : Fns Y E) (σ : Type) (sd : Side R C σ) (u : σ) (key : Key) (P : Player E R (Bytes × Sig)),
  mean (unif (Drawn F)) (fun ω => chanceR g key (formBy code g sd key (ahead X N g key false ω)) u P) ≤ chanceR g key (formBy code g sd key (right X N g key)) u P
/-- **The drawn pieces may enter the known streams at once.** -/
def Entered : Prop := Chain.Always fun {_ F Y C _} E R _ _ X code N _ => ∀ (g : Fns Y E) (σ : Type) (sd : Side R C σ) (u : σ) (key : Key) (ω : Drawn F)
  (P : Player E R (Bytes × Sig)),
  chanceR g key (formBy code g sd key (ahead X N g key true ω)) u P ≤ chanceR g key (formBy code g sd key (ahead X N g key false ω)) u P
/-- **What a move of the batches keeps on the left side.** -/
def KeepsL : Prop := Chain.Always fun {_ _ Y _ _} E _ _ _ X _ N _ => ∀ (g : Fns Y E) key c υ ω (x : Batch.Turn Y E) (l : Left Y E) (r : Right Y E), Rides x →
  Rel X g key c υ ω l r → ∀ a ∈ (left X N g key υ x l).support, (l.1.fixed.isSome → a.2.1.fixed = l.1.fixed) ∧ (Under l.1 → Under a.2.1) ∧
    (∀ b j, j ∈ a.2.1.takers b → j ∈ l.1.takers b ∨ a.2.1.front.stage j b = .ready) ∧
    ∀ rid B, l.2.2.records rid = some B → ∃ B₁, a.2.2.2.records rid = some B₁ ∧ B₁.x = B.x ∧ (B.first ≠ none → B₁.first = B.first)
/-- **What a move of the batches keeps on the right side.** -/
def KeepsR : Prop := Chain.Always fun {_ _ Y _ _} E _ _ _ X _ N _ => ∀ (g : Fns Y E) key c υ ω (x : Batch.Turn Y E) (l : Left Y E) (r : Right Y E), Rides x →
  Rel X g key c υ ω l r → ∀ a ∈ (ahead X N g key true ω x r).support, a.2.2.1.told = telling r.2.1 r.2.1.told x a.1 ∧ (Staged r.2.1 → Staged a.2.2.1) ∧
    (∀ y, r.2.1.names y ≠ none → a.2.2.1.names y ≠ none) ∧
    ((∀ j m rid o, r.1.home.runs j m = some (rid, o) → Ends r.1.func j m rid) → ∀ j m rid o, a.2.1.home.runs j m = some (rid, o) → Ends a.2.1.func j m rid)
/-- **Own points give the messages and entries that values and named points give.** -/
def Grounds : Prop := Chain.Always fun {_ _ Y C C'} E R _ _ X _ _ _ => ∀ (g : Fns Y E) key c υ ω (l : Left Y E) (r : Right Y E) j b (k : R.Known)
  (o : R.Offer × R.Masks) (u : R.Sight) (D : Cut), Rel X g key c υ ω l r → Runs l.1 j b → Cuts (Y := Y) X l.2.2 D → D b ≠ none →
  let G := ground C' key k o (readPieces l.1 j (piecesOf C' g.hidden l.1 b)) (readPoints l.1 j) j
  let G' : R.Ground := ⟨(trueUnder key r.2.2.2).less Y.firm D, k, offerOn l.1 ((D b).getD ∅) o.1, o.2, fun a => (unnamed r.2.1 D).at' (some (.attempt a))⟩
  u.sending C {j} G b j = u.sending C C'.1 G' b j ∧ entering C' u G b j = u.entering C G' b j C'
/-- **A reply is false on the streams of the functionality if and only if it is false on the vault.** -/
def Replies : Prop := Chain.Always fun {_ _ Y _ _} E _ _ _ X _ _ _ => ∀ (g : Fns Y E) key c υ ω (l : Left Y E) (r : Right Y E) j b e,
  Rel X g key c υ ω l r → (Wrong g key l.1 l.2.2 j b e ↔ ∃ a ∈ Y.firm.attempts b, .attempt a ∈ l.1.has j ∧ e a ≠ (r.2.2.2.nonces a).reply)

/-- A family of moves on which the two sides agree. -/
def AgreesOn (S : ∀ {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
    [Fintype F.R.Slot] [Fintype F.R.R₁], Act E R → Prop) : Prop :=
  Chain.Always fun {_ _ Y C _} E R _ _ X code N _ => ∀ (g : Fns Y E) (σ : Type) (sd : Side R C σ) key c υ ω (x : Act E R), Shared g → S x →
    Agrees X N code g sd key c υ ω x
def OnBatch : Prop := AgreesOn fun | .batch _ | .told .. => True | _ => False
def OnOffer : Prop := AgreesOn fun | .run (.ask _) | .run (.fix _) | .run (.offer ..) | .run (.start ..) => True | _ => False
def OnReply : Prop := AgreesOn fun | .run (.reply ..) | .run (.root ..) => True | _ => False
def OnList : Prop := AgreesOn fun | .run (.list ..) => True | _ => False

end RobustTables.Chain.Onto
