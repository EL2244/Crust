import LargeTables.Witness.Honest.Plan
import LargeTables.Witness.Honest.Beside

/-! # Honest runs at one point: the engine behind any ports, and the parts -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open MoulinTables (Name Shares KeyTest Admitted)
open MoulinCores (Valid commitment)
variable {p : Profile} {F : Frame p}

def kindOf : F.Order → Fin 4 | .first => 0 | .second .. => 1 | .attempts .. => 2 | .kits .. => 3
abbrev Memory (F : Frame p) := p.Party → F.Dg → F.setting.Outs
section
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type}
/-- A batch on the ports alone, with zero private values. -/
def plain (E : Ports F Q A Z β B) (K : Clerk F Z β B) (o : F.Order) (n : ℕ) :
    Prog Q A ((p.Party → Option F.Dg) × (p.Party → Option (F.Dg × β)) × F.Dg) := do
  let σ : p.Party → Option F.Dg ← every E.draw
  let a : p.Party → Option (F.Dg × β) ← every fun j => E.start j (o, fun l => (σ l).getD (Classical.arbitrary _)) 0
  pure (σ, a, ← (K.mid o n a).via E.pass)
/-- An engine at one point of its oracle. The aid for each kind of batch, such as its hidden streams, is chosen at the start. A state has the number of salts
that all have drawn, the kinds that have run, the store and the memory. -/
structure World (X : F.Rules) (C' : Finset p.Party) (E : Ports F Q A Z β B) (K : Clerk F Z β B) (allowed : Fin 4 → Prop) where
  (τ Aid : Type)
  h : (z : Q) → τ → PMF (A z × τ)
  some : Aid
  first : (Fin 4 → Aid) → τ
  last : Fin 4 → F.Dg
  St : (Fin 4 → Aid) → τ → ℕ → Finset (Fin 4) → F.setting.Store → Memory F → Prop
  init : ∀ aid, ∃ r ∈ (lawWith h (K.init.via E.pass) (first aid)).support, St aid r.2 0 ∅ (fun _ _ => none) fun _ _ _ _ => none
  store : ∀ aid u n D t mem e y, St aid u n D t mem → ∃ r ∈ (lawWith h (E.store e y) u).support, St aid r.2 n D (Store.put t .short e y) mem
  batch : ∀ o P w D t mem, X.program o = Option.some P → allowed (kindOf o) → kindOf o ∉ D → Given P t mem → Starts P t mem 0 w →
    ∃ a, ∀ aid u n, aid (kindOf o) = a → St aid u n D t mem → ∃ r ∈ (lawWith h (plain E K o (n + 1)) u).support,
      let out := P.outs C' (P.run w P.depth) 0
      (∀ j, (r.1.1 j).isSome ∧ (r.1.2.1 j).isSome) ∧ r.1.2.2 = last (kindOf o) ∧
      St aid r.2 (n + 1) (insert (kindOf o) D) t (fun j => update (mem j) (last (kindOf o)) (out j)) ∧
      ∀ j, lawWith h (E.result j (n + 1)) r.2 = PMF.pure (Option.some (last (kindOf o), out j), r.2)

variable (H : Bytes → Out) (g : (z : Wire.Table F.rings) → z.Val) (k : (z : F.Table) → z.Val)
/-- The code with fixed functions in place of the oracles beside the engine. -/
def plainOn {α : Type} (m : F.Code Q A α) : Prog Q A α :=
  m.via fun | .inl (.inl (.inl z)) => call z | .inl (.inl (.inr z)) => pure (H z) | .inl (.inr z) => pure (k z) | .inr z => pure (g z)
/-- One move, on the memory of the holders and the state of the engine. -/
def stepOn (C' : Finset p.Party) (N : ℕ) (E : Ports F Q A Z β B) {τ : Type} (h : (z : Q) → τ → PMF (A z × τ)) (dealer : Bool) (key : KeyOnly.Key) (ν : Shares → PMF Pair) :
    (x : Bytes ⊕ F.Turn Z) → F.Home × τ → PMF (Two (fun _ => Out) (Turn.Reply β B) x × F.Home × τ) :=
  under h fun x s => plainOn H g k (match x with
    | .inl z => (·, s) <$> Frame.hashed z
    | .inr x => turn ∅ C' N E (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s)
end
/-- All holders hold the key under the name kid, after n salts, and no item. -/
structure Keyed (C' : Finset p.Party) (key : KeyOnly.Key) (kid : Option F.Dg) (n : ℕ) (s : F.Home) (t : F.setting.Store) (mem : Memory F) : Prop where
  desk : s.desk = { book := { made := Set.univ, key := some key.pub }, mine := fun j => { key := Wire.keyPoints C' key.2 (fun _ => {}) j } }
  stage : (∀ j, s.stage j = .stored kid ∧ s.salts j = n) ∧ ¬ s.split
  wires : ∀ e j, let v : ℤ := Sum.elim key.2.1 key.2.2 e
    match kid with
    | none => t .short e = some (F.short.fill univ C' (fun _ => v) 0)
    | some g => mem j g .long (.equal e) = some (univ, F.long.fill univ C' (fun _ => (v + 4 : ℤ)) 0 j)
/-- A short key that passes its test. -/
def Fine (key : KeyOnly.Key) : Prop := size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2

/-- Beside the host h for no corrupt holder runs a host for the engine with C. A call for a holder in C leaves it, and each other call has the same reply. -/
def Twin {G : Setting} (C C' : Finset G.H) (X : G.Profile) {τ : Type} (h : (z : G.Call) → τ → PMF (Call.Ans G z × τ)) (u : τ) : Prop :=
  ∃ (h' : (z : G.Call) → τ → PMF (Call.Ans G z × τ)) (Rel : τ → τ → Prop), Rel u u ∧
    (∀ c a b, (∀ k, c = .fix k → k = fun _ => ⟨0, 0, 0, 0, 0, 0⟩) → Rel a b → ∀ y ∈ (h c a).support, (∃ i ∈ target c, i ∈ C) ∧ Rel y.2 b ∨
      ¬ (∃ i ∈ target c, i ∈ C) ∧ ∃ b', (y.1, b') ∈ (h' c b).support ∧ Rel y.2 b') ∧
    ∀ (m : Prog G.Call (Call.Ans G) Prop) u', (True, u') ∈ (lawWith h' m u).support → 0 < (real C C' X).Pr m
/-- The real engine is such a world. The batches of items end on the digest with the number 0, and the first batch on another one than all later batches. -/
def PartReal : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C' : Finset p.Party) fix, Setup F X ∅ C' → F.Sized → Mended X fix →
  ∃ W : World X C' F.mailPorts (mailClerk X C' fix) fun _ => True, (∀ i ≠ 0, W.last i ≠ W.last 0) ∧
    ((∀ i, 2 ≤ i → (Fintype.equivFin F.Dg (W.last i)).val = 0) ∧ ∀ C aid, Twin C C' X.profile W.h (W.first aid)) ∧
    ∀ aid (m : Prog F.setting.Call (Call.Ans _) Prop) u, (True, u) ∈ (lawWith W.h m (W.first aid)).support → 0 < (real ∅ C' X.profile).Pr m
/-- So is its functionality, for the two batches of key generation. -/
def PartRuns : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C' : Finset p.Party), Setup F X ∅ C' → F.Sized →
  ∃ W : World X C' F.runPorts (runClerk F) (· < 2), W.last 1 ≠ W.last 0 ∧
    ∀ aid (m : Prog F.setting.Both (Both.Ans _) Prop) u, (True, u) ∈ (lawWith W.h m (W.first aid)).support → 0 < (func ∅ C' X.profile).Pr m
/-- Key generation can end with any fine key, under any functions for the oracles. -/
def PartKey : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C' : Finset p.Party) (Q Z β : Type) (A : Q → Type) (B : Z → Type) (E : Ports F Q A Z β B)
  (K : Clerk F Z β B) allowed (W : World X C' E K allowed) (N : ℕ) H g k ν (key : KeyOnly.Key), Setup F X ∅ C' → allowed 0 → allowed 1 → W.last 1 ≠ W.last 0 → Fine key →
  ∃ a₀ a₁ mem, ∀ aid u, aid 0 = a₀ → aid 1 = a₁ → W.St aid u 0 ∅ (fun _ _ => none) (fun _ _ _ _ => none) →
    ∃ r ∈ (lawWith (stepOn H g k C' N E W.h false key ν) (keyOn K) ({}, u)).support, r.1 = (W.last 0, key.pub) ∧
      Keyed C' key (some (W.last 0)) 2 r.2.1 (fun _ _ => none) mem ∧ W.St aid r.2.2 2 {0, 1} (fun _ _ => none) mem
/-- From a key at all holders, two batches, Commit and one list can end in a valid signature. -/
def PartSign : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C' S : Finset p.Party) (Q Z β : Type) (A : Q → Type) (B : Z → Type) (E : Ports F Q A Z β B)
  (K : Clerk F Z β B) (W : World X C' E K fun _ => True) (N r : ℕ) H (key : KeyOnly.Key) (msg : Bytes) (h : 1 < F.most) ν, Setup F X ∅ C' → Gives ν → #S = p.T → 1 ≤ N →
  p.rank = Moulin.ranked → MoulinTables.digitError r p.T₂ ≤ 40000 → Fine key → Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) →
  (∀ i, 2 ≤ i → (Fintype.equivFin F.Dg (W.last i)).val = 0) → ∃ g : (z : Wire.Table F.rings) → z.Val, ((∀ l, g (.pads l) = 0) ∧ ∀ v i j y, g (.mac v i j y) = 0) ∧ ∀ k dealer kid n D t mem, (2 ∉ D ∧ 3 ∉ D) → (∀ x ∈ kid, ∀ i, 2 ≤ i → W.last i ≠ x) →
  (∃ s, Keyed C' key kid n s t mem) → ∃ a₂ a₃, ∀ aid s u, aid 2 = a₂ → aid 3 = a₃ → Keyed C' key kid n s t mem → W.St aid u n D t mem →
    ∃ z ∈ (lawWith (stepOn H g k C' N E W.h dealer key ν) (do
        let (x, _) ← batchOn K (.attempts kid 2) (n + 1); let (x', _) ← batchOn K (.kits kid 2) (n + 2)
        (closing F.rings r S key.pub msg (F.name x ⟨0, by omega⟩) (F.name x' ⟨0, by omega⟩)).via (movedOn β B)) (s, u)).support,
      ∃ y ∈ z.1, Valid H key.pub.pk msg y ∧ msg ∈ z.2.1.desk.book.signed ∧ z.2.1.desk.book.key = some key.pub ∧ ¬ z.2.1.split ∧ ∀ j, z.2.1.salts j = n + 2 ∧ z.2.1.stage j = .stored kid

end LargeTables.Witness.Honest
