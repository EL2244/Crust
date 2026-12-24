import MoulinUnaided.Statement.EngineWhole
/-! # The engine's network when the two sides of a pair hold different keys

The network of `EngineWhole`, where each stream names the party that reads it and its input before the hash. The adversary may *cut*
a side, which is a party with the handle of one of its keys, before that party reads under this handle. The party then reads a
random function of its own. The claim is that this gives the adversary nothing. A cut party tests a tag of its peer at the first
echo, and the test fails but for a guess. Before that echo it has sent a pad, tags and ciphertexts, which an adversary of
`EngineParts` replaces by fresh values. `Witness/EngineCut` plays the game with a cut and without one. All else is as `EngineWhole` lists it. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)

/-! ## Streams that name their reader -/
/-- An input before the hash: that of a tag or a ciphertext, or the pair and the view of a pad. -/
abbrev Plain (G : Setup) := Input G (Digest G) (Name G) ⊕ Party G × Party G × Digest G
def Plain.handle : Plain G → Handle G | .inl x => EngineWire.handle x | .inr (i, j, d) => (keyOf (nameOf d) i j, i, j)
def Suite.flat (Γ : Suite G) : Plain G → Input G Piece Piece ⊕ PadInput G
  | .inl x => .inl (Γ.hashed x) | .inr (i, j, d) => .inr (i, j, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked i j d).2)
/-- The party whose channel code calls the primitive. -/
def Prim.reader : Prim Γ → Option (Party G)
  | .tag _ i .. | .test _ _ i .. | .encrypt _ i .. | .receive _ i _ => some i | _ => none
abbrev Read (G : Setup) := Option (Party G) × Plain G
abbrev Wide.Ans (Γ : Suite G) := (Γ.Tag × Dealt) × Pad
namespace Named
/-- `zeroShare`, `padding`, `ground`, `carried` and `lines` with these streams. -/
abbrev Padding (F : Face G) (Γ : Suite G) := Prog ((Move F Γ ⊕ Small Γ) ⊕ Read G) (Two (Asking F Γ) fun _ => Wide.Ans Γ)
def pass (x : Move F Γ) : Padding F Γ x.Reply := .ask (.inl (.inl x)) .ret
def zeroShare (k : Named Γ) (i : Party G) (d : Digest G) : Padding F Γ Pad :=
  List.sum <$> ((d.1.old.erase i).sort (· ≤ ·)).mapM fun j => let x : Plain G := .inr (min i j, max i j, d)
    (fun y : Wide.Ans Γ => if i < j then y.2 else -y.2) <$>
      if j ∈ G.C then pure (Φ.F (k x.handle.1 i j) (Γ.flat x)) else .ask (.inr (i, x)) .ret
def padding : (x : Move F Γ ⊕ Small Γ) → Book Γ → Padding F Γ (Asking F Γ x × Book Γ)
  | .inl (.start j t), b => (fun r => (r, if r then { b with runs := b.runs ++ [(j, t)] } else b)) <$> pass (.start j t)
  | .inl (.begin c ns), b => (fun r => (r, r.elim b fun m => { b with ready := (c, ns, m.listed) :: b.ready })) <$> pass (.begin c ns)
  | .inl (.key n i j k), b => (·, { b with named := b.named.set n i j k }) <$> pass (.key n i j k)
  | .inl (.reply c r held sum tags), b => match b.runs[c]?, b.ready.lookup c with
    | some (i, t), some (ns, x) => if i ∈ t.old ∧ r.aux i = x ∧ #(t.old ∪ t.new) ≤ 256 then do
        let z ← zeroShare Φ b.named i (t, [bare { r with nonces := ns }])
        (·, { b with ready := b.ready.filter (·.1 ≠ c) }) <$> pass (.reply c r (cells z) sum tags)
      else (·, b) <$> pass (.reply c r held sum tags)
    | _, _ => (·, b) <$> pass (.reply c r held sum tags)
  | .inl (.base x), b => (·, b) <$> pass (.base x)
  | .inl (.pass c v tags), b => (·, b) <$> pass (.pass c v tags)
  | .inl (.G x), b => (·, b) <$> pass (.G x)
  | .inr y, b => .ask (.inl (.inr y)) fun r => .ret (r, b)
abbrev Lines (F : Face G) (Γ : Suite G) := Prog (Top F ⊕ Read G) (Two (Top.Reply F) fun _ => Wide.Ans Γ)
variable (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
def ground : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Held Γ → Lines F Γ (Asked F Γ x × Held Γ)
  | .inl (.inl x), z => (fun r => (r.1, r.2, z.2)) <$> (ofCoins (parties ρ s x z.1)).via fun y => .ask (.inl y) .ret
  | .inl (.inr (.toss x)), z => (fun r => (r.1.1, z.1, (z.2.1.1, r.1.2), r.2)) <$>
      (Tosses.steps _ _ true x z.2.1.2).serve (fun c t => sample (Parts.byParts c t)) z.2.2
  | .inl (.inr x), z => (fun r => (r.1, z.1, r.2, z.2.2)) <$>
      (primitives x z.2.1).via fun y => .ask (.inr (x.reader, .inl y.2)) fun r => .ret r.1
  | .inr y, z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> sample (Parts.byParts (.part y.1 y.2) z.2.2)
def carried : (x : (Move F Γ ⊕ Small Γ) ⊕ Read G) → Desk G × Held Γ → Lines F Γ (Two (Asking F Γ) (fun _ => Wide.Ans Γ) x × Desk G × Held Γ)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (ground ρ s) z.2
  | .inr y, z => .ask (.inr y) fun r => .ret (r, z)
def lines (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : Lines F Γ (Asking F Γ x × Whole Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (padding Φ x w.1).serve (carried ρ L s) w.2
/-- An adversary with further calls `X`, and the game that leaves these calls and all streams open. -/
abbrev Beside (F : Face G) (Γ : Suite G) (RX : X → Type) (α : Type) := F.I × Crs G → Prog ((Move F Γ ⊕ Small Γ) ⊕ X) (Two (Asking F Γ) RX) α
abbrev Open (Γ : Suite G) (RX : X → Type) := Prog (K.Z ⊕ X ⊕ Read G) (Two K.V (Two RX fun _ => Wide.Ans Γ))
def atop : (x : Top F ⊕ Read G) → K.σ → Open K Γ RX (Two (Top.Reply F) (fun _ => Wide.Ans Γ) x × K.σ)
  | .inl x, k => (K.around x k).via fun y => .ask (.inl y) .ret
  | .inr y, k => .ask (.inr (.inr y)) fun r => .ret (r, k)
def host : (x : (Move F Γ ⊕ Small Γ) ⊕ X) → Whole Γ × K.σ → Open K Γ RX (Two (Asking F Γ) RX x × Whole Γ × K.σ)
  | .inl x, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (lines Φ ρ L s x t.1).serve (atop K) t.2
  | .inr y, t => .ask (.inr (.inl y)) fun r => .ret (r, t)
def game (A : Beside F Γ RX α) : Open K Γ RX Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (host Φ ρ L s K) (.init, k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret
end Named
/-- **The names change nothing else.** With the reader dropped and the input hashed, a move runs as in `EngineWhole`, and each reader is one of
the two parties of its handle. -/
def Forgets : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) x (w : Whole Γ),
  ((Named.lines (F := F) Φ ρ L s x w).via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.2.handle, Γ.flat y.2)) .ret) =
    lines Φ ρ L s x w ∧ (Named.lines (F := F) Φ ρ L s x w).Calls (Sum.elim (fun _ => false) fun y => let h := y.2.handle
      decide ¬ (h.2.1 < h.2.2 ∧ (y.1 = some h.2.1 ∨ y.1 = some h.2.2))) 0

namespace Apart
/-! ## The game -/
/-- A set of sides. -/
abbrev Cut (G : Setup) := Party G → Handle G → Prop
abbrev Cutter (F : Face G) (Γ : Suite G) (α : Type) := Named.Beside F Γ (fun _ : Cut G => Unit) α
/-- The sides that are cut, those that have read, and whether a side was cut after it read. -/
structure Sides (G : Setup) where (cut read : Cut G) (late : Prop)
def Sides.init : Sides G := ⟨⊥, ⊥, False⟩
def marking {O : Type} {RO : O → Type} : (y : O ⊕ Cut G ⊕ Read G) → Sides G →
    Prog (O ⊕ Read G) (Two RO fun _ => Wide.Ans Γ) (Two RO (Two (fun _ => Unit) fun _ => Wide.Ans Γ) y × Sides G)
  | .inl y, T => .ask (.inl y) fun r => .ret (r, T)
  | .inr (.inl p), T => pure ((), ⟨T.cut ⊔ p, T.read, T.late ∨ ∃ i h, p i h ∧ T.read i h⟩)
  | .inr (.inr (i, x)), T => .ask (.inr (i.filter (T.cut · x.handle), x)) fun r =>
      .ret (r, { T with read := fun j h => T.read j h ∨ i = some j ∧ h = x.handle })
variable (ρ : Rules G) (L : Limits) (K : After F α)
/-- A side that is cut reads under its own name. The adversary wins only if each cut comes before the side reads. -/
def game (A : Cutter F Γ α) : Prog (K.Z ⊕ Read G) (Two K.V fun _ => Wide.Ans Γ) Prop :=
  (fun r => r.1 ∧ ¬ r.2.late) <$> (Named.game Φ ρ L K A).serve marking .init
def chance (A : Cutter F Γ α) : ℝ := (Env.random K.ν).Pr (aside (fun _ => unif _) (game Φ ρ L K A))

/-! ## The adversary with no cuts -/
/-- The sides that are cut, the party and task of each run, its nonces, and the runs that took their first reply. -/
structure Guard (G : Setup) where
  (cut : Cut G) (runs : List (Party G × Task G)) (nonces : ℕ → Option (Party G → ℕ ⊕ ℕ)) (moved : ℕ → Prop)
/-- In run `c`, the party is cut from these honest peers. -/
def Guard.alone (w : Guard G) (c : ℕ) (j : Party G) : Prop := ∃ y ∈ w.runs[c]?, ∃ ns ∈ w.nonces c,
  j ∈ (y.2.old ∪ y.2.new).erase y.1 \ G.C ∧ w.cut y.1 (keyOf (y.2, ns) y.1 j, min y.1 j, max y.1 j)
/-- Fresh values in place of those for the receivers in `T` from which the party is cut. -/
def afresh {Q Y : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (w : Guard G) (c : ℕ) (T : Task G → Finset (Party G)) (l : List Y) :
    Prog Q R (List Y) := ((w.runs[c]?.elim [] fun y => ((T y.2).erase y.1).sort (· ≤ ·)).zip l).mapM fun y =>
  if w.alone c y.1 then sample (unif Y) else pure y.2
abbrev Moves (F : Face G) (Γ : Suite G) := Prog (Move F Γ ⊕ Small Γ) (Asking F Γ)
def pass (x : Move F Γ) : Moves F Γ x.Reply := .ask (.inl x) .ret
/-- A cut party takes its first reply, with fresh tags and ciphertexts toward these peers, and no later one. -/
def guard : (x : (Move F Γ ⊕ Small Γ) ⊕ Cut G) → Guard G → Moves F Γ (Two (Asking F Γ) (fun _ => Unit) x × Guard G)
  | .inr p, w => pure ((), { w with cut := w.cut ⊔ p })
  | .inl (.inl (.start j t)), w => (fun r => (r, if r then { w with runs := w.runs ++ [(j, t)] } else w)) <$> pass (.start j t)
  | .inl (.inl (.begin c ns)), w => (fun r => (r, if r.isSome then { w with nonces := update w.nonces c ns } else w)) <$> pass (.begin c ns)
  | .inl (.inl (.reply c r held sum tags)), w => if ¬ ∃ j, w.alone c j then
      (fun m => (m, if m.isSome then { w with moved := fun k => w.moved k ∨ k = c } else w)) <$> pass (.reply c r held sum tags)
    else if w.moved c then pure (none, w) else do
      let some m ← pass (.reply c r held sum tags) | pure (none, w)
      let ts ← afresh w c (fun t => t.old ∪ t.new) m.tags; let ys ← afresh w c (·.new) m.sealed
      pure (some { m with tags := ts, sealed := ys }, { w with moved := fun k => w.moved k ∨ k = c })
  | .inl (.inl (.pass c v tags)), w => if ∃ j, w.alone c j then pure (none, w) else (·, w) <$> pass (.pass c v tags)
  | .inl (.inl (.base x)), w => (·, w) <$> pass (.base x)
  | .inl (.inl (.G x)), w => (·, w) <$> pass (.G x)
  | .inl (.inl (.key n i j k)), w => (·, w) <$> pass (.key n i j k)
  | .inl (.inr y), w => .ask (.inr y) fun r => .ret (r, w)
/-- The layer of pads, which draws their streams by side. -/
def padded : (x : (Move F Γ ⊕ Small Γ) ⊕ Cut G) → Book Γ × Cut G →
    Prog (((Move F Γ ⊕ Small Γ) ⊕ Cut G) ⊕ Read G) (Two (Two (Asking F Γ) fun _ => Unit) fun _ => Wide.Ans Γ)
      (Two (Asking F Γ) (fun _ => Unit) x × Book Γ × Cut G)
  | .inl x, b => (fun r => (r.1, r.2, b.2)) <$> (Named.padding Φ x b.1).via fun
      | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (y.1.filter (b.2 · y.2.handle), y.2)) .ret
  | .inr p, b => .ask (.inl (.inr p)) fun r => .ret (r, b.1, b.2 ⊔ p)
/-- **The adversary of `EngineParts`.** It runs `A` once, names the pads and guards the runs of cut parties. -/
def guarded (A : Cutter F Γ α) : Asker F Γ α := fun x => Prod.fst <$>
  (aside (fun _ => unif _) (Prod.fst <$> (A x).serve (padded Φ) (.init, ⊥))).serve guard ⟨⊥, [], fun _ => none, fun _ => False⟩

/-! ## Claims -/
/-- The adversary hands `n` messages to honest parties and makes `q` calls of `G` of both kinds at most. Cuts are not counted. -/
structure Asks (A : Cutter F Γ α) (n q : ℕ) : Prop where
  messages : ∀ x, (A x).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) n
  hashes : ∀ x, (A x).Calls (· matches .inl (.inl (.G _)) | .inl (.inr _)) q
  tosses : n ≤ G.R
/-- **An adversary that cuts sides gives one in the engine's network**, at one more guess of a tag for each test. -/
def Compiles : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits)
  (A : Cutter K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Asks A n q → let P := K.after ρ.lay
  chance Φ ρ L P A ≤ (Engine.Shared.game (naming L G) ρ P).chance (compileParts L (guarded Φ A)) + guesses Γ n q +
    256 * n / Fintype.card Γ.Tag
/-- **That adversary makes the same moves or fewer**, for each mark that does not read the pad. -/
def SameMoves : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (A : Cutter F Γ α) (o : Move F Γ ⊕ Small Γ → Bool) m,
  (∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))) →
  (∀ x, (A x).Calls (Sum.elim o fun _ => false) m) → ∀ x, (guarded Φ A x).Calls o m
end Apart
end MoulinUnaided.EngineWire
