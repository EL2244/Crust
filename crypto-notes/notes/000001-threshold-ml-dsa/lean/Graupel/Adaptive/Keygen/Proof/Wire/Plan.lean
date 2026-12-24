import Graupel.Adaptive.Keygen.Statement.Wired
import Graupel.Adaptive.Keygen.Proof.Plays.Sum
import Graupel.Keygen.Links.Proof.Both
import Graupel.Keygen.Links.Proof.Plan
/-! # Rounds 23 to 32 on real messages under adaptive corruption: the plan

For each party h there are two games between the real one and the layer. In the first, the parties run over three parts: the
oracles, the commitment of h with G, and the secret streams, of which some take values that are drawn before the run. In the
second, the parties hold their true secrets and run over the tables and the key store of the layer. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Graupel.Keygen.Whole (Held Names Stream Point Draw follows handed honest lead)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Lines Coins Peer Hosting less guesses)
open Graupel.Release (Entry)
open MoulinUnaided (Bits shareBits)
open scoped ENNReal
variable (Λ : Tools) (T N : ℕ) (h : Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count)

/-! ## The game over three parts -/
/-- The values that are drawn before the run. -/
inductive Class | masks | errors | coin (i : Party) | dealt (j : Party) | hidden (p : Party × Party) | named (p : Party × Party)
  deriving Fintype
abbrev Class.Value : Class → Type | masks | errors | coin _ => Coins | dealt _ | hidden _ | named _ => Lines
instance : (n : Class) → Fintype n.Value | .masks | .errors | .coin _ | .dealt _ | .hidden _ | .named _ => inferInstance
instance : (n : Class) → Nonempty n.Value | .masks | .errors | .coin _ | .dealt _ | .hidden _ | .named _ => inferInstance
abbrev Early := (n : Class) → n.Value
abbrev Read := Keygen.Links.Plant.Call (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)) Class.Value
abbrev Piece := Ask ⊕ Keygen.Links.Vows.Call Digest Party Digest Bits ⊕ Read Λ
abbrev Piece.Ans : Piece Λ → Type := Two Ask.Ans <| Two (Keygen.Links.Vows.Call.Ans Digest) fun c => Tools.Secret.Ans Λ c.x
abbrev Pieces := Prog (Piece Λ) (Piece.Ans Λ)
variable {Λ}
def vowing (x : Keygen.Links.Vows.Call Digest Party Digest Bits) : Pieces Λ (x.Ans Digest) := .ask (.inr (.inl x)) .ret
def readAt (x : Read Λ) : Pieces Λ (Tools.Secret.Ans Λ x.x) := .ask (.inr (.inr x)) .ret
def plain : (z : Cell Λ) → Pieces Λ z.Ans
  | .inl z => .ask (.inl z) .ret | .inr (.inl x) => vowing (.G x) | .inr (.inr z) => readAt ⟨z, none⟩
/-- The class of the stored key of a pair, where the parties of B had fallen at the first store. -/
def kind (B : Finset Party) (p : Party × Party) : (n : Class) × (n.Value ≃ Lines) :=
  if p.1 ∈ B ∨ p.2 ∈ B then ⟨.named p, .refl _⟩ else ⟨.hidden p, .refl _⟩
def cell (w : Store Λ) (i j : Party) (x : Keygen.Links.Input Λ.Name Λ.Hist) : Λ.Paired Λ.Name Λ.Hist := ((w.1.names i j, min i j, max i j), x)
/-- The real store, with the classes named and the commitment of h made by its part. -/
def laying (C B : Finset Party) (x : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ) (w : Store Λ) :
    Pieces Λ (Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ) x × Store Λ) :=
  let real (x) := running N plain C (call (R := Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ)) x) w
  match x with
  | .inr (.point i j s d) => if i = h ∧ s ∧ j ∉ C ∧ j ∉ w.2 i then
      (·.2.1, w) <$> readAt ⟨.inl (cell w i j (i, j, .point d.1 d)), some ⟨.dealt j, .refl _⟩⟩ else real (.inr (.point i j s d))
  | .inr (.encrypt i j d y) => if i = h ∧ j ∉ C ∧ j ∉ w.2 i then
      (y + ·.2.1, w) <$> readAt ⟨.inl (cell w i j (i, j, .encrypt d.1 d)), some ⟨.dealt j, less y⟩⟩ else real (.inr (.encrypt i j d y))
  | .inr (.masks i s) => (·.1, w) <$> readAt ⟨.inr (.masks s i), if i = h then some ⟨.masks, .refl _⟩ else none⟩
  | .inr (.errors i d) => (·.2.1, w) <$> readAt ⟨.inr (.errors d.1 i d), if i = h then some ⟨.errors, .refl _⟩ else none⟩
  | .inr (.coinKey i d y) => (·.2.2.2, w) <$> readAt ⟨.inr (.coinKey i d y), some ⟨.coin i, .refl _⟩⟩
  | .inr (.stored i j s) =>
      (·.2.2, w) <$> readAt ⟨.inl (turned (w.2 i) (cell w i j (min i j, max i j, .stored s))), some (kind B (min i j, max i j))⟩
  | .inr (.vow i d y) => if i ≠ h then real (.inr (.vow i d y)) else do
      let u ← real (.inr (.pad i 31 d 0)); (·, u.2) <$> vowing (.vow (Λ.sid d.1) i (some (shareBits (y + u.1).2.2.2)))
  | .inr (.reveal i) => if i ≠ h then real (.inr (.reveal i)) else (·, w) <$> vowing (.reveal i 0)
  | x => real x
/-- The class of a look at the cell of a stored key, after the first store. -/
def lookAt (B : Option (Finset Party)) (s : Party → Seat Λ) (w : Store Λ) : (z : Secret Λ) → Read Λ
  | .inl z => ⟨.inl z, B.bind fun B => if ∃ i ∈ honest N B, ∃ j, Peer N i j ∧
      z = turned (w.2 i) (cell w i j (min i j, max i j, .stored (s i).hist.1)) then some (kind B (z.2.1, z.2.2.1)) else none⟩
  | .inr z => ⟨.inr z, none⟩
def onPieces {α : Type} (p : Keygen.Code α) : Pieces Λ α := p.via fun z => call (R := Piece.Ans Λ) (.inl z)
variable (Λ) (whole : Bool)
/-- The state of the real game, with the set of parties that had fallen at the first store. -/
abbrev Laid := Option (Finset Party) × Stage Λ T N F
/-- The real answers over the parts. A fall of h is refused. -/
def laid : (x : Call Λ T N F ⊕ Names) → Laid Λ T N F → Pieces Λ (Tamper.Named (Call.Ans Λ T N F) Names x × Laid Λ T N F)
  | .inr σ, (B, b, s, w, g, l) => if b then pure ((), B, b, s, w, g, l) else do
      let d ← sample Keygen.Whole.Drawn.law
      if ¬ whole then pure ((), B, true, update s h { s h with held := handed N (others N h) σ d.whole h, round := 22 }, w, g, l) else
      let u ← sample (unif (Party → Held)); let C := fallen T N F g
      pure ((), B, true, fun i => { s i with held := handed N C (mixed C σ u) d.whole i, round := 22 }, w, g, l)
  | .inl (.move x), (B, b, s, w, u) => if Open Λ T N F s x then (fun r => (r.1, B, b, s, w, r.2)) <$> onPieces (signing T N F x u)
      else pure (refusal T N F x, B, b, s, w, u)
  | .inl (.stream z), u => (·, u) <$> call (Sum.inl (Sum.inr z))
  | .inl (.hash x), u => (·, u) <$> vowing (.G x)
  | .inl (.order i o), (B, b, s, w, g, l) => let C := fallen T N F g
      if i ∉ honest N C then pure (none, B, b, s, w, g, l) else (fun y => (y.1.1, if y.1.2.1.isSome then some (B.getD C) else B, b,
        update s i y.1.2.2, y.2, y.1.2.1.elim g fun p => ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩, l)) <$>
        ((s i).step T N loads o).serve (laying N h C (B.getD C)) w
  | .inl (.fall i), (B, b, s, w, u) => if N ≤ i.val ∨ i = h then pure (none, B, b, s, w, u) else
      (fun r => (r.1.map (s i, ·), B, b, s, w, r.2)) <$> onPieces (signing T N F (.corrupt i) u)
  | .inl (.look (.inl z)), (B, b, s, w, g, l) => if Shown (fallen T N F g) (.inl z) then
      (fun y => (some y, B, b, s, w, g, l)) <$> readAt (lookAt N B s w (.inl z)) else pure (none, B, b, s, w, g, l)
  | .inl (.look (.inr z)), (B, b, s, w, g, l) => if Shown (fallen T N F g) (.inr z) then
      (fun y => (some y, B, b, s, w, g, l)) <$> readAt ⟨.inr z, none⟩ else pure (none, B, b, s, w, g, l)
  | .inl (.seat j x), (B, b, s, w, g, l) => pure ((), B, b, seated N h whole (fallen T N F g) s j x, w, g, l)
def laidRun (A : Adversary Λ T N F) : Pieces Λ Prop := do
  let r ← (A ()).serve (laid Λ T N h loads F whole) (none, false, Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅), first T N F, [])
  onPieces (verdict Λ T N h F c r.1 r.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2)
variable {Λ} in
/-- The chance to win beside the parts. -/
def parts {σ : Type} (vows : Bool) (reads : Hosting (fun x : Read Λ => Tools.Secret.Ans Λ x.x) σ) (u : σ) (p : Pieces Λ Prop) : ℝ≥0∞ :=
  win (Keygen.Links.both (ro dist) (Keygen.Links.both (Keygen.Links.Vows.host vows) reads)) p (fun _ => none, (fun _ => none, fun _ => none), u)

/-! ## The game over the tables of the layer -/
abbrev Mid := Desk Λ × Config (scheme F T N) × List Entry
def onOver {α : Type} (p : Keygen.Code α) : Over Λ Ask.Ans α := p.via fun z => call (R := Two Ask.Ans (Note.Ans Λ)) (.inl z)
/-- The parties hold their true secrets, and P holds the true values of the hidden cells. -/
def middle (e : Spare) (P : Stand) : (x : Call Λ T N F ⊕ Names) → Mid Λ T N F →
    Over Λ Ask.Ans (Tamper.Named (Call.Ans Λ T N F) Names x × Mid Λ T N F)
  | .inr σ, (k, u) => if k.named then pure ((), k, u) else do
      let d ← sample Keygen.Whole.Drawn.law
      if ¬ whole then pure ((), { k with named := true, seats := update k.seats h { k.seats h with
        held := handed N (others N h) σ d.whole h, round := 22 } }, u) else
      let y ← sample (unif (Party → Held))
      pure ((), { k with named := true, seats := fun i => { k.seats i with
        held := handed N k.fallen (mixed k.fallen σ y) d.whole i, round := 22 } }, u)
  | .inl (.move x), (k, u) => if Open Λ T N F k.seats x then (fun r => (r.1, k, r.2)) <$> onOver Λ (signing T N F x u)
      else pure (refusal T N F x, k, u)
  | .inl (.stream z), u => (·, u) <$> call (Sum.inl (Sum.inr z))
  | .inl (.hash x), u => (·, u) <$> note (.read (.inl x))
  | .inl (.order i o), (k, g, l) => if i ∉ honest N k.fallen then pure (none, k, g, l) else do
      let a := k.seats i; let r ← k.step T N h loads e call P i a o; let k' := r.2.2; let b := k'.seats i
      match r.1, r.2.1 with
      | some m, some p => do
        let g' : Config (scheme F T N) := ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩
        if k.handle.isSome then pure (some m, k', g', l) else
          (fun _ => (some m, { k' with handle := p.handle }, g', l)) <$> k.keys N h e call
      | some m, none => if i ≠ h then pure (some m, k', g, l) else do
        let x ← if a.round = 30 then searched N h b else pure k'.commits
        if a.round = 30 then opening h b (a.view.check a.held + k'.vault.pad)
        pure (some m, { k' with commits := x, dealt := k'.dealt || b.round = 24 }, g, l)
      | none, _ => pure (none, k', g, l)
  | .inl (.fall j), (k, u) => if N ≤ j.val ∨ j = h then pure (none, k, u) else
      onOver Λ (signing T N F (.corrupt j) u) >>= fun r => r.1.elim (pure (none, k, r.2)) fun y => do
        k.shows T N h e j (k.vault.given j) y.1.secrets.share
          (if (k.seats j).round = 32 then y.1.secrets.keys else fun i => P.keys (min j i, max j i))
        pure (some (k.seats j, y), { k with fallen := insert j k.fallen }, r.2)
  | .inl (.look z), (k, u) => if Shown k.fallen z then (fun y => (some y, k, u)) <$> note (.read (.inr z)) else pure (none, k, u)
  | .inl (.seat j x), (k, u) => pure ((), { k with seats := seated N h whole k.fallen k.seats j x }, u)
variable {Λ} in
/-- The oracles and the tables as one host. -/
def tables : Hosting (Two Ask.Ans (Note.Ans Λ)) (Answers × Notes Λ) :=
  Keygen.Links.both (ro dist) fun x t => (lawWith (ro dist) (noting Λ x t : Keygen.Code _) fun _ => none).map Prod.fst
def midRun (e : Spare) (P : Stand) (A : Adversary Λ T N F) : Over Λ Ask.Ans Prop := do
  let r ← (A ()).serve (middle Λ T N h loads F whole e P) (.start Λ, first T N F, [])
  onOver Λ (verdict Λ T N h F c r.1 r.2.1.seats r.2.2.1 r.2.2.2)
/-- The values of the classes, from those of the layer, the true values, and the unread parts a and b of the coins of h. -/
def values (e : Spare) (P : Stand) (a b : Coins) : Early
  | .masks => (P.masks, a.2) | .errors => (b.1, P.errors, b.2.2)
  | .coin i => ((e.coins i).1, (e.coins i).2.1, (e.coins i).2.2.1, P.keys (i, i))
  | .dealt j => ((e.dealt j).1, if j ∈ follows T N h then P.streams j else e.sealed j, (e.dealt j).2.2)
  | .hidden p => ((e.hidden p).1, (e.hidden p).2.1, if p.1 = p.2 then (e.hidden p).2.2 else P.keys p)
  | .named p => e.named p
def Stand.law : PMF Stand := do pure ⟨true, ← unif _, ← unif _, ← unif _, ← unif _, none⟩
def Stand.draw (P : Stand) : Draw := { Keygen.Links.masks P.masks with e := Keygen.Links.errors P.errors }

/-! ## The layer over the game with one party -/
/-- The run of the layer, from the draws of P. -/
def simRun (e : Spare) (P : Stand) (A : Adversary Λ T N F) : Keygen.Code Prop := do
  let r ← (((A ()).serve (serving Λ T N h loads F e whole) (.start Λ)).serve (fun
    | .inl x, t => (·, t) <$> call x
    | .inr x, t => noting Λ x t) (fun _ => none : Notes Λ)).serve ((solo T N h F c).ideal N (others N h))
      (false, Plays.lonely T N F P.draw P.streams P.keys)
  (solo T N h F c).last (kept N h r.1.1.2.fallen r.1.1.1) r.2.2

/-! ## The steps -/
def Each (p : ∀ Λ T N (_ : Party) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) (_ : Bool), Adversary Λ T N F → Prop) :
    Prop := ∀ Λ T N h loads E F c whole A, Plays.Fit T N h → p Λ T N h loads E F c whole A
/-- A win lies in the cell of the least party that never falls. -/
def Lays : Prop := ∀ Λ T N loads (E : Evaluator) (F : Primitives E) c (A : Adversary Λ T N F), 1 ≤ T → T ≤ N → N ≤ 128 →
  .ofReal (forge Λ T N loads F c A) ≤
    ∑ h : Party with h.val < T, parts true Keygen.Links.Plant.real (fun _ => none) (laidRun Λ T N h loads F c true A)
/-- The same for the protocol of one cell. -/
def LaysAlone : Prop := Each fun Λ T N h loads _ F c _ A => .ofReal ((cellHost Λ T N h loads F c).chance N (others N h) A) ≤
  parts true Keygen.Links.Plant.real (fun _ => none) (laidRun Λ T N h loads F c false A)
/-- The commitment of h becomes ideal, and values are drawn before the run. -/
def Plants : Prop := Each fun Λ T N h loads _ F c whole A => ∀ qH q M, Counted Λ T N F A qH q M →
  parts true Keygen.Links.Plant.real (fun _ => none) (laidRun Λ T N h loads F c whole A) ≤ mean (unif Early) (fun v =>
    parts false (Keygen.Links.Plant.planted v) (fun _ => none, fun _ => False) (laidRun Λ T N h loads F c whole A)) + 2 * (q + 256 * M) ^ 2 / 2 ^ 512
/-- The hidden cells stay unread, and echoes and openings hold but for a guess. -/
def Guards : Prop := Each fun Λ T N h loads _ F c whole A => ∀ qH q M e P a b, Counted Λ T N F A qH q M → P.keep → P.point = none →
  parts false (Keygen.Links.Plant.planted (values T N h e P a b)) (fun _ => none, fun _ => False) (laidRun Λ T N h loads F c whole A) ≤
    win tables (midRun Λ T N h loads F c whole e P A) (fun _ => none, fun _ => none) + (128 * M / 2 ^ 256 + (q + 256 * M) ^ 2 / 2 ^ 512)
/-- The layer hides the secrets of h in the game with one party. -/
def Masks : Prop := Each fun Λ T N h loads _ F c whole A => ∀ e P, P.keep → P.point = none →
  win tables (midRun Λ T N h loads F c whole e P A) (fun _ => none, fun _ => none) ≤ win (ro dist) (simRun Λ T N h loads F c whole e P A) fun _ => none
/-- The drawn values have the right laws. -/
def Starts : Prop := (∀ T N h (φ : Early → ℝ≥0∞), mean (unif Early) φ = mean Spare.law fun e => mean Stand.law fun P =>
    mean (unif Coins) fun a => mean (unif Coins) fun b => φ (values T N h e P a b)) ∧
  Each fun Λ T N h loads _ F c whole A => (mean Spare.law fun e => mean Stand.law fun P => win (ro dist) (simRun Λ T N h loads F c whole e P A) fun _ => none) =
    .ofReal ((solo T N h F c).chance N (others N h) (wired Λ T N h loads F c whole A))
end Graupel.Adaptive.Keygen.Wire
