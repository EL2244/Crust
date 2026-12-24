import KeyMoves.Proof.EngineOne

/-! # Frazil on messages beside the ideal moves: the games under a fixed key and a fixed hash, and the steps between them -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open SeedEngine.Setting (hiddenKeys)
open MoulinTables (KeyTest)
open scoped ENNReal
variable {T : Sorts} {D : Design T} (C : Picks T) {g : ℕ} (π : Plan D g) (Q : ℕ) (key : KeyOnly.Key) (H : Bytes → Out)
namespace Plan

/-- The game with the ideal world of the moves. -/
def gameIdeal (A : Public → π.Player (Bytes × Sig)) : P Prop := do
  let key ← sample (KeyOnly.ideal Stock.key)
  let ask := call (R := Two (fun _ : Bytes => Out) fun _ : Pos T => Val T)
  let (((msg, σ), signed), _) ← aside (fun _ => unif (Val T)) ((π.signers Q key (A key.pub)).serve (σ := (State T × Named T) × (ℕ → T.V)) (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr x, s => (keyed (ideal D C) x s).via fun z => ask (.inr z)) (({}, {}), 0))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ KeyTest key.2 ∧ ∀ w, msg ∉ signed w)
/-- The last test. -/
def win (a : Bytes × Sig) (signed : Serving D g → List Bytes) : Prop := acc H key.pub.pk a.1 a.2 ∧ ∀ w, a.1 ∉ signed w

/-! ## All oracles as one family -/
abbrev Z := Pos T ⊕ π.Own
abbrev ZV : π.Z → Type := Two (fun _ => Val T) (Own.Val π)
def ν : (z : π.Z) → PMF (π.ZV z) | .inl _ => unif (Val T) | .inr z => Team.Own.law _ z.2
abbrev O := Prog π.Z π.ZV
def atPos (z : Pos T) : π.O (Val T) := call (R := π.ZV) (.inl z)
def atOwn (w : Serving D g) (z : (π.at' w).Own) : π.O (Team.Own.Val _ z) := call (R := π.ZV) (.inr ⟨w, z⟩)
abbrev Moves (T : Sorts) := (State T × Named T) × (ℕ → T.V)
abbrev Call := (Bytes ⊕ Act T) ⊕ π.Order
abbrev Call.Reply : π.Call → Type := Two (Two (fun _ => Out) fun _ => KeyMoves.Reply T) fun x => (π.at' x.1.1).Reply x.1.2
/-- The working keys that have served once this call is made. -/
def Call.next (S : Set (Serving D g)) : π.Call → Set (Serving D g) | .inr ⟨⟨w, _⟩, some _⟩ => insert w S | _ => S
/-- Hash, moves and oracles below the honest code, where `rd` reads the table. -/
def low (rd : Pos T → π.O (Val T)) : (x : (Bytes ⊕ Act T) ⊕ π.Own) → Moves T → π.O (Two (Two (fun _ => Out) fun _ => Reply T) (Own.Val π) x × Moves T)
  | .inl (.inl z), s => pure (H z, s)
  | .inl (.inr x), s => (keyed (ideal D C) x s).via rd
  | .inr z, s => (·, s) <$> π.atOwn z.1 z.2
abbrev Left := ((w : Serving D g) → π.Held w) × Moves T × Set (Serving D g)
/-- The honest code on the ideal moves. The way to read the table may depend on the state before the call. -/
def left (rd : State T × Named T → Set (Serving D g) → Pos T → π.O (Val T)) (c : π.Call) (s : π.Left) : π.O (Call.Reply π c × π.Left) :=
  let S := Call.next π s.2.2 c
  (fun r => (r.1.1, r.1.2, r.2, S)) <$> (π.honest Q key c s.1).serve (π.low C H (rd s.2.1.1 S)) s.2.1
def onLeft (rd : State T × Named T → Set (Serving D g) → Pos T → π.O (Val T)) (A : π.Player (Bytes × Sig)) : π.O Prop :=
  (fun r => win key H r.1.1 fun w => (r.2.1 w).1.desk.book.signed) <$>
    (A.serve (π.gates Q (π.forms.of key.2) key.pub) {}).serve (π.left C Q key H rd) (π.first key.pub, (({}, {}), 0), ∅)
def plainly : State T × Named T → Set (Serving D g) → Pos T → π.O (Val T) := fun _ _ => π.atPos

/-- The labels whose values the game for one working key draws itself: hidden streams, all pieces `υ_U`, and pads of honest pairs, inside the set-up. -/
def Drawn (w : Serving D g) : (π.at' w).Mark → Prop
  | .engine u => u.key ∈ hiddenKeys (G := (π.at' w).G) {(π.at' w).C'} ∧ ∀ a, u.key = .inr (.inl a) → ∀ j ∈ a, j.val + 1 ∈ w.1.L
  | .round .. => True
  | .pad _ a => ¬ a.IsDiag ∧ ∀ j ∈ a, j ∉ (π.at' w).C ∧ j.val + 1 ∈ w.1.L
  | .probe _ => False
/-- The entry `v` with the values `x` for its label. -/
def mend (w : Serving D g) (m : (π.at' w).Mark) (x : m.Val) (v : Val T) : Val T := (v.1, (π.split w m).symm (x, (π.split w m v.2).2))
/-- An entry under such a label takes its values from the oracle of its working key. -/
def laid (z : State T × Named T) (S : Set (Serving D g)) (y : Pos T) : π.O (Val T) :=
  if h : ∃ c : (w : Serving D g) × (π.at' w).Mark, c.1 ∈ S ∧ π.Drawn c.1 c.2 ∧ y = π.cell z c.1 c.2 then do
    let v ← π.atPos y; let x ← π.atOwn h.choose.1 (.inr h.choose.2); pure (π.mend h.choose.1 h.choose.2 x v)
  else π.atPos y

/-! ## The front, over one system for each working key -/
abbrev Sys := (w : Serving D g) × (π.at' w).Ask
abbrev Sys.Reply (x : π.Sys) : Type := Team.Ask.Reply _ x.2
abbrev Mid := Prog (π.Sys ⊕ Pos T) (Two (Sys.Reply π) fun _ => Val T)
def sys (w : Serving D g) (x : (π.at' w).Move) : π.Mid ((π.at' w).Reply x) := call (R := Two (Sys.Reply π) fun _ => Val T) (.inl ⟨w, .inr x⟩)
def midPos (z : Pos T) : π.Mid (Val T) := call (R := Two (Sys.Reply π) fun _ => Val T) (.inr z)
/-- The upper digits of the sum of all least lifts, where the piece of `C⁺` makes the sum the key. -/
def carry (t : Team) (Δ : T.V) (ϱ : t.G.Sets → T.V) (e : MoulinTables.Run.Frame.Entry) : ℤ :=
  ((π.forms.lift Δ e + ∑ U, π.forms.lift (if U = t.C' then π.forms.of key.2 - Δ - ∑ X with X ≠ t.C', ϱ X else ϱ U) e : ℕ) -
    MoulinTables.Run.Frame.coefficient key e) / 2 ^ e.elim (fun _ => 17) fun _ => 16
/-- `Plan.serve`, with the upper digits in the call for the key. -/
def opening (z : State T × Named T) (w : Serving D g) (y : π.Loaded w) : π.Mid Unit := do
  let t := π.at' w; let d := (z.2.pieces (w.1.kid D g)).getD 0; let ϱ := fun U => d.2 (t.lines U); let at' := π.forms.share t d.1 ϱ
  let n : t.Named := y.2.elim (fun _ => ({ s₁ := fun i j => (at' j).s₁ i, gram := fun i j => (at' j).gram i }, fun l j => (at' j).ring l)) id
  let c : MoulinTables.Run.Frame.Entry → ℤ := y.2.elim (fun _ => π.carry key t d.1 ϱ) 0
  let _ ← π.sys w (.key (fun _ => n.1) fun o => o.elim (fun l j => if j = y.1 then c l.2 else 0) fun _ => n.2)
  let k : t.G.Answers ← gather (Classical.arbitrary _) (fun u => (fun v => (π.split w (.engine u) v.2).1) <$> π.midPos (π.cell z w (.engine u))) univ.toList
  π.sys w (.fix k.table)
/-- `Plan.front`, over the systems. -/
def frontAt : (x : π.Call) → Moves T × Set (Serving D g) → π.Mid (Call.Reply π x × Moves T × Set (Serving D g))
  | .inl (.inl z), s => pure (H z, s)
  | .inl (.inr x), s => do
    let r ← (keyed (ideal D C) x s.1).via π.midPos
    if h : ∃ c : (w : Serving D g) × (π.at' w).F.Dg × (π.at' w).G.Sets, r.1.isSome ∧ ∃ k, x = .look k (π.word c.1 (.round c.2.1 c.2.2)) ∧
        (π.cell r.2.1 c.1 (.round c.2.1 c.2.2)).1 = some k then
      let c := h.choose
      (fun υ : Option _ => (r.1.map fun y => (y.1.map (π.mend c.1 (.round c.2.1 c.2.2) (υ.getD 0 c.2.2)), y.2), r.2, s.2)) <$> π.sys c.1 (.read c.2.1)
    else pure (r.1, r.2, s.2)
  | .inr ⟨⟨w, x⟩, y⟩, s => do
    if w ∈ s.2 then pure () else y.elim (pure ()) (π.opening key s.1.1 w)
    (·, s.1, Call.next π s.2 (.inr ⟨⟨w, x⟩, y⟩)) <$> π.sys w x
/-- The adversary, the gates and the front, before the table is put aside. -/
def fronted {α : Type} (A : π.Player α) : π.Mid α := (·.1.1) <$> (A.serve (π.gates Q 0 key.pub) {}).serve (π.frontAt C key H) ((({}, {}), 0), ∅)
def outer {α : Type} (A : π.Player α) : Prog π.Sys (Sys.Reply π) α := aside (fun _ => unif (Val T)) (π.fronted C Q key H A)
abbrev Mails := (w : Serving D g) → (π.at' w).F.Home × (π.at' w).G.Real
/-- The systems on messages, on the one family of oracles. -/
def mails : (x : π.Sys ⊕ Pos T) → π.Mails → π.O (Two (Sys.Reply π) (fun _ => Val T) x × π.Mails)
  | .inl x, s => (fun r => (r.1, update s x.1 r.2)) <$> ((π.at' x.1).stepMail Q key H x.2 (s x.1)).via (π.atOwn x.1)
  | .inr z, s => (·, s) <$> π.atPos z
def onRight (A : π.Player (Bytes × Sig)) : π.O Prop :=
  (fun r => win key H r.1 fun w => (r.2 w).1.desk.book.signed) <$> (π.fronted C Q key H A).serve (π.mails Q key H) fun w => (π.at' w).firstMail
end Plan

/-! ## The steps -/
def ToIdealMoves : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) (A : Public → π.Player (Bytes × Sig)) e₁ e₂ e₃ (q₁ q₂ q₃ : ℕ),
  D.Ok e₁ e₂ e₃ → C.Ok D → (∀ pub, (A pub).Calls (fun | .inl (.inr x) => x.opensCoin | _ => false) q₁ ∧
    (A pub).Calls (fun | .inl (.inr x) => x.weighs | _ => false) q₂ ∧ (A pub).Calls (fun | .inl (.inr x) => x.tests | _ => false) q₃) →
  Pr (π.game C Q A) ≤ Pr (π.gameIdeal C Q A) + (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃)
def LeftNormal : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) (A : Public → π.Player (Bytes × Sig)) H,
  fixed (V := fun _ => Out) H (π.gameIdeal C Q A) True ≤ mean (KeyOnly.ideal Stock.key) fun key =>
    if KeyTest key.2 then lazy π.ν (π.onLeft C Q key H π.plainly (A key.pub)) (fun _ => none) True else 0
def LeftLaid : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) key H (A : π.Player (Bytes × Sig)) k most ε,
  Injective D.H → C.Ok D → π.Ok C k most ε →
  lazy π.ν (π.onLeft C Q key H π.plainly A) (fun _ => none) True ≤ lazy π.ν (π.onLeft C Q key H π.laid A) (fun _ => none) True
def LaidRight : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) key H (A : π.Player (Bytes × Sig)) k most ε (o : (z : π.Z) → π.ZV z),
  Injective D.H → C.Ok D → π.Ok C k most ε → KeyTest key.2 →
  fixed o (π.onLeft C Q key H π.laid A) True ≤ fixed o (π.onRight C Q key H A) True
def RightNormal : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) key H (A : π.Player (Bytes × Sig)),
  lazy π.ν (π.onRight C Q key H A) (fun _ => none) True ≤
    many (fun w => (π.at' w).envMail Q key H) (fun _ s => s.1.1.desk.book.signed) [] (π.outer C Q key H A) (Plan.win key H)
/-- The systems on ideal steps, with the gate on attempts, are the game on many working keys with its one cap. -/
def ToMany : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) (A : Public → π.Player (Bytes × Sig)) H,
  (mean (KeyOnly.ideal Stock.key) fun key => if KeyTest key.2 then
    many (fun w => (π.at' w).envIdeal Q key H) (fun _ s => s.1.2.1.signed) [] (π.outer C Q key H (A key.pub)) (Plan.win key H) else 0) ≤
  fixed (V := fun _ => Out) H (gameMany π.crew Q (π.reduction C Q A)) True
/-- The five counts of `MailCalls`, as marks. -/
def Team.mark (t : Team) : Fin 5 → t.Ask → Bool
  | 0 => Sum.isLeft
  | 1 => fun | .inr (.hash _) => true | _ => false
  | 2 => fun | .inr (.engine (.hash _)) => true | _ => false
  | 3 => fun | .inl _ | .inr (.hash _) | .inr (.engine (.hash _)) => false | _ => true
  | 4 => fun | .inr (.read _) | .inr (.start ..) | .inr (.collect ..) => true | _ => false
def OuterCalls : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (g : ℕ) (π : Plan D g) (Q : ℕ) key H (α : Type) (A : π.Player α) c (n : Finset _ → Prop),
  Plan.Capped A c → (∀ S S', S ⊆ S' → n S' → n S) → Names (·.getRight?.map (·.1)) n A ∅ →
  (∀ k w, (π.outer C Q key H A).Calls (fun x => x.1 = w ∧ (π.at' x.1).mark k x.2) (![0, (c w).wire, (c w).engine, 3 * (c w).moves, (c w).items] k)) ∧
    Names (fun x => some x.1) n (π.outer C Q key H A) ∅

end KeyMoves.OnEngine
