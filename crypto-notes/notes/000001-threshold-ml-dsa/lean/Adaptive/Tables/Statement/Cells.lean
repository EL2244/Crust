import Adaptive.Tables.Statement.Weak
/-! # Weak tests over cells of encapsulations

A cell is a set of encapsulations to one receiver that count as exposed together. There is one reduction for each cell,
against one key with one challenge for each member, under one bit. So the advantages are summed over cells in place of
encapsulations. The other terms are those of WOne and WBoth, since a cell of r members holds a string with chance
r ν/|K|, and the sizes of the cells add up to n. This is Theorem K1 of proofs/adaptive-quantum-kem.md, for
inputs that are not named.

The price of a cell is that one exposure opens it whole. The table game here is that of Adaptive.Tables against the player
that asks for the rest of each cell (COpens), so later steps of a proof must count all members as exposed. A design that
discloses single secrets takes cells of one member. The game many is an assumption of its own. CHybrid pays for it by one
IND-CCA advantage for each member, and then cells gain nothing on WOne and WBoth. The search term counts all n and is a floor.
With 2^16 cells of 2^23 members, d = 2^32, J = 7, q = h = 2^128, ν = 1, |K| = 2^256 and p₀ = 0 it is 2^-52.7 for one side.
A tight bound on many then gains 5.1 bits at an advantage of 2^-94 for one challenge, and 18.1 bits at 2^-80.
Limits: those of Adaptive/Tables/Statement.lean (fixed hashes in the KEM, all keys drawn at the start, no price for
tests and tables) and the conditions in the comment on WOne. Named inputs are in Statement/CellsNamed.lean. -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Function
variable {K G α : Type} {RG : G → Type} {M : Box K}
namespace Box

structure Cells (M : Box K) where
  Γ : Type
  [finΓ : Fintype Γ]
  (cell : M.E → Γ) (home : Γ → M.B)
  dest_cell : ∀ e, M.dest e = home (cell e)
attribute [instance] Cells.finΓ
namespace Cells
variable (C : M.Cells)
/-- The encapsulations of a cell. -/
abbrev In (γ : C.Γ) : Type := {e // C.cell e = γ}
/-- The state in which each cell with an exposed member is exposed. -/
def whole (s : M.State) : M.State := { s with seen := {e | ∃ e' ∈ s.seen, C.cell e' = C.cell e} }
/-- The values f on the cell γ, and g elsewhere. -/
def patch {β : Type} (γ : C.Γ) (f : C.In γ → β) (g : M.E → β) (e : M.E) : β := if h : C.cell e = γ then f ⟨e, h⟩ else g e
/-- The challenges stand at the cell and at its receiver. All else is made from the coins z. -/
def plant (γ : C.Γ) (i : M.EK × (C.In γ → M.CT) × (C.In γ → K)) (z : M.Coins) : M.State :=
  let s := M.deal (update (fun b => (M.gen (z.1 b)).1) (C.home γ) i.1) z
  { s with pub := (s.pub.1, C.patch γ i.2.1 s.pub.2), key := C.patch γ i.2.2 s.key }
/-- The calls that hold a secret of a cell with no exposed member, and the calls that expose the cell γ. -/
def covered (s : M.State) (c : M.Call G) : Prop := hiddenCall (C.whole s) c
def exposes (γ : C.Γ) (_ : M.State) (c : M.Call G) : Prop := (∃ e, C.cell e = γ ∧ c = .sender e) ∨ c = .receiver (C.home γ)
/-- A secret of the cell equals another secret. -/
def Clashes (γ : C.Γ) (s : M.State) : Prop := ∃ e, C.cell e = γ ∧ ∃ e' ≠ e, s.key e' = s.key e
/-- Asks for the coins of each encapsulation in a list, and drops them. -/
def askAll : List M.E → Prog (M.Call G) (Call.Reply M RG) Unit
  | [] => .ret ()
  | e :: l => .ask (.sender e) fun _ => askAll l
/-- A call of sender first asks for the whole cell. Other calls pass. -/
def fill : (c : M.Call G) → Prog (M.Call G) (Call.Reply M RG) (c.Reply M RG)
  | .sender e => (askAll (Finset.univ.filter (C.cell · = C.cell e)).toList).bind fun _ => call (Call.sender e)
  | c => call c
/-- The player that runs A and opens the whole cell at each exposure. The further coins do not reach A. -/
def opening (A : M.Player RG α) : M.Player RG α :=
  ⟨A.S, A.start, fun i => (A.tree i).serve (fun c (_ : Unit) => (·, ()) <$> C.fill c) (fun a _ => .ret a) ()⟩
variable [Fintype K] [Nonempty K] (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X)
/-- The reduction for the cell γ at pass w, in the game whose points pt gives on whole cells. -/
def solver (A : M.Player RG α) (γ : C.Γ) (cl : Bool) (w : ℝ) :
    Attacker (M.EK × (C.In γ → M.CT) × (C.In γ → K)) ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X)
      (Two (Two RG fun _ => Option K) fun _ => M.Y) (Option (Set (M.Call G) × M.State)) :=
  ⟨A.S, A.start, fun i => .draw (unif M.Coins) fun z => let s := C.plant γ i z
    if C.Clashes γ s then .ret (some (∅, s)) else if ¬ Distinct s.pub then .ret none else
    Weak.wreport (host (fun s => pt (C.whole s)) (fun b c s => if b = C.home γ then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      cl C.covered (C.exposes γ) w (A.tree s.pub) s⟩
/-- The reduction accepts. -/
def wins (γ : C.Γ) : Option (Set (M.Call G) × M.State) → Prop
  | none => False
  | some (X, s) => C.Clashes γ s ∨ ∃ c ∈ X, ∃ e, C.cell e = γ ∧ (C.whole s).Holds e c
end Cells
variable [Fintype K] [Nonempty K]
/-- IND-CCA with one key and a family ι of challenges under one bit: the chance that D accepts, with the encapsulated keys
or with uniform ones. D may decapsulate each ciphertext other than the challenges. -/
def many (M : Box K) (ι : Type) [Fintype ι] (E : Env G RG)
    (D : M.EK × (ι → M.CT) × (ι → K) → Prog (G ⊕ M.CT) (Two RG fun _ => Option K) Prop) (real : Bool) : ℝ :=
  E.Pr (.draw (unif M.Sd) fun sd => .draw (unif (ι → M.Cn)) fun cn => .draw (unif (ι → K)) fun u =>
    let c i := M.enc (M.gen sd).1 (cn i)
    (D ((M.gen sd).1, fun i => (c i).1, fun i => if real then (c i).2 else u i)).via fun
      | .inl y => call y
      | .inr y => if ∃ i, y = (c i).1 then pure none else pure (some (M.dec (M.gen sd).2 y)))
/-- The hybrid for the challenge j. It makes the other challenges itself, with uniform keys before j and encapsulated keys
after j, and passes each call of D on by at most one call. -/
def step (M : Box K) {ι : Type} [Fintype ι] (D : M.EK × (ι → M.CT) × (ι → K) → Prog (G ⊕ M.CT) (Two RG fun _ => Option K) Prop)
    (j : ι) (i : M.EK × M.CT × K) : Prog (G ⊕ M.CT) (Two RG fun _ => Option K) Prop :=
  .draw (unif (ι → M.Cn)) fun cn => .draw (unif (ι → K)) fun u =>
    let c l := M.enc i.1 (cn l); let ct := update (fun l => (c l).1) j i.2.1
    (D (i.1, ct, fun l => if l = j then i.2.2 else if Fintype.equivFin ι l < Fintype.equivFin ι j then u l else (c l).2)).via fun
      | .inl y => call (Sum.inl y)
      | .inr y => if ∃ l, y = ct l then pure none else call (Sum.inr y)
/-- The same hybrid as a quantum program on the registers of B, which holds private oracles. -/
def stepQ {ι Z β : Type} {V : Z → Type} [Fintype ι]
    (B : Attacker (M.EK × (ι → M.CT) × (ι → K)) ((G ⊕ M.CT) ⊕ Z) (Two (Two RG fun _ => Option K) V) β) (j : ι) :
    Attacker (M.EK × M.CT × K) ((G ⊕ M.CT) ⊕ Z) (Two (Two RG fun _ => Option K) V) β :=
  ⟨B.S, B.start, fun i => .draw (unif (ι → M.Cn)) fun cn => .draw (unif (ι → K)) fun u =>
    let c l := M.enc i.1 (cn l); let ct := update (fun l => (c l).1) j i.2.1
    (B.tree (i.1, ct, fun l => if l = j then i.2.2 else if Fintype.equivFin ι l < Fintype.equivFin ι j then u l else (c l).2)).serve
      (fun x (_ : Unit) => (·, ()) <$> match x with
        | .inl (.inl y) => call (Sum.inl (Sum.inl y))
        | .inl (.inr y) => if ∃ l, y = ct l then pure none else call (Sum.inl (Sum.inr y))
        | .inr z => call (Sum.inr z)) (fun a _ => .ret a) ()⟩
namespace Cells
variable (C : M.Cells) (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (E : Env G RG) (A : M.Player RG α)
/-- The chance that the reduction accepts, its advantage, and bounds on the sums over cells as in Walks and AtCalls. -/
def accepts (γ : C.Γ) (cl : Bool) (w : ℝ) (real : Bool) : ℝ := M.many (C.In γ) E
  (fun i => C.wins γ <$> aside (fun _ => unif M.Y) ((C.solver pt A γ cl w).shadow i)) real
def advantage (γ : C.Γ) (cl : Bool) (w : ℝ) : ℝ := C.accepts pt E A γ cl w true - C.accepts pt E A γ cl w false
def Walks (s : ℝ) (J : ℕ) (B : ℝ) : Prop := Passes s J fun y => ∑ γ, C.advantage pt E A γ false (Real.tanh y) ≤ B
def AtCalls (B : ℝ) : Prop := ∑ γ, C.advantage pt E A γ true 1 ≤ B
end Cells
end Box
open Box

/-- The reductions have the player's slots and layers, one call for each query, and at most one call for each classical
call. -/
def CCounts : Prop := Box.Each fun M _ A a q d _ => ∀ (C : M.Cells) pt γ cl w, 0 ≤ w → w ≤ 1 →
  (C.solver pt A γ cl w).Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) · 1) q d 0 ∧
  ∀ N, (∀ i, Law.Calls (fun _ => true) (A.tree i).skel N) → ∀ i, Law.Calls (fun _ => true) ((C.solver pt A γ cl w).tree i).skel N
/-- One side, as in WOne, against the table game on whole cells, by J + 2 reductions for each cell. -/
def COne : Prop := Box.Each fun {K _ α _ _ _} M E A _ q d h => ∀ (C : M.Cells) (s : ℝ) (J : ℕ) (B : ℝ) P, 0 < s →
  C.Walks symbols E A s J B → C.AtCalls symbols E A B →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := M.ν / Fintype.card K; let B' := B + n * (n - 1) / Fintype.card K
  let p₀ := Weak.event (game (fun s => (C.whole s).entry) α) E () A C.covered (fun _ _ => False) 0 P
  chance State.point E A P ≤ (√p₀ + reach s J d B' (n * q * μ)) ^ 2 + B' + n * (√(h * μ) + 2 * √(d * q * μ)) ^ 2 +
    n * M.fails + M.twins
/-- Both sides, as in WBoth, against the table game on whole cells, by 2 J + 3 reductions for each cell. -/
def CBoth : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ (C : M.Cells) (s : ℝ) (J : ℕ) (B : ℝ) P, 0 < s →
  C.Walks symbols E A s J B → C.Walks State.entry E A s J B → C.AtCalls State.entry E A B →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := M.ν / Fintype.card K; let B' := B + n * (n - 1) / Fintype.card K
  let x := reach s J d B' (n * q * μ); let ε := B' + n * h * μ + n * M.fails + M.twins
  let p := chance State.point E A P; let p' := chance (fun s => (C.whole s).entry) E A P
  √p ≤ √(p' + ε) + 2 * x ∧ √p' ≤ √(p + ε) + 2 * x ∧ |p - p'| ≤ 2 * x + ε
/-- The advantage with many challenges is the sum of the IND-CCA advantages of the hybrids, one for each challenge. Around a
quantum program B a hybrid is stepQ, with the slots and layers of B and at most its classical calls. A draw of the event,
as in the reading families of the named form, moves outside the hybrid. -/
def CHybrid : Prop := ∀ (K G : Type) (RG : G → Type) [Fintype K] [Nonempty K] (M : Box K) (ι : Type) [Fintype ι] (E : Env G RG),
  ((∀ D, M.many ι E D true - M.many ι E D false = ∑ j, (M.kem G RG).cca E (M.step D j)) ∧
    ∀ (γ : Type) (p : PMF γ) (D : γ → _ → Prog _ _ Prop) (j : ι),
    (M.kem G RG).cca E (M.step (fun i => .draw p fun m => D m i) j) = (M.kem G RG).cca E fun i => .draw p fun m => M.step (D m) j i) ∧
  ∀ (Z β : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (P : β → Prop)
    (B : Attacker (M.EK × (ι → M.CT) × (ι → K)) ((G ⊕ M.CT) ⊕ Z) (Two (Two RG fun _ => Option K) V) β) j,
    (∀ i, M.step (fun i => P <$> aside ν (B.shadow i)) j i = P <$> aside ν ((stepQ B j).shadow i)) ∧
    (∀ (a : G → Bool) q d, let o := Sum.elim (Sum.elim a fun _ => false) fun _ => true
      B.Meets (fun _ => false) (Law.Plain o · 1) q d 0 → (stepQ B j).Meets (fun _ => false) (Law.Plain o · 1) q d 0) ∧
    ∀ N, (∀ i, Law.Calls (fun _ => true) (B.tree i).skel N) → ∀ i, Law.Calls (fun _ => true) ((stepQ B j).tree i).skel N
/-- The table game on whole cells is the table game against the player that opens whole cells, with tests and without.
That player has the same q, d and h, and the same chance in the real game. -/
def COpens : Prop := Box.Each fun M E A a q d h => ∀ (C : M.Cells) P,
  chance (fun s => (C.whole s).entry) E A P = chance State.entry E (C.opening A) P ∧
  chance State.point E A P = chance State.point E (C.opening A) P ∧ (C.opening A).Meets strings (Law.Plain (queried a) · 1) q d h ∧
  ∀ w, Weak.event (game (fun s => (C.whole s).entry) _) E () A C.covered (fun _ _ => False) w P =
    Weak.event (game State.entry _) E () (C.opening A) hiddenCall (fun _ _ => False) w P
def CClaim : Prop := CCounts ∧ COne ∧ CBoth ∧ CHybrid ∧ COpens
end Adaptive.Tables
