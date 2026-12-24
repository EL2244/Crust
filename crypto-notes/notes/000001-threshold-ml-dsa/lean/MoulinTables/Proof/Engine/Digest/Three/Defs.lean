import MoulinTables.Proof.Engine.Digest.Ground
import MoulinTables.Proof.Engine.Layer.World
import MoulinTables.Statement.Engine.Digested

/-! # Digests in three rounds: the oracles, and one program for both games -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Common.Prog Forest
open _root_.MoulinTables.Run.Frame Digests Digest
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α β : Type}

variable (L) in
/-- The oracles of the game on layers. -/
abbrev Cells := (L.Ask ⊕ Bytes) ⊕ Table F.R
variable (L) in
abbrev Cells.Ans : Cells L → Type := Two (Two Layers.Ask.Ans fun _ => Out) Table.Val
variable (L) in
def cells : (z : Cells L) → PMF (Cells.Ans L z) := Layer.both (Layer.both L.law fun _ => unif Out) Table.law
/-- The inputs of the oracle for shifts. -/
abbrev Shift (p : Profile) := Toss × Listing p × ℕ
/-- The labels of honest calls, their forests, their class and their places. -/
@[reducible] def Named : Use L → Type
  | .body _ => View p × p.Party × Chain F.R | .lock .. => View p | .shift .. => Listing p | .pad _ false _ => Listing p | .pad _ true _ => View p
def wood : (u : Use L) → Named u → Forest F.Tag
  | .body _, y => (F.ofView y.1).both (ofChain y.1 y.2.1 y.2.2) | .lock .., v => F.ofView v | .shift .., l => F.ofList l
  | .pad _ false _, l => F.ofList l | .pad _ true _, v => F.ofView v
def Good : (u : Use L) → Named u → Prop
  | .body _, y => Linked y.1 y.2.2 | .lock .., v => Small v | .shift .., l => l.positions.length ≤ 16
  | .pad _ false _, l => l.positions.length ≤ 16 | .pad _ true _, v => Small v
@[reducible] def place : (u : Use L) → Named u → Cells L ⊕ Shift p
  | .body i, y => .inl (.inr (.hash (.body y.1 i y.2.1 y.2.2))) | .lock i j k, v => .inl (.inr (.hash (.lock v i j k))) | .shift κ i, l => .inr (κ, l, i)
  | .pad k false a, l => .inl (.inl (.inl (.pad k (.list l) a))) | .pad k true a, v => .inl (.inl (.inl (.pad k (.step v) a)))
def read : (u : Use L) → (z : Named u) → Two (Cells.Ans L) (fun _ => Plus) (place u z) → u.Val G
  | .body _, _, v | .lock .., _, v | .shift .., _, v => v
  | .pad _ false _, _, v | .pad _ true _, _, v => (G.same _).symm v
@[reducible] def scheme : Scheme where
  A := Cells L ⊕ Shift p
  V := Two (Cells.Ans L) fun _ => Plus
  ν := Layer.both (cells L) fun _ => unif Plus
  Tag := F.Tag
  U := Use L
  D := F.Dg
  Val := Use.Val G
  μ u := G.law (.inr u, [])
  Z := Named
  wood := wood
  Good := Good
  place := place
  read := read G

/-! ## The program -/
variable (L) in
abbrev Low := (L.Call ⊕ Bytes) ⊕ Table F.R
variable (L) in
abbrev Low.Ans : Low L → Type := Two (Two L.Ans fun _ => Out) Table.Val
abbrev Top := V.Call ⊕ (scheme G).Call
abbrev Top.Ans : Top G → Type := Two (Outer.Ans V.O.Ans) (scheme G).Ans
abbrev Mid := Prog (Top G) (Top.Ans G)
def cell (z : Cells L) : Mid G (Cells.Ans L z) := call (R := Top.Ans G) (.inr (.inl (.inl (.inl z))))
def want (u : Use L) (z : Named u) : Mid G (u.Val G) := call (R := Top.Ans G) (.inr (.inr (.inl ⟨u, z⟩)))
/-- The two forms of an answer on digests. -/
def back : (z : Digests.Ask L) → Scheme.Raw.Ans (scheme G) z → G.Ans z | (.inl _, _), a | (.inr _, _), a => a
def asked (z : Digests.Ask L) : Mid G (G.Ans z) := back G z <$> call (R := Top.Ans G) (.inr (.inl (.inr z)))
/-- `Digests.route`, with wants in place of digests. -/
def routeD : (c : Low L) → Mid G (Low.Ans L c)
  | .inr (.hash (.body v i j k)) => want G (.body i) (v, j, k)
  | .inr (.hash (.lock v i j k)) => want G (.lock i j k) v
  | .inr z => cell G (.inr z)
  | .inl (.inr z) => cell G (.inl (.inr z))
  | .inl (.inl (.inr (.pad k (.list l) a))) => G.same _ <$> want G (.pad k false a) l
  | .inl (.inl (.inr (.pad k (.step v) a))) => G.same _ <$> want G (.pad k true a) v
  | .inl (.inl (.inr z)) => cell G (.inl (.inl z))
  | .inl (.inl (.inl z)) => call (R := Top.Ans G) (.inl z)
/-- The calls of a step of the book. -/
def bookD : (c : Bytes ⊕ MoulinTables.Ask p) → Mid G (Two (fun _ => Out) MoulinTables.Ask.Reply c)
  | .inl z => cell G (.inl (.inr z))
  | .inr (.plus κ l i) => want G (.shift κ i) l
  | .inr z => pure (blank z)
variable (N : ℕ) (key : Key)
abbrev State (L : Layers V) := F.Home × L.Rings
def turnD : (x : F.Turn C C' L.Post) → State L → Mid G (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L) × State L)
  | .late x, (s, k) => if Frame.Late x ∧ s.desk.Admits x then (Book.step C C'.1 N x s.desk.book).via (bookD G) >>= fun r =>
      let o := s.desk.note (fun _ => {}) r.2 x r.1
      match o.2 with
      | some (j, l, chals) => (fun u => ((r.1, some ⟨l, u⟩), { s with desk := o.1 }, k)) <$> (L.send (s.mine j) (k.at j) j chals key.1.2 0 l).via (routeD G)
      | none => pure ((r.1, none), { s with desk := o.1 }, k)
    else pure ((x.refuse, none), s, k)
  | x, s => (L.turn N key 0 x s).via (routeD G)
abbrev Step (L : Layers V) := Bytes ⊕ Digests.Move L
abbrev Step.Ans : Step L → Type := Two (fun _ => Out) G.Reply
def hostD : (x : Step L) → State L → Mid G (Step.Ans G x × State L)
  | .inl z, s => (·, s) <$> cell G (.inl (.inr z))
  | .inr (.inl x), s => turnD G N key x.1 s
  | .inr (.inr (.inr (.shift κ i), ds)), s => (·, s) <$> if s.1.desk.book.key = none then pure 0 else asked G (.inr (.shift κ i), ds)
  | .inr (.inr z), s => (·, s) <$> asked G z
/-- The last test, where `hash` calls `H`. -/
def last {Q : Type} {A : Q → Type} (hash : Bytes → Prog Q A Out) (m : Bytes × Sig) (B : Book p) : Prog Q A Prop := do
  pure ((← accepts hash 55 key.pub.pk m.1 m.2) ∧ B.key ≠ none ∧ m.1 ∉ B.signed)
/-- **The program.** -/
def whole (P : KeyShown → G.Player (Bytes × Sig)) : Mid G Prop :=
  sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w =>
    (P w).serve (hostD G N key) ({ fixed := True }, fun _ => none) >>= fun r => last key (fun z => cell G (.inl (.inr z))) r.1 r.2.1.desk.book
end MoulinTables.Run.Hashing
namespace MoulinTables.Run
open Hashing _root_.MoulinTables.Run.Frame Common SeedEngine Opened

/-! ## The steps -/
def SchemeOk : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L),
  (scheme G).Ok
def RealSide : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (N : ℕ)
  (P : KeyShown → G.Player (Bytes × Sig)) (W : Env V.Call (Outer.Ans V.O.Ans)),
  W.law (G.play N P) = W.law (aside (scheme G).laws ((whole G N P).via (scheme G).realUp))
def IdealSide : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (N : ℕ)
  (P : KeyShown → G.Player (Bytes × Sig)) (W : Env V.Call (Outer.Ans V.O.Ans)),
  W.law (aside (scheme G).laws (Prod.fst <$> (whole G N P).serve (scheme G).idealUp fun _ => none)) = W.law (L.play N fun w => G.undigested (P w))
def Weighed : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (N : ℕ)
  (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ), p.N ≤ 256 → (∀ w, G.Calls (P w) c q r) →
  (whole G N P).Spent (Sum.elim (fun _ => 0) fun z => ((scheme G).stray z).toNat) 0 ∧
    (whole G N P).Spent (Sum.elim (fun _ => 0) (scheme G).weight) (r + 2 ^ 16 * c.moves)
def Undigested : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L)
  (α : Type) (P : G.Player α) (c : Tally) (q r : ℕ), G.Calls P c q r → L.Calls (G.undigested P) { c with h' := c.h' + r, moves := c.moves + r } (q + r)

theorem digestsToViews_of (h : Digest.Hashed) (ok : SchemeOk) (a : RealSide) (b : IdealSide) (w : Weighed) (u : Undigested) : DigestsToViews := by
  intro p F C C' X V L G N P c q r hN hP
  refine ⟨?_, fun y => u p F C C' V L G _ _ c q r (hP y)⟩
  have := Digest.hosted h _ (ok p F C C' V L G) (Layer.world V X.profile matching) _ _ (w p F C C' V L G N P c q r hN hP).1 (w p F C C' V L G N P c q r hN hP).2
  rw [← a, b] at this
  simp only [Layer.late_eq]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) this).trans_eq (by
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]; rfl)

end MoulinTables.Run
