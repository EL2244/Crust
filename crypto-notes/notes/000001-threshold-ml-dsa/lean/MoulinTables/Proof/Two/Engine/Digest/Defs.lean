import MoulinTables.Proof.Engine.Digest.Hosted
import MoulinTables.Statement.Two.Engine.Digested
import MoulinTables.Proof.Two.Engine.Layer.Book

/-! # Digests in two rounds: the oracles, one program for both games, and the steps -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Digests
open MoulinCores.Run.Swap (lift)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α : Type}

/-- The inputs of the hash for shifts. -/
abbrev Sh (p : Profile) := Toss × Listing p × ℕ
/-- The labels of a use. -/
@[reducible] def Z : Use L → Type
  | .body _ => View p × p.Party × Chain F.R | .lock .. => View p × Bunch F.R | .shift .. | .pad _ false _ => Listing p | .pad _ true _ => View p
def wood : (u : Use L) → Z u → Forest F.Tag
  | .body _, y => (F.ofView y.1).both (ofChain y.1 y.2.1 y.2.2)
  | .lock i j, y => (F.ofView y.1).both (one (.key (attemptAt y.1 i) j true y.2))
  | .shift .., l | .pad _ false _, l => F.ofList l
  | .pad _ true _, v => F.ofView v
def Good : (u : Use L) → Z u → Prop
  | .body _, y => Small y.1 ∧ y.2.2.2.length ≤ 16 | .lock .., y => Small y.1 | .shift .., l | .pad _ false _, l => Paired l | .pad _ true _, v => Small v
def place : (u : Use L) → Z u → Keying.A L ⊕ Sh p
  | .body i, y => .inl (.inr (.hash (.body y.1 i y.2.1 y.2.2)))
  | .lock i j, y => .inl (.inr (.hash (.lock y.1 i j y.2)))
  | .shift κ i, l => .inr (κ, l, i)
  | .pad k false a, l => .inl (.inl (.inl (.pad k (.list l) a)))
  | .pad k true a, v => .inl (.inl (.inl (.pad k (.step v) a)))
abbrev AV (L : Layers V) : Keying.A L ⊕ Sh p → Type := Two (Keying.AV L) fun _ => Plus
def read : (u : Use L) → (z : Z u) → AV L (place u z) → u.Val G
  | .body _, _ | .lock .., _ | .shift .., _ => id
  | .pad _ false _, _ | .pad _ true _, _ => (G.same _).symm
/-- The scheme. -/
@[reducible] def scheme : Digest.Scheme where
  A := Keying.A L ⊕ Sh p
  V := AV L
  ν := Layer.both (Keying.law L) fun _ => unif Plus
  Tag := F.Tag
  U := Use L
  D := F.Dg
  Val := Use.Val G
  μ u := G.law (.inr u, [])
  Z := Z
  wood := wood
  Good := Good
  place := place
  read := read G

/-! ## One program -/
abbrev Big (L : Layers V) := (L.Call ⊕ Bytes) ⊕ Wire.Table F.R
abbrev Big.Ans : Big L → Type := Two (Two L.Ans fun _ => Out) Table.Val
abbrev TopAns : V.Call ⊕ (scheme G).Call → Type := Two (Outer.Ans V.O.Ans) (scheme G).Ans
abbrev Top := Prog (V.Call ⊕ (scheme G).Call) (TopAns G)
def own (u : Use L) (z : Z u) : Top G (u.Val G) := call (R := TopAns G) (.inr (.inr (.inl ⟨u, z⟩)))
def other (a : Keying.A L) : Top G (Keying.AV L a) := call (R := TopAns G) (.inr (.inl (.inl (.inl a))))
def rawD : (z : Digests.Ask L) → Top G (G.Ans z)
  | (.inl t, ds) => call (R := TopAns G) (.inr (.inl (.inr (.inl t, ds))))
  | (.inr u, ds) => call (R := TopAns G) (.inr (.inl (.inr (.inr u, ds))))
def routeD : (c : Big L) → Top G c.Ans
  | .inr (.hash (.body v i j k)) => own G (.body i) (v, j, k)
  | .inr (.hash (.lock v i j k)) => own G (.lock i j) (v, k)
  | .inr z => other G (.inr z)
  | .inl (.inr z) => other G (.inl (.inr z))
  | .inl (.inl (.inr (.pad k (.list l) a))) => G.same _ <$> own G (.pad k false a) l
  | .inl (.inl (.inr (.pad k (.step v) a))) => G.same _ <$> own G (.pad k true a) v
  | .inl (.inl (.inr z)) => other G (.inl (.inl z))
  | .inl (.inl (.inl c)) => call (R := TopAns G) (.inl c)
def shiftedD {β : Type} (x : Two.Code p β) : Top G β := x.via fun
  | .inl z => other G (.inl (.inr z))
  | .inr (.plus κ l i) => own G (.shift κ i) l
  | .inr z => pure (blank z)
variable (N : ℕ) (key : Key)
abbrev St (L : Layers V) := F.Home × L.Rings
def turnD : (x : F.Turn C C' L.Post) → St L → Top G (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L) × St L)
  | .late x, (s, k) => if Late x ∧ s.desk.Admits x then do
      let (r, B') ← shiftedD G (Book.step C C'.1 N x s.desk.book)
      let (D, sends) := s.desk.note (fun _ => {}) B' x r
      match sends with
      | some (j, l) => do
        let chals ← shiftedD G (D.picks l)
        (fun u => ((r, some ⟨l, u⟩), { s with desk := D }, k)) <$> (L.send (s.mine j) (k.at j) j chals 0 key.1.2 0 l).via (routeD G)
      | none => pure ((r, none), { s with desk := D }, k)
    else pure ((x.refuse, none), s, k)
  | x, s => (L.turn N key 0 x s).via (routeD G)
def showsD (j : p.Party) (n i : ℕ) (d : F.Dg) (s : F.Home) : Top G (Prop × F.Home) := (s.desk.sentAt j n i).elim (pure (False, s)) fun a => do
  let t : Prop ← call (R := TopAns G) (.inr (.inr (.inr (.key a j true ((s.mine j).keys a true), nil, d))))
  if t then pure (True, { s with desk := { s.desk with book := still C univ N s.desk.book (.reclaim j n i) } }) else pure (False, s)
abbrev MoveAns : Bytes ⊕ Digests.Move L → Type := Two (fun _ => Out) G.Reply
def hostD : (x : Bytes ⊕ Digests.Move L) → St L → Top G (MoveAns G x × St L)
  | .inl z, s => (·, s) <$> other G (.inl (.inr z))
  | .inr (.inl x), s => turnD G N key x.1 s
  | .inr (.inr (.inl (.inr (.shift κ i), ds))), s => (·, s) <$> if s.1.desk.book.key = none then pure 0 else rawD G (.inr (.shift κ i), ds)
  | .inr (.inr (.inl z)), s => (·, s) <$> rawD G z
  | .inr (.inr (.inr (j, n, i, d))), s => (fun r => (r.1, r.2, s.2)) <$> showsD G N j n i d s.1
/-- The last test. -/
def last {Q : Type} {A : Q → Type} (m : Bytes × Sig) (B : Book p) : F.Code Q A Prop := do
  pure ((← accepts hashed 55 key.pub.pk m.1 m.2) ∧ B.key ≠ none ∧ m.1 ∉ B.signed)
def bodyD (P : KeyShown → G.Player (Bytes × Sig)) : Top G Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let r ← (P w).serve (hostD G N key) ({ fixed := True }, fun _ => none)
  (last key r.1 r.2.1.desk.book).via (routeD G)

/-! ## The steps -/
/-- The scheme is in bounds. -/
def SchemeOk : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L), (scheme G).Ok
/-- The real form of the program is the game on digests. -/
def RealIs : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (N : ℕ)
  (P : KeyShown → G.Player (Bytes × Sig)) (W : Env V.Call (Outer.Ans V.O.Ans)), W.law (G.play N P) = W.law (aside (scheme G).laws ((bodyD G N P).via (scheme G).realTop))
/-- The ideal form is the game on keys at the translated adversary. -/
def IdealIs : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (N : ℕ)
  (P : KeyShown → G.Player (Bytes × Sig)) (W : Env V.Call (Outer.Ans V.O.Ans)),
  W.law (aside (scheme G).laws (Prod.fst <$> (bodyD G N P).serve (scheme G).idealTop fun _ => none)) = W.law (L.play N fun w => G.undigested (P w))
/-- The program makes no stray call and keeps to the weights. -/
def Weighed : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (N : ℕ)
  (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ), p.N ≤ 256 → (∀ w, G.Calls (P w) c q r) →
  (bodyD G N P).Calls (Sum.elim (fun _ => false) (scheme G).stray) 0 ∧ (bodyD G N P).Spent (Sum.elim (fun _ => 0) (scheme G).weight) (r + 2 ^ 16 * c.moves)
/-- The counts of the translated adversary. -/
def Counted : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (α : Type)
  (P : G.Player α) (c : Tally) (q r : ℕ), G.Calls P c q r → L.Calls (G.undigested P) { c with h' := c.h' + r, moves := c.moves + r } (q + r)
/-- The counts of the game on digests. -/
def Tallies : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (N : ℕ)
  (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ), (∀ w, G.Calls (P w) c q r) → let A := G.play N P; let m := c.steps + p.N ^ 2
  Tallied A ⟨0, m, m, m, m⟩ c.raw m ∧ A.Calls Sum.isRight c.fn ∧
    ∀ o, A.Calls (fun | .inl (.inl (.inl y)) => V.O.mark o y | _ => false) (if o then c.e else c.d)

end MoulinTables.Two.Run.Hashing
