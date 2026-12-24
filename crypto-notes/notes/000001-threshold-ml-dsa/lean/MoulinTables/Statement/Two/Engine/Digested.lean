import MoulinTables.Statement.Two.Engine.Layered
import MoulinTables.Statement.Engine.Forest

/-! # Frazil on the engine as specified, in two rounds: digests, keys and chain values

The game of `Two/Engine/Layered`, where labels hold digests and chains are hashed link by link, as `Engine/Digested` has it for three rounds. The keys `k^b` are digests too
(section 7 of specs/frazil.md), and a showing holds such a digest. The departures and the cost are those of `Engine/Digested`. The streams over tables, rows and bundles
name their attempt, and stay those of `Two/Wire/Game`. One stream of the specification covers a row for all garblers, and stands for `f + 1` calls of `Hash`. -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Forest
open MoulinCores (bits Chal)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α : Type} {V : Build (F.setting C C')}

/-! ## What is hashed -/
variable (F) in
/-- The inputs beside digests: an attempt with its `w*`, a list, the first step and a later one, the two links of a chain, and a key `k^b`. -/
inductive Tag
  | attempt (a : Name) (w : Moulin.Digits) | list (S : Finset p.Party) (msg : Bytes) (coin : Name)
  | first (κ : Toss) (c : ℕ) | next (c : ℕ) | chain (j : p.Party) (k : F.R.K) | reject | key (a : Name) (j : p.Party) (b : Bool) (ρ : Bunch F.R)
variable (F) in
/-- `d₁`. -/
def ofList (l : Listing p) : Forest F.Tag :=
  one (.list l.signers l.msg l.coin) (l.positions.foldr (fun x r => cons (.attempt x.attempt x.commit) nil r) nil)
variable (F) in
/-- The newest digest `d`. -/
def ofView (v : View p) : Forest F.Tag := match v.steps with
  | [] => F.ofList v.list
  | c :: l => l.foldl (fun d c => one (.next c) d) (one (.first v.toss c) (F.ofList v.list))
/-- The chain value of `j` at a body. Each link hashes the reject key of one earlier position. -/
def ofChain (v : View p) (j : p.Party) (k : Chain F.R) : Forest F.Tag :=
  k.2.zipIdx.foldl (fun c x => one .reject (c.both (one (.key (attemptAt v x.2) j false x.1)))) (one (.chain j k.1) (F.ofList v.list))

/-- The sizes of honest lists and views. A kit has the name of its attempt, and a view has a step. -/
def Paired (l : Listing p) : Prop := l.positions.length ≤ 16 ∧ ∀ x ∈ l.positions, x.kit = x.attempt
@[inherit_doc Paired] def Small (v : View p) : Prop := v.steps ≠ [] ∧ Paired v.list ∧ v.steps.length ≤ 16

/-- The stream of pads has one type under all labels, also those of Commit. -/
structure Digests (L : Layers V) where
  Stream : Type
  [stream : Fintype Stream] [stream' : Nonempty Stream]
  same : ∀ l, Stream ≃ L.Raw l
attribute [instance] Digests.stream Digests.stream'
namespace Digests
variable {L : Layers V} (G : Digests L)
/-- The streams on digests: over a body, over the point of a response, a shift, and the pads of a list (`false`) or a step. -/
inductive Use (L : Layers V)
  | body (i : Fin 16) | lock (i : Fin 16) (j : p.Party) | shift (κ : Toss) (i : ℕ) | pad (k : L.Secret) (step : Bool) (a : Sym2 p.Party)
@[reducible] def Use.Val : Use L → Type | .body _ => Body F.R × Vec 5 Fq | .lock .. => Vec 5 Fq | .shift .. => Plus | .pad .. => G.Stream
/-- Calls for a digest and for a stream. -/
abbrev Ask (L : Layers V) := (F.Tag ⊕ Use L) × List F.Dg
@[reducible] def Ans : Ask L → Type | (.inl _, _) => F.Dg | (.inr u, _) => u.Val G
def law : (z : Ask L) → PMF (G.Ans z)
  | (.inl _, _) | (.inr (.body _), _) | (.inr (.lock ..), _) | (.inr (.shift ..), _) | (.inr (.pad ..), _) => unif _

/-! ## The game -/
/-- Code that also calls these oracles. -/
abbrev Code := F.Code (L.Call ⊕ Ask L) (Two L.Ans G.Ans)
def ask (z : Ask L) : G.Code (G.Ans z) := port (call (R := Two L.Ans G.Ans) (.inr z))
/-- The stream on the digests of a forest. -/
def upon (u : Use L) (f : Forest F.Tag) : G.Code (u.Val G) := do G.ask (.inr u, ← f.digests fun t ds => G.ask (.inl t, ds))
/-- The calls of honest code, on digests. A party hashes a digest anew at each use, where the specification keeps it. This holds for the keys `k^b` too. -/
def route : (c : (L.Call ⊕ Bytes) ⊕ Wire.Table F.R) → G.Code (Two (Two L.Ans fun _ => Out) Table.Val c)
  | .inr (.hash (.body v i j k)) => G.upon (.body i) ((F.ofView v).both (ofChain v j k))
  | .inr (.hash (.lock v i j k)) => G.upon (.lock i j) ((F.ofView v).both (one (.key (attemptAt v i) j true k)))
  | .inr z => look z
  | .inl (.inr z) => hashed z
  | .inl (.inl (.inr (.pad k (.list l) a))) => G.same _ <$> G.upon (.pad k false a) (F.ofList l)
  | .inl (.inl (.inr (.pad k (.step v) a))) => G.same _ <$> G.upon (.pad k true a) (F.ofView v)
  | .inl (.inl z) => port (call (R := Two L.Ans G.Ans) (.inl z))
/-- Honest code that calls `H` and the hash for shifts. -/
def shifted {β : Type} (x : Two.Code p β) : G.Code β := x.via fun
  | .inl z => hashed z
  | .inr (.plus κ l i) => G.upon (.shift κ i) (F.ofList l)
  | .inr z => pure (blank z)
variable (N : ℕ)
/-- `Layers.turn` on digests. -/
def turn (key : Key) : (x : F.Turn C C' L.Post) → F.Home × L.Rings → G.Code (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L) × F.Home × L.Rings)
  | .late x, (s, k) => if Late x ∧ s.desk.Admits x then do
      let (r, B) ← G.shifted (Book.step C C'.1 N x s.desk.book)
      let (D, sends) := s.desk.note (fun _ => {}) B x r
      match sends with
      | some (j, l) => do
        let chals ← G.shifted (D.picks l)
        (fun u => ((r, some ⟨l, u⟩), { s with desk := D }, k)) <$> (L.send (s.mine j) (k.at j) j chals 0 key.1.2 0 l).via G.route
      | none => pure ((r, none), { s with desk := D }, k)
    else pure ((x.refuse, none), s, k)
  | x, s => (L.turn N key 0 x s).via G.route
/-- A showing: the party compares the digest with that of its accept key. -/
def shows (j : p.Party) (n i : ℕ) (d : F.Dg) (s : F.Home) : G.Code (Prop × F.Home) := (s.desk.sentAt j n i).elim (pure (False, s)) fun a => do
  if (← (one (.key a j true ((s.mine j).keys a true))).digests fun t ds => G.ask (.inl t, ds)) = [d] then
    pure (True, { s with desk := { s.desk with book := still C univ N s.desk.book (.reclaim j n i) } })
  else pure (False, s)
/-- The moves of `Two/Engine/Layered`, but for the calls whose labels hold a list or a view, and for showings. -/
def Allows (L : Layers V) (x : F.Turn C C' L.Post) : Prop := L.Allows x ∧ match x with
  | .hash (.body ..) | .hash (.lock ..) | .show .. | .late (.plus ..) | .engine (.inr (.pad _ (.list _) _)) | .engine (.inr (.pad _ (.step _) _)) => False
  | _ => True
/-- The moves, the calls on digests, and showings. -/
abbrev Move (L : Layers V) := {x : F.Turn C C' L.Post // Allows L x} ⊕ Ask L ⊕ p.Party × ℕ × ℕ × F.Dg
abbrev Reply : Move L → Type := Two (fun x => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)) (Two G.Ans fun _ => Prop)
/-- The adversary. -/
abbrev Player := Prog (Bytes ⊕ Move L) (Two (fun _ => Out) G.Reply)
/-- The game. -/
def play (P : KeyShown → G.Player (Bytes × Sig)) : V.Game Prop := aside L.law <| aside G.law <| aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let ((msg, σ), s, _) ← (P w).serve (σ := F.Home × L.Rings) (fun
    | .inl z, s => (·, s) <$> hashed z
    | .inr (.inl x), s => G.turn N key x.1 s
    | .inr (.inr (.inl (.inr (.shift κ i), ds))), s => (·, s) <$> if s.1.desk.book.key = none then pure 0 else G.ask (.inr (.shift κ i), ds)
    | .inr (.inr (.inl z)), s => (·, s) <$> G.ask z
    | .inr (.inr (.inr (j, n, i, d))), s => (fun r => (r.1, r.2, s.2)) <$> G.shows N j n i d s.1) ({ fixed := True }, fun _ => none)
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-! ## The translator -/
/-- **The adversary of `Two/Engine/Layered`.** It gives digests itself. If the digests in a call for a stream read back as a list, a view or a chain, it makes the call with
this label, and else it gives the stream itself. It notes whether the key stands and which lists were taken. For a showing it reads the digest back as an accept key of this
position and shows its values, or else answers no. -/
def undigested (P : G.Player α) : L.Player α :=
  let R₀ := Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' L.Post // L.Allows x} => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)
  let R := Two R₀ G.Ans
  let out (x : F.Turn C C' L.Post) (h : L.Allows x := by trivial) : Prog _ R (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L)) := call (R := R) (.inl (.inr ⟨x, h⟩))
  let own (z : Ask L) : Prog _ R (G.Ans z) := call (R := R) (.inr z)
  let stream (f : Option (Forest F.Tag)) (ds : List F.Dg) : (u : Use L) → Prog _ R (u.Val G)
    | .body i => if h : ∃ y : View p × p.Party × Chain F.R, (Small y.1 ∧ y.2.2.2.length ≤ 16) ∧ f = some ((F.ofView y.1).both (ofChain y.1 y.2.1 y.2.2)) then
        out (.hash (.body h.choose.1 i h.choose.2.1 h.choose.2.2)) else own (.inr (.body i), ds)
    | .lock i j => if h : ∃ y : View p × Bunch F.R, Small y.1 ∧ f = some ((F.ofView y.1).both (one (.key (attemptAt y.1 i) j true y.2))) then
        out (.hash (.lock h.choose.1 i j h.choose.2)) else own (.inr (.lock i j), ds)
    | .shift κ i => if h : ∃ l : Listing p, Paired l ∧ f = some (F.ofList l) then Prod.fst <$> out (.late (.plus κ h.choose i)) else own (.inr (.shift κ i), ds)
    | .pad k false a => if h : ∃ l : Listing p, Paired l ∧ f = some (F.ofList l) then (G.same _).symm <$> out (.engine (.inr (.pad k (.list h.choose) a)))
        else own (.inr (.pad k false a), ds)
    | .pad k true a => if h : ∃ v : View p, Small v ∧ f = some (F.ofView v) then (G.same _).symm <$> out (.engine (.inr (.pad k (.step h.choose) a)))
        else own (.inr (.pad k true a), ds)
  aside G.law (Prod.fst <$> P.serve (σ := Seen F.Tag F.Dg × Prop × (p.Party → ℕ → Option (Listing p))) (fun
    | .inl z, s => (·, s) <$> call (R := R) (.inl (.inl z))
    | .inr (.inl ⟨.key a b c, _⟩), s => (fun k : Option Public => (k, s.1, k ≠ none, s.2.2)) <$> out (.key a b c)
    | .inr (.inl ⟨.late (.list j l), _⟩), s => (fun r : Option (Option Toss) × Option (Message F.R) =>
        (r, s.1, s.2.1, if r.1.isSome then update s.2.2 j (update (s.2.2 j) l.coin (some l)) else s.2.2)) <$> out (.late (.list j l))
    | .inr (.inl x), s => (·, s) <$> out x.1 x.2.1
    | .inr (.inr (.inl (.inl t, ds))), s => (fun d : F.Dg => (d, s.1.note t ds d, s.2)) <$> own (.inl t, ds)
    | .inr (.inr (.inl (.inr (.shift κ i), ds))), s => (·, s) <$> if s.2.1 then stream (s.1.read ds) ds (.shift κ i) else pure 0
    | .inr (.inr (.inl (.inr u, ds))), s => (·, s) <$> stream (s.1.read ds) ds u
    | .inr (.inr (.inr (j, n, i, d))), s => (·, s) <$>
      if h : ∃ ρ, ∃ l ∈ s.2.2 j n, s.1 d = some (.key (attemptAt { list := l } i) j true ρ, nil) then out (.show j n i h.choose) else pure False)
    (fun _ => none, False, fun _ _ => none))

/-! ## Counts -/
/-- The adversary with draws in place of its calls on digests, and with showings of zero. -/
def plain (P : G.Player α) : L.Player α :=
  let R := Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' L.Post // L.Allows x} => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)
  P.via fun
    | .inl z => call (R := R) (.inl z) | .inr (.inl x) => call (R := R) (.inr ⟨x.1, x.2.1⟩)
    | .inr (.inr (.inl z)) => sample (G.law z) | .inr (.inr (.inr (j, n, i, _))) => call (R := R) (.inr ⟨.show j n i 0, trivial⟩)
/-- The counts of `Layers.Calls`, and at most `r` calls on digests. `c.h'` counts calls for tables, rows and bundles alone. -/
def Calls (P : G.Player α) (c : Tally) (q r : ℕ) : Prop := L.Calls (G.plain P) c q ∧ P.Calls (fun | .inr (.inr (.inl _)) => true | _ => false) r
variable (F) in
/-- The price for `r` calls on digests and `m` moves: two digests that meet, or a digest in a call or a showing before the adversary was given it. Only the first such digest
in a call needs a guess, and a move hashes under `2^16` trees. -/
def cost (r m : ℕ) : ℝ := (r + 2 ^ 16 * m : ℕ) ^ 2 / Fintype.card F.Dg
end Digests
end Frame
open _root_.MoulinTables.Two.Run.Frame

/-- **From digests to views,** behind the layer of `Engine/Opened`. Each call on digests gives at most one call of `Hash`, of `H₊` or of `F` under a layer key. -/
def DigestsToViews : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V)
  (G : Digests L) (N : ℕ) (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ), p.N ≤ 256 → (∀ w, G.Calls (P w) c q r) →
  let behind (A : V.Game Prop) := late X.profile matching (opened V.T X.profile V.I matching V.O.opens V.O.simulator A)
  behind (G.play N P) ≤ behind (L.play N fun w => G.undigested (P w)) + Digests.cost F r c.moves ∧
    ∀ w, L.Calls (G.undigested (P w)) { c with h' := c.h' + r, moves := c.moves + r } (q + r)
/-- **The joined bound,** from the set-up, the strings of batches and the messages on keys and digests to key-only forgery, with noise from chains and the masked values of
key generation. -/
def JoinedOnDigests : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V)
  (G : Digests L) (N : ℕ) (d : Chains) (δ : ℝ) (P : KeyShown → G.Player (Bytes × Sig)) (z b) (c : Tally) (q r : ℕ) (ε a : ℝ), Joined X z.k ε → V.Ok X.profile z b →
  ChainsFit d → p.dev = devs p.row.n d → L.Near (drawn p.row.n d) δ → N ≤ 2 ^ 65 → (∀ w, G.Calls (P w) c q r) →
  let h' := c.h' + r; let m := F.relayed c + r; let W := G.play N P
  let A := Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))
  A.Calls c.h h' m ∧ V.chance X.profile W ≤ V.terms X.profile W c.d c.e + V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + Digests.cost F r c.moves +
    L.cost δ (q + r) (c.moves + r) + factors p.N * (2 * (h' + m) * ε + p.row.floor N (c.h + 1088 * m) (49 * m) +
      2 ^ (0.21 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 1088 * m) (49 * m)) (bits a))
/-- **The same for the rules of a deployment,** under each corrupt set and each set `C⁺` that holds it. -/
def DeployedOnDigests : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (z : Specified.Sizes) (ε : ℝ) (d : Chains) (N : ℕ), D.Ok z.k ε →
  ChainsFit d → p.dev = devs p.row.n d → N ≤ 2 ^ 65 → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → let X := D.rules C C'
  ∀ (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (δ : ℝ) (P : KeyShown → G.Player (Bytes × Sig)) (b : ℕ) (c : Tally) (q r : ℕ) (a : ℝ),
  V.Ok X.profile z b → L.Near (drawn p.row.n d) δ → (∀ w, G.Calls (P w) c q r) →
  let h' := c.h' + r; let m := F.relayed c + r; let W := G.play N P
  let A := Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))
  V.chance X.profile W ≤ V.terms X.profile W c.d c.e + V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + Digests.cost F r c.moves +
    L.cost δ (q + r) (c.moves + r) + factors p.N * (2 * (h' + m) * ε + p.row.floor N (c.h + 1088 * m) (49 * m) +
      2 ^ (0.21 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 1088 * m) (49 * m)) (bits a))
/-- **The price in numbers,** for digests of 64 bytes. These calls cost more elsewhere, about `2^-125` at `2^128`. `LayeredNumbers` and `SpecifiedNumbers` apply where `q + r`,
`h' + r` and `moves + r` are at most `2^128`, and `steps + N^2` at most `2^100`. -/
def DigestNumbers : Prop := ∀ (p : Profile) (F : Frame p) (r m : ℕ), Fintype.card F.Dg = 2 ^ 512 → r ≤ 2 ^ 128 → m ≤ 2 ^ 128 → Digests.cost F r m < bits 223
/-- **The topmost bound at one set of caps.** Beside the terms of the set-up and the power of the end term, all terms of `JoinedOnDigests` sum to under `1.003 · 2^-117` on rows 2 and 2f,
and to under `1.002 · 2^-94` on each row. Calls for time count among the steps and among the moves on items.
The rest is a remark. This sum is not the whole bound (`Two/Engine/Whole`), since at these caps guesses of the challenge win with a chance over `2^-101`. The terms of the set-up may be far larger (`Engine/Solvers`). So may the end term. Its
forger makes the calls of the hash that `Two/Fine` counts, and as written takes `2^165` steps for its looks at names at 17 of 25, beside streams that
hold over `2^167` words at `2^32` pages (`Two/Engine/Specified`). No reader of the specification is
shown to meet `δ ≤ 2^-260`. To see all time of a batch takes one call for each label whose key the adversary lacks, up to about `2^20` at 17 of 25. -/
def TopNumbers : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V)
  (z : Specified.Sizes) (b N : ℕ) (c : Tally) (q r : ℕ) (ε δ : ℝ), Joined X z.k ε → ε ≤ bits 256 → p.N ≤ 25 → F.most ≤ 128 → Fintype.card F.Dg = 2 ^ 512 →
  Fintype.card V.Y.Fresh = 2 ^ 512 → Fintype.card V.S.Key = 2 ^ 256 → Fintype.card F.Mac = 2 ^ 256 → #F.family ≤ 2 ^ 16 → z.k = 2 ^ 256 → z.link = 0 → z.apart ≤ 1 →
  z.most ≤ 4 → V.Y.first.keys ≤ 2 → b ≤ 2 ^ 32 → z.δ ≤ 1 / 2 ^ 247 → z.η ≤ 1 / 2 ^ 260 → Nat.card L.Secret = 2 ^ 256 → Nat.card L.Fresh = 2 ^ 384 →
  Nat.card L.Seed = 2 ^ 512 → δ ≤ 1 / 2 ^ 260 → N ≤ 2 ^ 65 → c.h ≤ 2 ^ 128 → c.raw ≤ 2 ^ 128 → c.fn ≤ 2 ^ 128 → c.h' ≤ 2 ^ 127 → c.moves ≤ 2 ^ 127 → q ≤ 2 ^ 127 →
  r ≤ 2 ^ 127 → c.steps ≤ 2 ^ 99 → c.items ≤ 2 ^ 100 → let h' := c.h' + r; let m := F.relayed c + r
  let sum := V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + Digests.cost F r c.moves + L.cost δ (q + r) (c.moves + r) +
    factors p.N * (2 * (h' + m) * ε + p.row.floor N (c.h + 1088 * m) (49 * m))
  (p.row = .two ∨ p.row = .twoFine → sum < 1.003 * bits 117) ∧ sum < 1.002 * bits 94

end MoulinTables.Two.Run
