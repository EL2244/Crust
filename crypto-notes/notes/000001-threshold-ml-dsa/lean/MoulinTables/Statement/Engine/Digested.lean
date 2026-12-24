import MoulinTables.Statement.Engine.Layered
import MoulinTables.Statement.Engine.Forest

/-! # Frazil on the engine as specified, in three rounds: digests and chain values

The game of `Engine/Layered`, where labels hold digests and chains are hashed link by link, as in sections 5 and 6 of specs/frazil.md. The digests `d_a`, `d₁` and `d`, the chain
values, the streams over bodies and points, the shifts and the pads of lists and steps come from random oracles on digests. The adversary calls them on any digests.

**Against the specification.** A list hashes the message, where the specification hashes `μ`. A step does not hash the challenges and offsets, which follow from the
view, since Pick is exact here. No term pays for either departure, and the claims say nothing on a signer whose Pick differs. Each kind of input has its own oracle, apart from all others.
The specification has one label for all steps, whose first and later replies differ in length. No input holds `kid`. An item keeps the name of its batch in place of the last digest. No term pays for two last digests that meet.
Calls for shifts wait for the key, as in `Signers`. Streams cover values by sums, as in `Wire/Game`, and not bytes. The
limits of `Engine/Layered` stay, but for labels that hold views and chains.

**Cost.** The translator runs the adversary once and keeps a table of the digests that it has given, in which trees share their subtrees. For each call for a stream it
reads under 128 entries. `same` and its inverse must be cheap too. -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Forest
open MoulinCores (bits Chal)
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α : Type} {V : Build (F.setting C C')}

/-! ## What is hashed -/
variable (F) in
/-- The inputs beside digests: an attempt with its `w*`, a list, the first step and a later one, and the three links of a chain. -/
inductive Tag
  | attempt (a : Name) (w : Moulin.Digits) | list (S : Finset p.Party) (msg : Bytes) (coin : Name) (kits : List Name)
  | first (κ : Toss) (D : List Fp) (c : ℕ) | next (D : List Fp) (c : ℕ) | chain (j : p.Party) (k : F.R.K) | keeper (k : F.R.L) | reject (k : F.R.K)
variable (F) in
/-- `d₁`. -/
def ofList (l : Listing p) : Forest F.Tag :=
  one (.list l.signers l.msg l.coin (l.positions.map (·.kit))) (l.positions.foldr (fun x r => cons (.attempt x.attempt x.commit) nil r) nil)
variable (F) in
/-- The newest digest `d`. -/
def ofView (v : View p) : Forest F.Tag := match v.steps with
  | [] => F.ofList v.list
  | s :: l => l.foldl (fun d s => one (.next s.1 s.2) d) (one (.first v.toss s.1 s.2) (F.ofList v.list))
/-- The links of a chain in the order of time. A group of positions that is not empty takes the key of a keeper, and then its reject seeds. -/
def links : List ℕ → List F.R.L → List F.R.K → List F.Tag
  | [], _, _ => []
  | 0 :: g, x, k => links g x k
  | n :: g, x, k => (x.take 1).map .keeper ++ (k.take n).map .reject ++ links g (x.drop 1) (k.drop n)
/-- The chain value of `j` at a body. -/
def ofChain (v : View p) (j : p.Party) (k : Chain F.R) : Forest F.Tag :=
  (links (v.steps.dropLast.map (·.2)) k.2.1 k.2.2).foldl (fun c t => one t c) (one (.chain j k.1) (F.ofList v.list))
/-- The view has a step, and the sizes of honest views. -/
def Small (v : View p) : Prop := v.steps ≠ [] ∧ v.list.positions.length ≤ 16 ∧ v.steps.length ≤ 32
/-- The view is small, and all keys of the chain find a place among the links. -/
def Linked (v : View p) (k : Chain F.R) : Prop :=
  Small v ∧ k.2.1.length ≤ (starts 0 (v.steps.dropLast.map (·.2))).length ∧ k.2.2.length ≤ done v ∧ k.2.2.length ≤ 16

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
  | body (i : Fin 16) | lock (i : Fin 16) (j : p.Party) (k : F.R.K) | shift (κ : Toss) (i : ℕ) | pad (k : L.Secret) (step : Bool) (a : Sym2 p.Party)
@[reducible] def Use.Val : Use L → Type | .body _ => (p.Party → F.R.K) × Vec 5 Fq | .lock .. => Vec 5 Fq | .shift .. => Plus | .pad .. => G.Stream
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
/-- The calls of honest code, on digests. A party hashes a digest anew at each use, where the specification keeps it. -/
def route : (c : (L.Call ⊕ Bytes) ⊕ Wire.Table F.R) → G.Code (Two (Two L.Ans fun _ => Out) Table.Val c)
  | .inr (.hash (.body v i j k)) => G.upon (.body i) ((F.ofView v).both (ofChain v j k))
  | .inr (.hash (.lock v i j k)) => G.upon (.lock i j k) (F.ofView v)
  | .inr z => look z
  | .inl (.inr z) => hashed z
  | .inl (.inl (.inr (.pad k (.list l) a))) => G.same _ <$> G.upon (.pad k false a) (F.ofList l)
  | .inl (.inl (.inr (.pad k (.step v) a))) => G.same _ <$> G.upon (.pad k true a) (F.ofView v)
  | .inl (.inl z) => port (call (R := Two L.Ans G.Ans) (.inl z))
variable (N : ℕ)
/-- `Layers.turn` on digests. -/
def turn (key : Key) : (x : F.Turn C C' L.Post) → F.Home × L.Rings → G.Code (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L) × F.Home × L.Rings)
  | .late x, (s, k) => if Late x ∧ s.desk.Admits x then do
      let (r, B) ← (Book.step C C'.1 N x s.desk.book).via fun
        | .inl z => hashed z
        | .inr (.plus κ l i) => G.upon (.shift κ i) (F.ofList l)
        | .inr z => pure (blank z)
      let (D, sends) := s.desk.note (fun _ => {}) B x r
      match sends with
      | some (j, l, chals) => (fun u => ((r, some ⟨l, u⟩), { s with desk := D }, k)) <$> (L.send (s.mine j) (k.at j) j chals key.1.2 0 l).via G.route
      | none => pure ((r, none), { s with desk := D }, k)
    else pure ((x.refuse, none), s, k)
  | x, s => (L.turn N key 0 x s).via G.route
/-- The moves of `Engine/Layered`, but for the calls whose labels hold a list or a view. -/
def Allows (L : Layers V) (x : F.Turn C C' L.Post) : Prop := L.Allows x ∧ match x with
  | .hash _ | .late (.plus ..) | .engine (.inr (.pad _ (.list _) _)) | .engine (.inr (.pad _ (.step _) _)) => False
  | _ => True
/-- The moves, and the calls on digests. -/
abbrev Move (L : Layers V) := {x : F.Turn C C' L.Post // Allows L x} ⊕ Ask L
abbrev Reply : Move L → Type := Two (fun x => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)) G.Ans
/-- The adversary. -/
abbrev Player := Prog (Bytes ⊕ Move L) (Two (fun _ => Out) G.Reply)
/-- The game. -/
def play (P : KeyShown → G.Player (Bytes × Sig)) : V.Game Prop := aside L.law <| aside G.law <| aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let ((msg, σ), s, _) ← (P w).serve (σ := F.Home × L.Rings) (fun
    | .inl z, s => (·, s) <$> hashed z
    | .inr (.inl x), s => G.turn N key x.1 s
    | .inr (.inr (.inr (.shift κ i), ds)), s => (·, s) <$> if s.1.desk.book.key = none then pure 0 else G.ask (.inr (.shift κ i), ds)
    | .inr (.inr z), s => (·, s) <$> G.ask z) ({ fixed := True }, fun _ => none)
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-! ## The translator -/
/-- **The adversary of `Engine/Layered`.** It gives digests itself. If the digests in a call for a stream read back as a list, a view or a chain, it makes the call with
this label, and else it gives the stream itself. It notes whether the key stands. -/
def undigested (P : G.Player α) : L.Player α :=
  let R₀ := Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' L.Post // L.Allows x} => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)
  let R := Two R₀ G.Ans
  let out (x : F.Turn C C' L.Post) (h : L.Allows x := by trivial) : Prog _ R (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L)) := call (R := R) (.inl (.inr ⟨x, h⟩))
  let own (z : Ask L) : Prog _ R (G.Ans z) := call (R := R) (.inr z)
  let stream (f : Option (Forest F.Tag)) (ds : List F.Dg) : (u : Use L) → Prog _ R (u.Val G)
    | .body i => if h : ∃ y : View p × p.Party × Chain F.R, Linked y.1 y.2.2 ∧ f = some ((F.ofView y.1).both (ofChain y.1 y.2.1 y.2.2)) then
        out (.hash (.body h.choose.1 i h.choose.2.1 h.choose.2.2)) else own (.inr (.body i), ds)
    | .lock i j k => if h : ∃ v : View p, Small v ∧ f = some (F.ofView v) then out (.hash (.lock h.choose i j k)) else own (.inr (.lock i j k), ds)
    | .shift κ i => if h : ∃ l : Listing p, l.positions.length ≤ 16 ∧ f = some (F.ofList l) then Prod.fst <$> out (.late (.plus κ h.choose i)) else own (.inr (.shift κ i), ds)
    | .pad k false a => if h : ∃ l : Listing p, l.positions.length ≤ 16 ∧ f = some (F.ofList l) then (G.same _).symm <$> out (.engine (.inr (.pad k (.list h.choose) a)))
        else own (.inr (.pad k false a), ds)
    | .pad k true a => if h : ∃ v : View p, Small v ∧ f = some (F.ofView v) then (G.same _).symm <$> out (.engine (.inr (.pad k (.step h.choose) a)))
        else own (.inr (.pad k true a), ds)
  aside G.law (Prod.fst <$> P.serve (σ := Seen F.Tag F.Dg × Prop) (fun
    | .inl z, s => (·, s) <$> call (R := R) (.inl (.inl z))
    | .inr (.inl ⟨.key a b, _⟩), s => (fun k : Option Public => (k, s.1, k ≠ none)) <$> out (.key a b)
    | .inr (.inl x), s => (·, s) <$> out x.1 x.2.1
    | .inr (.inr (.inl t, ds)), s => (fun d : F.Dg => (d, s.1.note t ds d, s.2)) <$> own (.inl t, ds)
    | .inr (.inr (.inr (.shift κ i), ds)), s => (·, s) <$> if s.2 then stream (s.1.read ds) ds (.shift κ i) else pure 0
    | .inr (.inr (.inr u, ds)), s => (·, s) <$> stream (s.1.read ds) ds u) (fun _ => none, False))

/-! ## Counts -/
/-- The adversary with draws in place of its calls on digests. -/
def plain (P : G.Player α) : L.Player α :=
  let R := Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' L.Post // L.Allows x} => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)
  P.via fun | .inl z => call (R := R) (.inl z) | .inr (.inl x) => call (R := R) (.inr ⟨x.1, x.2.1⟩) | .inr (.inr z) => sample (G.law z)
/-- The counts of `Layers.Calls`, and at most `r` calls on digests. No move calls `Hash`, so `c.h'` may be 0. -/
def Calls (P : G.Player α) (c : Tally) (q r : ℕ) : Prop := L.Calls (G.plain P) c q ∧ P.Calls (fun | .inr (.inr _) => true | _ => false) r
variable (F) in
/-- The price for `r` calls on digests and `m` moves: two digests that meet, or a digest in a call before the adversary was given it. Only the first such digest in a call
needs a guess, and a move hashes under `2^16` trees. -/
def cost (r m : ℕ) : ℝ := (r + 2 ^ 16 * m : ℕ) ^ 2 / Fintype.card F.Dg
end Digests
end Frame
open _root_.MoulinTables.Run.Frame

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
  ChainsFit d → p.dev = devs 17 d → L.Near (drawn 17 d) δ → N ≤ 2 ^ 65 → (∀ w, G.Calls (P w) c q r) →
  let h' := c.h' + r; let m := F.relayed c + r; let W := G.play N P
  let A := Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))
  A.Calls c.h h' m ∧ V.chance X.profile W ≤ V.terms X.profile W c.d c.e + V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + Digests.cost F r c.moves +
    L.cost δ (q + r) (c.moves + r) + factors p.N * (2 * (h' + m) * ε + floor N (c.h + 544 * m) (33 * m) +
      2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 544 * m) (33 * m)) (bits a))
/-- **The same for the rules of a deployment,** under each corrupt set and each set `C⁺` that holds it. -/
def DeployedOnDigests : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (z : Specified.Sizes) (ε : ℝ) (d : Chains) (N : ℕ), D.Ok z.k ε →
  ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → let X := D.rules C C'
  ∀ (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (δ : ℝ) (P : KeyShown → G.Player (Bytes × Sig)) (b : ℕ) (c : Tally) (q r : ℕ) (a : ℝ),
  V.Ok X.profile z b → L.Near (drawn 17 d) δ → (∀ w, G.Calls (P w) c q r) →
  let h' := c.h' + r; let m := F.relayed c + r; let W := G.play N P
  let A := Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))
  V.chance X.profile W ≤ V.terms X.profile W c.d c.e + V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + Digests.cost F r c.moves +
    L.cost δ (q + r) (c.moves + r) + factors p.N * (2 * (h' + m) * ε + floor N (c.h + 544 * m) (33 * m) +
      2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 544 * m) (33 * m)) (bits a))
/-- **The price in numbers,** for digests of 64 bytes. These calls cost more elsewhere, about `2^-125` at `2^128`. `LayeredNumbers` and `SpecifiedNumbers` apply where `q + r`,
`h' + r` and `moves + r` are at most `2^128`, and `steps + N^2` at most `2^100`. -/
def DigestNumbers : Prop := ∀ (p : Profile) (F : Frame p) (r m : ℕ), Fintype.card F.Dg = 2 ^ 512 → r ≤ 2 ^ 128 → m ≤ 2 ^ 128 → Digests.cost F r m < bits 223
/-- **The topmost bound at one set of caps.** Beside the terms of the set-up and the power of the end term, all terms of `JoinedOnDigests` sum to under `1.002 · 2^-94`. The far end
gives `2^-159` for each attempt. The other terms sum to under `1.3 · 2^-116`, which the far end passes from `2^44` attempts on. Calls for time count among the steps and among the moves on items.
The rest is a remark. This sum is not the whole bound, which `Engine/Whole` states. The terms of the set-up may be far larger (`Engine/Solvers`). So may the end term. Its forger makes the calls of the hash
that `Fine` counts, and as written takes `2^166` steps for its looks at names at 17 of 25, beside streams that hold over `2^167` words at `2^32` pages
(`Engine/Specified`). One cap serves nonces, kits and coins, and no build is shown at batches above 128. No reader of the specification is
shown to meet `δ ≤ 2^-260`. To see all time of a batch takes one call for each label whose key the adversary lacks, up to about `2^20` at 17 of 25. -/
def TopNumbers : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V)
  (z : Specified.Sizes) (b N : ℕ) (c : Tally) (q r : ℕ) (ε δ : ℝ), Joined X z.k ε → ε ≤ bits 256 → p.N ≤ 25 → F.most ≤ 512 → Fintype.card F.Dg = 2 ^ 512 →
  Fintype.card V.Y.Fresh = 2 ^ 512 → Fintype.card V.S.Key = 2 ^ 256 → Fintype.card F.Mac = 2 ^ 256 → #F.family ≤ 2 ^ 16 → z.k = 2 ^ 256 → z.link = 0 → z.apart ≤ 1 →
  z.most ≤ 4 → V.Y.first.keys ≤ 2 → b ≤ 2 ^ 32 → z.δ ≤ 1 / 2 ^ 247 → z.η ≤ 1 / 2 ^ 260 → Nat.card L.Secret = 2 ^ 256 → Nat.card L.Fresh = 2 ^ 384 →
  Nat.card L.Seed = 2 ^ 512 → δ ≤ 1 / 2 ^ 260 → N ≤ 2 ^ 65 → c.h ≤ 2 ^ 128 → c.raw ≤ 2 ^ 128 → c.fn ≤ 2 ^ 128 → c.h' ≤ 2 ^ 127 → c.moves ≤ 2 ^ 127 → q ≤ 2 ^ 127 →
  r ≤ 2 ^ 127 → c.steps ≤ 2 ^ 99 → c.items ≤ 2 ^ 100 → let h' := c.h' + r; let m := F.relayed c + r
  let sum := V.error X.profile z b c.raw c.fn (c.steps + p.N ^ 2) + Digests.cost F r c.moves + L.cost δ (q + r) (c.moves + r) +
    factors p.N * (2 * (h' + m) * ε + floor N (c.h + 544 * m) (33 * m))
  sum < factors p.N * (2 * N * bits 160) + 1.3 * bits 116 ∧ sum < 1.002 * bits 94

end MoulinTables.Run
