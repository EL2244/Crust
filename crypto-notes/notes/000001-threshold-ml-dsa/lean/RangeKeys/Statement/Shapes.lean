import RangeKeys.Statement.Tight
import RangeKeys.Statement.Sampler
import RangeKeys.Statement.ListsQuantum
/-! # Range keys: a shape for each session

In `RangeKeys.Statement.Lists` all sessions share one shape. Here each name of a session also fixes its own shape: the nonces
wanted, the lots of a dealer, the key lots among them and the nonce lots that a dealer keeps. Each shape lies under the
largest one, which is that of the setting `G`. Honest parties must refuse a shape above it, as the specification's test of
range does (at most the row's cap of nonces, and under 1,024 spare lots of each kind). Lots carry their own numbers in the
calls of the hashes, as in the specification. All else is as in the game on lists, with its limits.

The forger for one shape (`toLists`) sends one move for each move. It numbers the lots of a session anew, so that key lots
and nonce lots keep their kinds, keeps further lots that no nonce reads, drops the further spare lots, and turns a request
past the session's own number of nonces into one that is refused. So a forger gains nothing from shapes: the bounds on lists
hold at the counts of the largest shape, which take the largest value of each field over all names, opened or not.

Like the list, the shape is read off a called name at no price here, since the new numbers read the key lots and lots of the
name. If all shapes have the key lots of `G`, the new numbers are the old ones (`Plain`) and a call of a hash reads nothing
off its name but the list. `RangeKeys.Statement.Hashed` prices names for one shape, and `HashedShapes` joins it with such shapes. Not carried
here are `Lists.OneMessage` and the claims under a root (`RangeKeys.Statement.ListsRoot`). The solvers of both
readings, after `toLists`, are quantum programs (`SolvesAfter`), and so are the forgers of identity keys (`Rest`). -/
noncomputable section
namespace RangeKeys.Shapes
open Common ShortLived RangeKeys.Lists Classical Finset Function

/-- A shape under that of `G`. With `Λ = ks + ny + x` for `x` spare nonce lots, as in the specification, `room` says that `x` is at
most the number of spare nonce lots of `G`. A shape wants a nonce and has a key lot and a kept nonce lot (`live`), as the
specification asks (`L` from 1, `ny = ⌈L D / N⌉`). -/
structure Shape (G : Setting) where
  (L Λ ks ny : ℕ) (nonces : L ≤ G.L) (keys : ks ≤ G.ks) (kept : ny ≤ G.ny) (inside : ks ≤ Λ)
  (room : G.ks + (Λ - ks) + (G.ny - ny) ≤ G.Λ) (live : 1 ≤ L ∧ 1 ≤ ks ∧ 1 ≤ ny ∧ ks + ny ≤ Λ)
/-- The repeats of the test of degree, and a sampler for each kind of lot. -/
structure Kinds where
  (repeats : ℕ) (Bits : Type) [finite : Fintype Bits] [some : Nonempty Bits] (key nonce : Bits → Pair)
attribute [instance] Kinds.finite Kinds.some
abbrev Kinds.dealing (Z : Kinds) (G : Setting) : Full.Dealing G :=
  ⟨Z.repeats, Z.Bits, fun a => if a.val < G.ks then Z.key else Z.nonce⟩
variable {G : Setting} (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds)
/-- The list and terms that a name fixes. -/
abbrev list (κ : Fin G.U) : Listing Y := Y.named κ
/-- The setting of the steps in session `κ`. -/
abbrev small (κ : Fin G.U) : Setting := { G with
  L := (sh κ).L, Λ := (sh κ).Λ, ks := (sh κ).ks, ny := (sh κ).ny, C := (list Y κ).bad, Γ := blank,
  str := fun pk _ => Y.str (list Y κ) pk }
inductive Move
  | hash (x : Bytes) | commit (e : Label G) (op : Op) | draw (e : Label G) (σ : Op) | «open» (κ : Fin G.U)
  | turn (κ : Fin G.U) (t : Turn (small Y sh κ) (Z.dealing _)) | sign (j : Fin Y.n) (m : Bytes)
/-- The opened names, the state of the steps in each session, and the indexes at which a hold was tested and met. -/
structure State where
  (opened : Finset (Fin G.U)) (steps : (κ : Fin G.U) → Full.State (small Y sh κ)) (passed : Set (Fin G.U × ℕ))
variable {Y sh Z}
abbrev Move.Reply : Move Y sh Z → Type
  | hash _ => Out | commit .. => Dig × Cover G | draw .. => Z.Bits × Op | «open» _ => Unit
  | turn κ t => Option (t.move κ).Reply | sign .. => Option G.Γ.Sig
def Move.isHash : Move Y sh Z → Bool | hash _ | commit .. | draw .. => true | _ => false
def State.empty : State Y sh := ⟨∅, fun _ => (.empty, ∅), ∅⟩
def State.begin (s : State Y sh) (κ : Fin G.U) : State Y sh :=
  if κ ∉ s.opened ∧ (list Y κ).Sound ∧ #s.opened < Y.most then { s with opened := insert κ s.opened } else s
def State.after (s : State Y sh) (κ : Fin G.U) (t : Turn (small Y sh κ) (Z.dealing _)) (u : Full.State (small Y sh κ)) : State Y sh :=
  { s with steps := update s.steps κ u, passed := s.passed ∪ {x | x.1 = κ ∧ t.Passes (s.steps κ).1 κ x.2} }
def State.MaySign (s : State Y sh) (j : Fin Y.n) (m : Bytes) : Prop :=
  (∃ κ i, (list Y κ).1 i = some j ∧ (i, m) ∈ (s.steps κ).1.vouched) ∨ ∀ (L : Listing Y) pk, L.Sound → m ≠ Y.str L pk
/-- A lot of a session under its own number. -/
def Shape.number (S : Shape G) (a : Fin S.Λ) : Lot G :=
  ⟨a, by have := S.room; have := S.keys; have := S.inside; have := a.2; omega⟩
/-- All sessions read the same oracles. -/
def common (κ : Fin G.U) : (z : Full.Point (small Y sh κ) (Z.dealing _)) → Full.Code G (Z.dealing G) z.Ans :=
  let num (e : Label (small Y sh κ)) : Label G := (e.1, e.2.1, (sh κ).number e.2.2)
  fun | .h x => Full.read (.h x) | .g e op => Full.read (G := G) (.g (num e) op) | .draw e σ => Full.read (G := G) (.draw (num e) σ)
      | .seed e => Full.read (G := G) (.seed (num e)) | .coef e => Full.read (G := G) (.coef (num e))
      | .mask κ' i => Full.read (G := G) (.mask κ' i)
def host (a : Rho × Mat) : (x : Move Y sh Z) → State Y sh → Prog _ (Lists.Below Y (Z.dealing G)) (x.Reply × State Y sh)
  | .hash x, s => (·, s) <$> up (Full.read (.h x))
  | .commit e op, s => (·, s) <$> up (Full.read (.g e op))
  | .draw e σ, s => (·, s) <$> up (Full.read (.draw e σ))
  | .«open» κ, s => pure ((), s.begin κ)
  | .turn κ t, s => if κ ∈ s.opened then (fun y => (some y.1, s.after κ t y.2)) <$>
        up ((Full.host a (fun _ => ()) (t.move κ) (s.steps κ)).via (common κ))
      else pure (none, s)
  | .sign j m, s => if s.MaySign j m then (·, s) <$> call (Sum.inr (j, m)) else pure (none, s)
abbrev Adversary (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) :=
  (Rho × Mat) × (Fin Y.n → G.Γ.PK) → Prog (Move Y sh Z) Move.Reply (Lists.Forgery Y)
/-- The indexes of sessions on this list and terms at which a hold was met, with a request on the message under the key. -/
def State.held (s : State Y sh) (a : Rho × Mat) (f : Lists.Forgery Y) : Finset (Fin G.U × ℕ) :=
  {x ∈ univ ×ˢ range G.L | list Y x.1 = f.L ∧ x ∈ (s.steps x.1).1.heldOn a f.pk f.msg ∧ x ∈ s.passed}
/-- The adversary wins with more valid signatures than held requests. -/
def game (𝒜 : Adversary Y sh Z) : Full.Code G (Z.dealing G) Prop := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (Lists.below fun j => (k j).2)
  let ok ← onH (Lists.passes a (fun j => (k j).1) y.1)
  pure (ok ∧ #(y.2.held a y.1) < y.1.sigs.length)
def chance (𝒜 : Adversary Y sh Z) : ℝ := (lazy Full.Point.law (game 𝒜) (fun _ => none) True).toReal

/-! ## The forger for one shape -/
/-- The new numbers: key lots stay, the session's nonce lots move up to the first nonce lots of `G`, and the numbers that they
cover move down into the gap. -/
def Shape.anew (S : Shape G) (b : Lot G) : Lot G :=
  ⟨if b.val < S.ks then b else if b.val < S.Λ then b + (G.ks - S.ks) else if b.val < S.Λ + (G.ks - S.ks) then b - (S.Λ - S.ks) else b,
    by have := S.room; have := S.keys; have := S.inside; have := b.2; split_ifs <;> omega⟩
def Shape.lift (S : Shape G) (a : Fin S.Λ) : Lot G := S.anew (S.number a)
/-- The kept lots: the session's own, then further ones, and past `ny` the rest of the session's list. -/
def Shape.keep (S : Shape G) (kept : ℕ → Fin S.Λ) (n : ℕ) : Lot G :=
  if h : S.ny ≤ n ∧ n < G.ny then ⟨G.ks + (S.Λ - S.ks) + (n - S.ny), by have := S.room; omega⟩
  else S.lift (kept (if n < S.ny then n else n - G.ny + S.ny))
def label (e : Label G) : Label G := (e.1, e.2.1, (sh e.1).anew e.2.2)
variable {κ : Fin G.U}
/-- A deal with the digests `x` of the further lots of its counted dealers. -/
def wideDeal (x : Party G → Lot G → Dig) (d : Deal (small Y sh κ)) : Deal (list Y κ).on :=
  ⟨d.counted, fun i => extend (sh κ).lift (d.cm i) (if i ∈ d.counted then x i else 0), fun i => (sh κ).lift (d.key i),
    fun i => (sh κ).keep (d.kept i)⟩
def widePlan (x : Party G → Lot G → Dig) (π : Plan (small Y sh κ)) : Plan (list Y κ).on := ⟨wideDeal x π.deal, π.r, π.P, π.K, π.sum⟩
/-- The digests of each dealing made, and the number of nonces of the plan that each party echoed. -/
abbrev Notes (G : Setting) := (Fin G.U → Party G → Lot G → Dig) × (Fin G.U → Party G → ℕ)
def wideAsk (n : Notes G) (l : Party G) : Ask (small Y sh κ) → Ask (list Y κ).on
  | .deal => .deal | .take i => .take i | .give i cm => .give i (extend (sh κ).lift cm 0)
  | .echoDeal d => .echoDeal (wideDeal (n.1 κ) d) | .spares => .spares | .echoPlan π => .echoPlan (widePlan (n.1 κ) π)
  | .openKey => .openKey | .vouch ops terms => .vouch ops terms
  | .request v msg sum => .request (if v < n.2 κ l then v else G.L) msg sum | .«open» v => .«open» v | .answer v ops => .answer v ops
def narrow (n : Notes G) (l : Party G) : (x : Ask (small Y sh κ)) → (wideAsk n l x).Value → x.Value
  | .deal, v => (v.1 ∘ (sh κ).lift, v.2 ∘ (sh κ).lift) | .spares, v => fun i => v i ∘ (sh κ).lift
  | .take _, v | .give .., v | .echoDeal _, v | .echoPlan _, v | .openKey, v | .vouch .., v | .request .., v | .«open» _, v
  | .answer .., v => v
def noteAsk (n : Notes G) (l : Party G) : (x : Ask (small Y sh κ)) → (wideAsk n l x).Value → Notes G
  | .deal, v => (update n.1 κ (update (n.1 κ) l fun b => (v.1 b).1), n.2)
  | .echoPlan π, _ => (n.1, update n.2 κ (update (n.2 κ) l π.size))
  | _, _ => n
def wideTurn (n : Notes G) : Turn (small Y sh κ) (Z.dealing _) → Turn (list Y κ).on (dealing (Z.dealing G) _)
  | .ask l x => .ask l (wideAsk n l x) | .points i => .points i | .seeds l => .seeds l
  | .scores i φ => .scores i (φ.comp (LinearMap.funLeft Fq _ (sh κ).lift))
def back (n : Notes G) : (t : Turn (small Y sh κ) (Z.dealing _)) → ((wideTurn n t).move κ).Reply → (t.move κ).Reply × Notes G
  | .ask l x, r => (r.map (narrow n l x), r.elim n (noteAsk n l x))
  | .points _, r => (r.map fun w j => ((w j).1 ∘ (sh κ).lift, (w j).2), n)
  | .seeds _, r => (r.map fun w i => w i ∘ (sh κ).lift, n)
  | .scores .., r => (r, n)
def moveOf (n : Notes G) : Move Y sh Z → Lists.Move Y (Z.dealing G)
  | .hash x => .hash x | .commit e op => .commit (label (sh := sh) e) op | .draw e σ => .draw (label (sh := sh) e) σ
  | .«open» κ => .«open» κ (list Y κ) | .turn κ t => .turn (list Y κ) κ (wideTurn n t) | .sign j m => .sign j m
def replyOf (n : Notes G) : (x : Move Y sh Z) → (moveOf n x).Reply → x.Reply × Notes G
  | .turn _ t, r => r.elim (none, n) fun y => (some (back n t y).1, (back n t y).2)
  | .hash _, r | .commit .., r | .draw .., r | .«open» _, r | .sign .., r => (r, n)
/-- One move for each move. -/
def toLists (𝒜 : Adversary Y sh Z) : Lists.Adversary Y (Z.dealing G) := fun i =>
  Prod.fst <$> (𝒜 i).serve (fun x n => replyOf n x <$> call (moveOf n x)) (0, 0)

/-! ## The claims -/
def Asks (𝒜 : Adversary Y sh Z) (n m : ℕ) : Prop := Sends Move.isHash 𝒜 n ∧ ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)
/-- **Shapes do not help.** The forger for one shape wins as often, with the same moves, calls and gains. -/
def Reduces : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) (𝒜 : Adversary Y sh Z),
  chance 𝒜 ≤ Lists.chance (toLists 𝒜) ∧ (∀ n m, Asks 𝒜 n m → Lists.Asks (toLists 𝒜) n m) ∧
    (∀ k, (∀ i, Law.Calls Move.isHash (𝒜 i) k) → ∀ i, Law.Calls Lists.Move.isHash (toLists 𝒜 i) k) ∧
    ∀ v : Rules, v.Bounds Move.isHash 𝒜 → v.Bounds Lists.Move.isHash (toLists 𝒜)
/-- **Unforgeability with a list and a shape for each session**, under the rules on oracles: the bound with ML-DSA-65's own
problems for each session, and the one that puts one SelfTargetMSIS target in all sessions and MLWE with a Gaussian secret,
a separate assumption, in each. -/
def Unforgeable : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) E w, Y.Fit E w → (Z.dealing G).Fit →
  ∀ W eS μ, G.signer.Fit W eS μ → ∀ (𝒜 : Adversary Y sh Z) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 ≤ Lists.bound E (toLists 𝒜) W eS μ w n m v ∧
    ∀ σ0, Many.Splits G.signer W σ0 → chance 𝒜 ≤ Tight.bound E (toLists 𝒜) W σ0 eS μ w n m v
/-- **With numbers**, for classical adversaries, at the counts of the largest shape and under the premises of `Lists.AtRows`. -/
def AtRows : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) E w, Y.Fit E w → (Z.dealing G).Fit →
  ∀ row, G.OnRow row → Y.most ≤ 2 ^ 40 → ∀ (𝒜 : Adversary Y sh Z) (k n m : ℕ), Asks 𝒜 n m →
  (∀ i, Law.Calls Move.isHash (𝒜 i) k) → Y.calls w k n m ≤ 2 ^ 130 → let ℬ := toLists 𝒜
  chance 𝒜 ≤ forged ℬ + (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ))) +
    1.004 * stockFew (G := bare G) E (toFirst E ℬ) Y.most row.widths + 1 / 2 ^ 249
/-- **Against quantum adversaries**, with numbers, at the classical shadow, for `c` counted calls in `d` layers: the bound with ML-DSA-65's
own problems for each session and the one-target reading. The reductions after `toLists` are quantum programs by `SolvesAfter` and `Rest`. -/
def AtRowsQuantum : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) E w, Y.Fit E w →
  (Z.dealing G).Fit → ∀ row, G.OnRow row → Y.most ≤ 2 ^ 40 →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Move Y sh Z) Move.Reply (Lists.Forgery Y)) (k d h n m c : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m →
  k + h + 2 * Y.added w n + (bare G).extra 0 (sent G n) m + 30000 * (Y.most + 1) ≤ c → d ≤ k → c ≤ 2 ^ 256 →
  let ℬ := toLists 𝒜.shadow
  chance 𝒜.shadow ≤ forged ℬ + 1.001 * (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ))) +
      1.007 * stockFew (G := bare G) E (toFirst E ℬ) Y.most row.widths + (c ^ 3 / 2 ^ 503 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 269) ∧
    chance 𝒜.shadow ≤ forged ℬ + 1.001 * (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ))) +
      1.003 * Tight.oneTarget (G := bare G) E (toFirst E ℬ) Y.most row.widths + (c ^ 3 / 2 ^ 502 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 149)
/-- The routine for calls of the hashes: one call at the new number. -/
def routine (_ : Unit) (x : Move Y sh Z) : Prog (Lists.Move Y (Z.dealing G) ⊕ Empty) (Two Lists.Move.Reply Nothing) x.Reply :=
  .ask (.inl (moveOf 0 x)) fun r => .ret (replyOf 0 x r).1
/-- Around a quantum adversary, `toLists` is a quantum program with the same calls and layers, and the game answers a call of a
hash by that one call. `SolvesAfter` composes it with the lattice solvers of both readings. -/
def Solves : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds), Nonempty (Lists.Forgery Y) →
  (∀ a sk, Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host (Y := Y) (sh := sh) (Z := Z) a x s).via (Lists.below sk)) ∧
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → Unit),
    Hop.Reduction ⟨σ, Empty, Nothing, ν, first, host, last⟩ Move.isHash Lists.Move.isHash (toLists (Y := Y) (sh := sh) (Z := Z)) data
      (fun _ => True) routine [] 1 0 1
/-- A reduction `F` of the first game, after `toLists` and the step to the first game, is a quantum program around a quantum
adversary of the game with shapes, in the sense of `Common.Hop.Reduction`: the layers compose, each call of a hash passes down
unchanged but for the new number of its lot, and a move sends one move below. -/
def RunsAfter {Q Z' I' α' T : Type} {R : Q → Type} {V : Z' → Type} (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds)
    (E : Fin G.f ↪ Party G) (w : ℕ) (o' : Q → Bool) (F : RangeKeys.Adversary (bare G) → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : RangeKeys.Move (bare G)) → Prog (Q ⊕ Z') (Two R V) x.Reply) (k n c : ℕ) : Prop :=
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _)
    (data : σ → Unit × Unit × Full.Shown (bare G) (bareDealing (Z.dealing G)) × T),
    Hop.Reduction ⟨σ, _, _, ν, first, host, last⟩ Move.isHash o' (fun 𝒜 : Adversary Y sh Z => F (toFirst E (toLists 𝒜))) data
      (fun t => fits t.2.2.2)
      (fun t x => (routine t.1 x).via (Hop.readsBoth
        (fun t' y => (Lists.routine t'.1 y).via (Hop.readsBoth (Full.after (X := bareDealing (Z.dealing G)) ans) t'.2)) t.2))
      ((Z.Bits × Op) :: Solver.kinds (bare G)) k (2 * (Y.perStep w * k + (G.N + 3) * (2 * n))) c
open Solver in
/-- **The reductions of both readings, after the step to one shape, are quantum programs** around a quantum adversary of
the game with shapes: the solvers of MSIS, of MLWE and SelfTargetMSIS for each rank, and of MLWE with a Gaussian secret and
SelfTargetMSIS for one target. A move costs twice the calls that it costs in `Lists.Solves`. -/
def SolvesAfter : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) E w, Y.Fit E w →
  ∀ (W : Widths) (σ0 : ℝ × ℝ) (u m : ℕ),
  RunsAfter Y sh Z E w (fun _ : Bytes => true) (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ => True)
    (passing fun x => call (Sum.inl x)) 1 (perMove (bare G) 0 + 7 * m) 1 ∧
  (∀ j, RunsAfter Y sh Z E w (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank (G := bare G) E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove (bare G) 0 + 2 * (G.L + 7 * m + 2)) 3 ∧
    RunsAfter Y sh Z E w (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank (G := bare G) E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove (bare G) 0 + 2 * (G.L + 3 * m + 2)) 3) ∧
  (∀ j, RunsAfter Y sh Z E w (fun _ : Bytes => true) (Tight.keySolver (G := bare G) E W σ0 u m j)
      (fun t : Tables (bare G) => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove (bare G) 0 + 3 * (G.L + 7 * m + 4)) 3) ∧
  RunsAfter Y sh Z E w (fun _ : Bytes => true) (Tight.sisSolver (G := bare G) E W u m)
      (fun t : Tables (bare G) => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove (bare G) 0 + 3 * (G.L + 7 * m + 4)) 3
/-- The cuts in `SolvesAfter` change nothing, and the forger of an identity key after `toLists` is a quantum program too. -/
def Rest : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) E w, Y.Fit E w →
  (∀ (𝒜 : Adversary Y sh Z) n m, Asks 𝒜 n m → let S := toFirst E (toLists 𝒜)
    Solver.cut m S = S ∧ (∀ j, ShortLived.cut m (toRank (G := bare G) E S j) = toRank (G := bare G) E S j) ∧
      Many.cut m (Tight.toMany (G := bare G) E S) = Tight.toMany (G := bare G) E S) ∧
  (Nonempty G.Γ.Sig → ∀ j : Fin Y.n, ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → Unit × Unit),
    Hop.Reduction ⟨σ, _, _, ν, first, host, last⟩ Move.isHash Sum.isLeft (fun 𝒜 : Adversary Y sh Z => Lists.toEuf (toLists 𝒜) j) data
      (fun _ => True) (fun t x => (routine t.1 x).via (Hop.readsBoth eufRoutine t.2)) [Dig × Cover G, Z.Bits × Op] 1
      (2 * Y.perStep w) 1)
/-- Each shape of the specification fits under one with at least as many nonces, key lots, kept lots and spare lots, the shape
of `G` itself is a shape, and the specification's sampler goes by kinds. -/
def Fits : Prop :=
  (∀ (G : Setting) (L ks ny x x' : ℕ), G.Λ = G.ks + G.ny + x' → 1 ≤ L → L ≤ G.L → 1 ≤ ks → ks ≤ G.ks → 1 ≤ ny → ny ≤ G.ny →
    x ≤ x' → ∃ S : Shape G, S.L = L ∧ S.ks = ks ∧ S.ny = ny ∧ S.Λ = ks + ny + x) ∧
  (∀ G : Setting, 1 ≤ G.L → 1 ≤ G.ks → 1 ≤ G.ny → G.ks + G.ny ≤ G.Λ →
    ∃ S : Shape G, S.L = G.L ∧ S.Λ = G.Λ ∧ S.ks = G.ks ∧ S.ny = G.ny ∧ ∀ b, S.anew b = b) ∧
  ∀ r n, ∃ Z : Kinds, ∀ G, Z.dealing G = Sampler.dealing G r n
/-- With the key lots of `G`, a session's lots keep their numbers, so the calls of hashes pass unchanged. -/
def Plain : Prop := ∀ (G : Setting) (S : Shape G), S.ks = G.ks → ∀ b, S.anew b = b
/-- **The one-target reading with numbers**, for classical adversaries, under the premises of `Tight.ListsAtRows`. -/
def TightAtRows : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) E w, Y.Fit E w →
  (Z.dealing G).Fit → ∀ row, G.OnRow row → Y.most ≤ 2 ^ 40 → ∀ (𝒜 : Adversary Y sh Z) (k n m : ℕ), Asks 𝒜 n m →
  (∀ i, Law.Calls Move.isHash (𝒜 i) k) → Y.calls w k n m ≤ 2 ^ 130 → let ℬ := toLists 𝒜
  chance 𝒜 ≤ forged ℬ + (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E ℬ))) +
    (1 + 1 / 2 ^ 23) * Tight.oneTarget (G := bare G) E (toFirst E ℬ) Y.most row.widths + 1 / 2 ^ 149
end RangeKeys.Shapes
