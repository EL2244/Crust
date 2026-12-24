import RobustTools.Statement.Accounts

/-! # Accounts with joined products: statements, steps and the claims of Lemma A

Section 2 of proofs/frazil-robust.md lets an account join its products. After the weights are known, the prover sums, for each *shared* factor, the weighted other
factors of all rows, and folds one product for each shared factor. This file states such accounts for any check rings, as `RobustTools/Statement/Forms` and `Accounts` do for plain
statements, and claims Lemma A of proofs/exact-robust.md for them with the same terms.

A statement lists its shared factors, which read the hand alone. Each row has one other factor for each of them, and may have products of its own, which are groups of one.
`spread` is the plain statement with all products listed one by one. It says what the rows mean, and all that reads no first claim is taken from it: wires, degree, places in use,
masks and the simulated parts. Only the first claim and the count of products are new. A shared factor stands on the right, and the weighted sum and `x₀` on the left.

**What stands.** All departures and limits of those two files stand. Each row has a pair of weights of its own, so the weights `ω_g ζ^i` of the first shortcut in section 5 are not
covered. Shared factors on the left, as in the first form of the check of the run, are not covered. The other factors of a row are a function on all numbers. No step of this file reads
them at a number with no shared factor, but a digest of the statement does. In a ring with no row the shared factors are tested for neither degree nor number, and again a digest alone
reads them (`Joined/Game`, where the terms have content). -/
noncomputable section
namespace RobustTables
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Used Straight Sound talk)
open RobustTools.Accounting (masked drawn)
open SeedEngine (Points Sets Triple Hashing)
open scoped Polynomial ENNReal
namespace Groups

/-- A row: products of its own, a rest, and the other factor beside each shared factor, by its number. -/
structure Row (η K : Type) extends Quad η K where other : ℕ → η → K
/-- The statement in one ring: the shared factors, inner forms, the number of small inputs, rows and block counts. -/
structure Grouped (η K : Type) where
  (shared : List (η → K)) (inner : List (Row η K)) (small : ℕ) (rows : List (Row (η × (ℕ → K)) K)) (blocks : List ℕ)

section OneRing
variable {η K : Type} [CommRing K]
/-- The row with all its products. -/
def Row.spread (q : Row η K) (shared : List (η → K)) : Quad η K := ⟨shared.mapIdx (fun g φ => (q.other g, φ)) ++ q.prods, q.rest⟩
namespace Grouped
variable (x : Grouped η K)
/-- The plain statement with the same rows, and all products one by one. -/
def spread : Claim η K := ⟨x.inner.map (·.spread x.shared), x.small, x.rows.map (·.spread (x.shared.map (· ∘ Prod.fst))), x.blocks⟩
/-- The rows without their shared factors. -/
def own : Claim η K := ⟨x.inner.map (·.toQuad), x.small, x.rows.map (·.toQuad), x.blocks⟩
/-- The other factors beside the shared factor `g`, in the order of the rows. -/
def others (g : ℕ) : List (η × (ℕ → K) → K) := x.inner.map (·.other g ∘ Prod.fst) ++ x.rows.map (·.other g)
/-- The number of products that are folded: one for each shared factor, and those of single rows. -/
def count : ℕ := x.shared.length + x.own.products.length
/-- At most `cap` rows, and block counts that fold the joined products and `x₀` to one wire. -/
def Ok (cap : ℕ) : Prop := x.spread.all.length ≤ cap ∧
  if x.spread.Plain then x.spread.blocks = [] else (∀ b ∈ x.spread.blocks, 1 ≤ b ∧ b ≤ 8) ∧ x.count < x.spread.blocks.prod
/-- The first claim for the weights `ω`. Each shared factor stands once, beside the weighted sum of its other factors. Then come the products of single rows and `x₀`. -/
def start (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) : Triple Unit K :=
  let c := x.own.start ω v x₀; let n := x.shared.length
  { X _ k := if k < n then ((x.others k).zipIdx.map fun y => ω y.2 * y.1 v).sum else c.X () (k - n)
    Y _ k := if k < n then (x.shared.map (· v.1)).getD k 0 else c.Y () (k - n)
    Z := c.Z }
end Grouped
/-- A plain statement, with no shared factor. -/
def lone (x : Claim η K) : Grouped η K := ⟨[], x.inner.map (⟨·, 0⟩), x.small, x.rows.map (⟨·, 0⟩), x.blocks⟩
end OneRing

/-! ## Steps 1 to 3, as for plain statements but for the first claim -/
abbrev Statement (G : Checks) := (c : G.Rg) → Grouped (G.η c) (G.K c)
section Steps
variable {G : Checks} (S : Statement G) (t : G.Talk) (c : G.Rg)
def spread : G.Statement := fun c => (S c).spread
def Valid : Prop := ∀ c, (S c).Ok G.cap
/-- The claim after `n` levels, on the hand `h`. -/
def folded (h : G.Held c) : ℕ → Triple Unit (G.K c)
  | 0 => (S c).start (omega t c) ((spread S c).wires h (said t c 0)) (h.2 .last)
  | n + 1 => (folded h n).next (G.node c) ((spread S c).blocks.getD n 0) ((spread S c).blocks.drop (n + 1)).prod ()
      (fun m => h.2 (.level n m) + said t c (n + 1) m) (coin t c (n + 1))
/-- `Δ = x Y - Z + ϑ (X - x)`, or `-Z` in a ring with no product. -/
def delta (h : G.Held c) : G.K c :=
  let d := folded S t c h (spread S c).blocks.length
  let x := said t c (depth (spread S) + 1) 0
  if (spread S c).Plain then -d.Z () else x * d.Y () 0 - d.Z () + coin t c (depth (spread S) + 1) * (d.X () 0 - x)
/-- The next part of an honest prover with the hand `h`. -/
def part (h : G.Hand) : G.Part := fun c m =>
  let n := t.length
  if Used (spread S) c n m then
    if n = 0 then ((spread S c).inner[m]?.map (·.eval (h c).1)).getD 0 - (h c).2 (.input m)
    else if n ≤ depth (spread S) then (folded S t c (h c) (n - 1)).part (G.node c) ((spread S c).blocks.getD (n - 1) 0) ((spread S c).blocks.drop n).prod
      (G.node c m) () - (h c).2 (.level (n - 1) m)
    else (folded S t c (h c) (spread S c).blocks.length).X () 0
  else 0
/-- The message of an honest prover with its coins. It sends nothing if a row is not zero on its points. -/
def prove {Q Dg : Type} {R : Q → Type} (hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)) (h : G.Hand) (st : Dg) : Prog Q R (Option G.Talk) :=
  if Sound (spread S) h (part S [] h) then talk (spread S) hash (fun t => pure (part S t h)) (depth (spread S) + 2) st [] else pure none
/-- The error of the claim after the parts so far, and `Δ` after the last one. -/
def slip (h : G.Held c) : G.K c :=
  if t.length ≤ depth (spread S) + 1 then
    let n := min (t.length - 1) (spread S c).blocks.length
    (folded S t c h n).error (if (spread S c).Plain then 0 else ((spread S c).blocks.drop n).prod)
  else delta S t c h
/-- In each ring with a false row the error is not zero. -/
def Caught (h : G.Hand) : Prop := t = [] ∨ ∀ c, ¬ (spread S c).Holds ((spread S c).wires (h c) (said t c 0)) → slip S t c (h c) ≠ 0
/-- A whole message on a valid statement has a false row in a ring where `Δ` is zero. -/
def Fooled (h : G.Hand) : Prop :=
  Valid S ∧ t.length = depth (spread S) + 2 ∧ ∃ c, ¬ (spread S c).Holds ((spread S c).wires (h c) (said t c 0)) ∧ delta S t c (h c) = 0
end Steps

/-! ## Messages and answers, as in `RobustTools/Statement/Accounts` -/
section Acts
variable {H : Type} [Fintype H] {f : ℕ} (G : Accounting H f)
/-- An honest `j` proves a statement, or holder `l` answers on a summary of `j`. -/
inductive Act
  | prove (j : H) (st : G.Dg) (S : Statement G.toChecks) (h : H → G.Hand)
  | answer (j : H) (sm : G.Sm) (l : H) (y : G.Masks → H → G.veils.Vals)
variable {G} in
@[reducible] def Act.Ans : Act G → Type | .prove .. => Option G.Talk | .answer .. => G.veils.Vals
/-- The answers, the points under each label, the accounts of honest provers, and whether the caller has fouled. -/
structure Log where
  (said : G.veils.Said) (first : H → G.Sm → Option (G.Masks → H → G.veils.Vals))
  (proved : H → G.Dg → Option (Statement G.toChecks × (H → G.Hand) × Option G.Talk)) (foul : Prop)
variable {G}
def Log.start : Log G := ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none, False⟩
/-- The promises of the caller are those for plain statements. -/
def Log.Fouls (L : Log G) : Act G → Prop
  | .prove j st S h => j ∈ G.corrupt ∨ L.proved j st ≠ none ∨ ¬ (Valid S ∧ Straight (spread S) ∧ depth (spread S) ≤ G.deep ∧
      Sound (spread S) (h j) (part S [] (h j)) ∧ ∀ c, (spread S c).inner.length ≤ G.wide ∧ Fit (G.pts c) (G.forms c) Set.univ f (h · c) ∧
        ∀ i < (spread S c).small, part S [] (h j) c i ∈ (G.emb c).range)
  | .answer j sm l y => l ∈ G.corrupt ∨ (∃ y', L.first j sm = some y' ∧ y' ≠ y) ∨
      if j ∈ G.corrupt then ∃ w, (∃ c, ¬ Lies (G.pts c) Set.univ f (y w · c)) ∨ ∃ l' ∈ G.corrupt, y w l' ≠ y 0 l'
      else ¬ ∃ st S h t, L.proved j st = some (S, h, some t) ∧ ∃ k : H → G.veils.Vals,
        (∀ c, (G.pts c).Shares ((G.pts c).x j) Set.univ f (k · c) 0) ∧ ∀ w l c, y w l c = delta S t c (masked w j st (spread S) l (h l) c) + k l c
variable {Q : Type} {R : Q → Type} (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins))
/-- The honest steps on the streams `w` and `ω`. -/
def real (w : G.Masks) (ω : G.veils.Table) : (x : Q ⊕ Act G) → Prog Q R (Two R Act.Ans x)
  | .inl z => call z
  | .inr (.prove j st S h) => prove S hash (masked w j st (spread S) j (h j)) st
  | .inr (.answer j sm l y) => pure (Veiling.answer ω j sm l (y w l))
/-- The simulation. A message reads the shape of the statement alone, and an answer reads the values on `C` alone. -/
def ideal : (x : Q ⊕ Act G) → Log G → Prog Q R (Two R Act.Ans x × Log G)
  | .inl z, L => (·, L) <$> call z
  | .inr (.prove j st S h), L => do
    let t ← talk (spread S) hash (fun t => sample (drawn (spread S) t)) (depth (spread S) + 2) st []
    pure (t, { L with proved := update L.proved j (update (L.proved j) st (some (S, h, t))), foul := L.foul ∨ L.Fouls (.prove j st S h) })
  | .inr (.answer j sm l y), L => do
    let u ← sample (unif G.veils.Vals)
    let m := L.said.next j sm l (fun l' => y 0 l') u
    pure (m, { L with
      said := L.said.note j sm l m, first := update L.first j (update (L.first j) sm (some y)), foul := L.foul ∨ L.Fouls (.answer j sm l y) })
end Acts
end Groups
open Groups

/-- **The error does not change.** On each length that holds the products, the first claim has the weighted sum of the rows for its error, in the joined form and in the plain one. -/
def JoinedError : Prop := ∀ (η K : Type) [CommRing K] (x : Grouped η K) (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) (n n' : ℕ), x.count ≤ n → x.spread.products.length ≤ n' →
  (x.start ω v x₀).error n = (x.spread.all.map fun y => ω y.2 * y.1.eval v).sum ∧ (x.start ω v x₀).error n = (x.spread.start ω v x₀).error n'

/-- **Plain statements are the case of groups of one.** With no shared factor all steps are those for plain statements. -/
def JoinedAlone : Prop := ∀ (G : Checks) (S : G.Statement) (t : G.Talk), let S' : Statement G := fun c => lone (S c)
  spread S' = S ∧ (Valid S' ↔ Checks.Valid S) ∧ part S' t = Checks.part S t ∧ delta S' t = Checks.delta S t ∧ ∀ h, Fooled S' t h ↔ Checks.Fooled S t h

/-- **A summary fixes `Δ`.** It is affine in the wires. Up to its constant term it reads only the shared factors, the other factors and the rests without their constants, the number
of inputs, the block counts, the coins and `x`, and no input. -/
def JoinedDelta : Prop := ∀ (G : Checks) (S S' : Statement G) (t t' : G.Talk) (c : G.Rg), G.Ok → Straight (spread S) →
  Affine (G.forms c) (delta S t c) ∧ ((∀ c, (S c).blocks = (S' c).blocks) → (S c).inner.length = (S' c).inner.length →
    List.Forall₂ RobustTools.Alike (S c).shared (S' c).shared →
    List.Forall₂ (fun y y' => List.Forall₂ (fun z z' => RobustTools.Alike z.1 z'.1 ∧ RobustTools.Alike z.2 z'.2) y.1.prods y'.1.prods ∧
      RobustTools.Alike y.1.rest y'.1.rest) (spread S c).all (spread S' c).all →
    t.map (·.2 c) = t'.map (·.2 c) → said t c (depth (spread S) + 1) 0 = said t' c (depth (spread S) + 1) 0 → RobustTools.Alike (delta S t c) (delta S' t' c))

/-- **A true account has `Δ(j) = 0`,** on all coins. -/
def JoinedTrue : Prop := ∀ (G : Checks) (S : Statement G) (t : G.Talk) (h : G.Hand), G.Ok → Valid S → t.length = depth (spread S) + 2 →
  (∀ n (hn : n < t.length), t[n].1 = part S (t.take n) h) → Sound (spread S) h (part S [] h) → ∀ c, delta S t c (h c) = 0

/-- **Each call frees a false account with chance at most `14/k` for each ring,** and a whole message that is caught is not fooled. -/
def JoinedRounds : Prop := ∀ (G : Checks) (S : Statement G) (t : G.Talk) (h : G.Hand), G.Ok → Valid S → Caught S t h →
  ¬ Fooled S t h ∧ ∀ e, mean (unif G.Coins) (fun a => ind (¬ Caught S (t ++ [(e, a)]) h)) ≤ G.perCall

/-- **Joined accounts are sound under hashed coins** (Lemma A (a)), in the game of `RobustTools.AccountsSound` and with its terms. -/
def JoinedSound : Prop := ∀ (G : Checks) (Name Dg : Type) [Fintype Dg] [Nonempty Dg] (claim : Name → Statement G), G.Ok →
  ∀ (A : Prog (Named.Ask Name (Dg → G.Hand) Dg G.Part) (Named.Ask.Ans G.Coins) (Name × List G.Part)) (Q : ℕ),
    let game := Named.cheats G.Coins (fun x v g t => Fooled (claim x) t (v g)) A
    game.Calls (fun _ => true) Q → (Hashing.oracle _).law game True ≤ Q * G.perCall + 2 * Q ^ 2 / Fintype.card Dg

/-- **The view of joined accounts** (Lemma A (b)). Whatever answers the hash, the honest steps on uniform streams and the simulation give each caller one distribution off a foul. -/
def JoinedAccounts : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q : Type) (R : Q → Type) (E : Env Q R)
    (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (α : Type) (A : Prog (Q ⊕ Act G) (Two R Act.Ans) α),
  Within ((unif (G.Masks × G.veils.Table)).bind fun w => E.law (A.via (real hash w.1 w.2))) (E.law (A.serve (ideal hash) .start)) (·.foul) 0

/-- **A joined account ends with the right name** (Lemma A (a) and (c), on values), as in `RobustTools.AccountVerdict`. -/
def JoinedVerdict : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Checks) (S : Statement G) (t : G.Talk) (c : G.Rg) (π : Points H (G.K c))
    (a : G.K c) (C T : Finset H) (h : H → G.Hand) (j : H) (p : Sets H f → G.K c) (z : H → G.K c) (g : (G.K c)[X]),
  G.Ok → Valid S → Straight (spread S) → t.length = depth (spread S) + 2 → Fit π (G.forms c) Set.univ f (h · c) → #C ≤ f →
  (∀ l ∉ C, z l = delta S t c (h l c) + veil π a j p l) → 2 * f + 1 ≤ #T → g.natDegree ≤ f → (∀ l ∈ T, g.eval (π.x l) = z l) →
    ((∀ n (hn : n < t.length), t[n].1 = part S (t.take n) (h j)) → Sound (spread S) (h j) (part S [] (h j)) → g.eval (π.x j) = 0) ∧
    (¬ (spread S c).Holds ((spread S c).wires (h j c) (said t c 0)) → ¬ Fooled S t (h j) → g.eval (π.x j) ≠ 0)

end RobustTables
