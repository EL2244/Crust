import SeedEngine.Setup.Statement.Stored

/-! # The engine as specified: a dealer that derives all keys from fresh bytes

In section 7 of `specs/seed-engine.md` a dealer draws 64 fresh bytes. Their hash with the terms is a salt, which each holder hashes with the terms and the origin of its dealer to the name of the deal (here the salt itself is the name), a further hash
gives one key, and `F` under this key gives each pair key and each key of a set. This file states the dealer in this form and takes it to the
ideal step of `Setup.Statement.Ideal`. Both hashes are random oracles with classical calls.

**Model.** The dealer is honest, erases its bytes and keys, and reaches honest holders on private and authentic links. Corrupt
holders get their keys at once. The environment says when an honest holder takes its keys. It opens a run for each honest holder
before the deal, which shows nothing. A holder takes keys under a name once. Labels name parties and sets, where the specification writes
places in the list of holders. The two agree where all terms list the same holders in one order with one family.

**Not covered.** Corrupt dealers, whose keys no honest holder stores here, a copied name that shuts out the true keys, and a game with
both dealers and runs on a KEM. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common
open GyreHelped.Links (eachOf)
open SeedEngine.Keyed (fetch)
open Setup Setup.Setting

variable {P : Setup.Setting}

/-- The names of dealt keys: pairs and sets. -/
abbrev Dealt (P : Setup.Setting) := Sym2 P.H ⊕ P.S

/-- The fresh bytes of a deal, `F` under the key of the dealer, and `F` under pair keys. Both read the name of the deal. -/
structure Dealing (P : Setup.Setting) where
  Fresh : Type
  [fresh : Fintype Fresh] [fresh' : Nonempty Fresh]
  derive : P.K → P.Dg × Dealt P → P.K
  F : P.K → (y : (P.Dg × Sym2 P.H) × P.X) → P.Out y.2

attribute [instance] Dealing.fresh Dealing.fresh'

namespace Dealing
variable (D : Dealing P)

/-- Inputs of the hash for names of deals, and of the hash for the key of the dealer. -/
abbrev Hash := P.Terms × D.Fresh ⊕ D.Fresh
/-- The answers. -/
abbrev Hash.Ans : D.Hash → Type := Two (fun _ => P.Dg) fun _ => P.K
/-- They are uniform. -/
def Hash.law : (z : D.Hash) → PMF (Hash.Ans D z)
  | .inl _ => unif P.Dg
  | .inr _ => unif P.K

/-- The messages of the environment. -/
inductive Post (D : Dealing P)
  /-- The caller of party `i` names the terms on which it takes keys. -/
  | wait (m : P.Id) (i : P.H) (τ : P.Terms)
  /-- The dealer deals, to these runs of the honest holders. -/
  | deal (τ : P.Terms) (runs : P.H → P.Id)
  /-- A run takes its keys. -/
  | take (m : P.Id)
  | hash (z : D.Hash)

variable {D} in
/-- The answers. A deal shows its name and the keys of corrupt holders. -/
@[reducible] def Post.Ans : D.Post → Type
  | .wait .. => Unit
  | .deal .. => Option (P.Dg × (Dealt P → Option P.K))
  | .take _ => Prop
  | .hash z => Hash.Ans D z

/-- An environment. -/
abbrev Network := Prog (D.Post ⊕ P.Look) (Two Post.Ans Look.Ans)
end Dealing
open Dealing

/-- The state of a run. It reads only the keys of its party. -/
inductive Taker (P : Setup.Setting)
  | unused
  | waiting (i : P.H) (τ : P.Terms)
  | sent (h : P.Head) (keys : Dealt P → P.K)
  | stored (h : P.Head) (keys : Dealt P → P.K)

/-- A corrupt holder gets the key. -/
def Shown (τ : P.Terms) : Dealt P → Prop
  | .inl a => ¬ a.IsDiag ∧ (∀ j ∈ a, j ∈ P.holders τ) ∧ ¬ Quiet a
  | .inr U => ¬ Hidden τ U

section Code
variable (D : Dealing P) {Q α : Type} {R : Q → Type} (make : ℕ → P.Terms → Prog Q R (P.Dg × (Dealt P → P.K)))
  (hash : (z : D.Hash) → Prog Q R (Hash.Ans D z))

/-- The dealer and the holders. Here `make` gives the name and the keys of the deal with a number. The state counts the deals. -/
def posts : (c : D.Post) → ℕ × (P.Id → Taker P) → Prog Q R (c.Ans × ℕ × (P.Id → Taker P))
  | .wait m i τ, s => pure ((), if s.2 m = .unused ∧ i ∉ P.corrupt ∧ i ∈ P.holders τ then (s.1, update s.2 m (.waiting i τ)) else s)
  | .deal τ runs, s =>
    if ∀ j ∈ P.holders τ \ P.corrupt, s.2 (runs j) = .waiting j τ then
      (fun a => (some (a.1, fun y => if Shown τ y then some (a.2 y) else none), s.1 + 1, fun m =>
        if h : ∃ j ∈ P.holders τ \ P.corrupt, runs j = m then .sent ⟨h.choose, τ, a.1⟩ a.2 else s.2 m)) <$> make s.1 τ
    else pure (none, s)
  | .take m, s => pure (
    match s.2 m with
    | .sent h keys => if ∃ m' h' keys', s.2 m' = .stored h' keys' ∧ h'.party = h.party ∧ h'.name = h.name then (False, s)
      else (True, s.1, update s.2 m (.stored h keys))
    | _ => (False, s))
  | .hash z, s => (·, s) <$> hash z

/-- Only a run that has stored shows its keys or reads its pair keys. -/
def shows (s : P.Id → Taker P) : (c : P.Look) → c.Ans
  | .result m => match s m with
    | .stored h keys => some ⟨h, fun U => if h.party ∈ P.members h.terms U then some (keys (.inr U)) else none⟩
    | _ => none
  | .read m l y => match s m with
    | .stored h keys => if l ∈ (P.holders h.terms).erase h.party then
        some (D.F (keys (.inl s(h.party, l))) ((h.name, s(h.party, l)), y)) else none
    | _ => none

/-- The environment with the dealer and the holders. -/
def dealing (A : D.Network α) : Prog Q R α := Prod.fst <$> A.serve (σ := ℕ × (P.Id → Taker P)) (fun
  | .inl c, s => posts D make hash c s
  | .inr c, s => pure (shows D s.2 c, s)) (0, fun _ => .unused)
end Code

variable (D : Dealing P)

/-- **The real world.** -/
def dealtFresh (A : D.Network Prop) : ℝ := (Env.random (Hash.law D)).Pr (dealing D (fun _ τ => do
  let s ← sample (unif D.Fresh)
  let n : P.Dg ← call (R := Hash.Ans D) (.inl (τ, s))
  let k : P.K ← call (R := Hash.Ans D) (.inr s)
  pure (n, fun y => D.derive k (n, y))) call A)

/-- The game for the solvers against `F` under the keys of the dealer. Names are uniform, and each key is a call that holds the number of its deal. -/
def masters (A : D.Network Prop) : Prog (ℕ × P.Dg × Dealt P) (fun _ => P.K) Prop :=
  aside (Hash.law D) (dealing D (R := Two (fun _ => P.K) (Hash.Ans D)) (fun d _ => do
    let n ← sample (unif P.Dg)
    (n, ·) <$> eachOf fun y => .ask (.inl (d, n, y)) .ret) (fun z => .ask (.inr z) .ret) A)

/-- What the simulator tells the ideal step: the runs of a deal join its name, and a run that takes its keys stores. -/
def reports : (c : D.Post) → c.Ans → (P.Id → Taker P) → Prog P.Adv (fun _ => Unit) Unit
  | .deal τ runs, some a, _ => (P.holders τ \ P.corrupt).toList.forM fun j => call (R := fun _ => Unit) (Adv.join (runs j) a.1)
  | .take m, ok, s =>
    match s m with
    | .stored h keys => if ok then
        call (.store m (fun U => keys (.inr U)) fun j l y => D.F (keys (.inl s(j, l))) ((h.name, s(j, l)), y)) else pure ()
    | _ => pure ()
  | _, _, _ => pure ()

/-- **The simulator** runs the same code on uniform names and keys, with a random function for both hashes. -/
def dealtSimulator : P.Simulator D.Post Post.Ans where
  σ := (ℕ × (P.Id → Taker P)) × ((z : D.Hash) → Option (Hash.Ans D z))
  first := .pure ((0, fun _ => .unused), fun _ => none)
  act c s := do
    let r ← (posts D (fun _ _ => sample (unif (P.Dg × (Dealt P → P.K)))) call c s.1).serve (fetch (Hash.law D)) s.2
    reports D c r.1.1 r.1.2.2
    pure (r.1.1, r.1.2, r.2)

variable {D} in
/-- The message opens a run. -/
def Dealing.Post.opens : D.Post → Option (P.Id × P.H × P.Terms)
  | .wait m i τ => some (m, i, τ)
  | _ => none

variable {D} in
/-- The deals, and the calls of the two hashes. -/
def Dealing.Post.deals : D.Post → Bool
  | .deal .. => true
  | _ => false
variable {D} in
@[inherit_doc Dealing.Post.deals] def Dealing.Post.hashes : D.Post → Bool
  | .hash _ => true
  | _ => false

/-- One PRF term for each of `d` deals, and one for each run and peer as in `Setup.Dealer`. -/
def dealtTerms (A : D.Network Prop) (d : ℕ) : ℝ :=
  prfTerms (Y := fun _ => P.K) D.derive d (masters D A) +
    prfTerms D.F (Fintype.card P.Id * Fintype.card P.H) (dealt Post.opens (dealtSimulator D) id A)

/-- Fresh bytes that one of `q` calls holds or that repeat, and names that repeat. -/
def dealtCost (d q : ℕ) : ℝ := d * (q + d) / Fintype.card D.Fresh + d ^ 2 / Fintype.card P.Dg

/-- **The dealer of the specification realizes the ideal step.** -/
def DealtFresh : Prop := ∀ (P : Setup.Setting), P.Ok → ∀ (D : Dealing P) (A : D.Network Prop) (d q : ℕ),
  A.Calls (Sum.elim Post.deals fun _ => false) d → A.Calls (Sum.elim Post.hashes fun _ => false) q →
  dealtFresh D A ≤ (idealWith Post.opens (dealtSimulator D)).Pr A + dealtTerms D A d + dealtCost D d q

/-- **The calls of a solver for the key of a deal:** one for each pair and each name of a set. A party with itself counts as a pair too, so `N` parties have `N (N + 1) / 2` pairs. -/
def DealtCalls : Prop := ∀ (P : Setup.Setting) (D : Dealing P) (A : D.Network Prop) (n : ℕ),
  (Setup.solver (Y := fun _ => P.K) D.derive n (masters D A)).Calls Sum.isRight (Fintype.card (Dealt P))

end SeedEngine.Specified
