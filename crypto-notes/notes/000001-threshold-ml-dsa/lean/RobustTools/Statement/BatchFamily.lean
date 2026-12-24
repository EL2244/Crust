import RobustTools.Statement.BatchSimulator
/-! # Tools for robust signers on seeds: batches on several numbers of slots

A batch among `M` preparers packs on `M - 2f` slots, reads no wire of the signing key, and carries a part only under the list of preparers that
made it. This file treats a variant of the protocol, in which the batches on one number of slots form a setting of their own, and puts
several settings side by side.

**Departures from proofs/exact-robust.md.**
* Each setting has a functionality, a set-up, hashes, hidden streams, keys for pads and covers, and salts of its own. That file has one of
  each, and there the request alone names the preparers, after the salts are drawn, as in proofs/seed-engine.md. Nothing ties the settings to each other. The
  step to one hash and one set-up is not claimed, so collisions across settings have
  no term, and the claim bounds no design that shares them.
* All wires of a setting with bundles lie in at most `M - 2f` slots. In proofs/exact-robust.md gates also lie in further slots. Such batches fit no setting as written.
* A setting has one family of sets for covers. That file takes few anchors by rank in each list, which no single family gives. So a
  setting uses more keys and sends more covers than that file, or there is one setting for each list.
* The bound is a sum, and a call that may go to any setting counts in each. With `f + 1` settings the bound grows by this factor, and the
  figure `2⁻¹²⁰` of `BatchesAtSize` does not carry over. The limits of `Batches` hold in each setting, and the draws have no sampler. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Setting residues)
open SeedEngine.Setting

section Family
variable {K : Type} {Q : K → Type} {R : ∀ k, Q k → Type}
/-- Environments side by side. Each starts at its first call. -/
def family (W : ∀ k, Env (Q k) (R k)) : Env (Σ k, Q k) fun x => R x.1 x.2 where
  σ := ∀ k, Option (W k).σ
  start := .pure fun _ => none
  answer x s := ((s x.1).elim (W x.1).start .pure).bind fun t => ((W x.1).answer x.2 t).map fun r => (r.1, update s x.1 (some r.2))
/-- A mark on the calls of one environment. -/
def markAt (k : K) (o : Q k → Bool) : (Σ k, Q k) → Bool := fun x => if h : x.1 = k then o (h ▸ x.2) else false
/-- A value that is read from the calls and answers of one environment. -/
def readOf {β : Type} (k : K) (φ : (c : Q k) → R k c → Option β) : (x : Σ k, Q k) → R x.1 x.2 → Option β
  | ⟨k', c⟩, a => if h : k' = k then (h ▸ φ : (c : Q k') → R k' c → Option β) c a else none
end Family

namespace Extra
variable {G : Setting} [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching)
/-- The parties as an environment. -/
def realWorld : Env E.Call (Call.Ans E) :=
  let hash (z : G.Hash) := call (R := Two (Setting.Hash.Ans G) fun _ : E.Hash => G.Dg) (.inl z)
  { σ := (E.Mem × E.Held) × (E.beside G.oracle).σ
    start := (unif (G.Table × E.Marks)).bind fun t => (E.beside G.oracle).start.map
      ((.start, ⟨t, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩), ·)
    answer := under (E.beside G.oracle).answer
      (front X hash (fun z => call (R := Two (Setting.Hash.Ans G) fun _ => G.Dg) (.inr z)) (parties X hash) False) }
/-- The simulator over the functionality as an environment. -/
def idealWorld : Env E.Call (Call.Ans E) :=
  let up (c : G.Both) := call (R := Two (Both.Ans G) fun _ : E.Hash => G.Dg) (.inl c)
  (E.beside (func X M)).served (front X (fun z => up (.inr (.hash z)))
    (fun z => call (R := Two (Both.Ans G) fun _ => G.Dg) (.inr z)) (simulator X M up) True)
    (.start, ⟨⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, none, [], fun _ => none,
      fun _ => none, fun _ _ => none, fun _ => none⟩)
/-- The kinds of calls with their counts, as in `Counts.Bound`. -/
def Counts.kinds (N : Counts) : List ((E.Call → Bool) × ℕ) :=
  [(fun | .inl (.inl _) => true | _ => false, N.hashes), (fun | .inl (.inr (.inl (.commit ..))) => true | _ => false, N.leaves),
    (fun | .inl (.inr (.inl (.root ..))) => true | _ => false, N.tops), (fun | .inl (.inr (.inr _)) => true | _ => false, N.latches),
    (fun | .inr (.draw _) => true | _ => false, N.salts), (fun | .inr (.start ..) => true | _ => false, N.starts),
    (fun | .inr (.root ..) => true | _ => false, N.roots), (fun | .inr (.list ..) => true | _ => false, N.lists),
    (fun | .inr (.reply ..) => true | _ => false, N.replies), (fun | .inr (.ready ..) => true | _ => false, N.readies)]
end Extra

/-- **These environments are the two sides of `Batches`.** -/
def BatchWorlds : Prop := ∀ (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching) (α : Type)
  (A : Prog E.Call (Extra.Call.Ans E) α), (E.realWorld X).law A = E.real X A ∧ (E.idealWorld X M).law A = E.ideal X M A

/-- **Batches in several settings side by side.** If each setting meets the premises of `Batches`, parties and simulators lie within the sum
of the bounds. -/
def BatchesApart : Prop := ∀ (K : Type) [Fintype K] (G : K → Setting) [∀ k, (G k).Chosen] [∀ k, Subsingleton (G k).Entry]
    [∀ k, Subsingleton (G k).Read] (E : ∀ k, Extra (G k)) (X : ∀ k, (G k).Profile) (M : ∀ k, (G k).Program → (G k).Matching) (link : K → ℕ),
  (∀ k, (G k).Ok ∧ (X k).Ok (M k) ∧ (∀ x y, (X k).parse x = some y → Extra.Robust y.prog) ∧ 1 ≤ (E k).least ∧
    (∀ c, (E k).least ≤ residues ((G k).ring c).Λ) ∧ (link k = 1 ∨ ∀ x y, (X k).parse x = some y → ¬ y.prog.Linked)) →
  ∀ (α : Type) (A : Prog (Σ k, (E k).Call) (fun x => Extra.Call.Ans (E x.1) x.2) α) (N : K → Extra.Counts),
    (∀ k, (∀ y ∈ (N k).kinds (E k), A.Calls (markAt k y.1) y.2) ∧ Few (readOf (R := fun k => Extra.Call.Ans (E k)) k Extra.Call.taken) (N k).names A ∅) →
    statDist ((family fun k => (E k).realWorld (X k)).law A) ((family fun k => (E k).idealWorld (X k) (M k)).law A) ≤
      ∑ k, (E k).bound (X k) (N k) (link k)

end RobustTools
