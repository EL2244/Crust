import Refine.NilasRoot.Statement.Game
import Refine.Nilas.Statement.Stock
import Nilas.Statement.Quantum
/-!
# Under a root, with FIPS 204 as the identity scheme

The game of `Statement/Game.lean` shows the coins of each identity signature at a corruption, so the model's identity scheme
`Y.I` puts them before its signatures. `CoinsUnseen` says that this costs nothing for the adversary of Nilas's game that the
root's reduction gives: the forger for each party refuses to corrupt it and never shows its coins. So with calls that are FIPS
204's, as in `Refine.Nilas.Code.SecureStock`, the identity term is a forgery against the standard's algorithms, with the bounds on
loops that are named there. `Refine.Nilas.Code.Outer` holds for these forgers too.

Each solver below the root's term plays the root's whole game, and only calls of `H` are counted. It also runs the face's tests `holds`
and `anchors` and the tester's program and functions. So the terms mean something where all these are cheap, which a reader checks
in their text.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas Refine.Nilas.Code Fips204
open _root_.NilasRoot (Root sharedH labelled asNilas toLeaf toRoot)

/-- The adversary of Nilas's game that the root's reduction gives. -/
def toNilas {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} (F : Face Y root) {C : Outside Y}
    (W : Tester C) (mat : Rho × Mat → Rho → Mat) (n : ℕ) (A : Adversary F) : Nilas.Adversary Y.P Y.I :=
  asNilas Y.P Y.I ((toLeaf (join F n) Prod.fst fun o _ => o.2).run (toJoin F W mat A))

/-- **The shown coins cost nothing under a root.** The forger for party `p` has the same chance against signatures with no coins,
when it puts zeros in their place. -/
def CoinsUnseen : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) (root : Root (sharedH.sum Z₀)) (F : Face Y root)
  (C : Outside Y) (W : Tester C) (mat : Rho × Mat → Rho → Mat) (n p : ℕ) (A : Adversary F) (E : Env Bytes fun _ => Out),
  let B := toNilas F W mat n A
  Y.I.euf E (Nilas.toEuf Y.P Y.I n p B) = Y.bare.euf E (blind (Nilas.toEuf Y.P Y.I n p B))

/-- **Under a root, the code is unforgeable if the root and ML-DSA are**, counted on lists of the game's threshold and set. The premises and small terms are those of `SecureAtRows` and
`Refine.Nilas.Code.SecureStock`. A forgery against the code costs a forgery against the root, one against the standard's ML-DSA for
one of the `n` identity keys, or ML-DSA-65's own MSIS, MLWE or SelfTargetMSIS. At ML-DSA-65 each forger of the standard is bounded in
turn by one on ideal draws, for at most `2^64` moves. This step adds for each key the chance that ExpandA passes its bound and `2^-126`,
which is `2^-119` at `n = 128` and far above the other small terms. The root's term stays as the root's game has it. -/
def SecureStock : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (Z₀ : _root_.NilasRoot.Oracles)
  [∀ z, Countable (Z₀.V z)] (root : Root (sharedH.sum Z₀)) (F : Face Y root) (W : Tester S.toOutside) (n q N U w w₀ qI : ℕ)
  (A : Adversary F), Y.Ok → Y.K.Standard G Λ (Mldsa.par Y.ids) → (∀ k m σ, NoDraw (Y.K.verify k m σ)) → Counted A q N U w →
  Nilas.Bounded Y.I qI → (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) → root.toChallenger.Works true Sum.isLeft w₀ →
  let mat := fun a => matrixOf (S.G' a) Mldsa.used; let J := join F n; let D := toJoin F W mat A
  let B := toNilas F W mat n A; let test := 1 + 128 * qI; let q' := q + test * N + (w₀ + test) * (N + 1)
  Nilas.calls Y.P n q' N w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  chance F S.toOutside n A ≤ ENNReal.ofReal (J.rootTerm D + mainTerms Λ G n U w 1.004 B + 1 / 2 ^ 203) + n / 2 ^ 256 ∧
  ∀ p, let F' := forger Λ n p B
    (∀ pk, (F' pk).Calls (·.isLeft) (Nilas.calls Y.P n q' N w qI) ∧ (F' pk).Calls (·.isRight) N) ∧
    (Y.ids = .MlDsa65 → N ≤ 2 ^ 64 → againstStandard G (Mldsa.par Y.ids) F' ≤ againstIdeal G F' + matrixFails G Mldsa.used + 1 / 2 ^ 126)
/-- **The same against quantum adversaries**, at the classical shadow of an adversary with `q` calls in superposition in `d` layers
and `h` classical calls. The count `h'` adds the approvers' calls and the root's calls of `H`, and `M` adds the reductions' own. The root's
calls of its own oracles are not in these counts. Each forger of the standard asks for at most `N` signatures. At ML-DSA-65 it is bounded in
turn by one on ideal draws, in root form. At `q = 2^128` and `d = 2^64` the term outside the root is `2^-31`. No bound on the ideal advantage lies under a search among
challenges, estimated at `d q / 2^225`, which is `2^-33` there. With the ideal advantage at this floor, the chance that ExpandA passes its bound under `G` far below it and at most `2^64` moves, the step adds about `2^-46.5`, and the bound is about `2^-33` a key, or
`2^-26` at `n = 128`, where the printed terms are `2^-122` and `2^-127` (at `U = 2^40` and `M` near `2^128`). These figures are computed outside
Lean. Only `M` caps the moves (near `2^105` at `M = 2^128` and `qI = 36008`), the first bound is void from `M = 2^169` on and, by the same search, once `U d M` nears `2^225` (at these counts from about `2^33` Offers), and the term `N^2 / 2^256` inside the root passes `2^-33` near `N = 2^112`. The
step says nothing from `d q = 2^254` on. `Solvers` makes the terms advantages of quantum programs, under
two more premises on the root. `SolversFit` shows them for one stock signer and both forms of Moulin, and no claim does for Rime, Graupel
or Gyre's engine. -/
def SecureStockQuantum : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (Z₀ : _root_.NilasRoot.Oracles)
  [∀ z, Countable (Z₀.V z)] (root : Root (sharedH.sum Z₀)) (F : Face Y root) (W : Tester S.toOutside) (n N U w w₀ qI : ℕ)
  (A : Attacker F) (q d h M : ℕ), Y.Ok →
  Y.K.Standard G Λ (Mldsa.par Y.ids) → (∀ k m σ, NoDraw (Y.K.verify k m σ)) → A.Caps Move.isOracle 1 q d h →
  (∀ i, (A.shadow i).Calls (fun x => !x.isOracle) N ∧ (A.shadow i).Calls Move.isOffer U ∧
    Leaves (fun o => o.sigs.length ≤ w) (A.shadow i)) →
  Nilas.Bounded Y.I qI → (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) → root.toChallenger.Works true Sum.isLeft w₀ →
  let mat := fun a => matrixOf (S.G' a) Mldsa.used; let J := join F n; let D := toJoin F W mat A.shadow
  let B := toNilas F W mat n A.shadow; let test := 1 + 128 * qI; let h' := h + test * (N + 2) + (w₀ + test) * (N + 2)
  q + h' + Nilas.own Y.P n N w qI ≤ M → d ≤ q → U ≤ M → M ≤ 2 ^ 256 →
  chance F S.toOutside n A.shadow ≤ ENNReal.ofReal (J.rootTerm D + mainTerms Λ G n U w 1.006 B + M ^ 3 / 2 ^ 506 +
    U * (d + 1) * M / 2 ^ 359) + n / 2 ^ 256 ∧
  ∀ p, Sends Sum.isLeft (forger Λ n p B) N ∧ (Y.ids = .MlDsa65 → √(againstStandard G (Mldsa.par Y.ids) (forger Λ n p B)) ≤
    √(againstIdeal G (forger Λ n p B) + Fips204.inner G Mldsa.used q d (h' + Nilas.own Y.P n N w qI) N) + Fips204.outer q d N)

/-! ## The reductions as quantum programs -/
section
variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} (F : Face Y root) (C : Calls Y)
  (W : Tester C.toOutside) (n : ℕ) (kinds₀ : List Type)
/-- The reduction `S` of the model, run on `toNilas`, answers a call of one of the root's oracles by a private random function, and each other
call by the routine of `S`, with `k` calls. A slot of the usual model costs `2 k` calls, and a move at most `m` calls. -/
def Solves {I' Q' α' T Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (o' : Q' → Bool)
    (S : Nilas.Adversary Y.P Y.I → I' → Prog Q' R' α') (fits : T → Prop)
    (route : T → (x : Nilas.Point Bytes Y.P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (k m : ℕ) : Prop :=
  let U := Two Nothing (Two Z₀.V (Two Nothing V)); let none₀ : (e : Empty) → PMF (Nothing e) := fun _ => .pure ()
  ∃ (σ : Type) (first host last : _) (data : σ → T) (ans : _),
    (∀ x s, host (.leaf (.point x)) s = (·, s) <$> right (right (right (route (data s) x)))) ∧
    (∀ z s, host (.own z) s = (·, s) <$> call (R := Two R' U) (.inr (.inr (.inl z)))) ∧
    Hop.Reduction (⟨σ, Empty ⊕ Z₀.Z ⊕ Empty ⊕ Z, U, Common.laws none₀ (Common.laws Z₀.ν (Common.laws none₀ ν)), first, host, last⟩ :
        Layer (Input root) (Move.Reply (Y := Y) (root := root)) (Output F.Aux) I' R' α') Move.isOracle o'
      (fun A => S (toNilas F W C.mat n A)) data fits ans (kinds₀ ++ Nilas.kinds Y.P) k m (2 * k)
/-- The forger against the root keeps no data. It passes on each call of `H` and of the root's own oracles, and it answers Nilas's other
hashes by a private random function. A move costs at most `m` calls. -/
def ForgesRoot (m : ℕ) : Prop :=
  let R' := Two (sharedH.sum Z₀).V root.R; let Z₁ := labelled Bytes Y.row.b; let U := Two Nothing Z₁.V
  ∃ (σ : Type) (first host last : _) (ans : _),
    (∀ z s, host (.own z) s = (·, s) <$> call (R := Two R' U) (.inl (.inl (.inr z)))) ∧
    (∀ y s, host (.leaf (.point (.h y))) s = (·, s) <$> call (R := Two R' U) (.inl (.inl (.inl y)))) ∧
    (∀ (x : Z₁.Z) s, host (.leaf (.point x.1)) s = (·, s) <$> call (R := Two R' U) (.inr (.inr x))) ∧
    Hop.Reduction (⟨σ, Empty ⊕ Z₁.Z, U, Common.laws (fun _ => .pure ()) Z₁.ν, first, host, last⟩ : Layer (Input root)
        (Move.Reply (Y := Y) (root := root)) (Output F.Aux) root.I R' (root.Key × Bytes × root.Witness)) Move.isOracle Sum.isLeft
      (fun A => (toRoot (join F n) Prod.fst).run (toJoin F W C.mat A)) (fun _ => ()) (fun _ => True) ans (Nilas.kinds Y.P) 1 m 1
end
open ShortLived in
/-- **The terms are advantages of quantum programs**, if the root's own oracles are uniform on the types `kinds₀` and a step of the root makes
at most `w₀` calls of all its oracles. The forger against the root needs a target to name. The solvers of MSIS, MLWE and
SelfTargetMSIS and both forgers of identity keys have the routines and tables that `Nilas.Solvers` and `ForgersSolve` name. The cuts
change nothing, as there. A move is charged eight moves of the model's reduction, which is a loose count. -/
def Solvers : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) (root : Root (sharedH.sum Z₀)) (F : Face Y root) (C : Calls Y)
  (W : Tester C.toOutside) (kinds₀ : List Type) (Ws : Widths) (n U w w₀ qI : ℕ), (∀ k m σ, NoDraw (Y.K.verify k m σ)) →
  Nilas.Bounded Y.I qI → (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) → Hop.Uniform Z₀.ν kinds₀ →
  root.toChallenger.Works false (fun _ => true) w₀ →
  let test := 1 + 128 * qI; let m := Nilas.perMove Y.P n qI; let own := 2 * w₀ + 3 * test
  (F.Aux → ForgesRoot F C W n (test + 2 * ((n + 1) * qI + Y.T + 5 + test))) ∧
  Solves F C W n kinds₀ Nilas.Point.law (fun _ : Bytes => true) (fun B => Nilas.toMsis Y.P Y.I n (Nilas.cut w B)) (fun _ : Unit => True)
    (fun _ x => Nilas.plainly Y.P Y.I [] (.inl x)) 1 (own + 8 * (m + 3 * w)) ∧
  (∀ u, Solves F C W n kinds₀ (Common.laws Nilas.Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun B (i : (Rho × Mat) × Vec 6 Fq) => toKey Ws (cut w (Nilas.toCore Y.P Y.I n U u B)) i.1 i.2)
      (_root_.Nilas.Small Y.P U) (Nilas.fromTables Y.P Y.I) 2 (own * 2 + 8 * (m + 2 * (Y.P.cap + 7 * w + 2))) ∧
    Solves F C W n kinds₀ (Common.laws Nilas.Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun B (i : (Rho × Mat) × Vec 6 Fq) => toSis Ws (cut w (Nilas.toCore Y.P Y.I n U u B)) i.1 i.2)
      (_root_.Nilas.Small Y.P U) (Nilas.fromTables Y.P Y.I) 2 (own * 2 + 8 * (m + 2 * (Y.P.cap + 3 * w + 2)))) ∧
  ∀ Λ G p, Solves F C W n kinds₀ Nilas.Point.law Sum.isLeft (forger (Y := Y) Λ n p) (fun _ : Unit => True)
      (fun _ => byBlock Λ (R := RealReplies) fun x => call (R := Two RealReplies _) (.inl (.inl x))) 1 (own + 8 * m) ∧
    Solves F C W n kinds₀ Nilas.Point.law Sum.isLeft (fun B => toIdeal false 1000 G Mldsa.used fun pk => forger (Y := Y) Λ n p B pk.1)
      (fun _ : Unit => True) (fun _ => byBlock Λ (R := IdealReplies) fun x =>
        (fun (o : Out) (t : Tail) => (Fin.append o t : Long)) <$> call (R := Two IdealReplies _) (.inl (.inl (.inl x))) <*>
          call (R := Two IdealReplies _) (.inl (.inl (.inr x)))) 2 (own * 2 + 8 * (2 * m))
end Refine.NilasRoot.Code
