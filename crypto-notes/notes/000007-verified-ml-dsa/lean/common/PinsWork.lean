import Pins
import Quant.CallsDef
import Quant.Wise
import Quant.SimDef
import Quant.PolyDef
import Pins.OnceDef
import Pins.SolverDef
/-! Claims that fix the predicates under the results on the work of the reductions, and the bound of permutationAnswers. -/
namespace MlDsa.Claim
open Skel Skel.Q Signer Classical

/-! ### Tables and points -/
/-- The count of uses of a table. An algorithm without the table has none, and one that returns distinct entries has as many as it returns. A path
depends on at most k entries, a call permutes the basis states, the chance of true is the same under laws that agree on 2k points, and
one call finds the parity of two entries. -/
def tableCalls : Prop :=
  (∀ {X Y J V : Type} [DecidableEq X] [DecidableEq J] (R : Reg X Y) k,
    (∀ {Q A α : Type} (P : QP R Q A α), Quant.Calls k fun _ : J → V => P) ∧
    (∀ {Q A : Type} (js : List J) (v v' : V), v ≠ v' → js.Nodup →
      (Quant.Calls k (fun T => (.ret (js.map T) : QP R Q A (List V))) ↔ js.length ≤ k)) ∧
    (∀ {Q A α : Type} (F : (J → V) → QP R Q A α), Quant.Calls k F → ∀ T l, Quant.Path false (F T) l →
      ∃ js : List J, js.length ≤ k ∧ ∀ T', (∀ j ∈ js, T' j = T j) → Quant.Path false (F T') l) ∧
    (∀ π : R.B → R.B, (∀ b, π (π b) = b) → (Quant.perm π).l = [()] ∧ ∀ v, R.app ((Quant.perm π).M ()) v = fun b => v (π b)) ∧
    ∀ u (F : (J → V) → QP R X Y Bool), Full u → Quant.Calls k F → ∀ D D', Quant.Wise (2 * k) D D' →
      val u [] (.coin D F) = val u [] (.coin D' F)) ∧
  ∃ (R : Reg Unit Unit) (F : (Bool → Bool) → QP R Unit Unit Bool),
    Quant.Calls 1 F ∧ ∀ T, val [()] [] (F T) = ind (T false ^^ T true)
/-- Laws agree on k points if the values at any k points have one law. Uniform tables and constant tables agree on one point and not on two. -/
def agreement : Prop :=
  (∀ {X Y : Type} k (D D' : Skel.Dist (X → Y)), Quant.Wise k D D' ↔
    ∀ xs : List X, xs.length ≤ k → ∀ ys, D.Pr (xs.map · = ys) = D'.Pr (xs.map · = ys)) ∧
  let D := Dist.unif [fun _ => false, fun _ => true, id, not]
  let D' := Dist.unif [fun _ : Bool => false, fun _ => true]
  Quant.Wise 1 D D' ∧ ¬ Quant.Wise 2 D D'
/-- QAsks speaks of the classical queries on all paths. A list covers an algorithm, or all solvers on instances of the problems, if it
holds the queries on all paths and the points of the registers, and then it holds each point that their meaning asks. -/
def namedPoints : Prop :=
  (∀ {X Y Q A α : Type} [Nonempty A] (R : Reg X Y) (T : QP R Q A α) p,
    Quant.QAsks p T ↔ ∀ l, Quant.Path false T l → ∀ q, .inl q ∈ l → p q) ∧
  (∀ {X Y α : Type} [DecidableEq X] [Nonempty Y] (R : Reg X Y) (T : QP R X Y α) zs,
    ((∀ l, Quant.Path false T l → ∀ x, .inl x ∈ l → x ∈ zs) → Cov zs T) ∧
    (Cov zs T → ∀ h v l, Asks (T.born h v) l → ∀ x ∈ l, x ∈ zs)) ∧
  ∀ (B : QRed) zs,
    let each (P : ∀ {α : Type}, QP B.R B.X Problems.Y α → Prop) := ∀ M, Problems.matLaw.Supp M →
      P (B.short M) ∧ ∀ t, Problems.flatT.Supp t ∨ (∃ s, Problems.keyLaw.Supp s ∧ t = Problems.tOf M s) →
        P (B.dist M t) ∧ (Problems.flatT.Supp t → ∀ sb, P (B.solve sb M t))
    ((∀ b, B.R.pt b ∈ zs) → (each fun T => ∀ l, Quant.Path false T l → ∀ x, .inl x ∈ l → x ∈ zs) → Reach B zs) ∧
    (Reach B zs → (∀ b, B.R.pt b ∈ zs) ∧ each fun T => ∀ l, Asks (T.den id) l → ∀ x ∈ l, x ∈ zs) ∧
    (∃ M, Problems.matLaw.Supp M) ∧ (∃ t, Problems.flatT.Supp t) ∧ ∃ s, Problems.keyLaw.Supp s

open Skel.QL Lang Processor
/-! ### The work of the reductions -/
section
open Once Quant
open Problems (Y Sb Rho unifT advMLWE succSTM bytesOf rhoBytes)
/-- A run under a wrapper follows the adversary step by step: a command is one step of the wrapper, a call in superposition is one call
of the tables and one of the oracle, and the forgery goes to the last step. So the solvers of onceQ make at most as many calls in
superposition as the adversary, and as many if it makes s calls and stops. -/
def singleRun : Prop :=
  (∀ {C β : Type} (G : Reg XQ Y) (W : Once.Wrapper C) x,
    (∀ f, run W x (.ret f : QP G ..) = .ofProg (W.last (f, W.start))) ∧
    (∀ c k, run W x (.ask c k : QP G ..) = (QP.ofProg (W.step W.start c)).bind fun r => run { W with start := r.2 } x (k r.1)) ∧
    (∀ (d : Skel.Dist β) k, run W x (.coin d k : QP G ..) = .coin d fun b => run W x (k b)) ∧
    (∀ (I : Ins G β) k, run W x (.meas I k) = .meas ⟨I.l, I.M, I.le⟩ fun o => run W x (k o)) ∧
    ∀ u k, run W x (.qry u k : QP G ..) = .meas (perm (R := reg G) fun b => (Orc.known x.1 x.2.1 (G.pt b)).elim b (G.act · b)) fun _ =>
      .qry (W.book W.start).ov (run W x k)) ∧
  ∀ {X : Type} B W, Once.Is (X := X) B W → ∀ G g M t sb,
    let few A n := ((B G A g).short M).Budget (fun _ => 0) 1 n ∧ ((B G A g).dist M t).Budget (fun _ => 0) 1 n ∧
      ((B G A g).solve sb M t).Budget (fun _ => 0) 1 n
    let one A n := ((B G A g).short M).Budget (fun _ => 0) 1 n ∨ ((B G A g).dist M t).Budget (fun _ => 0) 1 n ∨
      ((B G A g).solve sb M t).Budget (fun _ => 0) 1 n
    (∀ A n, A.Budget (fun _ => 0) 1 n → few A n) ∧ ∀ f s n, one (calls (.ret f) s) n → s ≤ n
/-- The one table has the law of the tables that the reductions draw. Each of the three solvers is held to the count of uses. A wrapper
that reads the streams at the distinct points l meets a count only from their number on, and its solvers take them from the law L. -/
def tableReads : Prop :=
  (∀ d M g, (setUp d M).E g = (unifT Rho).E fun ρ => (law d).E fun T => g (T.setting M ρ)) ∧
  (∀ {C : Type} G k W (A : QP G C Ans Forgery), Sparing k W A ↔ ∀ M t ρ,
    let E (T : Tables) := (T.setting M ρ).1
    let S (T : Tables) := run (W (T.setting M ρ) t) (T.setting M ρ) A
    (Calls k fun T => (S T).bind fun r => .ofProg (free (E T) M t r)) ∧ (Calls k fun T => (S T).map (·.1)) ∧
      Calls k fun T => (S T).map (gap (E T) M t)) ∧
  (∀ {X : Type} B W, Once.Is (X := X) B W → ∀ G A g q k n c, Plain A → A.Budget (·.1.isXof) 1 q → A.Budget (·.1.isMake) 0 k →
    A.Budget (·.1.isSign) 0 n → all q k n ≤ c → Sparing c (W g) A ∧
      ∀ L, (∀ d, Wise (2 * c) (law d) (L d)) → ∀ s, (redOn L (W g) A).den.adv s = (B G A g).den.adv s) ∧
  ∀ {X : Type} l G f, let A : QP G (Cmd × X) Ans Forgery := .ret f
    (l.Nodup → (∀ k, Sparing k (peek l) A ↔ l.length ≤ k) ∧
      (Once.Is (X := X) (fun _ A _ => red (peek l) A) (fun _ => peek l) ↔ l.length ≤ all 0 0 0)) ∧
    ∀ L c M t sb, let B := redOn L (peek l) A; let free d := ∀ T, (L d).Supp T → c (firsts l T.sb) = 0
      ((B.short M).Budget c 0 0 ↔ free (unifT Sb)) ∧ ((B.dist M t).Budget c 0 0 ↔ free (unifT Sb)) ∧
        ((B.solve sb M t).Budget c 0 0 ↔ free (.pure sb))
/-- The solvers of sampledQ ask at most c queries, and from some level of the tower on they have the advantages of B. A wrapper that
asks at the points ps meets this only up to the count. The tables are values of polynomials with k coefficients, agree with the drawn
tables on k points at a time, and keep a table of streams that is given. -/
def polynomialTables : Prop :=
  (∀ {X : Type} B W, Once.Sampled (X := X) B W → ∀ G A g q k n, Plain A → A.Budget (·.1.isXof) 1 q → A.Budget (·.1.isMake) 0 k →
    A.Budget (·.1.isSign) 0 n → let c := all q k n; let B' := redOn (polys (2 * c)) (W g) A
    (∀ M t sb, (B'.short M).Budget (fun _ => 1) 1 c ∧ (B'.dist M t).Budget (fun _ => 1) 1 c ∧ (B'.solve sb M t).Budget (fun _ => 1) 1 c) ∧
    ∃ l, ∀ l' ≥ l, ∀ strong, (B'.sampled (graded Signer.number (2 * c) l')).adv strong = (B G A g).den.adv strong) ∧
  (∀ {X : Type} ps, Once.Sampled (X := X) (fun _ A _ => red (asking fun _ => ps) A) (fun _ => asking fun _ => ps) ↔ ps.length ≤ all 0 0 0) ∧
  (∀ k d, Wise k (law d) (polys k d)) ∧ (∀ k sb T, (polys k (.pure sb)).Supp T → T.sb = sb) ∧
  let values (K n k) {J V : Type} (name : J → Bytes) (φ : List Nat → V) (f : J → V) := ∃ cs : List (rise K n).T, cs.length = k ∧
    ∀ j, f j = φ (coords K n (FinSum.peval cs (pack K n (name j))))
  ∃ φ χ ψ, ∀ k T, (polys k (unifT Sb)).Supp T → values octet 9 k bytesOf φ T.sb ∧
    values residue 14 k rhoBytes χ (fun r => (T (.inl r)).1) ∧ values octet 16 k rhoBytes ψ fun r => (T (.inl r)).2.1
/-- The reductions of lazyTables have the same three advantages in both forms, and each solver is held to both counts. A wrapper that
answers a free command by queries at the points ps fails if there are more than the count, be they points of the tables or not, and
passes if there are none. -/
def drawnTables : Prop := ∀ {X : Type},
  (∀ (K : Lazy.Kind X) R, Lazy.Drawn K R → ∀ A g, let B := R A g; let B' := Lazy.red K A g
    advMLWE B.dist = advMLWE B'.dist ∧ succSTM B.solve = succSTM B'.solve ∧ succMSIS B.short = succMSIS B'.short ∧
    ∀ q m n, A.Budget (·.1.isXof) q → A.Budget (·.1.isMake) m → A.Budget (·.1.isSign) n → ∀ M k sb,
      let few {α : Type} (T : Lazy.Rd XQ Y α) := T.Budget Reads.isRead (all q m n) ∧
        (Reads.drawn (Lazy.law sb) T).Budget (fun _ => 1) (all q m n)
      few (Lazy.decides K M k A g) ∧ few (Lazy.solves K M k A g) ∧ few (Lazy.shortens K M k A g)) ∧
  (∃ R, Lazy.Drawn (X := X) (Lazy.asking []) R) ∧ ∀ (_ : X) ps b R, (∀ p ∈ ps, held p = b) → Lazy.Drawn (X := X) (Lazy.asking ps) R → ps.length ≤ all 0 0 0
end

/-! ### The erased run -/
/-- The predicates of erasedCost. Each query counts on each path. A bound on work holds for the call and for its erased run, on four
strings of up to 2^32 bytes. The loop of reading, whose length is revealed, takes 517 units at 255 turns, so 516 is no bound for it. -/
def erasedCounts : Prop :=
  (∀ q e k k' l n, ¬ (Sim.ask q k).Asks 0 ∧ ((Sim.ask q k).Asks (n + 1) ↔ ∀ y, (k y).Asks n) ∧ ((Sim.leak e l).Asks n ↔ l.Asks n) ∧
    ((Sim.mark k').Asks n ↔ ∀ x, (k' x).Asks n)) ∧
  (∀ n p, Quick n p ↔ ∀ O a b c d words, (∀ x ∈ [a, b, c, d], IsBytes x ∧ x.length ≤ 2 ^ 32) →
    max (p.work O [a, b, c, d]) (p.erasedWork O [a, b, c, d] words) ≤ n) ∧
  ¬ Quick 516 ⟨⟨"", 0, [⟨"n", .u8, .pub⟩, ⟨"i", .u8, .pub⟩], [], []⟩, .seq (.reveal 0 (.lit 0)) (.for 1 (.lit 0) (.var 0) .skip), .lit 0⟩

/-! ### The solvers in standard form -/
section
open Quant Problems
/-- Split says that the basis states are pairs of a rest, which names the point, and an answer, to which a call adds its value bit by bit.
So an answer other than 0 moves every state. This fails for reg G, the registers of the reductions, once G can name a point of the
tables. It holds for the registers of both standard forms, which read the same inputs as inputs of H. -/
def answerRegister : Prop := ∀ G : Reg XQ Y,
  (Nonempty (Split G) ↔ ∃ (C : Type) (_ : FinSum.FinT C) (p : C → XQ) (e : C × Y → G.B), (∀ b, ∃ x, e x = b) ∧ (∀ x x', e x = e x' → x = x') ∧
    ∀ c y a, G.pt (e (c, y)) = p c ∧ G.act a (e (c, y)) = e (c, fun i => y i ^^^ a i)) ∧
  ((∃ b, held (G.pt b)) → ¬ Nonempty (Split (reg G))) ∧
  ∀ S : Split G, (∀ a b, G.act a b = b → a = fun _ => 0) ∧ ∀ dist solve short,
    Nonempty (Split (S.solvers dist solve short).R) ∧ Nonempty (Split (S.solver solve).R) ∧
      (S.solvers dist solve short).inH = inH ∧ (S.solver solve).inH = inH
/-- Standard, stated on paths. A solver with one call more, one that writes an entry, and one that loses the advantage of exhaustive
search are refused. -/
def standardPaths : Prop :=
  (∀ B B' : Signer.QRed, Standard B B' ↔
    advMLWE B'.den.dist = advMLWE B.den.dist ∧ succSTM B'.den.solve = succSTM B.den.solve ∧ succMSIS B'.den.short = succMSIS B.den.short ∧
    ∀ sb M t, (Unwritten (B'.dist M t) ∧ Unwritten (B'.solve sb M t) ∧ Unwritten (B'.short M)) ∧
      Shorter (B'.dist M t) (B.dist M t) ∧ Shorter (B'.solve sb M t) (B.solve sb M t) ∧ Shorter (B'.short M) (B.short M)) ∧
  ∀ G : Reg XQ Y, let I := idle G
    let calling (u : Table XQ Y) : Signer.QRed := { I with short _ := .qry u (.ofProg .fail) }
    Standard I I ∧ Standard (calling []) I ∧ ¬ Standard I (calling []) ∧ (∀ u, u ≠ [] → ¬ Standard (calling u) (calling u)) ∧
      ¬ Standard { I with dist M t := .ret (∃ s, Lattice.Small Params.η (256 * (Params.l + Params.k)) s ∧ t = Lattice.sample M s) } I
/-- Alone, stated on paths. The meaning of such a solver draws no entry of a spare oracle. Registers that name a point outside H and a
classical query outside H are refused. -/
def alonePaths : Prop :=
  (∀ B B' : Quant.QRed, (Alone B B' ↔ succSTM B'.den.solve = succSTM B.den.solve ∧ (∀ x ∈ B'.R.pts, ∃ m, B'.inH x = some m) ∧
      ∀ sb M t, Unwritten (B'.solve sb M t) ∧ Shorter (B'.solve sb M t) (B.solve sb M t) ∧
        ∀ l, Path false (B'.solve sb M t) l → ∀ x, .inl x ∈ l → ∃ m, B'.inH x = some m) ∧
    (Alone B B' → ∀ sb M t, Cover.Rets (·.2 = []) (((B'.solve sb M t).den id).via (spare B'.inH) []))) ∧
  ∀ G : Reg XQ Y, let asking (x : XQ) : Quant.QRed := ⟨XQ, inH, G, fun _ _ => .ret false, fun _ _ _ => .ask x fun _ => .ofProg .fail⟩
    ∀ x, Alone (asking x) (asking x) ↔ ∀ x' ∈ x :: G.pts, ∃ m, x' = hpt m
end

/-! ### Completeness over the permutation -/
/-- AnswersP with its bound as a number. At ML-DSA-44 the bound passes 1 at 2^47 calls or 2^63 calls of π on 2^10 keys, at 2^57 calls or
2^73 calls of π on one key, and at 2^29 keys alone, and not at half of these counts. At each set it passes 1 at 2^54 keys, at the other
two sets not at 2^52. A signer with empty keys and one that faults are refused. -/
def permutationRare : Prop := let miss := Test.missP Params.permCalls
  (∀ {X : Type} (run : _ → X → Exec) off a, AnswersP run off a ↔ ∀ (A : Prog ((Cmd × X) ⊕ Sponge.PQ) (Ans ⊕ Sponge.St) Octets) q k n ℓ,
    A.Budget (Sponge.onCmd fun c => off c.2 c.1 + c.1.isXof) 0 → A.Budget Sponge.isPerm q → A.Budget (Sponge.onCmd (·.1.isMake)) k →
    A.Budget (Sponge.onCmd (·.1.isSign)) n → A.Budget (Sponge.onCmd (·.1.bytes)) ℓ →
    Sponge.wins (fun π w c => step (run π c.2) w c.1) {} (fun _ w => .ret (empty w)) A ≤ Test.missP a q k n ℓ) ∧
  miss 0 1 1 64 ≤ 1 / 2 ^ Params.firstBits ∧
  miss (2 ^ Params.many) (2 ^ 10) (2 ^ Params.many) (64 * 2 ^ Params.many) ≤ 1 / 2 ^ Params.manyBits ∧
  (Params.k = 4 →
    (∀ c ∈ [(0, 2 ^ 10, 2 ^ 47), (2 ^ 63, 2 ^ 10, 0), (0, 1, 2 ^ 57), (2 ^ 73, 1, 0), (0, 2 ^ 29, 0)], 1 ≤ miss c.1 c.2.1 c.2.2 0) ∧
    ∀ c ∈ [(0, 2 ^ 10, 2 ^ 46), (2 ^ 62, 2 ^ 10, 0), (0, 1, 2 ^ 56), (2 ^ 72, 1, 0), (0, 2 ^ 28, 0)], miss c.1 c.2.1 c.2.2 (64 * c.2.2) < 1) ∧
  (Params.k ≠ 4 → miss 0 (2 ^ 52) 0 0 < 1) ∧ 1 ≤ miss 0 (2 ^ 54) 0 0 ∧
  ∀ l ∈ [[.reply [] []], [.reply [1] [], .fault]], ¬ AnswersP (fun _ (_ : Unit) _ _ => .ret l) (fun _ _ => 0) Params.permCalls
end MlDsa.Claim
