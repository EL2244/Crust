import Common.Layer
import Common.OracleGames.Proof.NestLaw
import Quantum.Lift.Statement.Lift
import Quantum.Textbook.Statement
/-! # One-way to hiding with a set that the game moves

A game answers an adversary's hash queries by one of two rules, which agree outside a set of points. The game's state
fixes the set, so points may leave it as messages arrive: a secret is hidden until its holder is corrupted. The claims
follow Ambainis, Hamburg and Unruh (Crypto 2019). They bound the gap between the two games by the chance that a quantum
program, which runs the adversary once and measures its queries, finds a point of the set. That program may hold a
challenge in the game's state, so the set may be hidden by a computational assumption.

A game is a layer: code with a state and private random oracles, over an environment such as the challenger of a hard
problem. Each query of the adversary reads one point.

Limits. No gates, time or memory are counted. The test of a set is one operation with no price, so a use must show a
short reversible test from the game's state, and a PRF or an independent family for the private oracles. A set reads the
game's state alone, and not the values of an oracle. A point that joins the set is found at each later query, so
reprogramming needs its own rule (ReprogramRule). For a set of share μ the gap is about 4 √(d q μ), the cost of a
search: at q = d = 2^64 it is 2^-62 for μ = 2^-256, and the bound is void for μ = 2^-128. -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Textbook
variable {I Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-! ## Runs that watch the adversary's queries -/
/-- How a watched run ends: at a find, in a layer of quantum queries or at a classical call, at a stop, or as usual. -/
inductive Verdict (β : Type) | found (quantum : Bool) | stopped | done (b : β)
/-- The routine queries a point that meets P. -/
def Asks (P : Q → Prop) (f : Prog Q R β) : Prop := ∃ x k, f = .ask x k ∧ P x
/-- In the basis state z, some slot of the layer queries a point that meets P. -/
def Meets (P : Q → Prop) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (z : S.Basis) : Prop := ∃ u ∈ l, Asks P (f (z.1 u))
/-- The projective measurement with outcome 1 on P, 2 on P' off P, and 0 elsewhere. -/
def test (P P' : S.Basis → Prop) (o : Fin 3) : Matrix S.Basis S.Basis ℂ :=
  .diagonal fun z => if (if P z then 1 else if P' z then 2 else 0) = o then 1 else 0
variable (h : (x : Q) → σ → Prog G RG (R x × σ))
/-- The run under the host h with the oracle punctured. Before each layer it measures whether a slot queries a point
of mine, and else of rest. A classical call, a message too, is tested in the same way. -/
def watch (fin : α → σ → Prog G RG β) (mine rest : σ → Q → Prop) : Tree S Q R α → σ → Tree S G RG (Verdict β)
  | .ret a, s => after (fin a s) fun b => .ret (.done b)
  | .draw p k, s => .draw p fun b => watch fin mine rest (k b) s
  | .ask x k, s => if mine s x then .ret (.found false) else if rest s x then .ret .stopped
      else after (h x s) fun r => watch fin mine rest (k r.1) r.2
  | .act m op k, s => .act m op fun o => watch fin mine rest (k o) s
  | .layer l f k, s => .act 2 (test (Meets (mine s) l f) (Meets (rest s) l f)) fun
      | 0 => .layer l (fun x => Prod.fst <$> (f x).serve h s) (watch fin mine rest k s)
      | 1 => .ret (.found true)
      | 2 => .ret .stopped
/-- The run punctured on rest alone, up to step i. If quantum holds, step i is layer i, whose inputs are measured, and
else it is classical call i among those that c marks. It outputs the points with the host's state. -/
def extract (rest : σ → Q → Prop) (c : Q → Bool) (quantum : Bool) : Tree S Q R α → σ → ℕ → Tree S G RG (Option (Set Q × σ))
  | .ret _, _, _ => .ret none
  | .draw p k, s, i => .draw p fun b => extract rest c quantum (k b) s i
  | .ask x k, s, i => if ¬ quantum ∧ c x ∧ i = 0 then .ret (some ({x}, s)) else if rest s x then .ret none
      else after (h x s) fun r => extract rest c quantum (k r.1) r.2 (if ¬ quantum ∧ c x then i - 1 else i)
  | .act m op k, s, i => .act m op fun o => extract rest c quantum (k o) s i
  | .layer l f k, s, i => if quantum ∧ i = 0 then .act _ (measure S) fun o =>
        .ret (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s))
      else .act 2 (test (fun _ => False) (Meets (rest s) l f)) fun
        | 0 => .layer l (fun x => Prod.fst <$> (f x).serve h s) (extract rest c quantum k s (if quantum then i - 1 else i))
        | _ => .ret none
/-- The watched run that outputs what it finds, with the host's state: after a find in a layer it measures the inputs. -/
def report (mine rest : σ → Q → Prop) : Tree S Q R α → σ → Tree S G RG (Option (Set Q × σ))
  | .ret _, _ => .ret none
  | .draw p k, s => .draw p fun b => report mine rest (k b) s
  | .ask x k, s => if mine s x then .ret (some ({x}, s)) else if rest s x then .ret none
      else after (h x s) fun r => report mine rest (k r.1) r.2
  | .act m op k, s => .act m op fun o => report mine rest (k o) s
  | .layer l f k, s => .act 2 (test (Meets (mine s) l f) (Meets (rest s) l f)) fun
      | 0 => .layer l (fun x => Prod.fst <$> (f x).serve h s) (report mine rest k s)
      | 1 => .act _ (measure S) fun o =>
          .ret (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s))
      | 2 => .ret none

/-! ## Games, and chances in an environment -/
variable {I' Q' α' : Type} {R' : Q' → Type} (L : Layer I R α I' R' α')
/-- A quantum program on the calls of L's code. -/
abbrev Over (β : Type) := Attacker I' (Q' ⊕ L.Z) (Two R' L.V) β
/-- The same game with another host. -/
abbrev Host := (x : Q) → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x × L.σ)
abbrev withHost (h : Host L) : Layer I R α I' R' α' := { L with host := h }
/-- The program that runs A under L with the oracle punctured. -/
def watched (A : Attacker I Q R α) (mine rest : L.σ → Q → Prop) : Over L (Verdict α') :=
  ⟨A.S, A.start, fun i => after (L.first i) fun y => watch L.host L.last mine rest (A.tree y.1) y.2⟩
def reporter (A : Attacker I Q R α) (mine rest : L.σ → Q → Prop) : Over L (Option (Set Q × L.σ)) :=
  ⟨A.S, A.start, fun i => after (L.first i) fun y => report L.host mine rest (A.tree y.1) y.2⟩
/-- The extractor draws its step uniformly below n. It tests rest alone, so a reduction must be able to compute rest. -/
def extractor (A : Attacker I Q R α) (rest : L.σ → Q → Prop) (c : Q → Bool) (quantum : Bool) (n : ℕ) :
    Over L (Option (Set Q × L.σ)) := ⟨A.S, A.start, fun i => .draw (unif (Fin (n - 1 + 1))) fun j =>
      after (L.first i) fun y => extract L.host rest c quantum (A.tree y.1) y.2 j⟩
variable (E : Env Q' R') (i : I')
/-- The chance of an event when B runs on the input i in the environment E, with L's private oracles drawn at random. -/
def chance (B : Over L β) (P : β → Prop) : ℝ := pr (E.law (aside L.ν (B.shadow i))) P
/-- The chance of a find in a layer (quantum = true) or at a classical call. -/
def finds (A : Attacker I Q R α) (mine rest : L.σ → Q → Prop) (quantum : Bool) : ℝ :=
  chance L E i (watched L A mine rest) (· = .found quantum)
/-- The chance that the extractor's points meet the set mine of that moment. -/
def guesses (A : Attacker I Q R α) (mine rest : L.σ → Q → Prop) (c : Q → Bool) (quantum : Bool) (n : ℕ) : ℝ :=
  chance L E i (extractor L A rest c quantum n) fun r => ∃ y ∈ r, ∃ x ∈ y.1, mine y.2 x
/-- A makes q queries in d layers, each at one point that o marks, and n classical calls that c marks. L answers a query
by at most k calls, of its private oracles or marked by a, with no draw and no change of state. E is a mixture of tables
for the calls that a marks, such as a challenger's random oracle. -/
structure Fits (A : Attacker I Q R α) (o c : Q → Bool) (a : Q' → Bool) (k q d n : ℕ) : Prop where
  counts : A.Meets c (Law.Plain o · 1) q d n
  pointwise : Law.Pointwise o (Sum.elim a fun _ => true) k L.host
  tabled : Tabled E a
/-- A claim on each game, environment, input and adversary that fit. -/
def Each (P : ∀ {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (_ : Layer I R α I' R' α') (_ : Env Q' R') (_ : I')
    (_ : Attacker I Q R α) (_ _ : Q → Bool) (_ : Q' → Bool) (_ _ _ _ : ℕ), Prop) : Prop :=
  ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') E i A o c a k q d n,
    Fits L E A o c a k q d n → P L E i A o c a k q d n
abbrev none' : σ → Q → Prop := fun _ _ => False

/-! ## The claims -/
/-- Watched runs, reporters and extractors are quantum programs with A's registers, slots and layers. Their classical
calls are among those of L's code on A's classical steps. -/
def Counts : Prop := Each fun L _ i A _ c a k q d _ => ∀ mine rest quantum m,
  let Good {β : Type} (B : Over L β) := B.Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · k) q d 0 ∧ ∀ mark N,
    Law.Calls mark (L.first i >>= fun y => (A.tree y.1).skel.serve L.host y.2 >>= fun r => L.last r.1 r.2) N →
    Law.Calls mark (B.tree i).skel N
  Good (watched L A mine rest) ∧ Good (reporter L A mine rest) ∧ Good (extractor L A rest c quantum m)
/-- A watched run does not see the host's answers on the two sets. -/
def Blind : Prop := Each fun L E i A o _ a k _ _ _ => ∀ h mine rest P,
  Law.Pointwise o (Sum.elim a fun _ => true) k h → (∀ s x, ¬ mine s x → ¬ rest s x → h x s = L.host x s) →
  chance (withHost L h) E i (watched (withHost L h) A mine rest) P = chance L E i (watched L A mine rest) P
/-- The semi-classical lemma (Theorem 1 there). Two hosts agree off the set hit. Finds have one chance under both. The
value 2 √(d P_find) is as in Bindel, Hamburg, Hövelmanns, Hülsing and Persichetti (TCC 2019, Lemma 3). The last two
clauses count finds of both kinds at once, and classical calls do not count in d. -/
def SemiClassical : Prop := Each fun L E i A o _ a k _ d _ => ∀ h hit P,
  Law.Pointwise o (Sum.elim a fun _ => true) k h → (∀ s x, ¬ hit s x → h x s = L.host x s) →
  let p := pr (E.law (L.run A.shadow i)) P; let p' := pr (E.law ((withHost L h).run A.shadow i)) P
  let F := finds L E i A hit none'
  (∀ b, finds (withHost L h) E i A hit none' b = F b) ∧ Close p p' (2 * √(d * F true)) (F false) ∧
    |p - p'| ≤ √((4 * d + 1) * (F true + F false)) ∧ |√p - √p'| ≤ √((4 * d + 1) * (F true + F false))
/-- The game against its punctured run, on the runs that end with no find (forms (3) and, by Blind, (4) of Theorem 1).
So a proof may take steps inside the punctured game. -/
def Unfound : Prop := Each fun L E i A _ _ _ _ _ d _ => ∀ hit P,
  let p := pr (E.law (L.run A.shadow i)) P; let F := finds L E i A hit none'
  let p₀ := chance L E i (watched L A hit none') fun v => ∃ b, v = .done b ∧ P b
  p₀ - p ≤ √(d * F true) ∧ p - p₀ ≤ √((d + 1) * F true) + F false ∧
    √p₀ ≤ √p + √(d * F true) ∧ √p ≤ √(p₀ + F false) + √(d * F true)
/-- The reporter outputs a point of the set exactly as often as the watched run finds. So where a solution of a search
problem can be tested, the chance of a find is the advantage of the reporter. -/
def Reports : Prop := Each fun L E i A _ _ _ _ _ _ _ => ∀ mine rest,
  chance L E i (reporter L A mine rest) (fun r => ∃ y ∈ r, ∃ x ∈ y.1, mine y.2 x) =
    finds L E i A mine rest true + finds L E i A mine rest false
/-- Finding is no easier than extracting (Theorem 2 there, which has 4 d g at n = 0). -/
def Extracts : Prop := Each fun L E i A _ c _ _ _ d n => ∀ mine rest, (∀ s x, mine s x → c x) →
  let g := guesses L E i A mine rest c true d; let g' := guesses L E i A mine rest c false n
  finds L E i A mine rest true + finds L E i A mine rest false ≤ (√(d * g + n * g') + √(d * g)) ^ 2
/-- A set that is drawn apart from the game, and holds each point with chance at most μ (Corollary 1 there). The host
may read the draw w on the two sets, as when a message in rest exposes it. The value is at most 4 q μ + 2 n μ. -/
def Unrelated : Prop := Each fun L E i A o c a k q _ n => ∀ (κ : Type) (ω : PMF κ) (h : κ → Host L) (mine : κ → L.σ → _ → Prop)
  (rest : L.σ → _ → Prop) (μ : ℝ),
  0 ≤ μ → (∀ w, Law.Pointwise o (Sum.elim a fun _ => true) k (h w)) → (∀ w s x, ¬ mine w s x → ¬ rest s x → h w x s = L.host x s) →
  (∀ w s x, mine w s x → c x) → (∀ s x, pr ω (mine · s x) ≤ μ) →
  chance L E i ⟨A.S, A.start, fun i => .draw ω fun w => (watched (withHost L (h w)) A (mine w) rest).tree i⟩ (∃ b, · = .found b) ≤
    (√((q + n) * μ) + √(q * μ)) ^ 2
/-- A set that the state fixes, and that no classical program meets with a chance above μ when it names one point. The
programs have no bound on calls or work, so μ is statistical: it is 1 if a public value fixes a secret, and hiding by an
assumption goes through Splits, Reports, Extracts or Measured. Many secrets that are exposed one by one cost no factor
for their number if each point names its secret. Else that factor lies in μ. -/
def Hidden : Prop := Each fun {I Q _ _ _ _ R _} L E i A _ c _ _ q _ n => ∀ mine (μ : ℝ), (∀ s x, mine s x → c x) →
  (∀ p : I → Prog Q R (Option Q),
    pr (E.law (aside L.ν (L.first i >>= fun y => (p y.1).serve L.host y.2))) (fun r => ∃ x ∈ r.1, mine r.2 x) ≤ μ) →
  finds L E i A mine none' true + finds L E i A mine none' false ≤ (√((q + n) * μ) + √(q * μ)) ^ 2
/-- A find in a union of sets is a find for one of them. The program for e tests its own set first, and stops at a point
of others e, such as the union of the other sets. -/
def Splits : Prop := Each fun L E i A _ _ _ _ _ _ _ => ∀ (ι : Type) [Fintype ι] (part others : ι → L.σ → _ → Prop) mine rest b,
  (∀ s x, mine s x ↔ ∃ e, part e s x) → (∀ e s x, part e s x ∨ others e s x ↔ mine s x ∨ rest s x) →
  finds L E i A mine rest b ≤ ∑ e, finds L E i A (part e) (others e) b
/-- A run may stop at a message after which the set stays empty, such as the exposure of the secret e. With Blind, the
program for e then never answers that message, and so it can hold a challenge in place of the secret. -/
def Stops : Prop := Each fun L E i A o _ _ _ _ _ _ => ∀ (mine rest stop : L.σ → _ → Prop) (dead : L.σ → Prop) b,
  (∀ s x, dead s → ¬ mine s x) → (∀ x s, dead s ∨ stop s x → Leaves (fun r => dead r.2) (L.host x s)) → (∀ s x, stop s x → ¬ o x) →
  finds L E i A mine rest b = finds L E i A mine (fun s x => rest s x ∨ stop s x) b
/-- One-way to hiding with extractors that do not test the set (Theorem 3 there). They run under L's own host. -/
def Measured : Prop := Each fun L E i A o c a k _ d n => ∀ h hit P,
  Law.Pointwise o (Sum.elim a fun _ => true) k h → (∀ s x, ¬ hit s x → h x s = L.host x s) → (∀ s x, hit s x → c x) →
  Close (pr (E.law (L.run A.shadow i)) P) (pr (E.law ((withHost L h).run A.shadow i)) P)
    (2 * d * √(guesses L E i A hit none' c true d)) (n * guesses L E i A hit none' c false n)
/-- A watched run does not change under a map e of states that the code and the sets respect. A host g below it joins
the host above (Law.nest h g serves the code of h by g), so a key may move between the game's state and a challenger.
The joining of hosts holds for reporters and extractors too. -/
def Moves : Prop := ∀ (Q G α β σ : Type) (R : Q → Type) (RG : G → Type) (S : Regs) (h : (x : Q) → σ → Prog G RG (R x × σ))
  (fin : α → σ → Prog G RG β) mine rest (t : Tree S Q R α) s,
  (∀ (τ : Type) (e : τ → σ) h' u, (∀ x u, h x (e u) = Prod.map id e <$> h' x u) → e u = s →
    watch h' (fun a u => fin a (e u)) (fun u => mine (e u)) (fun u => rest (e u)) t u = watch h fin mine rest t s) ∧
  ∀ (G' τ : Type) (RG' : G' → Type) (g : (y : G) → τ → Prog G' RG' (RG y × τ)) u,
    (watch h fin mine rest t s).serve g (fun v _ => .ret v) u =
      watch (Law.nest h g) (fun a z => Prod.fst <$> (fin a z.1).serve g z.2) (fun z => mine z.1) (fun z => rest z.1) t (s, u) ∧
    (report h mine rest t s).serve g (fun v u => .ret (v.map fun y => (y.1, y.2, u))) u =
      report (Law.nest h g) (fun z => mine z.1) (fun z => rest z.1) t (s, u) ∧
    ∀ c b i, (extract h rest c b t s i).serve g (fun v u => .ret (v.map fun y => (y.1, y.2, u))) u =
      extract (Law.nest h g) (fun z => rest z.1) c b t (s, u) i

/-! ## The form with no host -/
variable {X Y : Type}
/-- A pair of functions as a game: it draws the pair, hands over the input and answers from F b. -/
def game (D : Pair I X Y) (b : Bool) (α : Type) : Layer I (fun _ : X => Y) α Unit (fun _ : Empty => Unit) (D.Ω × α) :=
  ⟨D.Ω, Empty, fun _ => Unit, fun _ => .pure (), fun _ => (fun w => (D.z w, w)) <$> sample D.ω,
    fun x w => .ret (D.F b w x, w), fun a w => .ret (w, a)⟩
/-- Forms (1) and (3) of Theorem 1, where P_find is the chance that the oracle punctured on S finds. Here d does not count
classical queries. With none, F false is 0 and these are the published bounds. -/
def Published : Prop := ∀ (I X Y α : Type) (A : Alg I X Y α) q d n (D : Pair I X Y) P, Queries A q d n →
  let B := watched (game D false α) A (fun w x => x ∈ D.S w) none'
  let find := chance _ .closed () B (∃ b, · = .found b); let F b := chance _ .closed () B (· = .found b)
  let p b := D.pr b A.shadow P; let p₀ := chance _ .closed () B fun v => ∃ r, v = .done r ∧ P r.1 r.2
  |p true - p false| ≤ 2 * √((d + 1) * find) ∧ |√(p true) - √(p false)| ≤ 2 * √((d + 1) * find) ∧
    |p false - p₀| ≤ √((d + 1) * F true) + F false ∧ |√(p false) - √p₀| ≤ √((d + 1) * find)
def Claim : Prop := Counts ∧ Blind ∧ SemiClassical ∧ Unfound ∧ Reports ∧ Extracts ∧ Unrelated ∧ Hidden ∧ Splits ∧ Stops ∧
  Measured ∧ Moves ∧ Published
end Quantum.Puncture
