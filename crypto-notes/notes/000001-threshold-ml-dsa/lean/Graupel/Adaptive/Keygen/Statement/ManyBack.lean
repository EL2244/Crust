import Graupel.Adaptive.Keygen.Statement.Many
import Graupel.Adaptive.Keygen.Statement.NetBack
/-! # Part (b) for many key generations on the lattice engine

The game is that of Many, with the pads of Pads in each session. The forger with number k makes no guess on the parties. It
treats the k-th session that passes as NetBack does, and it runs all other sessions on their true rows. So the sum over the T n
pairs of a party and a run meets the sum of n key-only terms, as in part (b) of Theorem B in proofs/adaptive-graupel.md. The limits of Many, Back and
NetBack hold here, but for the one start of each party, and NetBackCosts says when part (b) gains.

*Differences.* A look at a pad is answered only once its session has passed, so at n = 1 this is not the game of NetBack. That
this costs nothing is a guess. Draws by rejection would take about 2 ^ 182 table draws at N = 128 and n = 2 ^ 20, and there are
2 ^ 39 terms of LWE or more there, where Theorem B has 2 ^ 33.2 (computed). Starts meet no count, and no witness plays this game. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Moulin.Engine (Crs Trapdoor O Q0 soundnessError learning)
open Graupel.Keygen.Whole (Names Made Padded Halves Public Stream lead checks price)
open Graupel.Keygen.Program (layout rules reduce draw Attacker)
open Net (Seat Base World Opens alone rivals static heard)
open Many (Later Falls Target renamed)
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)

/-! ## The game with pads -/
/-- A pad is named by the number of its session. -/
abbrev Look := ℕ × Pads.Edge
abbrev Move := Many.Move T N F ⊕ Look
abbrev Move.Ans : Move T N F → Type := Two (Many.Move.Ans T N D F) fun _ => Option Padded
abbrev Adversary := Crs (Base N) → Prog (Move T N F) (Move.Ans T N D F) (ℕ × Forgery types)
/-- A reply that is never read. -/
def unread : (x : Call T N F) → x.Ans T N D F
  | .move x => refusal T N F x | .stream (.projection _) | .stream (.claims _) | .stream (.forms _) => 0 | .reply .. | .fall _ => none
/-- The state of Pads for a session that opens after the falls of C. -/
def cover (C : Finset Party) : Pads.Cover := { Pads.Cover.start 0 with fallen := C }
/-- The layer of Pads in each session, over the moves of Many and a private oracle for the pads. -/
def padded : (x : Move T N F) → Finset Party × List Pads.Cover →
    Prog (Many.Move T N F ⊕ Look) (Two (Many.Move.Ans T N D F) fun _ => Padded) (x.Ans T N D F × Finset Party × List Pads.Cover) :=
  fun x (C, K) => let inside (j : ℕ) {α : Type} (p : Pads.Under T N D F α) := p.via fun
    | .inl (.inl y) => (fun r : Option (y.Ans T N D F) => r.getD (unread T N D F y)) <$> call (Sum.inl (Many.Move.within j y))
    | .inl (.inr _) => pure () | .inr z => call (Sum.inr (j, z))
  match x with
  | .inl (.within j y) => (K[j]?.filter fun _ => ∀ i, y ≠ .fall i).elim (pure (none, C, K)) fun k =>
      (fun r => (some r.1, C, K.set j r.2)) <$> inside j (Pads.answer T N D F Pads.Cover.fell (.inl (.inl y)) k)
  | .inl (.fall i) => (fun y => (y, if y.isSome then (insert i C, K.map (.fell i)) else (C, K))) <$> call (Sum.inl (Many.Move.fall i))
  | .inl (.pass d) => (fun y => (y, C, if y.isSome then K ++ [cover C] else K)) <$> call (Sum.inl (Many.Move.pass d))
  | .inl x => (·, C, K) <$> call (Sum.inl x)
  | .inr (j, z) => K[j]?.elim (pure (none, C, K)) fun k => (fun r => (r.1, C, K)) <$> inside j (Pads.answer T N D F Pads.Cover.fell (.inr z) k)
def padding (A : Adversary T N D F) : Many.Adversary T N D F := fun s =>
  aside (fun _ => unif Padded) (Prod.fst <$> (A s).serve (padded T N D F) (∅, []))
/-- The chance that A forges under the key of a session. -/
def forge (A : Adversary T N D F) : ℝ := Many.forge T N loads D F c n (padding T N D F A)
/-- A look at a pad counts as a call of an oracle. -/
def Counted (A : Adversary T N D F) (qH M : ℕ) : Prop := ∀ s,
  Law.Calls (Sum.elim (Many.isOracle T N F) fun _ => true) (A s) qH ∧ Law.Calls (Sum.elim (Many.isLate T N F) fun _ => false) (A s) M

/-! ## All sessions but one -/
/-- The moves of Network with looks at the pads of one session, and a question on the session that passes as number j on the
digest d. The reply is none if it may not pass, some none if it is the chosen one, and else its rows. -/
abbrev Focus := (Net.Move T N F ⊕ Pads.Edge) ⊕ ℕ × Net.Digest N
abbrev Focus.Ans : Focus T N F → Type :=
  Two (Two (Net.Move.Ans T N D F) fun _ => Option Padded) fun _ => Option (Option (Party → Keygen.Whole.Held))
abbrev Outer := Prog (Focus T N F ⊕ Look) (Two (Focus.Ans T N D F) fun _ => Padded)
def move (x : Net.Move T N F) : Outer T N D F (x.Ans T N D F) := call (Sum.inl (Sum.inl (Sum.inl x)))
def down {α : Type} (p : Keygen.Code α) : Outer T N D F α := p.via fun
  | .inl z => move T N D F (.base (.move (.oracle z))) | .inr z => move T N D F (.base (.stream z))
/-- The fallen parties, the sessions, of which the chosen one has no state here, and what the falls showed of it. -/
abbrev Book := List Party × List (Net.Digest N × Option (Later T N loads D F c × Pads.Cover)) × List (Many.Shown D (E := E))
/-- The layer runs all other sessions itself, with their pads. -/
def sorting : (x : Move T N F) → Book T N loads D F c → Outer T N D F (x.Ans T N D F × Book T N loads D F c) := fun x (L, S, l) =>
  let H := host T N loads D F c
  let inside (j : ℕ) (y : Pads.Call T N F) (u : Later T N loads D F c × Pads.Cover) := (Pads.answer T N D F Pads.Cover.fell y u.2).serve (fun
    | .inl (.inl y), a => down T N D F (H.answer y a) | .inl (.inr _), a => pure ((), a) | .inr z, a => (·, a) <$> call (Sum.inr (j, z))) u.1
  match x with
  | .inl (.ask z) => (·, L, S, l) <$> down T N D F (call z)
  | .inl (.fall i) => if Falls T N L i then do
      let z ← move T N D F (.base (.fall i))
      (fun y => (some (y.map (·.1)), L ++ [i], y.map (·.2), l ++ [z])) <$> S.mapM fun u => u.2.elim (pure (z, u)) fun a =>
        (fun r => (r.1, u.1, some (r.2, a.2.fell i))) <$> down T N D F (H.answer (.fall i) a.1)
    else pure (none, L, S, l)
  | .inl (.within j y) => (S[j]?.filter fun _ => ∀ i, y ≠ .fall i).elim (pure (none, L, S, l)) fun u =>
      u.2.elim ((fun r => (some r, L, S, l)) <$> move T N D F (.base y)) fun a =>
        (fun r => (some r.1.1, L, S.set j (u.1, some (r.2, r.1.2)), l)) <$> inside j (.inl (.inl y)) a
  | .inl (.start j) => (·, L, S, l) <$> move T N D F (.start j)
  | .inl (.reply j i r held) => (·, L, S, l) <$> move T N D F (.reply j i r held)
  | .inl (.coin e d) => (·, L, S, l) <$> move T N D F (.coin e d)
  | .inl (.tape j) => (·, L, S, l) <$> move T N D F (.tape j)
  | .inl (.pass d) => if d ∈ S.map (·.1) then pure (none, L, S, l) else
      call (Sum.inl (Sum.inr (S.length, d))) >>= (·.elim (pure (none, L, S, l)) (·.elim
        ((fun _ => (some l, L, S ++ [(d, none)], l)) <$> move T N D F (.pass d)) fun x =>
        (fun r => (some r.1, L, S ++ [(d, some (r.2, cover L.toFinset))], l)) <$> down T N D F (Many.opening T N loads D F c L x)))
  | .inr (j, z) => S[j]?.elim (pure (none, L, S, l)) fun u => u.2.elim ((·, L, S, l) <$> call (Sum.inl (Sum.inl (Sum.inr z)))) fun a =>
      (fun r => (r.1.1, L, S, l)) <$> inside j (.inr z) a
abbrev Player := Crs (Base N) → Prog (Focus T N F) (Focus.Ans T N D F) (Forgery types)
/-- The forgery goes on only if it names the chosen session. -/
def focused (A : Adversary T N D F) : Player T N D F := fun s => aside (fun _ => unif Padded) do
  let r ← (A s).serve (sorting T N loads D F c) ([], [], [])
  pure (if ∃ d, r.2.2.1[r.1.1]? = some (d, none) then r.1.2 else { r.1.2 with sig := ⟨[], 0, fun _ => false⟩ })
/-- The reply to the question, where pick names the chosen session. -/
def side (s : Crs (Base N)) (pick : ℕ → Net.Digest N → Prop) (w : World N) (C : Finset Party) (x : ℕ × Net.Digest N) :
    Option (Option (Party → Keygen.Whole.Held)) := if w.Tagged C .final x.2 then some (if pick x.1 x.2 then none else some (w.rows s x.2)) else none

/-! ## One cell on exact draws -/
section
variable (h : Seat N) (m : ℕ)
/-- The moves below the pads of the chosen session. -/
abbrev Bare := Net.Move T N F ⊕ ℕ × Net.Digest N
abbrev Bare.Ans : Bare T N F → Type := Two (Net.Move.Ans T N D F) fun _ => Option (Option (Party → Keygen.Whole.Held))
/-- The pads of the chosen session. -/
def covering (X : Player T N D F) (s : Crs (Base N)) : Prog (Bare T N F) (Bare.Ans T N D F) (Forgery types) :=
  aside (fun _ : Pads.Edge => unif Padded) (Prod.fst <$> (X s).serve (fun
    | .inl x, k => (Net.Padded.answer T N D F x k).via fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr z => call (Sum.inr z)
    | .inr x, k => (·, k) <$> call (Sum.inl (Sum.inr x))) (Pads.Cover.start 0))
/-- Run m of h goes to the static game, and all other runs make exact draws. The layer gives up as NetBack.serving does. -/
def serving (s : Crs (Base N)) : (x : Bare T N F) → Prop × World N × Desk D →
    Many.Under T N F c h (x.Ans T N D F × Prop × World N × Desk D) := fun x (lost, w, k) =>
  let go y := (fun r => (r.1, lost, r.2, k)) <$> Net.engine N n k.fallen (Many.toss T N F c h m)
    (fun j i w => if j = h ∧ i = m then Many.up T N F c h (static T N F c h (.start h (Net.task _)) >>= Many.watch T N F c h m [] w)
      else sample ((NetBack.begin N s j i w).map (·.2)))
    (fun j i r x a w => if j = h ∧ i = m then Many.up T N F c h (static T N F c h (.reply 0 (heard h (renamed N h m r)) x.held 0) >>=
      Many.watch T N F c h m (r :: a.dg) w) else sample (NetBack.goes N j i r x a w)) y w
  match x with
  | .inl (.base x) => (fun r => (r.1, lost ∨ x = .fall h.party ∧ #k.fallen + 1 < T, w, r.2)) <$>
      Many.solo' T N F c h (playing T N h.party F loads D x k)
  | .inl (.start j) => go (.inl j)
  | .inl (.reply j i r held) => go (.inr (j, i, r, held))
  | .inl (.coin e d) => if Opens e ∧ w.Opened k.fallen e d then (fun x => (some x, lost, w, k)) <$> Many.look T N F c h m w e d
      else pure (none, lost, w, k)
  | .inl (.pass d) => if Target N h m d ∧ ¬ w.passed ∧ w.Tagged k.fallen .final d then (fun y => ((), lost ∨ y = none, { w with passed := true },
      { k with run := { k.run with held := w.rows s d, round := fun _ => 22 } })) <$> Many.up T N F c h (static T N F c h (.pass 0 ()))
      else pure ((), lost, w, k)
  | .inl (.tape j) => pure (if j.party ∈ k.fallen then w.tape j else [], lost, w, k)
  | .inr x => pure (side N s (fun _ => Target N h m) w k.fallen x, lost, w, k)
def cell (A : Adversary T N D F) : Attacker (alone T N F c h) N N (rivals N h) 0 := fun y => do
  let s := Net.string y.2; let f ← sample (Back.fitted D); let x ← sample (unif (Party → Party → Keygen.Whole.Point))
  let r ← aside (fun _ => unif _) ((covering T N D F (focused T N loads D F c A) s).serve (serving T N loads D F c n h m s)
    (False, ⟨fun _ => [], [], fun _ => [], false⟩,
      ⟨fun j => (f j).2, .start (update (fun j => (f j).1) h.party ⟨0, 0, 0, 0, 0, 0, 0⟩) (update x h.party 0) 0, ∅⟩))
  pure (NetBack.ending N D h r.1 (r.2.1, r.2.2.1, r.2.2.2, fun _ => none))
def forger (A : Adversary T N D F) : After.Adversary After.ideal F T N :=
  Solo.forger T N F c h.party (reduce (alone T N F c h) N N (rivals N h) 0 1 (cell T N loads D F c n h m A))
end

/-! ## The run on dummy secrets -/
/-- NetBack.answer for the session that pick names. The state also holds the digest of this session. -/
def answer (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (s : Crs (Base N)) (π : Trapdoor (Base N)) (who : Seat N → Prop)
    (pick : ℕ → Net.Digest N → Prop) : (x : Focus T N F) → NetBack.Stage N D × Option (Net.Digest N) →
      NetBack.Under T N F (x.Ans T N D F × NetBack.Stage N D × Option (Net.Digest N))
  | .inr x, u => pure (side N s pick u.1.world u.1.desk.fallen x, u)
  | .inl (.inl (.pass y)), u => if ∃ j, pick j y then (fun r => ((), r.2, if r.2.world.passed ∧ ¬ u.1.world.passed then some y else u.2)) <$>
      NetBack.answer T N loads D F n P d b o s π who (.inl (.pass y)) u.1 else pure ((), u)
  | .inl x, u => (fun r => (r.1, r.2, u.2)) <$> NetBack.answer T N loads D F n P d b o s π who x u.1
/-- NetBack.dummy for this session. The test keep also reads its digest. -/
def dummy (s : Crs (Base N)) (π : Trapdoor (Base N)) (who : Seat N → Prop) (pick : ℕ → Net.Digest N → Prop)
    (keep : Finset Party → Option (Net.Digest N) → Prop) (κ : Made) (A : Adversary T N D F) : After.Adversary After.ideal F T N :=
  fun y => aside Stream.dist (aside (laws (fun _ => unif _) fun _ => unif _) do
  let P ← sample (Back.publics y.1)
  let d : Keygen.Whole.Drawn := ⟨κ, ← sample (unif _), P.coin, ← sample (unif _), ← sample (unif _)⟩
  let b ← (Back.rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inl (Sum.inr x)))
  let o := Back.offset P (Back.moved y.1.A y.1.t κ.s); let f ← sample (Back.fitted D); let x ← sample (unif _)
  let r ← (focused T N loads D F c A s).serve (answer T N loads D F n P d (b.getD 0) o s π who pick) (⟨⟨fun _ => [], [], fun _ => [], false⟩,
    fun _ => [], .start (Back.carrier N o), 0, 0, ⟨fun j => (f j).2, .start (fun j => (f j).1) x 0, ∅⟩, false⟩, none)
  pure (if ¬ r.2.1.lost ∧ keep r.2.1.desk.fallen r.2.2 then r.1 else { r.1 with sig := ⟨[], 0, fun _ => false⟩ }))
/-- **The key-only forger for the session with number k.** -/
def oblivious (k : ℕ) (A : Adversary T N D F) : Ladder.KeyOnly .rom := fun i => do
  let κ ← sample (given Made.law (·.bit = 1)); let s ← Moulin.Engine.draws Moulin.Engine.crs; let π ← Moulin.Engine.draws (NetBack.trapdoors N)
  (Back.toForger c.late).run (NetBack.lower T N F κ (dummy T N loads D F c n (NetBack.planted s π fun _ _ => True) π (fun _ => True)
    (fun j _ => j = k) (fun _ _ => True) κ A)) i
/-- The solver for row g of the trapdoor at the place of h, on the session of run m of h. -/
def toTrapdoor (h : Seat N) (m : ℕ) (g : Fin 32) (A : Adversary T N D F) (x : (Fin 6 → Fin 6 → O) × (Fin 6 → O)) : Closed Bool := do
  let κ ← sample (given Made.law (·.bit = 1)); let s ← Moulin.Engine.draws Moulin.Engine.crs; let π ← Moulin.Engine.draws (NetBack.trapdoors N)
  let s := NetBack.planted { s with Ae := fun e i => x.1 i e, W := update s.W h (update (s.W h) g x.2) } π fun i l => i ≠ h ∨ l < g
  (Back.judge c.late).run (NetBack.lower T N F κ (dummy T N loads D F c n s π (· = h) (fun _ => Target N h m)
    (fun C d => lead N C = h.party ∧ d.isSome) κ A)) ()

/-! ## The claim -/
/-- **Part (b) for n starts of each party**, with x for the generator's term and y for the chance of the key-only forgers. The
numbers e, e' and a₀ to a₃ bound the terms of each pair (h, m), as in NetBack.WayBack. -/
def WayBackWith (x : ∀ T N {E : Evaluator} (F : Primitives E), Count → After.Adversary After.ideal F T N → ℝ) (y : Ladder.KeyOnly .rom → ℝ) :
    Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) (c : Count) n (A : Adversary T N D F) qH M ε e e' a₀ a₁ a₂ a₃,
  let core (K : Ladder.KeyOnly .rom) := (if c.late then 2 ^ (1.21 : ℝ) else 1) * y K + 2 ^ (-197 : ℝ)
  2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Counted T N D F A qH M →
  (∀ h : Seat N, h.val < T → ∀ m < n, let ρ := rules N N (rivals N h) 0 1; let P := (draw (alone T N F c h) N N (rivals N h) 0).after layout
    let X := cell T N loads D F c n h m A; let B := forger T N loads D F c n h m A; let S := After.central F T N B
    P.trapdoorTerms ρ X ≤ e ∧ P.hidingTerms ρ X ≤ e' ∧ After.advCollision F T N B ≤ a₀ ∧
    After.Ideal.table c.late S + x T N F c B + After.advLock c.late After.drawn S ≤ a₁ ∧
    advantage IdealKeygen.circular (Back.toCircular c.late S) + advantage IdealKeygen.openingLwe (Back.toOpening c.late S) +
      (Back.longRate + 2 ^ (-20 : ℝ)) * core (Back.toLong c.late S) ≤ a₂ ∧
    ∑ g, learning 16 Q0 6 6 (toTrapdoor T N loads D F c n h m g A) ≤ a₃) →
  let q := qH + 16400 * M; let k := calls q (M + 1)
  forge T N loads D F c n A ≤ Real.exp (N * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * (T * n) * (e + soundnessError 1 +
    Moulin.Engine.factor 1 * (e' + checks q + price (bound k ε (a₀ + k / 2 ^ 256) a₁
      (Back.back a₂ ((∑ j ∈ range n, core (oblivious T N loads D F c n j A)) / (T * n) + a₃ + 2 * 2 ^ (-200 : ℝ))))))
def WayBack : Prop := WayBackWith (fun T N _ F c B => After.advGenerator c.late After.drawn (After.central F T N B)) (World.rom.nma65 true)
def FromStandard : Prop := ∀ x ∈ generatorTerms,
  let g T N {E : Evaluator} (F : Primitives E) (c : Count) B := x ((After.Solver.generator After.drawn F T N c.late).run B ())
  (∀ y ∈ keyTerms, WayBackWith g y) ∧ ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → WayBackWith g (advStock passes pre S)
end Graupel.Adaptive.Keygen.ManyBack
