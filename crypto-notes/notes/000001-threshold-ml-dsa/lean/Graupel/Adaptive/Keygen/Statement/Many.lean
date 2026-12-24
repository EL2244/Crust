import Graupel.Adaptive.Keygen.Statement.NetCosts
/-! # Many key generations on the lattice engine under adaptive corruption

This is the game of Network in which each session that passes round 22 goes on to the store and to signing under its own key.
A fall reaches all sessions. The adversary wins by a forgery under the key of any session. The win is split by the least party h
that never falls and by the run m of h in the winning session. Run m alone goes to the static game, so each of the T n terms
holds the engine's terms for one run, as in part (a) of Theorem B in proofs/adaptive-graupel.md. Each term pays for the trapdoors and has 8 hiding
terms, as Cell says, and its solvers also run all other sessions. No claim bounds this work.

*More than the protocol gives.* The specification lets a party go on to round 24 in one run alone and store one share. Here it may
do both in each session, and the caps of signing count for each key. *Differences.* There is one committee. The later rounds of a
session draw their coins when the session passes. Sessions share the oracles, and the streams of the coins read no name of a
session. The ideal parts and the limits of Network and Game hold here too, and padded values go in the clear. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins Body soundnessError)
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Program (layout rules reduce draw Attacker)
open Net (Seat Base Heard Cells World Opens root later begin goes alone rivals Static Caller static named heard onward Bound)
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)

/-! ## The game -/
/-- The state of one session after round 22, and what a fall shows of it. -/
abbrev Later := (host T N loads D F c).S
abbrev Shown := Option (Inside D × State E × List (State E))
/-- A call of an oracle or a stream, a fall, a call in session k, and the moves of Network. -/
inductive Move
  | ask (z : Ask) | fall (i : Party) | within (k : ℕ) (x : Call T N F) | start (j : Seat N)
  | reply (j : Seat N) (i : ℕ) (r : Heard N) (held : Cells) | coin (e : Echo) (d : Net.Digest N) | pass (d : Net.Digest N) | tape (j : Seat N)
abbrev Move.Ans : Move T N F → Type
  | ask z => z.Ans | fall _ | pass _ => Option (List (Shown D (E := E))) | within _ x => Option (x.Ans T N D F)
  | start _ | reply .. => Option (Body (Base N)) | coin .. => Option (Coins (Base N)) | tape _ => List ℕ
/-- Party i may fall after the parties of L. -/
def Falls (L : List Party) (i : Party) : Prop := i.val < N ∧ i ∉ L ∧ L.length + 1 < T
/-- A new session with the rows x. The parties of L fall in it at once. -/
def opening (L : List Party) (x : Party → Keygen.Whole.Held) : Keygen.Code (List (Shown D (E := E)) × Later T N loads D F c) := do
  let H := host T N loads D F c
  let r ← L.foldlM (fun b i => (fun r => (b.1 ++ [r.1], r.2)) <$> H.answer (.fall i) b.2) ([], (← H.init).2)
  (r.1, ·) <$> H.enter x r.2
/-- The network, the fallen parties in their order, and the sessions with their digests. -/
abbrev Stage (σ : Type) := World N × List Party × List (Net.Digest N × σ)
def answer (s : Crs (Base N)) : (x : Move T N F) → Stage N (Later T N loads D F c) →
    Net.Code N (x.Ans T N D F × Stage N (Later T N loads D F c)) := fun x (w, L, S) =>
  let H := host T N loads D F c; let C := L.toFinset; let toss (e : Echo) (d : Net.Digest N) : Net.Code N (Coins (Base N)) := call (Sum.inr (e, root d))
  let go y := (fun r => (r.1, r.2, L, S)) <$> Net.engine N n C toss (fun j i w => sample (begin N s j i w))
    (fun j i r x a w => sample (goes N j i r x a w)) y w
  match x with
  | .ask z => (·, w, L, S) <$> call (Sum.inl z)
  | .fall i => if Falls T N L i then (fun y => (some (y.map (·.1)), w, L ++ [i], y.map (·.2))) <$>
      S.mapM fun u => (fun r => (r.1, u.1, r.2)) <$> later N (H.answer (.fall i) u.2) else pure (none, w, L, S)
  | .within k x => (S[k]?.filter fun _ => ∀ i, x ≠ .fall i).elim (pure (none, w, L, S)) fun u =>
      (fun r => (some r.1, w, L, S.set k (u.1, r.2))) <$> later N (H.answer x u.2)
  | .start j => go (.inl j)
  | .reply j i r held => go (.inr (j, i, r, held))
  | .coin e d => if Opens e ∧ w.Opened C e d then (fun x => (some x, w, L, S)) <$> toss e d else pure (none, w, L, S)
  | .pass d => if d ∉ S.map (·.1) ∧ w.Tagged C .final d then
      (fun r => (some r.1, w, L, S ++ [(d, r.2)])) <$> later N (opening T N loads D F c L (w.rows s d)) else pure (none, w, L, S)
  | .tape j => pure (if j.party ∈ C then w.tape j else [], w, L, S)
/-- The adversary names a session and a forgery. -/
abbrev Adversary := Crs (Base N) → Prog (Move T N F) (Move.Ans T N D F) (ℕ × Forgery types)
def forge (A : Adversary T N D F) : ℝ := (Env.random (laws (laws Query.law Keygen.Whole.Stream.dist) fun _ => unif _)).Pr do
  let s ← Moulin.Engine.draws Moulin.Engine.crs
  let r ← (A s).serve (answer T N loads D F c n s) (⟨fun _ => [], [], fun _ => [], false⟩, [], [])
  r.2.2.2[r.1.1]?.elim (pure False) fun u => later N ((host T N loads D F c).last r.1.2 u.2)

/-! ## The layer for run m of party h -/
variable (h : Seat N) (m : ℕ)
/-- The first reply of the digest names run m of h. In the static game this run has the number 0. -/
def Target (d : Net.Digest N) : Prop := ∃ r ∈ d.getLast?, r.nonces h = .inl m
set_option exponentiation.threshold 512 in
def renamed (r : Heard N) : Heard N := { r with nonces := update r.nonces h (Equiv.swap (.inl m) (.inl 0) (r.nonces h)) }
/-- The layer calls the static game and a private oracle for all other tosses. -/
abbrev Under := Prog (Static T N F c h ⊕ Echo × Net.Digest N) (Two Moulin.Engine.Move.Reply fun _ => Coins (Base N))
def up {α : Type} (p : Caller T N F c h α) : Under T N F c h α := p.via fun x => call (Sum.inl x)
def solo' {α : Type} (p : Solo.Caller T N F α) : Under T N F c h α := up T N F c h (p.via (onward T N F c h))
def down {α : Type} (p : Keygen.Code α) : Under T N F c h α := solo' T N F c h (p.via (toSolo T N F))
def toss (e : Echo) (d : Net.Digest N) : Under T N F c h (Coins (Base N)) :=
  if Target N h m d then up T N F c h (Net.toss T N F c h e (d.map (renamed N h m))) else call (Sum.inr (e, root d))
/-- A look at a toss reads the value that h drew in run m, if h has tagged a digest with this first reply there. -/
def look (w : World N) (e : Echo) (d : Net.Digest N) : Under T N F c h (Coins (Base N)) :=
  (w.tags.find? fun x => x.1 = h ∧ x.2.1 = e ∧ root x.2.2 = root d).elim (call (Sum.inr (e, root d))) fun x => toss T N F c h m e x.2.2
/-- After a step of run m, the layer reads which echo h has tagged, as Net.watch does. -/
def watch (d : Net.Digest N) (w : World N) (y : Moulin.Engine.Seen (Net.setup N (rivals N h))) :
    Caller T N F c h (Option (Body (Base N)) × World N) := do
  let e := (← static T N F c h .look)[0]?.bind (·.2.2); let ended ← static T N F c h (.coin .final (named N h (d.map (renamed N h m))))
  pure (y.elim (none, w.put h m ⟨d, none, none⟩ none) fun y => (some (Net.body y.1),
    if ended.isSome then w.put h m ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩ (some .final)
    else w.put h m ⟨d, some (e, fun _ => failure), none⟩ e))
/-- The session of run m has no state in the list. The layer plays it on the desk k, and l holds what its falls showed. -/
def serving (s : Crs (Base N)) : (x : Move T N F) → Stage N (Option (Later T N loads D F c)) × Desk D × List (Shown D (E := E)) →
    Under T N F c h (x.Ans T N D F × Stage N (Option (Later T N loads D F c)) × Desk D × List (Shown D (E := E))) := fun x ((w, L, S), k, l) =>
  let H := host T N loads D F c; let C := L.toFinset; let play x := solo' T N F c h (playing T N h.party F loads D x k)
  let go y := (fun r => (r.1, (r.2, L, S), k, l)) <$> Net.engine N n C (toss T N F c h m)
    (fun j i w => if j = h ∧ i = m then up T N F c h (static T N F c h (.start h (Net.task _)) >>= watch T N F c h m [] w)
      else sample (begin N s j i w))
    (fun j i r x a w => if j = h ∧ i = m then up T N F c h (static T N F c h (.reply 0 (heard h (renamed N h m r)) x.held 0) >>=
      watch T N F c h m (r :: a.dg) w) else sample (goes N j i r x a w)) y w
  match x with
  | .ask z => (·, (w, L, S), k, l) <$> down T N F c h (call z)
  | .fall i => if Falls T N L i then do
      let z ← play (.fall i)
      (fun y => (some (y.map (·.1)), (w, L ++ [i], y.map (·.2)), z.2, l ++ [z.1])) <$> S.mapM fun u => u.2.elim (pure (z.1, u)) fun a =>
        (fun r => (r.1, u.1, some r.2)) <$> down T N F c h (H.answer (.fall i) a)
    else pure (none, (w, L, S), k, l)
  | .within j x => (S[j]?.filter fun _ => ∀ i, x ≠ .fall i).elim (pure (none, (w, L, S), k, l)) fun u =>
      u.2.elim ((fun r => (some r.1, (w, L, S), r.2, l)) <$> play x) fun a =>
        (fun r => (some r.1, (w, L, S.set j (u.1, some r.2)), k, l)) <$> down T N F c h (H.answer x a)
  | .start j => go (.inl j)
  | .reply j i r held => go (.inr (j, i, r, held))
  | .coin e d => if Opens e ∧ w.Opened C e d then (fun x => (some x, (w, L, S), k, l)) <$> look T N F c h m w e d
      else pure (none, (w, L, S), k, l)
  | .pass d => if d ∉ S.map (·.1) ∧ w.Tagged C .final d then
      if Target N h m d then (fun _ => (some l, (w, L, S ++ [(d, none)]),
        { k with run := { k.run with held := w.rows s d, round := fun _ => 22 } }, l)) <$> up T N F c h (static T N F c h (.pass 0 ()))
      else (fun r => (some r.1, (w, L, S ++ [(d, some r.2)]), k, l)) <$> down T N F c h (opening T N loads D F c L (w.rows s d))
    else pure (none, (w, L, S), k, l)
  | .tape j => pure (if j.party ∈ C then w.tape j else [], (w, L, S), k, l)
/-- The adversary in the static game with one run. The forgery goes on only if it names the session of run m. -/
def cell (A : Adversary T N D F) : Attacker (alone T N F c h) N N (rivals N h) 0 := fun y => do
  let s := Net.string y.2; let k ← sample (Desk.law h.party D)
  let r ← aside (fun _ => unif _) ((A s).serve (serving T N loads D F c n h m s) ((⟨fun _ => [], [], fun _ => [], false⟩, [], []), k, []))
  pure (if ∃ d, r.2.1.2.2[r.1.1]? = some (d, none) then kept N h.party r.2.2.1.fallen r.1.2 else { r.1.2 with sig := ⟨[], 0, fun _ => false⟩ })
def soloist (A : Adversary T N D F) : (solo T N h.party F c).Adversary :=
  reduce (alone T N F c h) N N (rivals N h) 0 1 (cell T N loads D F c n h m A)

/-! ## The claims -/
/-- Marks the calls of oracles and of streams, and the other calls in sessions, the falls and the moves that ask for a pass. -/
def isOracle : Move T N F → Bool | .ask _ => true | .within _ x => Keygen.isOracle T N F (.inl x) | _ => false
def isLate : Move T N F → Bool | .within _ x => !Keygen.isOracle T N F (.inl x) | .fall _ | .pass _ => true | _ => false
def Counted (A : Adversary T N D F) (qH M : ℕ) : Prop :=
  ∀ s, Law.Calls (isOracle T N F) (A s) qH ∧ Law.Calls (isLate T N F) (A s) M
/-- **The split.** A win is a win in one of T n static games with one run. -/
def Splits : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F), 1 ≤ T → T ≤ N → N ≤ 128 →
  forge T N loads D F c n A ≤ ∑ h : Seat N with h.val < T, ∑ m ∈ range n, (((Keygen.Program.rest (alone T N F c h) N N (rivals N h) 0).after
    layout).real (rules N N (rivals N h) 0 1)).chance (cell T N loads D F c n h m A)
/-- The forgers after the ideal key generation keep these counts. A step of signing in another session costs 2 ^ 14 calls at most. -/
def Costs : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F) qH M h m, Counted T N D F A qH M →
  After.Bounded F T N (Solo.forger T N F c h.party (soloist T N loads D F c n h m A)) (qH + 16387 * M) (M + 1)
/-- **Many key generations**, for n starts of each party. -/
def OnNetwork (b : Bound) : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F) ε qH M,
  2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Counted T N D F A qH M →
  forge T N loads D F c n A ≤ ∑ h : Seat N with h.val < T, ∑ m ∈ range n,
    let ρ := rules N N (rivals N h) 0 1; let P := (draw (alone T N F c h) N N (rivals N h) 0).after layout
    let B := cell T N loads D F c n h m A
    P.trapdoorTerms ρ B + soundnessError 1 + Moulin.Engine.factor 1 * (P.hidingTerms ρ B + checks (qH + 16387 * M) +
      price (b T N F c ε (Solo.forger T N F c h.party (soloist T N loads D F c n h m A)) (qH + 16387 * M) (M + 1)))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, OnNetwork (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → OnNetwork (Net.replaced x (advStock passes pre S))
/-- The bound of OnNetwork plain if all advantages are 0, read as in NetCosts. -/
def size (T N n qH M : ℕ) (ε : ℝ) : ℝ := let k := calls (qH + 16387 * M) (M + 1)
  T * n * (N / 2 ^ 294 + soundnessError 1 + Moulin.Engine.factor 1 * (2 ^ (-135 : ℝ) + checks (qH + 16387 * M) +
    price (bound k ε (k / 2 ^ 256) 0 0)))
/-- The sum in OnNetwork plain is this size if, in each cell, the terms of the engine are their constants, no collision is found
and the other advantages are 0. -/
def Reads : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F) (qH M : ℕ) ε, T ≤ N →
  let ρ (h : Seat N) := rules N N (rivals N h) 0 1; let P (h : Seat N) := (draw (alone T N F c h) N N (rivals N h) 0).after layout
  let B (h : Seat N) (m : ℕ) := cell T N loads D F c n h m A
  let X (h : Seat N) (m : ℕ) := Solo.forger T N F c h.party (soloist T N loads D F c n h m A)
  (∀ h m, let S := After.central F T N (X h m)
    (P h).trapdoorTerms (ρ h) (B h m) = N / 2 ^ 294 ∧ (P h).hidingTerms (ρ h) (B h m) = 2 ^ (-135 : ℝ) ∧
    After.advCollision F T N (X h m) = 0 ∧ After.Ideal.table c.late S = 0 ∧ After.advGenerator c.late After.drawn S = 0 ∧
      After.advLock c.late After.drawn S = 0 ∧ After.advForgery c.late After.drawn S = 0) →
  ∑ h : Seat N with h.val < T, ∑ m ∈ range n, ((P h).trapdoorTerms (ρ h) (B h m) + soundnessError 1 + Moulin.Engine.factor 1 *
    ((P h).hidingTerms (ρ h) (B h m) + checks (qH + 16387 * M) + price (Net.plain T N F c ε (X h m) (qH + 16387 * M) (M + 1)))) =
    size T N n qH M ε
/-- The size at T = N and 2 ^ 64 other moves is at most n times these figures, at 2 ^ 84 and at 2 ^ 128 calls. So n = 2 ^ 20 adds 20
to each exponent. Part (a) of Theorem B in proofs/adaptive-graupel.md gives, by code/calc/security/adaptive-graupel-keys.py, 2 ^ (-127.8), 2 ^ (-124.7) and 2 ^
(-122.8) at T = 2, 17 and 67 for one run and few calls,
with the terms of real messages, which are left out here. -/
def Small : Prop := ∀ x ∈ [(2, -127.8, -123.7), (17, -124.7, -120.6), (67, -122.7, -118.6), ((128 : ℕ), (-121.8 : ℝ), (-117.7 : ℝ))],
  ∀ n : ℕ, let s (qH : ℕ) := size x.1 x.1 n qH (2 ^ 64) (2 ^ (-130.91 : ℝ)); s (2 ^ 84) ≤ n * 2 ^ x.2.1 ∧ s (2 ^ 128) ≤ n * 2 ^ x.2.2
def Figures : Prop := Reads ∧ Small
end Graupel.Adaptive.Keygen.Many
