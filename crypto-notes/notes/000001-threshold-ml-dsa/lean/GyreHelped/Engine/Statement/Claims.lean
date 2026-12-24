import GyreHelped.Engine.Statement.Game
/-! # Helped Gyre's engine: the claims and the simulator

**Claims.** `Correct`: but for luck, whenever an honest helper has passed a signing batch or batch 1 of key generation,
every honest helper joined it and holds the view on which each echo was made, the honest helpers' points of each of the
program's random sharings lie on polynomials of degree `D₀`, read on the polynomials through their points the batch opened the
true lanes of each of the program's shows, and in the clear on those lanes it passes with the result of the circuit run in the
clear. `OneLabel`: honest signers take
at most one label on a group, and each label once. `KeyOpened`: the `ρ` and `t` that a helper opens are the run's key.
`Realizes`: the game is won no more often than the sum, over the
runs that count, of the bare layer (`Bare.game`) against the written simulator `toBare`, plus luck. `Unforgeable` and
`Unforgeable65` join this with `Bare.Reduces` and the signing layer's bound.

**Luck.** Put `ε = (2^24 + 256 + 3124 N)/q^16`: a batch's check fails to find a false show, fold or point with chance at most
`ε` for each batch that the least honest helper joins (key generation's two batches and its test of form included), and a
call of the coin hash before its coin opens hits it with chance `q^-16`. So luck is `(Q_b + 2 R_k) ε + Q_c/q^16`. Here `2^24` caps
the shows and random sharings of a batch, `256 = 8 · 32` bounds the bad coins of its at most eight folds, and `3124 N` bounds
those of the test of form, for a lock field with `ℓ · d ≤ 3124` (the design's has `ℓ · d = 284 · 11`). The bound differs
from that of `proofs/gyre-helped.md`: `2 Q_G/|F|` stands once for each run that counts, `n` counts the live lanes of taken labels, luck has
`(Q_b + 2 R_k) ε` where that file has `(Q_b + 3 R_k) ε_c`, `M ≤ 1024` where it has 128, and corruption is static, so its terms for keys, MACs, nonces and
digests, and its sum over corruptions, do not appear.

**Figures.** The leading statistical term of the joined claims is `2 Q_G/|F|` for each run that counts: at `|F| = q^11` and
`Q_G = 2^128` it is above `2^-124` a run. The MLWE loss is `3 · n · count` terms, three for each live lane of a taken label,
used or not, and the statistical term of the matrix's regularity is charged once for each such lane. Luck is far smaller: at `N ≤ 1024`,
`Q_c = 2^128`, `Q_b = 2^64` and `R_k = 2^32` it lies between `2^-240` and `2^-239` (the term `Q_c/q^16` leads, and
`(Q_b + 2 R_k) ε` is below `2^-279`), so it is not the margin. A lock field packs the share's `308 + 5 · 256 + 6 · 256 = 3124`
values into `F^ℓ` one to one, so `ℓ · d ≥ 3124` and the premise `ℓ · d ≤ 3124` forces `ℓ · d = 3124`.

**The simulator** `toBare g n 𝒜` plays the bare layer. It runs all parties of the engine on a table of its own, and in the run
that is the `g`-th to count (*the planted run*) it differs in four places.
(a) Each honest helper sends its sealed points of `ρ` and of `t` plus `Z_{C'}(x_j)` times the gap between the given value and
its own value at 0, where `Z_{C'}` is one at 0 and zero on `C'`; so `ρ` and `t` open to the given key while the corrupt
helpers' points stay.
(b) At the first honest take of a label under the planted run it names the corrupt holders' keys, as the helpers hold them
(their values at 0), and asks one hand-off for each live lane of the label, at most `n` in all, with nothing named.
(c) It answers each round of an attempt under the planted run by the bare layer's reply plus offsets that it computes: the
signer's own share less, at the least honest signer, the lane's own value; its own share of the key less `Z_{Cs'}(j')` times
the own secret, where `Z_{Cs'}` is one at 0 and zero on `Cs'`; and in its own lock, less `⟨δ_j, P(c*) - V*⟩`, where `δ_j` is the gap between the key that the helpers hold for
`j` and `j`'s own.
(d) It keeps a table of `G`. It answers the adversary's calls from it, else passes them on to the bare layer and stores the
answer; an honest signer of another run reads the table, else the simulator's own private `G`. So it passes on no more calls
than the adversary makes. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## Luck -/

/-- The chance that one batch's check misses a fault: `ε = (2^24 + 256 + 3124 N)/q^16`. -/
def Setup.eps (p : Setup) : ℝ := (2 ^ 24 + 256 + 3124 * p.N) / (q : ℝ) ^ 16
/-- Luck: `(Q_b + 2 R_k) ε + Q_c/q^16`. -/
def luck (p : Setup) (Qc Qb Rk : ℕ) : ℝ := (Qb + 2 * Rk) * p.eps + Qc / (q : ℝ) ^ 16

/-! ## A passed batch is true -/

/-- The plan of a signing batch of task `t` on held values `S`, with the public map `pub`, the matrix `A` of the run's key and the
tapes `τ` and `τ'`. A helper's plan is this one at its point (`Proc.signPlan`). -/
def signOn {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin p.κ → Fq) →ₗ[Fq] S) (t : TaskNo p) (A : Mat) (τ τ' : ℕ → S) :
    Plan p.κ S (Fin t.val → Circuit.Out p.κ S) :=
  batch p.toGeometry pub (t.val * Circuit.size p.κ) (t.val * Circuit.shows p.κ) τ τ' (Circuit.groups pub t.val A τ)
/-- The process of helper `a` in the signing batch `rid`: the one whose number is `a`'s nonce in the list, if it joined it. -/
def State.member (s : State p L) (rid : Rid p) (a : Fin p.M) : Option (Proc p p.κ) :=
  (s.batches[(rid.nonces a).val]?).filter fun x =>
    x.party = .inl a ∧ x.nonces = some rid.nonces ∧ x.run = rid.run ∧ x.task = rid.task
/-- The honest helpers. -/
def Setup.honest (p : Setup) : Finset (Fin p.M) := univ \ p.Ch
/-- The polynomial through the honest helpers' points `v`, of degree below their count. -/
def honestPoly (v : Fin p.M → Fq) : Fq[X] := Lagrange.interpolate p.honest helperPt v
/-- The lanes of the honest helpers' points `pts` of a tape, place by place: those of the polynomial through their points. -/
def laneTape {κ : ℕ} (pts : Fin p.M → ℕ → Fq) : ℕ → Fin κ → Fq := fun i => toLanes κ (honestPoly fun a => pts a i)
/-- The honest helpers' points of both tapes of a signing batch (its takes 0 and 1; zero for a helper that did not join). -/
def signTapes (ω : Table p L) (s : State p L) (rid : Rid p) (a : Fin p.M) : (ℕ → Fq) × (ℕ → Fq) :=
  ((s.member rid a).map fun x => ((x.held ω (.inl (rid.task, rid.nonces)) x.view 0).1,
    (x.held ω (.inl (rid.task, rid.nonces)) x.view 1).1)).getD (0, 0)
/-- The same for batch 1 of a key generation (its takes 1 and 2). -/
def keyTapes (ω : Table p L) (s : State p L) (r : Run p) (a : Fin p.M) : (ℕ → Fq) × (ℕ → Fq) :=
  ((s.keyProc (.inl a) r).map fun x => ((x.held ω (.inr ()) x.view 1).1, (x.held ω (.inr ()) x.view 2).1)).getD (0, 0)
/-- The signing batch `rid` (with `A` from its key) is *true* at the view `W` on which an honest helper passed it: for each echo in
`W`, every honest helper's process in the batch has a view that begins with the view on which the echo was made; the
polynomials through the honest helpers' points of each of the program's random sharings have degree at most `D₀`; read on the
polynomials through the honest helpers' points of both tapes, each round of the program's shows (before the first echo) in `W`
was answered by the lanes of the shows' values; and in the clear on their lanes, the plan passes `W` with the result of the
circuit run in the clear. -/
def BatchTrue (ω : Table p L) (s : State p L) (rid : Rid p) (A : Mat) (W : List (Input p.κ)) : Prop :=
  let τP : ℕ → Fq[X] := fun i => honestPoly fun a => (signTapes ω s rid a).1 i
  let τP' : ℕ → Fq[X] := fun i => honestPoly fun a => (signTapes ω s rid a).2 i
  let t := rid.task
  (∀ V, V ++ [.echoed] <+: W → ∀ a, a ∉ p.Ch → ∃ x ∈ s.member rid a, V <+: x.view) ∧
  (∀ i < t.val * Circuit.size p.κ, (τP i).natDegree ≤ p.D₀) ∧
  (∀ V₀ o, V₀ ++ [.shown o] <+: W → Input.echoed ∉ V₀ → ∃ v k, (signOn (lanePoly p.κ) t A τP τP').run V₀ = .show v k ∧
    o = v.map fun y => toLanes p.κ y.value) ∧
  (signOn LinearMap.id t A (toLanes p.κ ∘ τP) (toLanes p.κ ∘ τP')).run W =
    .pass (Circuit.groups LinearMap.id t.val A (toLanes p.κ ∘ τP)).run.2
/-- Batch 1 of run `r`'s key generation is true at the view `W` (after the forms' dealing and take) on which an honest helper
passed it, in the same sense, for the key circuit on one lane. -/
def KeyTrue (ω : Table p L) (s : State p L) (r : Run p) (W : List (Input 1)) : Prop :=
  let τP : ℕ → Fq[X] := fun i => honestPoly fun a => (keyTapes ω s r a).1 i
  let τP' : ℕ → Fq[X] := fun i => honestPoly fun a => (keyTapes ω s r a).2 i
  (∀ V, V ++ [.echoed] <+: W → ∀ a, a ∉ p.Ch → ∃ x ∈ s.keyProc (.inl a) r, V <+: x.view.drop 2) ∧
  (∀ i < Key.tapeLen, (τP i).natDegree ≤ p.h) ∧
  (∀ V₀ o, V₀ ++ [.shown o] <+: W → Input.echoed ∉ V₀ → ∃ v k,
    (batch (Key.geo p.M p.h) (lanePoly 1) Key.tapeLen Key.showLen τP τP' (Key.circuit (lanePoly 1) τP)).run V₀ = .show v k ∧
    o = v.map fun y => toLanes 1 y.value) ∧
  (batch (Key.geo p.M p.h) LinearMap.id Key.tapeLen Key.showLen (toLanes 1 ∘ τP) (toLanes 1 ∘ τP')
      (Key.circuit LinearMap.id (toLanes 1 ∘ τP))).run W =
    .pass (Key.circuit LinearMap.id (toLanes 1 ∘ τP)).run.2
/-- Every batch that an honest helper has passed is true at the view on which it passed: the signing batches, and batch 1 of each
key generation. -/
def AllTrue (expandA : Rho → Mat) (ω : Table p L) (s : State p L) : Prop :=
  (∀ x ∈ s.batches, ∀ j ns, x.party = .inl j → j ∉ p.Ch → x.nonces = some ns → (x.signAt expandA ω x.view).Passed →
    BatchTrue ω s ⟨x.run, x.task, ns⟩ (expandA x.pk.1) x.view) ∧
  ∀ x ∈ s.keys, ∀ j, x.party = .inl j → j ∉ p.Ch → ∀ V, V <+: x.view → ((keyBatch1 ω x j V).run (V.drop 2)).Passed →
    KeyTrue ω s x.run (V.drop 2)
/-- **Correctness of the batch** (its soundness). But for luck, every signing batch and every batch 1 of key generation that an
honest helper has passed is true. -/
def Correct : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L)
    (Qc QG Qb Rk : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
  (Layer.W H expandA).Pr (do let (_, s, ω) ← play H expandA sl 𝒜; pure (¬ AllTrue expandA ω s)) ≤ luck p Qc Qb Rk

/-! ## One label -/

section Reach
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- One move of the game, on some answers of the private oracles. -/
def Next (ω : Table p L) (s s' : State p L) : Prop :=
  ∃ (mv : Move p L) (r : mv.Reply), ¬ Leaves (· ≠ (r, s')) (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω mv s)
/-- The states that the game reaches on the table `ω`. -/
abbrev Reached (ω : Table p L) : State p L → Prop := Relation.ReflTransGen (Next H expandA sl ω) State.empty
end Reach
/-- **One label**. In every state that the game reaches, honest signers have taken at most one label on each group of a
batch, and each honest signer has taken each label once. -/
def OneLabel : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (ω : Table p L) (s : State p L), p.Ok → Reached H expandA sl ω s →
  (∀ x ∈ s.takes, ∀ y ∈ s.takes, x.2.1.rid = y.2.1.rid → (∃ g ∈ x.2.1.req.groups, g ∈ y.2.1.req.groups) → x.2.1 = y.2.1) ∧
    (s.takes.map fun x => (x.1, x.2.1)).Nodup

/-- **One key.** In every state that the game reaches, the `ρ` and `t` that a helper opened as its two sealed lists, after the
test of form, are the run's key (`keyOf`); and so are the `ρ` and `t` of a holder's key (`holderKey`), under which its rounds 2
and 3 sign, in both settings. -/
def KeyOpened : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (ω : Table p L) (s : State p L), p.Ok → Reached H expandA sl ω s →
  (∀ (r : Run p) (a : Fin p.M) (x : Proc p 1) (V : List (Input 1)) (f pr pt : List Fq[X]),
    s.keyProc (.inl a) r = some x → V ++ [.listed f, .sealed pr, .sealed pt] <+: x.view →
    ((Key.rhoOf (Key.atZero 32 pr), expandA (Key.rhoOf (Key.atZero 32 pr))), Key.atZero (6 * 256) pt) = keyOf expandA ω s r) ∧
  ∀ (i : Fin p.N) (r : Run p) (key : Layer.KeyShare L p.N) (rho : Rho) (t : Vec 6 Fq),
    holderKey expandA sl ω s i r = some (key, rho, t) → ((rho, expandA rho), t) = keyOf expandA ω s r

/-! ## The simulator -/

section Simulator
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The calls of a forger of the bare layer. -/
abbrev BareQ (H : Bytes → Out) (expandA : Rho → Mat) (p : Setup) (L : Layer.LockField) :=
  (Layer.W H expandA).Q ⊕ Bare.Ask (Name p) L p.N
/-- Their answers. -/
abbrev BareR (H : Bytes → Out) (expandA : Rho → Mat) (p : Setup) (L : Layer.LockField) : BareQ H expandA p L → Type :=
  Two (Layer.W H expandA).R Bare.Ask.Reply
/-- A call of the bare layer, from the simulator. -/
def bare (x : Bare.Ask (Name p) L p.N) : Act p L (BareQ H expandA p L) (BareR H expandA p L) (Bare.Ask.Reply x) :=
  call (R := Two (BareR H expandA p L) Oracle.Reply) (.inl (.inr x))
/-- The simulator's table of `G`: the points that the adversary or an honest signer of another run has read. -/
abbrev GCache (p : Setup) (L : Layer.LockField) := GIn p L → Option (Fin 640 → Fq)
/-- The simulator's answers to the host's calls: `G` from its table, else its own private draw, which it stores; the
other private oracles are its own. No call of the host reaches the bare layer's `G`. -/
def simCall : (x : BareQ H expandA p L ⊕ Oracle p L) → GCache p L →
    Act p L (BareQ H expandA p L) (BareR H expandA p L) (Two (BareR H expandA p L) Oracle.Reply x × GCache p L)
  | .inr (.g y), c => match c y with
    | some v => pure (v, c)
    | none => (fun v => (v, update c y (some v))) <$> ask (.g y)
  | x, c => (·, c) <$> call x

/-- The value at `x` of the polynomial through the points `v` of the helpers `J`. -/
def through {V : Type} [AddCommGroup V] [Module Fq V] (J : Finset (Fin p.M)) (x : Fq) (v : Fin p.M → V) : V :=
  ∑ b ∈ J, helperWeight J b x • v b
/-- The polynomial of degree `|C|` that is one at 0 and zero at the points of the helpers `C`, at `y`. -/
def zeroOn (C : Finset (Fin p.M)) (y : Fq) : Fq := ∏ c ∈ C, (helperPt c - y) * (helperPt c)⁻¹
/-- Run `r` is the `g`-th to count, once it counts. -/
def State.Planted (s : State p L) (g : ℕ) (r : Run p) : Prop := (if r ∈ s.born then s.born else s.born ++ [r])[g]? = some r
/-- What the helpers hold of holder `i`'s key at the level `l`, at the point `x`, in run `r`, as they keep it from their last echo of
key generation. -/
def heldKey (ω : Table p L) (s : State p L) (r : Run p) (l : ℕ) (i : Fin p.N) (x : Fq) : Fin L.ℓ → L.F :=
  through (p.J (l + p.h)) x fun b => ((helperHeld expandA sl ω s b r).map fun o a => sl.elt (o.levels l i a)).getD 0
/-- The run's own secret as the helpers hold it, at 0: `s₁` through batch 1's outputs, and each `σᵢ`. -/
def ownSecret (ω : Table p L) (s : State p L) (r : Run p) : Layer.KeyShare L p.N :=
  (through (p.J (p.h + 1)) 0 fun b => ((batch1Out ω s b r).map (·.s1)).getD 0,
    through (p.J (p.h + 1)) 0 fun b => ((helperHeld expandA sl ω s b r).map fun o i k => sl.elt (o.sigma i k)).getD 0)

/-- Planting (a): in the planted run, what honest helper `j` sends of the sealed list of `ρ` (its first) or of `t` (its second) is
its own points plus `Z(x_j)` times the gap between the given value and the own value at 0, for `Z` one at 0 and zero on `C'`. -/
def planting (g : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) : Plant p L := fun s r V j v =>
  if s.Planted g r then
    let J := p.J (p.h + 1)
    let own (f : Key.Out1 Fq → Fq) : Fq := through J 0 fun b => ((batch1Out ω s b r).map f).getD 0
    let s1 : Vec 5 Fq := fun i => own (·.s1 i)
    let s2 : Vec 6 Fq := fun i => own (·.s2 i)
    let gap : List Fq := if (V.filter fun i => i matches .sealed _).length = 0 then
        List.ofFn fun i : Fin 32 => ((pk.1.1 i : ℕ) : Fq) - own (·.rho i)
      else List.ofFn fun i => pk.2 i - (pk.1.2.app s1 + s2) i
    v.zipWith (fun a b => a + zeroOn p.C' (helperPt j) * b) gap
  else v

/-- The lane's own value of an attempt (the values of the lane in the simulator's own run): `ξ`, `x` and `E` through `D₀ + 1`
honest helpers' outputs, `m` through `D₀ + κ`, and each tag from the helpers' level of the key. -/
def laneVal (ω : Table p L) (s : State p L) (a : Name p) : Layer.Share L p.N :=
  let out (b : Fin p.M) : Option (Circuit.Out p.κ Fq) := (s.member a.1.rid b).bind fun x =>
    (lastOut (x.signAt expandA ω) x.view).bind fun outs => if h : a.2.1 < x.task.val then some (outs ⟨a.2.1, h⟩) else none
  let pt := lanePt a.2.2
  let J₁ := p.J (p.D₀ + 1)
  let xi : Vec 5 Fq := through J₁ pt fun b => ((out b).map (·.xi)).getD 0
  let xx : Vec 6 Fq := through J₁ pt fun b => ((out b).map (·.x)).getD 0
  let E : Vec 6 Fq := through J₁ pt fun b => ((out b).map (·.e)).getD 0
  let m : Vec 5 Fq := through (p.J (p.D₀ + p.κ)) pt fun b => ((out b).map fun o i => (o.m i).value).getD 0
  (xi, xx, Layer.packE E, Layer.packMask m, fun i => if i ∈ a.1.req.signers then
    Layer.dot L (heldKey expandA sl ω s a.1.rid.run a.1.req.level i pt) (L.pack (Layer.packE E, xi, xx)) else 0)
/-- Holder `j` is the least honest signer of the attempt. -/
def Least (a : Name p) (j : Fin p.N) : Prop := (a.1.req.signers \ p.Cs).min = (j : WithTop (Fin p.N))
/-- Offset (c) of the shares: the signer's own share less, at the least honest signer, the lane's own value. -/
def shareOff (ω : Table p L) (s : State p L) (a : Name p) (j : Fin p.N) (own : Layer.Share L p.N) : Layer.Share L p.N :=
  own - if Least a j then laneVal expandA sl ω s a else 0
/-- Offset (c) of the key: the signer's own share of the key less `Z(j')` times the own secret, with `Z` one at 0 and zero on `Cs'`. -/
def keyOff (ω : Table p L) (s : State p L) (r : Run p) (j : Fin p.N) (key : Layer.KeyShare L p.N) : Layer.KeyShare L p.N :=
  key - Bare.vanishing p.Cs' (Layer.point j) • ownSecret expandA sl ω s r

/-- The simulator's state: the engine's, whether it has named the corrupt holders' keys, the hand-offs that it has asked, and its
table of `G`. -/
structure SimState (p : Setup) (L : Layer.LockField) where (s : State p L) (keyed : Bool) (asked : ℕ) (gcache : GCache p L)

/-- The game's host inside the simulator, on its own table, with the planting (a) and its own calls of `G`. -/
def simHost (g : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (mv : Move p L) (z : SimState p L) :
    Act p L (BareQ H expandA p L) (BareR H expandA p L) (mv.Reply × SimState p L) :=
  (fun y => (y.1.1, { z with s := y.1.2, gcache := y.2 })) <$>
    (answerWith H expandA sl (planting g pk ω) ω mv z.s).serve (simCall H expandA) z.gcache
/-- How the simulator answers a move. Outside the planted run it is the game's host on its own table (with (a)). The adversary's
calls of `G` are answered from the simulator's table, else passed to the bare layer and stored (d). -/
def simAnswer (g n : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) :
    (mv : Move p L) → SimState p L → Act p L (BareQ H expandA p L) (BareR H expandA p L) (mv.Reply × SimState p L)
  | .accept i lab named, z => do
    let (ok, z') ← simHost H expandA sl g pk ω (.accept i lab named) z
    let s := z'.s
    if ok ∧ z.s.born[g]? = some lab.rid.run ∧ ¬ ∃ y ∈ z.s.takes, y.2.1 = lab then do
      let l := p.levels.headD p.κ
      let _ ← if z.keyed then pure () else
        bare H expandA (.keys fun c => heldKey expandA sl ω s lab.rid.run l c 0)
      let asked ← ((s.lanes lab.rid.run).filter (·.1 = lab)).foldlM (fun k a => if k < n then
          (fun _ => k + 1) <$> bare H expandA (.handoff a ((a.pub.map (·.2)).getD 0) lab.req.signers (fun _ => 0) 0)
        else pure k) z.asked
      pure (ok, { z' with keyed := true, asked := asked })
    else pure (ok, z')
  | .round1 a j msg, z => if z.s.born[g]? = some a.1.rid.run then
      match z.s.took a j, a.pub with
      | some named, some (false, _) => if j ∉ p.Cs ∧ z.s.msg1 a j = none then do
          let off := shareOff expandA sl ω z.s a j (← shareOf a j named)
          let y ← bare H expandA (.round1 a j msg)
          pure (y.map (· + off.2.2.1), if y.isSome then
            { z with s := { z.s with msg1 := update z.s.msg1 a (update (z.s.msg1 a) j (some msg)) } } else z)
        else pure (none, z)
      | _, _ => pure (none, z)
    else simHost H expandA sl g pk ω (.round1 a j msg) z
  | .round2 a j e, z => if z.s.born[g]? = some a.1.rid.run then
      match z.s.took a j, a.pub, z.s.msg1 a j, holderKey expandA sl ω z.s j a.1.rid.run with
      | some named, some (false, d), some msg, some (key, rho, t) => if z.s.e2 a j = none then do
          let mu ← digest (fun x => (pure (H x) : Act p L (BareQ H expandA p L) (BareR H expandA p L) Out))
            (PK.of (rho, expandA rho) t) msg
          let c := Wrapped.chal H mu (Layer.highOfPacked d e)
          let off := shareOff expandA sl ω z.s a j (← shareOf a j named)
          let w := Layer.weight a.1.req.signers j • (keyOff expandA sl ω z.s a.1.rid.run j key).1
          let y ← bare H expandA (.round2 a j e)
          pure (y.map (· + (off.1 + 8 • scale c w, off.2.1 + 16 • (expandA rho).app (scale c w))), if y.isSome then
            { z with s := { z.s with e2 := update z.s.e2 a (update (z.s.e2 a) j (some e)) } } else z)
        else pure (none, z)
      | _, _, _, _ => pure (none, z)
    else simHost H expandA sl g pk ω (.round2 a j e) z
  | .round3 a j psi psi', z => if z.s.born[g]? = some a.1.rid.run then
      match z.s.took a j, a.pub, z.s.msg1 a j, z.s.e2 a j, holderKey expandA sl ω z.s j a.1.rid.run with
      | some named, some (false, d), some msg, some e, some (key, rho, t) => if z.s.v3 a j = none then do
          let mu ← digest (fun x => (pure (H x) : Act p L (BareQ H expandA p L) (BareR H expandA p L) Out))
            (PK.of (rho, expandA rho) t) msg
          let w1 := Layer.highOfPacked d e
          let c := Wrapped.chal H mu w1
          let z' : SimState p L := { z with s := { z.s with v3 := update z.s.v3 a (update (z.s.v3 a) j (some (psi, psi'))) } }
          if Passes d t c (w1, psi, psi') then do
            let y ← bare H expandA (.round3 a j psi psi')
            let off := shareOff expandA sl ω z.s a j (← shareOf a j named)
            let ks := keyOff expandA sl ω z.s a.1.rid.run j key
            let δ := heldKey expandA sl ω z.s a.1.rid.run a.1.req.level j 0 - ω.key a.1.rid.run j
            let lockOff : Fin p.N → L.F := fun i => if i ∈ a.1.req.signers then
              off.2.2.2.2 i + (∑ k, c k • (Layer.weight a.1.req.signers j • ks.2 i k)) -
                (if i = j then Layer.dot L δ (Layer.pubPart L c t - L.pack (e, psi, psi')) else 0) else 0
            pure (y.map fun y => (y.1 + off.2.2.2.1, y.2 + lockOff), z')
          else pure (none, z')
        else pure (none, z)
      | _, _, _, _, _ => pure (none, z)
    else simHost H expandA sl g pk ω (.round3 a j psi psi') z
  | .oracle y, z => match z.gcache y with
    | some v => pure (v, z)
    | none => (fun v => (v, { z with gcache := update z.gcache y (some v) })) <$> bare H expandA (.oracle y.1 y.2.1 y.2.2)
  | mv, z => simHost H expandA sl g pk ω mv z

/-- **The simulator** `toBare g n 𝒜`: a forger of the bare layer that runs the adversary once against `simAnswer` on a table of
its own, with its own coin hash, streams and pads, and outputs the adversary's message and signature. It draws the whole table at
the start, for a short statement. `GyreHelped.Engine.Statement.Lazy` writes the simulator that draws cells of the table as it
reads them, and states that the two have one distribution. -/
def toBare (g n : ℕ) (𝒜 : Adversary p L) : Bare.Forger H expandA (Name p) L p.N := fun pk => do
  let ω ← sample (unif (Table p L))
  let (y, _) ← aside Oracle.law (𝒜.serve (simAnswer H expandA sl g n pk ω) ⟨State.empty, false, 0, fun _ => none⟩)
  pure y.2
end Simulator

/-! ## The engine realizes the bare layer, and unforgeability -/

/-- **The engine realizes the bare layer**. The game is won no more often than the bare layer against the simulator,
summed over the runs that count, plus luck; and the simulator makes at most `n` hand-offs and `Q_G` calls of `G`. -/
def Realizes : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L)
    (count n Qc QG Qb Rk : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
  (Layer.W H expandA).Pr (game H expandA sl count n 𝒜) ≤
      ∑ g ∈ range count, (Layer.W H expandA).Pr (Bare.game H expandA p.T p.Cs p.Cs' n (toBare H expandA sl g n 𝒜)) +
        luck p Qc Qb Rk ∧
    ∀ g, (toBare H expandA sl g n 𝒜).Bounds n QG

section Joined
open Common.Regularity
/-- **Unforgeability of the engine**, joined from `Realizes`, `Bare.Reduces` and the signing layer's bound, for every
function in place of the hash and of ExpandA, with static corruption, ideal links and classical calls of the hashes. Here the stock signer is ML-DSA-65's signer in the game `euf65` with
`t` given and `t₀` shown, with an ideal seed, key and nonces, and `passes` its count of passes, any count from 6; the
regularity of the matrix is a premise on a fixed ExpandA (its mean over `rho`); and of the three MLWE terms for each lane one is subtracted. For each
run `g` that counts, the forger of the stock signer is the signing layer's, run on `toLayer` of the simulator; the loss is, for
each run, three terms of decision MLWE at the masks' distribution for each lane, `n` times the statistical term of the matrix's regularity, `n/2^299` and
`2 Q_G/|F|`, and luck once. -/
def Unforgeable : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p lock) (count n Qc QG Qb Rk passes : ℕ), p.Ok → lock.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
    6 ≤ passes →
  let W : World := .plain H expandA
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  W.Pr (game H expandA sl count n 𝒜) ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H expandA true (B₁ g) τ) -
        W.mlwe maskKey (Online.lieTest H expandA false (B₁ g) τ) + W.mlwe maskKey (prep.test H expandA passes (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk
/-- **The joined forger asks little.** For each run `g` that counts, the forger of the stock signer in `Unforgeable` asks the
signing oracle at most `n` times. -/
def Asks : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p lock) (n Qc QG Qb Rk passes g : ℕ), p.Ok → lock.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk → ∀ pk,
  (prep.toStock H expandA passes (Online.toWrapped H expandA (Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜)))) pk).Calls Sum.isRight n
/-- **The same onto ML-DSA-65's own MLWE** (rung 2): each MLWE term is one of ML-DSA-65's own instance, for the distinguisher
that adds a fresh widening to its sample. Here the stock signer is ML-DSA-65's signer in the game `euf65` with
`t` given and `t₀` shown, with an ideal seed, key and nonces, and `passes` its count of passes, any count from 6; the
regularity of the matrix is a premise on a fixed ExpandA (its mean over `rho`); and of the three MLWE terms for each lane one is subtracted. -/
def Unforgeable65 : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (H : Bytes → Out)
    (expandA : Rho → Mat)
    (𝒜 : Adversary p lock) (count n Qc QG Qb Rk passes : ℕ), p.Ok → lock.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
    6 ≤ passes →
  let W : World := .plain H expandA
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  W.Pr (game H expandA sl count n 𝒜) ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H expandA passes (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk
end Joined
end GyreHelped.Engine
