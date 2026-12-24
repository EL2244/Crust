import Nunatak.Whole.Bound.Statement
/-! # Nunatak as a whole, with the partner of an instance fixed late

`Whole.Bound` pays every term once for each pair of instances. This file bounds the same game (`Bound.chance`) under the same premises. It
pays the terms of stock ML-DSA-65, of signing and of the engine once for each instance of one honest party. Only the terms of key
generation still count pairs.

**Why this holds.** Over ideal key generation, the two instances of a pair answer rounds 0 and 1 as the honest code does. The
simulation shows only from round 2 on, and an instance takes round 2 only on a check that passes, which names its partner. So a
reduction for one instance of party `c + 1` can play all instances honestly, wait for that check, and fix the partner then.

**The reductions**, each of which runs the forger once.

* `onPair k` is `Bound.onPair k` with two changes. Before each delivery it forgets all but what its later steps need (`forget`), so that its
  state at the check depends on the real instances alone. It names its run only if the pair has met (`Met`), so that one ask names one
  partner. The solvers for key generation's terms run on it, one set for each pair.
* `atRun j` is a forger of the engine's byte game on a given public key. It plays the instances honestly until an ask gives the
  instance of party `c + 1` in run `j` its partner (`partner`). It then builds the simulated run from these two instances (`resume`), and
  goes on as the reduction for that pair does (`planting`).

**The claims.** `Reduces` is `Bound.Reduces` for the new `onPair`. `Merges`: over ideal key generation, the chances for all pairs of one
instance sum to at most the chance of `atRun`. `Counts` carries the counts over. `Realizes` and `Unforgeable` join these with the bounds of
key generation, of the engine and of signing, and `AtKmac` is the second at KMACXOF256. The assumptions are those of `Whole.Bound`.

**What is counted.** The count is over the instances of party `c + 1` alone. A target that is fixed at this party pays one term, with any
partner, and a target that is fixed at party `c + 2` pays `n₁` terms (`Witness.fixed`). By hand, the mirror image of the proof counts the
instances of party `c + 2`. By hand too, a forger that uses many keys after all were made and picks its target last pays `n₁` terms
for signing, `n₁²` for key generation and `n₁` times the binding: for each instance, name the pair that it formed and open the others.
The honest parties' calls of the oracles on the opened keys then count among the forger's.

**Sizes.** Take those of `Whole.Bound`, with `2^128` calls and `n = n₁ = 2^20` runs. The terms of signing and of the engine are then those of
`Whole.Bytes` for `n₁` runs, and 20 bits better than in `Whole.Bound`. The slips give `2^-45.6` by hand (`Witness.slips` is a floor). The other prices are heuristics, with
the advantage linear in the work (`Witness.sizes`).

* *Signing.* At 181 bits, the stock forger's terms leave 161 bits, or 126 with the simulator's factor `2^35`. In the strong game they
  rest on MSIS at 176 bits, and leave 156 or 121. By hand, the terms of MLWE leave 95 or 60 bits, and about 171 or 136 at the
  masks' own distribution. **At `2^128` calls the bound passes 1** at the plain price of MLWE, already for one instance. With the factor `2^35` the stock
  forger's terms alone reach 1 at `n₁ = 2^18`, or at `2^13` in the strong game. Each written solver runs the simulator,
  so **at the solvers' work the bound passes 1 at `2^20` runs** at any price of MLWE. At the forger's work alone, with MLWE at the masks'
  distribution, these terms sum to less than `2^-32`, or `2^-27` in the strong game (`Witness.prices`).
* *Key generation*, over `2^40` pairs. The statistical terms sum to `2^-79` (`Bound.Witness.slack_pairs`). At the solvers' work of `2^157`
  bytes (`Bytes.Kmac.Statement`), the 31 PRF terms of a pair are `2^-94` and sum to `2^-54` over all pairs. The terms for ML-KEM-1024 sum to
  `2^-55` at that work and an estimate of 252 bits (core-SVP). Both grow with `n₁²`. Together they pass the slips by `n₁ = 2^28` and reach 1
  by `n₁ = 2^47` (`Witness.prices`).

**What is left.** By hand, only the two hops on ML-KEM need all pairs, and most of the engine's error can be paid once. Here the PRF
terms and the numbers of key generation count pairs, and the engine's terms count instances. No claim counts steps. All that
`Whole.Bound` leaves out is left out here too. `Whole.Signed.Late` pays for a forged signature in round 1. -/
noncomputable section
namespace Nunatak.Whole.Late
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept pairs collides binding)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
  (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)
  (dg : Keygen.Bind.Digest G κ)

/-! ## The forger for one pair -/
/-- The runs of key generation's game with the binding. -/
abbrev Instances (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) := List (Keygen.Bind.Run G κ (Both L L'))
/-- Forgets all of run `k` but the note, the broadcasts of round 1 between the honest parties, the instances outside the pair `run`, and
the count of rounds of an instance of the pair with its flag `stopped`. An opening of such an instance then shows these two, the roles and constants, and the pair is not clean. -/
def forget (run : Party → ℕ) (k : ℕ) (r : Keygen.Bind.Run G κ (Both L L')) : Keygen.Bind.Run G κ (Both L L') :=
  let out (i : Party) := i ≠ c ∧ k ≠ run i
  ⟨{ roles := r.note.roles, key := 0, tables := (fun _ => none, fun _ _ => none)
     coins := fun i => if out i then r.run.coins i else Classical.arbitrary _
     party := fun i => if out i then r.run.party i else if i = c then (Keygen.PState.init i r.note.roles 0).stop else
       { Keygen.PState.init i r.note.roles 0 with stage := (r.run.party i).stage, stopped := (r.run.party i).stopped }
     sent := fun m i j => if m = 1 ∧ i ≠ c ∧ j = Keygen.third i c then r.run.sent m i j else none }, r.note⟩
/-- `Bound.front`, which forgets before each delivery. -/
def front (k : ℕ) : (x : BindCall G κ L) → Kept G κ L L' → Bytes.RunProg G κ L L' (BindReply G κ L x × Kept G κ L L')
  | .inr (.deliver j i bad peer d src xs), s => Bound.front c D nm Mac prf expandA dg k (.inr (.deliver j i bad peer d src xs))
      (s.1.mapIdx (forget c (pairAt c k)), update s.2 c none)
  | x, s => Bound.front c D nm Mac prf expandA dg k x s
/-- The pair `run` has *met*: it is clean, one of its instances passed its check on the digest of the other, and no third instance
passed on the digest of its instance of party `c + 1`. -/
def Met (run : Party → ℕ) (N : List (Keygen.Bind.Note κ)) : Prop :=
  Keygen.Bind.Clean c N run ∧ (∃ i ≠ c, ∃ n, N[run i]? = some n ∧ n.passed i = some (run (Keygen.third i c))) ∧
    ∀ a n, N[a]? = some n → n.passed (c + 2) = some (run (c + 1)) → a = run (c + 2)
/-- **The forger of `Whole.Bytes` for pair `k`**, as `Bound.onPair`. It names run 0 only if the pair has met when `B` names it. -/
def onPair {W : World} (k : ℕ) (B : Forger (paired G κ L c) F M W) : Forger (wired G κ L L') F M W where
  σ := (ℕ × B.σ) × Kept G κ L L'
  first := (fun r => (if r.1.1.1 = k ∧ Met c (pairAt c k) (r.2.1.map (·.note)) then 0 else 1, r.1.1, r.2)) <$>
    B.one.serve (front c D nm Mac prf expandA dg k) ([], fun _ => none)
  rest y pk both :=
    let R := Two (Bytes.RunReply G κ L L') (BatchReply F M W)
    Prod.fst <$> (B.two y.1.1 y.1.2 pk both).serve (fun
      | .inl x, s => (front c D nm Mac prf expandA dg k x s).via fun z => call (R := R) (.inl z)
      | .inr x, s => (·, s) <$> call (R := R) (.inr x)) y.2

/-! ## The forger for one instance -/
/-- The state of the simulated run: that of `Bytes.front`, and that of key generation's ideal game. -/
abbrev Simulated (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) :=
  (List (Keygen.Run G κ (Both L L')) × List (Keygen.Wire.Note G κ)) × KeyState G κ (Both L L')
/-- The instances as the reduction for pair `k` plays them, over the simulated run on the public key `pk`. -/
def planting (pk : Nunatak.Key) (k : ℕ) (x : BindCall G κ L) (u : Kept G κ L L' × Simulated G κ L L') :
    Prog (Keygen.Call G κ) Keygen.Call.Reply (BindReply G κ L x × Kept G κ L L' × Simulated G κ L L') :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((front c D nm Mac prf expandA dg k x u.1).serve
    (Bytes.front c D nm Mac prf expandA 0) u.2.1).serve (plantedHost c prf expandA pk 0) u.2.2
/-- The simulated run whose honest parties stand as in the run `r`, before either has answered round 2. -/
def simulated (r : Keygen.Run G κ (Both L L')) : Simulated G κ L L' :=
  (([⟨r.roles, Classical.arbitrary _, fun i => .init i r.roles 0, 0, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩],
    [⟨r.roles, fun i => (r.party i).stage, fun i => (r.party i).stopped, fun m i => r.sent m i c, fun _ _ => none, fun _ _ => none⟩]),
   [⟨r, fun _ => none, false⟩], fun _ => .init)
/-- The state of the reduction for the pair `run`, made from the real instances `s` once both instances of the pair have answered round
1. The spare run `spare` gives the draws that no instance holds. -/
def resume (run : Party → ℕ) (spare : Keygen.Run G κ (Both L L')) (s : Instances G κ L L') : Kept G κ L L' × Simulated G κ L L' :=
  let inst (i : Party) := if i = c then spare else ((s[run i]?).map (·.run)).getD spare
  let hello (i : Party) : Option (Keygen.Msg G κ) := ((s[run i]?).bind (·.note.own i)).map .hello
  let roles := (((s[run (c + 1)]?).map (·.note.roles)).getD spare.roles)
  ((s, fun i => some (Keygen.Wire.pairUp c i ((hello i).map .inl) ((hello i).map .inl))), simulated c
    { spare with
      roles := roles
      coins := fun i => (inst i).coins i
      party := fun i => if i = c then .init c roles (spare.party c).fresh else (inst i).party i
      sent := fun m i j => if i = c ∨ j = i then none else if m = 0 then hello i else
        if m = 1 then (inst i).sent 1 i (Keygen.third i c) else none })
/-- The partner that an ask gives the instance of party `c + 1` in run `j`: the ask is a delivery in round 2 whose check passes, to that
instance on the digest of the partner, or to the partner on the digest of that instance. -/
def partner (j : ℕ) (s : Instances G κ L L') : BindCall G κ L → Option ℕ
  | .inr (.deliver k i _ _ d src _) =>
    if ∃ r, s[k]? = some r ∧ ¬ (r.run.party i).done ∧ (r.run.party i).stage = 2 ∧ Keygen.Bind.Checks c s r i d src then
      if i = c + 1 ∧ k = j then src else if i = c + 2 ∧ src = some j then some k else none
    else none
  | _ => none
/-- The state of the reduction for one instance: the real instances, or a pair with the state of the reduction for that pair. -/
abbrev Waiting (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) := Instances G κ L L' ⊕ ℕ × Kept G κ L L' × Simulated G κ L L'
/-- Plays all instances as the honest parties do, until an ask gives the instance of party `c + 1` in run `j` its partner. From that
ask on it is the reduction for this pair. -/
def waiting (pk : Nunatak.Key) (j : ℕ) (spare : Keygen.Run G κ (Both L L')) (x : BindCall G κ L) :
    Waiting G κ L L' → Prog (Keygen.Call G κ) Keygen.Call.Reply (BindReply G κ L x × Waiting G κ L L')
  | .inl s => match partner c j s x with
    | none => (fun y => (y.1, .inl y.2)) <$>
      (Keygen.Bind.host (X := Empty) (RX := fun e => e.elim) c D nm Mac prf expandA dg x s).via fun
        | .inl y => call y
        | .inr e => e.elim
    | some a => (fun y => (y.1, .inr (Nat.pair j a, y.2))) <$>
      planting c D nm Mac prf expandA dg pk (Nat.pair j a) x (resume c (pairAt c (Nat.pair j a)) spare s)
  | .inr (k, u) => (fun y => (y.1, .inr (k, y.2))) <$> planting c D nm Mac prf expandA dg pk k x u
/-- **The forger of the engine's byte game for the instance of party `c + 1` in run `j`.** It runs the first stage of `B` once over `waiting`,
with oracles of its own. If `B` names the pair that the instance has formed, it goes on as `Bytes.bytesAt` does for that pair, and does
not test `Met`, which can only add wins. -/
def atRun (H : Bytes → Out) (j : ℕ) (B : Forger (paired G κ L c) F M (.plain H expandA)) : Wire.Forger F M (.plain H expandA) where
  σ := Option (Σ k, (Bytes.bytesAt c D nm Mac prf expandA H 0 (onPair c D nm Mac prf expandA dg k B)).σ)
  first pk := do
    let spare ← Keygen.Run.draw 1
    let ((r, u), T) ← (B.one.serve (waiting c D nm Mac prf expandA dg pk j spare) (.inl [])).serve
      (fun y T => keeps Keygen.Call.law (.inr y) T) fun _ => none
    match u with
    | .inl _ => pure (0, 0, none)
    | .inr (k, t, st, ks) =>
      let (keys, y) ← (pairKeys (X := wired G κ L L') c 0).serve
        (played c prf expandA (X := wired G κ L L') (Bytes.front c D nm Mac prf expandA 0) pk) (st, ks, T)
      pure ((((y.2.1.2 0).named).map Prod.fst).getD 0, keys, if r.1.1 = k then some ⟨k, pk, ((0, r.1, t), []), y⟩ else none)
  rest
    | none => pure ([], ⟨[], 0, fun _ => true⟩)
    | some ⟨k, y⟩ => (Bytes.bytesAt c D nm Mac prf expandA H 0 (onPair c D nm Mac prf expandA dg k B)).rest y
/-- The runs of party `c + 1` among the pairs in `J` of the first `n₁` runs. There are at most `n₁`. -/
def firsts (J : Set ℕ) (n₁ : ℕ) : Finset ℕ := (pairs J n₁).image (·.unpair.1)

/-! ## The claims -/
/-- **One pair at a time**: `Bound.Reduces` for the forger that names run 0 only if the pair has met. -/
def Reduces : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (dg : Keygen.Bind.Digest G κ) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n : ℕ),
  Bound.Starts c B n₁ n →
  Bound.chance c e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ k ∈ pairs J n₁, Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) +
      collides c e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255
/-- **The pairs of one instance share one forger.** Take any finite set `P` of pairs whose instance of party `c + 1` is that of run `j`, and
a forger with at most `N` asks that read seeds, with a digest of at most one call. Over ideal key generation, the chances of the adversaries for these pairs sum to at
most the chance that `atRun j` wins the byte game with random records for the honest pair, plus `N / 2^304`. The claim rests on no
assumption. -/
def Merges : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (dg : Keygen.Bind.Digest G κ) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (j N : ℕ) (P : Finset ℕ),
  (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) → (∀ k ∈ P, k.unpair.1 = j) → B.BatchCalls (Wire.back FAsk.isRead) N →
  let W : World := .plain H expandA
  ∑ k ∈ P, Keygen.idealPr prf c expandA (Keygen.Wire.toLink D nm Mac prf c
      (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (onPair c D nm Mac prf expandA dg k B))) ≤
    W.Pr (aside (fun _ => unif (Wire.Record F M L))
      (Wire.openProg W (corrupt c) C Fw strong (atRun c D nm Mac prf expandA dg H j B))) + N / 2 ^ 304
/-- **The counts.** If the digest makes at most one call, `onPair` keeps the counts of `Bound.Counts`, and `atRun` makes no more calls of
the batches of any class than the forger. It is stated for the world of the bounds, and leaves out steps. -/
def Counts : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂) (M : EtaMac)
    (L L' : ℕ) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (dg : Keygen.Bind.Digest G κ)
    (B : Forger (paired G κ L c) F M (.plain H expandA)), (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) →
  (∀ k d q, Bound.Generates c B d q → Bytes.Generates (onPair c D nm Mac prf expandA dg k B) (d + 2) (q + 301 * d)) ∧
    (∀ j o m, B.BatchCalls o m → ∀ y, ((atRun c D nm Mac prf expandA dg H j B).rest y).Calls o m) ∧
    ∀ k, (∀ d q, Bound.Generates c B d q → (onPair c D nm Mac prf expandA dg k B).KeyCalls (· matches .inl (.inr (.start _))) 1) ∧
      ∀ o m, B.BatchCalls o m → (onPair c D nm Mac prf expandA dg k B).BatchCalls o m
/-- **The whole against ideal key generation and preprocessing, by instances.** The game and the premises are those of `Bound.Realizes`.
Each run of party `c + 1` among the pairs in `J` pays the chance of the engine's simulator in `Statement.Protocol`'s game and the terms
of the engine. Each pair pays the terms of key generation, and the terms of the binding are paid once. -/
def Realizes : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party) (dg : Keygen.Bind.Digest G κ)
    (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n d q m r : ℕ) (b : Budget),
  (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) → Bound.Starts c B n₁ n → Bound.Generates c B d q → B.Counts m r → B.Within b →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let S (j : ℕ) := sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA dg H j B))
  Bound.chance c e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ j ∈ firsts J n₁, (W.Pr (Protocol.game W M strong (corrupt c) (S j)) + engineLoss F b m r) +
      ∑ k ∈ pairs J n₁, Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA
        (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (onPair c D nm Mac prf expandA dg k B)) (d + 2) (q + 301 * d) +
      binding c e e' Fw D nm Mac prf expandA dg H C strong B n d q
/-- **Unforgeability of the whole, by instances**, in the ordinary and in the strong game. The game and the premises are those of
`Bound.Unforgeable`. Each run of party `c + 1` among the pairs in `J` pays a forger of stock ML-DSA-65 with `t` given, `3N` or `4N` terms of
ML-DSA-65's own MLWE instance, the term for the matrix, and the statistical terms of signing and of the engine. Each pair pays
the terms of key generation, and the terms of the binding are paid once. -/
def UnforgeableAt (K : PairKey → Bytes × ℕ → Fin 256) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (ι : (Fin 11 → Fq) ≃ G.E) (c : Party) (dg : Keygen.Bind.Digest G κ)
    (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n d q m r N P : ℕ) (b : Budget),
  (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) → Bound.Starts c B n₁ n → Bound.Generates c B d q → B.Counts m r → B.Within b →
  B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA dg H j B)))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery + engineLoss F b m r
  let keygen (strong : Bool) := ∑ k ∈ pairs J n₁, Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA
      (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (onPair c D nm Mac prf expandA dg k B)) (d + 2) (q + 301 * d) +
    binding c e e' Fw D nm Mac prf expandA dg H C strong B n d q
  Bound.chance c e e' Fw D nm Mac prf expandA dg H C false J B ≤
    ∑ j ∈ firsts J n₁, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) + rare) +
      keygen false ∧
  Bound.chance c e e' Fw D nm Mac prf expandA dg H C true J B ≤
    ∑ j ∈ firsts J n₁, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 + rare) +
      keygen true
/-- **These bounds for every function in place of KMAC.** -/
def Unforgeable : Prop := ∀ K, UnforgeableAt K
/-- **These bounds at KMACXOF256**, as `Labels.kmac` gives it. -/
def AtKmac : Prop := UnforgeableAt Labels.kmac
end Nunatak.Whole.Late
