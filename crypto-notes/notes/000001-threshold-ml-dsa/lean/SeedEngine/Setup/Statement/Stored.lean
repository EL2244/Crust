import SeedEngine.Setup.Statement.Kem

/-! # The set-up of keys: set-ups on stored pair keys

Pair keys may also come from a run of their own or from a dealer, and serve many set-ups. Such a run is the protocol of
`Statement.Kem` on the empty family: its echo is a MAC on the name and both ends. Here `P` is the setting of these runs and `G` that
of the set-ups. A
set-up reads `F` under the keys that a run of `P` has stored. All other labels under these keys stay open to the environment, such
as those of keys for a signing layer. This is the first form of step 1 in section 1 of `proofs/cores-joined.md`.

**Departures from that file.** The environment names the stored run for each peer as the set-up first needs its keys. A party tests
that the run is its own, has stored, and holds this peer. It does not test that the terms name this run. The echo fails if two honest
ends read different runs, and in this model all stored runs are sound alike. Where they are not, as with a dealer who is trusted for
some keys only, the test is needed. If the terms hold the name of the run and the caller tests it, `Agree` gives one run for all
that store. The tests that the run is stored at the start and has the same lists read public values and are left to the
environment. Under a key from the KEM a label also holds the name and the pair of the lower run, which `F` may ignore (`DropName`).

**A dealer** is the ideal step itself, with `F` under a uniform key for each name and honest pair in place of the random function.
Beside the label `F` reads `seen` of the dealt name and the pair. This may be both, as in the specification, or nothing, as under labels
that name no set-up. The rules of duty (S2), one set of terms for a name and keys taken once, are part of this game. Terms for keys that are not used are zero. The adversary `S` names all keys with a corrupt end, and the environment starts a run for each honest holder before
the first one takes its keys, which shows nothing. So `AllStart` promises nothing for dealt keys. The dealer is honest, erases its
keys and hands them over private and authentic links. Its keys are uniform, as in section 4 of `proofs/cores-joined.md`, where the specification derives the
name and all keys from one seed.

**Not covered.** The step from keys that `F` gives to their streams, the same for hidden keys (`Statement.Engine` has it for one
set-up), and a game with both runs on a KEM and
dealers. The code between the levels reads only the heads of lower results, but no claim restates the promises of the lower
ideal step for it. -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common
open GyreHelped.Links (eachOf)
open SeedEngine.Keyed (fetch)

namespace Setting

/-- The same parties are corrupt in both settings, and the labels of `G` are among the further labels of `P`. -/
structure Stack (P G : Setting) where
  same : G.H ≃ P.H
  corrupt : ∀ j, same j ∈ P.corrupt ↔ j ∈ G.corrupt
  label : G.Label ↪ P.X
  answer : ∀ z, P.Out (label z) ≃ Label.Ans G z

variable {P G : Setting} (T : Stack P G) {B Q L α : Type} {RB : B → Type} {R : Q → Type}

variable (P G) in
/-- An environment of both levels. Messages `B` go to the runs for pair keys. A link of a set-up names such a run. -/
abbrev Double (B : Type) (RB : B → Type) := Prog ((B ⊕ P.Look) ⊕ G.Call P.Id) (Two (Two RB Look.Ans) Call.Ans)

/-- The code between the levels. It keeps the heads of set-ups, and it refuses reads of the environment on labels of set-ups. -/
def floor [Nonempty L] (lower : (c : B ⊕ P.Look) → Prog Q R (Two RB Look.Ans c)) (upper : (c : G.Call L) → Prog Q R c.Ans)
    (link : P.Id → P.Head → G.H → Prog Q R L) : (c : (B ⊕ P.Look) ⊕ G.Call P.Id) → (G.Id → Option G.Head) →
      Prog Q R (Two (Two RB Look.Ans) Call.Ans c × (G.Id → Option G.Head))
  | .inl (.inr (.read m l y)), t => if y ∈ Set.range T.label then pure (none, t) else (·, t) <$> lower (.inr (.read m l y))
  | .inl (.inr (.result m)), t => (·, t) <$> lower (.inr (.result m))
  | .inl (.inl c), t => (·, t) <$> lower (.inl c)
  | .inr (.inl (.start m i τ)), t => (·, t) <$> upper (.inl (.start m i τ))
  | .inr (.inl (.name m salts)), t => (fun h : Option G.Head => (h, update t m (h.or (t m)))) <$> upper (.inl (.name m salts))
  | .inr (.inl (.deal m runs)), t =>
    match t m with
    | none => pure (none, t)
    | some h => do
      let peers := (G.holders h.terms).erase h.party
      let kept ← eachOf fun l => if l ∈ peers then (lower (.inr (.result (runs l))) : Prog Q R (Option P.Result)) else pure none
      if ∀ l ∈ peers, ∃ a ∈ kept l, a.party = T.same h.party ∧ T.same l ∈ P.holders a.terms then do
        let links ← eachOf fun l => (kept l).elim (pure (Classical.arbitrary L)) fun a => link (runs l) a.toHead l
        (·, t) <$> upper (.inl (.deal m links))
      else pure (none, t)
  | .inr (.inl (.echo m got)), t => (·, t) <$> upper (.inl (.echo m got))
  | .inr (.inl (.finish m macs)), t => (·, t) <$> upper (.inl (.finish m macs))
  | .inr (.inr c), t => (·, t) <$> upper (.inr c)

/-! ## The set-ups as users of stored keys -/

/-- A link is a stored run and a peer, and `F` is a read of this run. -/
def onReads : (c : (B ⊕ P.Look) ⊕ G.Call (Option (P.Id × G.H))) → G.State (Option (P.Id × G.H)) →
    Prog (B ⊕ P.Look) (Two RB Look.Ans) (Two (Two RB Look.Ans) Call.Ans c × G.State (Option (P.Id × G.H)))
  | .inl c, s => .ask c fun a => .ret (a, s)
  | .inr c, s => (honest c s).via fun y : Option (P.Id × G.H) × G.Plain =>
      y.1.elim (pure (Classical.arbitrary _)) fun x => .ask (.inr (.read x.1 (T.same x.2) (T.label y.2.label))) fun a =>
        .ret ((a.map fun v => T.answer y.2.label v).getD (Classical.arbitrary _))

/-- The environment with the honest parties of the set-ups, as an environment of the runs for pair keys. -/
def upper (A : Double P G B RB α) : Prog (B ⊕ P.Look) (Two RB Look.Ans) α :=
  (·.1.1) <$> (A.serve (floor T (R := Two (Two RB Look.Ans) Call.Ans) (fun c => .ask (.inl c) .ret) (fun c => .ask (.inr c) .ret)
    fun m _ l => pure (some (m, l))) fun _ => none).serve (onReads T) fun _ => .unused

/-! ## The ideal step for pair keys as a part of the environment -/
variable (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB)

variable (P G) in
/-- Calls of the lower level or for the values that its adversary has named, and calls of the set-ups. -/
abbrev Split (B : Type) := ((B ⊕ P.Look) ⊕ P.Dg) ⊕ G.Call (G.Link P.Dg)
/-- The answers. -/
abbrev Split.Ans (RB : B → Type) : Split P G B → Type :=
  Two (Two (Two RB Look.Ans) fun _ => Option ((P.S → P.K) × P.Streams)) Call.Ans

/-- The ideal world of the lower level, over its uniform values. Calls of the set-ups pass. -/
def onStep : (c : Split P G B) → S.σ × P.Func →
    Prog (G.Call (G.Link P.Dg) ⊕ P.Draw) (Two Call.Ans (Draw.Ans P)) (Split.Ans RB c × S.σ × P.Func)
  | .inl (.inl c), s => (fun r => (r.1.1, r.1.2, r.2)) <$> ((front opens S c s.1).serve step s.2).via fun z => .ask (.inr z) .ret
  | .inl (.inr n), s => pure (s.2.named n, s)
  | .inr c, s => .ask (.inl c) fun a => .ret (a, s)

/-- The environment with the ideal world for pair keys, as an environment for ideal pair keys. The origin is the name of the
stored run. The answers toward a corrupt peer are those that the adversary has named. So links hold public values only. -/
def lower (A : Double P G B RB α) : Prog (G.Call (G.Link P.Dg)) Call.Ans α := do
  let s ← sample S.first
  aside (Draw.law P) ((·.1.1) <$> (A.serve (floor T (R := Split.Ans RB) (fun c => .ask (.inl (.inl c)) .ret) (fun c => .ask (.inr c) .ret)
    fun _ h l => .ask (.inl (.inr h.name)) fun v =>
      .ret (h.name, fun z => (v.map fun v => T.answer z (v.2 h.party (T.same l) (T.label z))).getD (Classical.arbitrary _)))
    fun _ => none).serve (onStep opens S) (s, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩))

/-! ## Keys from a dealer -/

/-- Keys of sets come from a table, and answers under pair keys are calls by name and pair. -/
def dealing {D : Type} (seen : P.Dg × Sym2 P.H → D) : (z : P.Draw) → (P.Dg → Option (P.S → P.K)) →
    Prog ((P.Dg × Sym2 P.H) × D × P.X) (fun y => P.Out y.2.2) (Draw.Ans P z × (P.Dg → Option (P.S → P.K)))
  | .inl n, t => fetch (fun _ => unif (P.S → P.K)) n t
  | .inr z, t => .ask ((z.1, z.2.1), seen (z.1, z.2.1), z.2.2) fun a => .ret (a, t)

/-- An environment of the lower level with a simulator and the ideal step, whose answers under keys of honest pairs stay open. -/
def dealt {D : Type} (seen : P.Dg × Sym2 P.H → D) (A : Prog (B ⊕ P.Look) (Two RB Look.Ans) α) :
    Prog ((P.Dg × Sym2 P.H) × D × P.X) (fun y => P.Out y.2.2) α := do
  let s ← sample S.first
  (·.1.1.1) <$> ((A.serve (front opens S) s).serve step ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩).serve
    (dealing seen) fun _ => none

end Setting
open Setting

/-- **Set-ups on stored pair keys.** Let the ideal step give pair keys, under any simulator. Set-ups that read these keys
realize the ideal step of their own level, beside that of the lower level. -/
def OnStored : Prop := ∀ (P G : Setting), G.Ok → ∀ (T : Stack P G) (B : Type) (RB : B → Type)
  (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (α : Type) (A : Double P G B RB α),
  statDist ((idealWith opens S).law (upper T A)) ((G.ideal P.Dg).law (lower T opens S A)) ≤ bound (lower T opens S A)

/-- **Both levels.** Runs for pair keys from a KEM, and set-ups on the keys that they store. -/
def TwoLevels : Prop := ∀ (P G : Setting), P.Ok → G.Ok → ∀ (T : Stack P G) (W : P.Wiring) (A : Double P G (Wire W) Wire.Ans Prop)
  (q : ℕ), A.Calls (Sum.elim Wire.isHash fun _ => false) q →
  let A' := lower T Wire.opens (wiredSimulator W) A
  wired (upper T A) ≤ (G.ideal P.Dg).Pr A' + wiredBound (upper T A) q + bound A'

/-- **A dealer gives the ideal step,** at one PRF term for each run and peer. -/
def Dealer : Prop := ∀ (P : Setting) (D : Type) (seen : P.Dg × Sym2 P.H → D) (F : P.K → (y : D × P.X) → P.Out y.2) (B : Type)
  (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (A : Prog (B ⊕ P.Look) (Two RB Look.Ans) Prop),
  (underKeys F).Pr (dealt opens S seen A) =
    (idealWith opens S).Pr A + prfTerms F (Fintype.card P.Id * Fintype.card P.H) (dealt opens S seen A)

/-- **The calls of its solvers:** at most one for each read. -/
def DealerCalls : Prop := ∀ (P : Setting) (D : Type) (seen : P.Dg × Sym2 P.H → D) (F : P.K → (y : D × P.X) → P.Out y.2) (B : Type)
  (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (A : Prog (B ⊕ P.Look) (Two RB Look.Ans) Prop)
  (n q : ℕ), A.Calls (fun | .inr (.read ..) => true | _ => false) q → (solver F n (dealt opens S seen A)).Calls Sum.isRight q

/-- **Set-ups on dealt pair keys.** -/
def OnDealt : Prop := ∀ (P G : Setting), G.Ok → ∀ (T : Stack P G) (D : Type) (seen : P.Dg × Sym2 P.H → D)
  (F : P.K → (y : D × P.X) → P.Out y.2) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB)
  (A : Double P G B RB Prop),
  let game := dealt opens S seen (upper T A)
  let A' := lower T opens S A
  (underKeys F).Pr game ≤ (G.ideal P.Dg).Pr A' + prfTerms F (Fintype.card P.Id * Fintype.card P.H) game + bound A'

/-- **The calls of the set-ups.** They send no message to the lower level, and a message to a set-up costs as many reads as it
costs calls of `F`. -/
def StoredCalls : Prop := ∀ (P G : Setting) (T : Stack P G) (B α : Type) (RB : B → Type) (A : Double P G B RB α) (o : B → Bool)
  (n t q σ : ℕ), (∀ τ j, #{U | j ∈ G.members τ U} ≤ σ) → A.Calls (fun | .inl (.inl c) => o c | _ => false) n →
  A.Calls (Sum.elim (fun _ => false) Call.isStep) t →
  A.Calls (fun | .inl (.inr (.read ..)) | .inr (.inr (.read ..)) => true | _ => false) q →
  (upper T A).Calls (Sum.elim o fun _ => false) n ∧
    (upper T A).Calls (fun | .inr (.read ..) => true | _ => false) (t * (σ + Fintype.card G.H * σ + Fintype.card G.H) + q)

end SeedEngine.Setup
