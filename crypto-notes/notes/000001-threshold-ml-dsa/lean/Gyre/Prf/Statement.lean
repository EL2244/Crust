import Gyre.Band.Engine.Strong.Statement.Quantum
import Gyre.Band.Reshare.Strong.Statement
import Gyre.Band.Reshare.QuantumStock
import Gyre.Reshare.QuantumStock
import Quantum.Lift.Statement.Prf
/-! # The engine's quantum bounds with a PRF in place of the reductions' private oracles

The circuits of `QuantumToStock` keep `G` and the pads as private random oracles. Here a keyed family `F` computes them, so no solver holds an
oracle. The exchange is made in the online game, before the sum over attempts. So it costs one signed advantage against `F` for each of the
`NG` key generations, and none for each attempt. Each distinguisher is the adversary's circuit inside the reduction and the online game,
with `q` queries in `d` layers and `n` classical calls. In single queries these are `2 q` in `2 d` layers (`Singles`).

* The games do not change: `G` is a random oracle read in superposition, pads and links are ideal, corruption is static, and the
  other limits of `QuantumToStock` stay. `F` is free in the claims, and a device of the proof, which no party
  runs. It adds an assumption, a PRF against superposition queries, to each bound, also to those that otherwise rest on the stock signer alone.
* No claim fixes `F`. Its term is to be read at a named family and at the distinguisher's time (`Quantum/Lift/Statement/Prf`). `AtBlocks` brings one term
  to a PRF whose blocks are read in base `q`, for any one-to-one code of points, and `Joined` does so for the sums in the eight bounds. `Gyre.Prf.Words.Coded`
  gives a written code. By the generic figure `T^2 / keys` (not proved) at time `T = 2^96`, a key of 256 bits gives `2^-64` a term, and one of 512 bits `2^-320`.
* Points have no bound on length, and one may hold a whole transcript. A family that hashes first carries a term for collisions in its advantage.
  The code of a point runs in superposition at each query, and is not counted.
* A keyed solver evaluates `F` up to `n` times classically and about `2 q` times in superposition. Its caps count neither: the last count `h` is idle. The pads
  are keyed with `G`, though no query reads them in superposition, which makes `n` larger than it need be. With resharing `n` reads the number
  `p.N` of all parties, and not the largest committee. No time is counted. -/
noncomputable section
namespace Gyre.Prf
open Common Classical Finset Quantum
open Gyre.Engine (Setup gyre ByCircuits ByStrongCircuits ByForgers)
open Gyre.Band.Engine (band)
open scoped BigOperators

variable (H : Bytes → Out) (E : Rho → Mat)
/-- A game that draws a key of ML-DSA-65, shows the matrix, its seed and all of `t`, answers by `host` and decides by `last`. -/
def keyGame {Q σ : Type} {R : Q → Type} (s₀ : σ) (host : (Rho × Mat) × Pair → (x : Q) → σ → (World.plain H E).Prog (R x × σ))
    (last : (Rho × Mat) × Pair → (Bytes × Sig) × σ → (World.plain H E).Prog Prop) :
    Code Online.Key R (Bytes × Sig) Unit (World.plain H E).R Prop :=
  ⟨((Rho × Mat) × Pair) × σ, fun _ => do let a ← (World.plain H E).matrix; let s ← sample Stock.key; pure ((a, image a.2 s), (a, s), s₀),
    fun x u => (fun r => (r.1, u.1, r.2)) <$> host u.1 x u.2, fun y u => last u.1 (y, u.2)⟩
/-- The codes of `Online.game`, `Online.Released.game`, `Band.game` and `Band.Released.game`. -/
def onlineCode := let W := World.plain H E
  keyGame H E (R := Two W.R fun _ : Online.Ask => Online.Shown) ([] : Online.Log) (fun k => fun
    | .inl y, log => (·, log) <$> call y
    | .inr (d, m), log => do
      let r ← Online.attempt W.hash k.1.2 k.2 d (← digest W.hash (.of k.1 (image k.1.2 k.2)) m)
      pure (r.1, (m, r.2) :: log))
    fun k r => do pure ((← accepts W.hash 55 (.of k.1 (image k.1.2 k.2)) r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.map Prod.fst)
def releasedCode := let W := World.plain H E
  keyGame H E (R := Two W.R Online.Released.Call.Reply) ([] : List Online.Released.Entry) (fun k => fun
    | .inl y, es => (·, es) <$> call y
    | .inr (.inl (d, m)), es => do
      let r ← Online.attempt W.hash k.1.2 k.2 d (← digest W.hash (.of k.1 (image k.1.2 k.2)) m)
      pure (r.1.1, es ++ [⟨m, r.1, r.2, false⟩])
    | .inr (.inr i), es => pure (Online.Released.openAt i es))
    fun k r => do pure ((← accepts W.hash 55 (.of k.1 (image k.1.2 k.2)) r.1.1 r.1.2) ∧
      ¬ ∃ e ∈ r.2, e.opened ∧ e.msg = r.1.1 ∧ e.sig = some r.1.2)
def bandCode := let W := World.plain H E
  keyGame H E (R := Two W.R fun _ : Online.Ask => Band.Shown) ([] : Online.Log) (fun k => fun
    | .inl y, log => (·, log) <$> call y
    | .inr (d, m), log => do
      let r ← Band.attempt W.hash k.1.2 k.2 d (← digest W.hash (.of k.1 (image k.1.2 k.2)) m)
      pure (r.1, (m, r.2) :: log))
    fun k r => do pure ((← accepts W.hash 55 (.of k.1 (image k.1.2 k.2)) r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.map Prod.fst)
def bandReleasedCode := let W := World.plain H E
  keyGame H E (R := Two W.R Band.Released.Call.Reply) ([] : List Band.Released.Entry) (fun k => fun
    | .inl y, es => (·, es) <$> call y
    | .inr (.inl (d, m)), es => do
      let r ← Band.attempt W.hash k.1.2 k.2 d (← digest W.hash (.of k.1 (image k.1.2 k.2)) m)
      pure (Band.Released.early r.1, es ++ [⟨m, r.1, r.2, false⟩])
    | .inr (.inr i), es => pure (Band.Released.openAt i es))
    fun k r => do pure ((← accepts W.hash 55 (.of k.1 (image k.1.2 k.2)) r.1.1 r.1.2) ∧
      ¬ ∃ e ∈ r.2, e.opened ∧ e.msg = r.1.1 ∧ e.sig = some r.1.2)
/-- These codes are the games. -/
def Plays : Prop := ∀ H E, let W := World.plain H E
  (∀ B, (onlineCode H E).run B () = Online.game W false B) ∧ (∀ B, (releasedCode H E).run B () = Online.Released.game W B) ∧
  (∀ B, (bandCode H E).run B () = Band.game W false B) ∧ ∀ B, (bandReleasedCode H E).run B () = Band.Released.game W B

section
variable {I Q α Q' : Type} {R : Q → Type} {R' : Q' → Type} (A : Attacker I Q R α) (on : ℕ → Layer I R α Online.Key R' (Bytes × Sig))
/-- The sum of the distinguishers' signed advantages (random less keyed) over the key generations. -/
def gains (F : (g : ℕ) → Family (on g).V) (c : Code Online.Key R' (Bytes × Sig) Unit (World.plain H E).R Prop) (NG n : ℕ) : ℝ :=
  ∑ g ∈ range NG, told (World.plain H E).env A (on g) (F g) c n
/-- Each distinguisher has `q` queries of `k` calls in `d` layers, and `n` classical calls. -/
def Tellers {G : Type} {RG : G → Type} (c : Code Online.Key R' (Bytes × Sig) Unit RG Prop) (k q d n : ℕ) : Prop :=
  ∀ g, (teller A (on g) c n).Caps (ownCalls _ _) k q d n
end

/-- One committee, short masks. -/
def Short : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Engine.Move p) (fun _ => List Fq) (Engine.Name p × Bytes × Sig)) (F : Family (Engine.Ask.Reply (p := p)))
  (NG N a q d h M L : ℕ), p.Ok → A.Caps Engine.hashes 1 q d h → Law.Calls Engine.driving (A.shadow ()) a → Sends Engine.hashes A.shadow M → 6 ≤ L →
  let on g := Engine.onlineLayer (p := p) H E g N; let c := onlineCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.N * a)) * Engine.luck p + gains H E A on (fun _ => F) c NG n
  ByCircuits H E L A (fun g => keyed (on g) F) ((World.plain H E).Pr (Engine.game gyre H E NG N (A.shadow ()))) e NG N q d h ∧ Tellers A on c 1 q d n
/-- The strong game. -/
def ShortStrong : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Engine.Move p) (fun _ => List Fq) (Engine.Name p × Bytes × Sig)) (F : Family (Engine.Ask.Reply (p := p)))
  (NG N a q d h M L : ℕ), p.Ok → A.Caps Engine.hashes 1 q d h → Law.Calls Engine.driving (A.shadow ()) a → Sends Engine.hashes A.shadow M → 6 ≤ L →
  let on g := Engine.Strong.releasedLayer (p := p) H E g N; let c := releasedCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.N * a)) * Engine.luck p + gains H E A on (fun _ => F) c NG n
  ByStrongCircuits H E L A (fun g => keyed (on g) F) ((World.plain H E).Pr (Engine.Strong.game H E NG N (A.shadow ()))) e NG N q d h ∧ Tellers A on c 1 q d n
/-- With resharing. -/
def ShortReshare : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Reshare.Move p) (fun _ => List Fq) (Reshare.Name p × Bytes × Sig)) (F : Family (Reshare.Ask.Reply (p := p)))
  (NG N a q d h M L : ℕ), A.Caps Reshare.hashes 1 q d h → Law.Calls Reshare.driving (A.shadow ()) a → Sends Reshare.hashes A.shadow M → 6 ≤ L →
  let on g := Reshare.onlineLayer (p := p) H E g N; let c := onlineCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.T * a)) * Reshare.luck p + gains H E A on (fun _ => F) c NG n
  ByCircuits H E L A (fun g => keyed (on g) F) ((World.plain H E).Pr (Reshare.game gyre H E NG N (A.shadow ()))) e NG N q d h ∧ Tellers A on c 1 q d n
/-- The strong game with resharing. -/
def ShortReshareStrong : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Reshare.Move p) (fun _ => List Fq) (Reshare.Name p × Bytes × Sig)) (F : Family (Reshare.Ask.Reply (p := p)))
  (NG N a q d h M L : ℕ), A.Caps Reshare.hashes 1 q d h → Law.Calls Reshare.driving (A.shadow ()) a → Sends Reshare.hashes A.shadow M → 6 ≤ L →
  let on g := Reshare.Strong.releasedLayer (p := p) H E g N; let c := releasedCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.T * a)) * Reshare.luck p + gains H E A on (fun _ => F) c NG n
  ByStrongCircuits H E L A (fun g => keyed (on g) F) ((World.plain H E).Pr (Reshare.Strong.game H E NG N (A.shadow ()))) e NG N q d h ∧ Tellers A on c 1 q d n
/-- One committee, wide masks. -/
def Wide : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Engine.Move p) (fun _ => List Fq) (Engine.Name p × Bytes × Sig)) (F : Family (Engine.Ask.Reply (p := p)))
  (NG N a q d h M L : ℕ), p.Ok → A.Caps Engine.hashes 1 q d h → Law.Calls Engine.driving (A.shadow ()) a → Sends Engine.hashes A.shadow M → 6 ≤ L →
  let on g := Band.Engine.bandLayer (p := p) H E g N; let c := bandCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.N * a)) * Engine.luck p + gains H E A on (fun _ => F) c NG n
  ByForgers H E L A (fun g => keyed (on g) F) (Band.Engine.stockLayer H E L) false ((World.plain H E).Pr (Engine.game band H E NG N (A.shadow ()))) 
    (NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + e) NG N q d h ∧ Tellers A on c 1 q d n
/-- The strong game. -/
def WideStrong : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Engine.Move p) (fun _ => List Fq) (Engine.Name p × Bytes × Sig)) (F : Family (Engine.Ask.Reply (p := p)))
  (NG N a q d h M L : ℕ), p.Ok → A.Caps Engine.hashes 1 q d h → Law.Calls Engine.driving (A.shadow ()) a → Sends Engine.hashes A.shadow M → 6 ≤ L →
  let on g := Engine.BandStrong.releasedLayer (p := p) H E g N; let c := bandReleasedCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.N * a)) * Engine.luck p + gains H E A on (fun _ => F) c NG n
  ByForgers H E L A (fun g => keyed (on g) F) (fun k => (Engine.BandStrong.keepLayer H E).comp (Band.Engine.stockLayer H E L k)) true
    ((World.plain H E).Pr (Engine.BandStrong.game H E NG N (A.shadow ()))) 
    (NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 2000) + e) NG N q d h ∧ Tellers A on c 1 q d n
/-- With resharing. -/
def WideReshare : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Reshare.Move p) (fun _ => List Fq) (Reshare.Name p × Bytes × Sig)) (F : Family (Reshare.Ask.Reply (p := p)))
  (NG N a q d h M L : ℕ), A.Caps Reshare.hashes 1 q d h → Law.Calls Reshare.driving (A.shadow ()) a → Sends Reshare.hashes A.shadow M → 6 ≤ L →
  let on g := Band.Reshare.bandLayer (p := p) H E g N; let c := bandCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.T * a)) * Reshare.luck p + gains H E A on (fun _ => F) c NG n
  ByForgers H E L A (fun g => keyed (on g) F) (Band.Engine.stockLayer H E L) false ((World.plain H E).Pr (Reshare.game band H E NG N (A.shadow ()))) 
    (NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + e) NG N q d h ∧ Tellers A on c 1 q d n
/-- The strong game with resharing. -/
def WideReshareStrong : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Reshare.Move p) (fun _ => List Fq) (Reshare.Name p × Bytes × Sig)) (F : Family (Reshare.Ask.Reply (p := p)))
  (NG N a q d h M L : ℕ), A.Caps Reshare.hashes 1 q d h → Law.Calls Reshare.driving (A.shadow ()) a → Sends Reshare.hashes A.shadow M → 6 ≤ L →
  let on g := Reshare.BandStrong.releasedLayer (p := p) H E g N; let c := bandReleasedCode H E; let n := Engine.perMove p * (M + 2) + h
  let e := (8 * d * q + 2 * (h + p.T * a)) * Reshare.luck p + gains H E A on (fun _ => F) c NG n
  ByForgers H E L A (fun g => keyed (on g) F) (fun k => (Engine.BandStrong.keepLayer H E).comp (Band.Engine.stockLayer H E L k)) true
    ((World.plain H E).Pr (Reshare.BandStrong.game H E NG N (A.shadow ()))) 
    (NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 2000) + e) NG N q d h ∧ Tellers A on c 1 q d n
/-- A block below `B` read as 16 digits in base `q`, or as one. -/
def digits {B : ℕ} {Z Z' : Type} : (z : Z ⊕ Z') → Fin B → Two (fun _ => Engine.Ext Fq) (fun _ => Fq) z
  | .inl _, x => fun k => ZMod.finEquiv q (finFunctionFinEquiv.symm (Fin.ofNat (q ^ 16) x) k)
  | .inr _, x => ZMod.finEquiv q (Fin.ofNat q x)
/-- One family for `AtBlocks`: a hash on a key of 64 bytes and the coded point, with its 256 bytes read as a number. -/
def prefixed (G : Bytes → Out) (k : Dig) (x : Bytes) : Fin (256 ^ 256) := finFunctionFinEquiv (G (List.ofFn k ++ x))
/-- For a layer with the engine's two kinds of private values, each term is the advantage of a circuit that queries in superposition
a PRF `f` with a uniform key and blocks below `B`, up to
`2 (2 q' + n) q^16 / B`. For blocks of 256 bytes the share `q^16 / B` is under `2^-1679`. -/
def AtBlocks : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (I Q α Q' σ Z Z' K X : Type) [Fintype K] [Nonempty K] (R : Q → Type) (R' : Q' → Type)
  (B : ℕ) [NeZero B] ν first host last (A : Attacker I Q R α) (c : Code Online.Key R' (Bytes × Sig) Unit (World.plain H E).R Prop)
  (f : K → X → Fin B) (e : Z ⊕ Z' → X) (q' d n : ℕ), (∀ z, ν (.inl z) = unif (Engine.Ext Fq)) → (∀ z, ν (.inr z) = unif Fq) → Function.Injective e →
  let L : Layer I R α Online.Key R' (Bytes × Sig) := ⟨σ, Z ⊕ Z', Two (fun _ => Engine.Ext Fq) fun _ => Fq, ν, first, host, last⟩
  let F : Family fun _ : X => Fin B := ⟨K, unif K, f⟩
  let D := (teller A L c n).inside (reading (W' := fun _ : X => Fin B) (Sum.elim e Empty.elim) (samplers digits))
  (teller A L c n).Caps (ownCalls _ _) 1 q' d n → D.Caps (ownCalls _ _) 1 q' d n ∧
    |told (World.plain H E).env A L (F.mapped e digits) c n + prf .closed (fun k x => pure (f k x)) (D.shadow ())| ≤
      2 * (2 * q' + n) * ((q : ℝ) ^ 16 / B)
/-- With the counts of `Tellers`, the terms at the family that reads blocks of `f` by `m` sum to advantages against `f` of circuits with these counts, and the shares. -/
def Summed {I Q α Q' K X : Type} [Fintype K] [Nonempty K] {R : Q → Type} {R' : Q' → Type} {B : ℕ} [NeZero B] (A : Attacker I Q R α)
    (on : ℕ → Layer I R α Online.Key R' (Bytes × Sig)) (c : Code Online.Key R' (Bytes × Sig) Unit (World.plain H E).R Prop) (f : K → X → Fin B)
    (e : (g : ℕ) → (on g).Z → X) (m : (g : ℕ) → (z : (on g).Z) → Fin B → (on g).V z) (NG q' d n : ℕ) : Prop :=
  let F : Family fun _ : X => Fin B := ⟨K, unif K, f⟩
  let D g := (teller A (on g) c n).inside (reading (W' := fun _ : X => Fin B) (Sum.elim (e g) Empty.elim) (samplers (m g)))
  Tellers A on c 1 q' d n → (∀ g, (D g).Caps (ownCalls _ _) 1 q' d n) ∧ gains H E A on (fun g => F.mapped (e g) (m g)) c NG n ≤
    ∑ g ∈ range NG, - prf .closed (fun k x => pure (f k x)) ((D g).shadow ()) + NG * (2 * (2 * q' + n) * ((q : ℝ) ^ 16 / B))
/-- This holds for the layers and games of the eight bounds, each of which gives `Tellers`. -/
def Joined : Prop := ∀ (p : Setup) H E (K X : Type) [Fintype K] [Nonempty K] (B : ℕ) [NeZero B] (f : K → X → Fin B) (e : Engine.Ask p → X) (e' : Reshare.Ask p → X)
  (A : Attacker Unit (Engine.Move p) (fun _ => List Fq) (Engine.Name p × Bytes × Sig))
  (A' : Attacker Unit (Reshare.Move p) (fun _ => List Fq) (Reshare.Name p × Bytes × Sig)) (NG N q' d n : ℕ), Function.Injective e → Function.Injective e' →
  Summed H E A (Engine.onlineLayer (p := p) H E · N) (onlineCode H E) f (fun _ => e) (fun _ => digits) NG q' d n ∧
  Summed H E A (Engine.Strong.releasedLayer (p := p) H E · N) (releasedCode H E) f (fun _ => e) (fun _ => digits) NG q' d n ∧
  Summed H E A (Band.Engine.bandLayer (p := p) H E · N) (bandCode H E) f (fun _ => e) (fun _ => digits) NG q' d n ∧
  Summed H E A (Engine.BandStrong.releasedLayer (p := p) H E · N) (bandReleasedCode H E) f (fun _ => e) (fun _ => digits) NG q' d n ∧
  Summed H E A' (Reshare.onlineLayer (p := p) H E · N) (onlineCode H E) f (fun _ => e') (fun _ => digits) NG q' d n ∧
  Summed H E A' (Reshare.Strong.releasedLayer (p := p) H E · N) (releasedCode H E) f (fun _ => e') (fun _ => digits) NG q' d n ∧
  Summed H E A' (Band.Reshare.bandLayer (p := p) H E · N) (bandCode H E) f (fun _ => e') (fun _ => digits) NG q' d n ∧
  Summed H E A' (Reshare.BandStrong.releasedLayer (p := p) H E · N) (bandReleasedCode H E) f (fun _ => e') (fun _ => digits) NG q' d n
/-- Such a circuit in single queries: twice the queries and layers, and the same advantage. -/
def Singles : Prop := ∀ (K X : Type) [Fintype K] [Nonempty K] (B : ℕ) [NeZero B] (f : K → X → Fin B)
  (D : Attacker Unit (Empty ⊕ X) (Two (fun _ => Unit) fun _ => Fin B) Prop) (q' d n : ℕ), D.Caps (ownCalls _ _) 1 q' d n →
  let enc : (x : Empty ⊕ X) → Two (fun _ => Unit) (fun _ => Fin B) x → Fin B := fun | .inl x => x.elim | .inr _ => id
  let D' := D.unrolled (ownCalls _ _) enc 1
  D'.Meets (ownCalls _ _) (Once (ownCalls _ _) enc) (2 * 1 * q') (2 * 1 * d) n ∧
    prf .closed (fun k x => pure (f k x)) (D.shadow ()) = prf .closed (fun k x => pure (f k x)) (D'.shadow ())
/-- The key of `prefixed` has 512 bits. With blocks of 256 bytes and `2 q' + n` up to `2^98`, the share costs under `2^-1581` a key generation. -/
def Share : Prop := Fintype.card Dig = 2 ^ 512 ∧ 2 * 2 ^ 98 * q ^ 16 * 2 ^ 1581 < 256 ^ 256
end Gyre.Prf
