import Common.Hops.Statement.ShortStream
import Moulin.Model.ReductionConcrete
import Moulin.Proof.Chain.PartSpec
import Moulin.Proof.Chain.SpecPlant
import MoulinUnaided.Proof.Shared.RowValues
import MoulinUnaided.Proof.Signer.G.SpecLaw
import MoulinUnaided.Whole.Digest.OnKeys
import MoulinUnaided.Whole.Digest.SeedBytes
import MoulinUnaided.Whole.Parts.Caps
import MoulinUnaided.Whole.Parts.OneLine
import MoulinUnaided.Whole.Register
/-! # The whole game, the layers of the proof and the terms of the bound

The game stacks four layers: the registration of committees, pairwise keys, digests, and the protocol over ideal
channels. The encapsulation scheme is code on `H` and SHAKE128, and the matrix `A` comes from 30 streams of SHAKE128.
The layers of the proof take the adversary down this stack to the ideal signer of one key. Each term of the bound is
the advantage of a solver that runs the adversary behind some of these layers. -/
open Common.ExpandA Moulin.Engine Moulin.Proof Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Committees.Register MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.DigestLayer.OnKeys MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Real
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open MoulinUnaided.Engine.Shared (simulator)
open MoulinUnaided.Whole.Pairwise (prf)
open MoulinUnaided.Whole.Pairwise.KemCode (Site Val Ans marks)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Slot Drawn Up place)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (keyed toKem toTable toPair hosts)
open MoulinUnaided.Whole.DigestLayer.OnHosts (coded)
open MoulinUnaided.Whole.DigestLayer.OnKeys (finds others)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Values Unset swapping naming)
open _root_.Common (Layer Game Gains Nothing Sends)
open Common.Hop (raise)
open Common.ExpandA (narrow expandA)
open Moulin.Proof.Chain (law21 toOne toKey toSis)
open Moulin.Proof.Box (Ora X)
open MoulinUnaided.Whole.Marking (onClaim onLeak)
export MoulinUnaided.Whole.Committees (Input through)
export MoulinUnaided.Whole.Setting (Kit own front middle forged)
variable {G : Box.Setup} {α β : Type}

variable (l : Places) (k : Kit G) (last : α → State G → X Bool)
/-- The protocol over ideal channels, as a family with one line. -/
abbrev family : Family G 0 (Committees.Reply G) α (Lines.flat l k.nb last true).σ := let Φ := world l k.base last
  ⟨Φ.B, Φ.Λ, Φ.S, Φ.route, false, Φ.ask, telling G⟩
/-- The game of digests of the family, under the base of the kit. -/
abbrev digests := Committees.Register.digests k.base (family l k last)
/-- The network of the game of the family, under the base of the kit. -/
abbrev net := Committees.Register.net k.base (family l k last)
/-- The calls that the game of digests answers. -/
abbrev Low := Handed.Call (family l k last).B (family l k last).Λ
/-- The reply type of each call in `Low`. -/
abbrev Low.Reply : Low l k last → Type := Handed.Call.Reply _ _
/-- The call to the game of digests that asks the oracle `z`. The oracle is H, ExpandA, or the hash G at the label of the weights of
share conversion. -/
def ora (z : Ora) : Low l k last := .free (.move (.base (.inl (.up ⟨.ora z, trivial⟩))))
/-- Holds for every call except the ExpandA call for a whole matrix. -/
def Plain (c : Low l k last) : Prop := ∀ rho, c ≠ ora l k last (.a rho)
/-- Maps each oracle of the game of digests to code. H is the first oracle, and ExpandA builds the matrix A from the
second oracle. Every other oracle passes through. -/
def typed : (z : (digests l k last).Z) → Prog (Pairwise.KemCode.Hash ⊕ (digests l k last).Z)
    (Two Ans (digests l k last).V) ((digests l k last).V z)
  | .inl (.h y) => call (Sum.inl (Sum.inl y)) | .inl (.a rho) => expandA (fun p => .ask (.inl (.inr p)) .ret) rho
  | z => call (Sum.inr z)
/-- The game of digests as code on two oracles. A call for a whole matrix gets the idle reply, and every other step runs
through `typed`. -/
def code : Layer (Public k.N × Unit) (Low.Reply l k last) α (Public k.N) Ans Bool :=
  let D := digests l k last
  { σ := D.σ, Z := D.Z, V := D.V, ν := D.ν, first := fun p => (raise (D.first p)).via (typed l k last)
    host := fun x t => if Plain l k last x then (raise (D.host x t)).via (typed l k last) else pure (OnKeys.idle _ _ x, t)
    last := fun a t => (raise (D.last a t)).via (typed l k last) }
variable {l k last} in
def values (z : (code l k last).σ) : Values := (z.2.lines 0).2.1.2.2.2.2.1
/-- The view of the network `net` in the states of `code`. -/
abbrev seen : Pairwise.Sight (net l k last) (code l k last).σ := Committees.Register.seen k.base (family l k last)
/-- The game of digests with real pairwise keys. -/
abbrev linked := keyed k.K (code l k last) k.nb (through k.base) (seen l k last)
/-- A call of the adversary. It is either a call to the game or a direct call to H or to SHAKE128. -/
abbrev Call := Committees.Register.Call k.base (family l k last) ⊕ Site
/-- The reply to a `Call`. It is either a reply of the game or a value from H or SHAKE128. -/
abbrev Reply : Call l k last → Type := Two (Committees.Register.Call.Reply k.base (family l k last)) Pairwise.KemCode.Val
/-- The outer layer of the game. It answers the call that would end the game with the empty reply and does not pass that
call on. It passes every other game call through the layer `Committees.Register.registering` and forwards each direct
call to H or SHAKE128 unchanged. -/
def registering : Layer (Input k.base) (Reply l k last) β (Input k.base) (Two (Up.Reply (net l k last) k.N) Pairwise.KemCode.Val) β :=
  let L := Committees.Register.registering (β := β) k.base (family l k last)
  { σ := L.σ, Z := Empty, V := Nothing, ν := fun _ => pure (), first := fun i => pure (i, i.2, []), last := fun a _ => pure a
    host := fun
      | .inl (.act (.go (_, none) _)), t => pure (none, t)
      | .inl x, t => (L.host x t).via fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr e => e.elim
      | .inr z, t => (·, t) <$> call (Sum.inl (Sum.inr z)) }
/-- The whole game. The layer `registering` runs over the game with real pairwise keys. -/
def game := (registering l k last).comp (linked l k last)
/-- An adversary as a program. It takes the game's input, makes calls of type `Call`, and returns a value of type `α`. -/
abbrev Player := Input k.base → Prog (Call l k last) (Reply l k last) α
/-- A quantum adversary with the input, calls and replies of the game. -/
abbrev Machine := Quantum.Attacker (Input k.base) (Call l k last) (Reply l k last) α
/-- Marks the calls of the adversary to the oracles H, SHAKE128 and the hash G. This covers the direct calls and the
oracle calls made through the game. -/
abbrev mark : Call l k last → Bool := Pairwise.KemCode.marks (Committees.Register.isOra k.base (family l k last))

/-- The layer for the keys of the network `net`. It is built on the encapsulation scheme `k.K`. -/
abbrev toKeys := Pairwise.OnHosts.KemCode.plain (α := α) k.K k.nb (through k.base) (net l k last)
/-- The replies of the game of digests on keys that its caller names. -/
abbrev Told := OnKeys.Reply (family l k last).B (family l k last).Λ (Public k.N)
/-- Holds for every call and every public key except the ExpandA call for a whole matrix. -/
def Whole (c : Low l k last ⊕ Public k.N) : Prop := ∀ rho, c ≠ .inl (ora l k last (.a rho))
/-- The replies in the wide form for calls that satisfy `Whole`. -/
abbrev Asks := ExpandA.Ask.Reply (Told l k last) (ok := Whole l k last)
/-- Writes a call in the wide form. A call that satisfies `Plain` goes through, and the call for a whole matrix gets the
idle reply. A call to H becomes the oracle call of H, and a call to SHAKE128 goes through as it is. -/
def asks : (x : Low l k last ⊕ Site) → Prog (ExpandA.Ask (Whole l k last)) (Asks l k last) (Two (Low.Reply l k last) Pairwise.KemCode.Val x)
  | .inl c => if h : Plain l k last c then .ask (.send (.inl c) fun r e => h r (Sum.inl.inj e)) .ret else pure (OnKeys.idle _ _ c)
  | .inr (.inl x) => .ask (.send (.inl (ora l k last (.h (x.elim List.ofFn List.ofFn)))) nofun) fun r =>
      .ret ((r.bind (·.1)).elim 0 (·.1.1))
  | .inr (.inr p) => .ask (.x p) .ret
/-- This layer computes the keys of the owners of long-term keys and sends their public keys. It then writes each call in
the form that `asks` gives. -/
def toAsks : Layer ((Public k.N × Unit) × Pairwise.OnHosts.Drawn k.N) (Two (Low.Reply l k last) Pairwise.KemCode.Val) α Unit (Asks l k last) α :=
  let up {γ : Type} (p : Prog _ (Asks l k last) γ) : Prog (_ ⊕ Empty) (Two (Asks l k last) Nothing) γ := p.via fun y => call (Sum.inl y)
  { σ := Unit, Z := Empty, V := Nothing, ν := fun z => z.elim, last := fun a _ => pure a
    first := fun _ => up (hosts k.K (fun z => asks l k last (.inr z)) >>= fun d =>
      .ask (.send (.inr d.pk) nofun) fun _ => .ret (((d.pk, ()), d), ()))
    host := fun x t => (·, t) <$> up (asks l k last x) }
/-- The layer from the wide form to the game of digests on whole matrices. It answers a call of SHAKE128 at the seed
`rho` by the ExpandA call for `rho` and a private stream, and it forwards every other call. -/
abbrev toMat := narrow Unit (Told l k last) α (Whole l k last) (fun rho => .inl (ora l k last (.a rho))) fun _ r =>
  (r.bind (·.1)).elim 0 (·.1.1)
/-- The layer from the game of digests on whole matrices to the flat game. -/
abbrev toFlat := OnKeys.others (family l k last).B k.A (telling G) k.nb (family l k last).route (family l k last).Λ (fun _ => [])
  (family l k last).ask 0
/-- The layer at place `x` that handles the tosses of the protocol. -/
abbrev toCoins (x : Fin 128) :=
  CrsLayer.plain (F := ProtocolLayer.face G) (α := α) (but x) sidOf (fun no => (recOf no).run) k.nb
/-- The layers from the adversary to the game of digests with SHAKE128. They are `registering`, then `toKeys`, then
`toAsks`. -/
abbrev ahead := (registering l k last).comp ((toKeys l k last).comp (toAsks l k last))
variable (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (name : (ℕ → ℕ) → α → α)
/-- The layers from the game of digests down to the ideal signer F_sign for key `r`. They belong to the part of the proof
for keys whose first honest party stands at place `x`. The argument `out` is the last step of the simulator over
F_sign. -/
abbrev above (out : α → Sim G → Box.Boxed Output) (x : Fin 128) (r : ℕ) := (toFlat l k last).comp
  ((apart l k.nb last (idle x) x name).comp ((toCoins k x).comp
    ((Engine.Shared.simulator (F := coordinator (Keyed G (but x))) (naming (but x) (eng G)) (rules G k.nb)).comp ((keeping (Keyed G (but x)) α).comp
      ((CheckKeys.own (G := G) Store.ring (withTrapdoors (but x)) out).comp (toOne G.caps r))))))
/-- The layers from the adversary past the ideal signer F_sign to the calls on key `r` with the matrix A given. They belong to the part of the proof for
keys whose first honest party stands at place `x`. They run `ahead`, then a layer at the caps of `G` for calls that
satisfy `Whole`. That layer writes A into the streams of SHAKE128 and runs `above` over `Chain.toCore`. -/
abbrev down (out : α → Sim G → Box.Boxed Output) (x : Fin 128) (r : ℕ) :=
  (ahead l k last).comp (Chain.Wide.planted G.caps (above l k last idle name out x r) (Whole l k last))
variable {l k last} (A : Player l k last)
/-- The adversary of the game under `registering`, obtained by running `registering` on `A`. -/
def taken := (registering l k last).run A
/-- The adversary of the game of digests on whole matrices. The layers `ahead` and `toMat` build it from `A`. -/
def keyless := (toMat l k last).run ((ahead l k last).run A)
/-- The adversary of the flat game. The layer `toFlat` builds it from `keyless A`. -/
def hashless := (toFlat l k last).run (keyless A)
/-- The adversary of the part of the proof for keys whose first honest party stands at place `x`. The layer `apart` builds
it from `hashless A`. -/
def lined (x : Fin 128) := (apart l k.nb last (idle x) x name).run (hashless A)
/-- The adversary of the engine in the part of the proof for keys whose first honest party stands at place `x`. The layer
`toCoins` builds it from `lined`. -/
def coinless (x : Fin 128) := (toCoins k x).run (lined idle name A x)

/-- The adversary against the CCA security of the encapsulation scheme at slot `c`, built from `taken A`. -/
def forKem (c : Pairwise.OnHosts.Slot k.N) := (toKem k.K (code l k last) k.nb (through k.base) (seen l k last) c).run (taken A)
/-- The adversary against the PRF under the keys of the ciphertexts between honest parties, drawn ahead, built from `taken A`. -/
def forTable := (toTable k.K (code l k last) k.nb (through k.base) (seen l k last)).run (taken A)
/-- The adversary against the PRF under the pairwise keys of honest pairs, built from `taken A`. -/
def forPair := (toPair k.K (code l k last) k.nb (through k.base) (seen l k last)).run (taken A)
/-- The terms for the pairwise keys. They sum a failure term of the encapsulation scheme for each slot, a clash term for
each pair of slots under one long-term key, the CCA term of the encapsulation scheme at each slot, two PRF terms, n_b /
2^256, and two searches for a collision of Hash. -/
def links : ℝ := Fintype.card (Pairwise.OnHosts.Slot k.N) * k.K.fail + #{p : Pairwise.OnHosts.Slot k.N × Pairwise.OnHosts.Slot k.N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * k.K.clash +
  ∑ c : Pairwise.OnHosts.Slot k.N, k.K.cca (forKem A c) + prf k.f (coded k.A (forTable A)) + prf k.f (coded k.A (forPair A)) +
  k.nb / 2 ^ 256 + coll k.A (forTable A) +
  coll k.A (forPair A)
/-- The third search for a collision of Hash, run on `keyless A`. -/
def chains : ℝ := finds (family l k last).B k.A (telling G) k.nb (family l k last).route (family l k last).Λ (fun _ => []) (keyless A)
variable (x : Fin 128)
/-- The part of the trapdoor term that belongs to the lattice commitment. It belongs to the part of the proof for keys
whose first honest party stands at place `x`. -/
def commitTerm : ℝ := trapdoorTerm (but x) sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false last) (rules G k.nb) (lined idle name A x)
def engine (y : ℝ) : ℝ :=
  let E := coordinated (pulled (ProtocolLayer.bound false last) Store.ring (withTrapdoors (but x))); let ν := naming (but x) (eng G)
  trapdoorTerms ν (rules G k.nb) E (coinless idle name A x) + soundnessError k.nb +
    factor k.nb * (hidingTerms ν (rules G k.nb) E (coinless idle name A x) + y)
variable (v : Gains) (M : ℕ)
def split (k : Kit G) : Gains := (middle v M k).under id (4096 * (12 * M + 74))
def inner (k : Kit G) : Gains := (split v M k).under (max · 1) (24 * M + 150)
def side (y : ℝ) : ℝ := let u := split v M k
  (√(engine idle name A x y + (commitTerm idle name A x + swapping (eng G) k.nb + G.coins * max 0 (u.freshE 1 (48 * M + 300) 1 (1 / 2 ^ 512)) +
      max 0 (u.freshE 1 (24 * M + 150) (3 * k.nb) (1 / 2 ^ 512)) + (G.coins ^ 2 + 9 * k.nb ^ 2) / 2 ^ 512)) +
    (G.coins * max 0 (u.freshX 1 (48 * M + 300) 1 (1 / 2 ^ 512)) + max 0 (u.freshX 1 (24 * M + 150) (3 * k.nb) (1 / 2 ^ 512)))) ^ 2
def total (y : Fin 128 → ℝ) : ℝ := chains A + k.nb ^ 2 / 2 ^ 512 + ∑ x ∈ lines l, side idle name A x v M (y x)
def Within (y : Fin 128 → ℝ) : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) g, (m.seeded g).chance A ≤
  Draws.seeds g (m.solver.run A) + links A +
    plusShort (front v M k) (30 * ((21546 + 7 * (2 * M + 11)) * (2 * M + 12))) (total idle name A v M y)
def signing (a : ℝ) (out : α → Sim G → Box.Boxed Output) (x : Fin 128) : ℝ :=
  checks G + 2 * hides G + Chain.Wide.boundOn G.caps law21 a ((inner v M k).under id (131 * 1024 * (120 * M + 756)))
    (131 * 32 * (120 * M + 756)) fun r => (down l k last idle name out x r).run A
def twice (k : Kit G) : ℝ := ((inner v M k).under id (2 * (120 * M + 756))).collide 1 (1024 * (31200 * M + 196824)) (1 / 2 ^ 512)

variable (l k last)
def Against (claim : Player l k last → Gains → ℕ → Prop) : Prop :=
  (∀ A v M, v.Bounds (mark l k last) A → Sends (mark l k last) A M → claim A v M) ∧
  (∀ A q M, (∀ i, Law.Calls (mark l k last) (A i) q) → Sends (mark l k last) A M → claim A (Gains.counted q) M) ∧
  ∀ (F : Machine l k last) q d h M, F.Caps (mark l k last) 1 q d h → Sends (mark l k last) F.shadow M →
    claim F.shadow (Gains.quantum q d h) M
/-- `Each claim` holds when `claim` holds for every setup `G`, every `l`, every kit of fixed functions and sizes `k`, and
every `idle`. `G` and `k` must be valid, and `idle x` must satisfy `Idle x` at each place `x` of `l`. -/
def Each (claim : ∀ G, Places → Kit G → (Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) → Prop) : Prop :=
  ∀ (G : Box.Setup) l (k : Kit G) idle, G.Ok → k.Ok → (∀ x ∈ lines l, Idle x (idle x)) → claim G l k idle

variable {l k last}
/-- The advantage in MLWE of the solver that the layers `down` build from `A` for key `r`. The layers belong to the part
of the proof for keys whose first honest party stands at place `x`. -/
def learned (A : Player l k last) (out : α → Sim G → Box.Boxed Output) (x : Fin 128) (r : ℕ) : ℝ :=
  Chain.mlwe ((toKey G.caps).run ((down l k last idle name out x r).run A))
/-- The advantage in SelfTargetMSIS of the solver that the layers `down` build from `A` for key `r`. The layers belong to
the part of the proof for keys whose first honest party stands at place `x`. -/
def targeted (A : Player l k last) (out : α → Sim G → Box.Boxed Output) (x : Fin 128) (r : ℕ) : ℝ :=
  Shared.Gauss.selfTarget ((toSis G.caps).run ((down l k last idle name out x r).run A))
/-- The terms that name a problem in the part of the proof for keys whose first honest party stands at place `x`. They sum
`commitTerm` and the engine's trapdoor term less 128 · |cover| / 2^294. They add the engine's hiding term less n_b ·
2^-135. -/
def named (A : Player l k last) (x : Fin 128) : ℝ :=
  let E := coordinated (pulled (ProtocolLayer.bound false last) Store.ring (withTrapdoors (but x))); let ν := naming (but x) (eng G); let ρ := rules G k.nb
  commitTerm idle name A x + (trapdoorTerms ν ρ E (coinless idle name A x) - 128 * ν.cover.card / 2 ^ 294 +
    (hidingTerms ν ρ E (coinless idle name A x) - k.nb * 2 ^ (-135 : ℝ)))
def priced (A : Player l k last) : ℝ := links A + chains A + ∑ x ∈ lines l, named idle name A x
/-- A quantum adversary with at most 2^76 messages. Its slots, layers and classical calls total at most 2^258. If `e` is a
number, the adversary also satisfies `Ranged` for that number. -/
def Capped (F : Machine l k last) (e : Option ℝ) : Prop :=
  ∃ n d h M, F.Caps (mark l k last) 1 n d h ∧ Sends (mark l k last) F.shadow M ∧ M ≤ 2 ^ 76 ∧ n + d + h ≤ 2 ^ 258 ∧
    ∀ x ∈ e, Ranged (mark l k last) F.shadow n d h x
def Close (F : Machine l k last) (e : ℝ) (Y : Fin 128 → ℝ) : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) g,
  (m.seeded g).chance F.shadow ≤ Draws.seeds g (m.solver.run F.shadow) + (l.val + 1) * (0.83 / 2 ^ 65 + e) +
    1.001 * (priced idle name F.shadow + ∑ x ∈ lines l, Part.signing G (Y x))

def Bound : Prop := Each fun _ l k idle => ∀ a, 1 < a → a ≤ 2 ^ 16 →
  Against l k (Box.verdict Unmet)
    (fun A v M => Within idle onClaim A v M (signing idle onClaim A v M a forged)) ∧
  Against l k (Box.verdict Unsigned) fun A v M =>
    Within idle onClaim A v M fun x => signing idle onClaim A v M a forged x + twice v M k
def Hidden : Prop := Each fun _ l k idle => ∀ a, 1 < a → a ≤ 2 ^ 16 → Against l k leaked fun A v M =>
  Within idle onLeak A v M fun x => signing idle onLeak A v M a Sim.leak x + 1 / q ^ 1280
def Silent : Prop := ∀ (G : Box.Setup) l (k : Kit G) idle x r,
  (∀ A : Player l k leaked, targeted idle onLeak A Sim.leak x r = 0) ∧
  ∀ New (A : Player l k (Box.verdict New)), (∀ i, Leaves (· matches .found ..) (A i)) → targeted idle onClaim A forged x r = 0
def Host : Prop := ∀ (G : Box.Setup) l (k : Kit G) (α : Type) (last : α → State G → X Bool) t,
  let Γ := game l k last
  (∀ p, Γ.host (.inr (.inr p)) t = .ask (.inr (.inr (.inl (.inl (.inr p))))) fun r => .ret (r, t)) ∧
  (∀ x, Γ.host (.inr (.inl x)) t = .ask (.inr (.inr (.inl (.inl (.inl (x.elim List.ofFn List.ofFn)))))) fun r => .ret (r, t)) ∧
  (∀ y, Γ.host (.inl (.act (.ora (ora l k last (.h y))))) t =
    .ask (.inr (.inr (.inl (.inl (.inl y))))) fun r => .ret (some (some (some ((r, none), []), [])), t)) ∧
  (∀ sid ω, Γ.host (.inl (.act (.ora (ora l k last (.tie sid ω))))) t =
    .ask (.inr (.inr (.inl (.inr (.inl (.tie sid ω)))))) fun r => .ret (some (some (some ((r, none), []), [])), t)) ∧
  (∀ p, Γ.host (.inl (.act (.ora (.free (.oracle p))))) t =
    .ask (.inr (.inr (.inl (.inr (.inr (.inl p)))))) fun r => .ret (some (some r), t)) ∧
  (∀ x, Γ.host (.inl (.act (.ora (.free (.move (.base (.inr x))))))) t = (values t.2.2.2.2.1 x).elim
    (.ask (.inr (.inr (.inl (.inr (.inr (.inr x)))))) fun r => .ret (some (some (some r, [])), t))
    fun r => .ret (some (some (some r, [])), t)) ∧
  (∀ rho, Γ.host (.inl (.act (.ora (ora l k last (.a rho))))) t = .ret (some none, t)) ∧
  (∀ x, ¬ (net l k last).free x → Γ.host (.inl (.act (.ora x))) t = .ret (none, t)) ∧
  ∃ Inv, Γ.Steps (mark l k last) (fun _ => false) Inv 0 ∧ ∀ t, Inv t → Unset (values t.2.2.2.2.1)
def Figure : Prop := Each fun G l k idle => Sizes.Sized G k →
  (∀ (F : Machine l k (Box.verdict Unmet)) e (Y : Fin 128 → ℝ), Capped F e →
    (∀ x ∈ lines l, ∀ r < G.R, learned idle onClaim F.shadow forged x r + targeted idle onClaim F.shadow forged x r ≤ Y x) →
    Close idle onClaim F 0 Y) ∧
  (∀ (F : Machine l k (Box.verdict Unsigned)) e (Y : Fin 128 → ℝ), Capped F (some e) →
    (∀ x ∈ lines l, ∀ r < G.R, learned idle onClaim F.shadow forged x r + targeted idle onClaim F.shadow forged x r ≤ Y x) →
    Close idle onClaim F e Y) ∧
  ∀ (F : Machine l k leaked) e (Y : Fin 128 → ℝ), Capped F e →
    (∀ x ∈ lines l, ∀ r < G.R, learned idle onLeak F.shadow Sim.leak x r ≤ Y x) → Close idle onLeak F 0 Y
def Claims : Prop := Bound ∧ Hidden ∧ Silent ∧ Host ∧ Figure
end MoulinUnaided.Whole.Real
