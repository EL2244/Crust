import MoulinUnaided.Proof.Whole.Flat.SureSplit
import MoulinUnaided.Whole.Game
/-! # The single-part game over the flat game, with the list of attempts of the first honest party
This module defines one security game in which a single part covers all keys. It also defines the layers that lead
from the adversary to that game and the terms that bound a win. A list of the attempts of the first honest party i_0,
for all keys, lies beside the state after the final check. The list starts empty, and the last step of the game reads
it. For each place x, the module also defines the adversary of the ideal preprocessing F_prep. In this game no call
ends a part, no owner of a long-term key and no party turns corrupt, and no claim is stated. -/
open Common.ExpandA Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Committees.Register MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.OnHosts MoulinUnaided.Whole.DigestLayer.OnKeys MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Lines.Listed MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Lines.Listed
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.DigestLayer.Lines (Many)
open MoulinUnaided.Whole.Committees.OneWorld (Family)
open Moulin.Proof.FirmUp (Book)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Committees.Kit G) (last : α → State G → Moulin.Proof.FirmUp.Book → X Bool)
/-- The flat game with the list of attempts, as the single part of a family. Its initial state is empty, and its list of
attempts is empty. -/
abbrev one : Lines.Many 0 (OneWorld.Reply G) α where
  σ _ := (flat l k.nb last true).σ
  Z := (flat l k.nb last true).Z
  V := (flat l k.nb last true).V
  ν := (flat l k.nb last true).ν
  init _ := ((.empty, ⟨[], [], [], []⟩, (([], CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩), []), none, fun _ => none, false), ())
  host _ := (flat l k.nb last true).host
  last _ := (flat l k.nb last true).last
/-- The family whose single part is `one`, over the stored shares with the list of attempts. Its oracle step reads the
oracles, which the two games share. -/
abbrev world : OneWorld.Family G 0 (OneWorld.Reply G) α (flat l k.nb last true).σ := let B := Firm.listed ∅ last k.pk
  ⟨B, one l k last, fun _ => ⟨B.sealed, B.regate, B.pads, B.repad⟩, fun _ _ => some 0,
    ask l k.nb fun (_ : α) (_ : State G) => pure false⟩
end MoulinUnaided.Whole.Lines.Listed
namespace MoulinUnaided.Whole.Real.Listed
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
open MoulinUnaided.Whole.CrsLayer (Values swapping naming)
open _root_.Common (Layer Game Gains Nothing Sends)
open Common.Hop (raise)
open Common.ExpandA (narrow expandA)
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.FirmUp (Book)
open MoulinUnaided.Whole.Parts.Firm (booked)
export MoulinUnaided.Whole.Committees (Input through)
export MoulinUnaided.Whole.Setting (Kit own front middle)
export MoulinUnaided.Whole.Real (split inner)
variable {G : Box.Setup} {α β : Type}

variable (l : Places) (k : Kit G) (last : α → State G → Moulin.Proof.FirmUp.Book → X Bool)
/-- The family of `world` with a single part, in the form that the later layers use. -/
abbrev family : Register.Family G 0 (Committees.Reply G) α (Listed.flat l k.nb last true).σ := let Φ := Listed.world l k.base last
  ⟨Φ.B, Φ.Λ, Φ.S, Φ.route, false, Φ.ask, telling G⟩
/-- The game of digests of `family`. -/
abbrev digests := Register.digests k.base (family l k last)
/-- The network of `family`. -/
abbrev net := Register.net k.base (family l k last)
/-- The calls of the game of digests. -/
abbrev Low := Handed.Call (family l k last).B (family l k last).Λ
/-- The reply type of each call in `Low`. -/
abbrev Low.Reply : Low l k last → Type := Handed.Call.Reply _ _
/-- The call of the oracle `z` in the game of digests. The oracle is H, ExpandA, or G at the label of the weights of
share conversion. -/
def ora (z : Ora) : Low l k last := .free (.move (.base (.inl (.up ⟨.ora z, trivial⟩))))
/-- All calls except those that ask for a whole matrix A from a seed `rho`. -/
def Plain (c : Low l k last) : Prop := ∀ rho, c ≠ ora l k last (.a rho)
/-- It answers H with the first oracle and expands A from streams of the second oracle. All other calls pass on unchanged. -/
def typed : (z : (digests l k last).Z) → Prog (Pairwise.KemCode.Hash ⊕ (digests l k last).Z)
    (Two Ans (digests l k last).V) ((digests l k last).V z)
  | .inl (.h y) => call (Sum.inl (Sum.inl y)) | .inl (.a rho) => expandA (fun p => .ask (.inl (.inr p)) .ret) rho
  | z => call (Sum.inr z)
/-- The game of digests as code on both oracles. A call for a whole matrix gets an idle reply. -/
def code : Layer (Public k.N × Unit) (Low.Reply l k last) α (Public k.N) Ans Bool :=
  let D := digests l k last
  { σ := D.σ, Z := D.Z, V := D.V, ν := D.ν, first := fun p => (raise (D.first p)).via (typed l k last)
    host := fun x t => if Plain l k last x then (raise (D.host x t)).via (typed l k last) else pure (OnKeys.idle _ _ x, t)
    last := fun a t => (raise (D.last a t)).via (typed l k last) }
/-- The view of the network in a state of `code`. -/
abbrev seen : Pairwise.Sight (net l k last) (code l k last).σ := Register.seen k.base (family l k last)
/-- The game `code` with real pairwise keys. -/
abbrev linked := keyed k.K (code l k last) k.nb (through k.base) (seen l k last)
/-- The calls of the adversary. A call goes either to the family or to a site below it. A site is a call of the hash or a
call to the layer of long-term keys. -/
abbrev Call := Register.Call k.base (family l k last) ⊕ Site
/-- The reply type of each call in `Call`. -/
abbrev Reply : Call l k last → Type := Two (Register.Call.Reply k.base (family l k last)) Pairwise.KemCode.Val
/-- The layer that refuses the call that ends a part. It passes the other calls of the family down, and it forwards each
call at a site unchanged. -/
def taking : Layer (Input k.base) (Reply l k last) β (Input k.base) (Two (Up.Reply (net l k last) k.N) Pairwise.KemCode.Val) β :=
  let L := Register.registering (β := β) k.base (family l k last)
  { σ := L.σ, Z := Empty, V := Nothing, ν := fun _ => pure (), first := fun i => pure (i, i.2, []), last := fun a _ => pure a
    host := fun
      | .inl (.act (.go (_, none) _)), t => pure (none, t)
      | .inl x, t => (L.host x t).via fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr e => e.elim
      | .inr z, t => (·, t) <$> call (Sum.inl (Sum.inr z)) }
/-- The whole game: `taking` over `linked`. -/
def game := (taking l k last).comp (linked l k last)
/-- A classical adversary. On its input, it runs a program that makes calls in `Call`. -/
abbrev Player := Input k.base → Prog (Call l k last) (Reply l k last) α
/-- A quantum adversary with the same input, calls and replies as `Player`. -/
abbrev Machine := Quantum.Attacker (Input k.base) (Call l k last) (Reply l k last) α
/-- It marks the calls of H, SHAKE128 and G. -/
abbrev mark : Call l k last → Bool := Pairwise.KemCode.marks (Register.isOra k.base (family l k last))

/-- The plain layer of long-term keys and pairwise keys over `net`. -/
abbrev toKeys := Pairwise.OnHosts.KemCode.plain (α := α) k.K k.nb (through k.base) (net l k last)
/-- The replies of the game of digests on keys that its caller names. -/
abbrev Told := OnKeys.Reply (family l k last).B (family l k last).Λ (Public k.N)
/-- All calls except those that ask for a whole matrix A. -/
def Whole (c : Low l k last ⊕ Public k.N) : Prop := ∀ rho, c ≠ .inl (ora l k last (.a rho))
/-- The replies to calls in the wide form, where the calls allowed are those in `Whole`. -/
abbrev Asks := ExpandA.Ask.Reply (Told l k last) (ok := Whole l k last)
/-- It writes a call in the wide form. A call for a whole matrix gets an idle reply, and a call at a hash site becomes a
call of H. All other calls pass through. -/
def asks : (x : Low l k last ⊕ Site) → Prog (ExpandA.Ask (Whole l k last)) (Asks l k last) (Two (Low.Reply l k last) Pairwise.KemCode.Val x)
  | .inl c => if h : Plain l k last c then .ask (.send (.inl c) fun r e => h r (Sum.inl.inj e)) .ret else pure (OnKeys.idle _ _ c)
  | .inr (.inl x) => .ask (.send (.inl (ora l k last (.h (x.elim List.ofFn List.ofFn)))) nofun) fun r =>
      .ret ((r.bind (·.1)).elim 0 (·.1.1))
  | .inr (.inr p) => .ask (.x p) .ret
/-- It computes the keys of the owners of long-term keys and names the public keys. Then it writes each call in the wide
form. -/
def toAsks : Layer ((Public k.N × Unit) × Pairwise.OnHosts.Drawn k.N) (Two (Low.Reply l k last) Pairwise.KemCode.Val) α Unit (Asks l k last) α :=
  let up {γ : Type} (p : Prog _ (Asks l k last) γ) : Prog (_ ⊕ Empty) (Two (Asks l k last) Nothing) γ := p.via fun y => call (Sum.inl y)
  { σ := Unit, Z := Empty, V := Nothing, ν := fun z => z.elim, last := fun a _ => pure a
    first := fun _ => up (hosts k.K (fun z => asks l k last (.inr z)) >>= fun d =>
      .ask (.send (.inr d.pk) nofun) fun _ => .ret (((d.pk, ()), d), ()))
    host := fun x t => (·, t) <$> up (asks l k last x) }
/-- The layer that answers calls of SHAKE128 by calls of `ora` for whole matrices A. -/
abbrev toMat := narrow Unit (Told l k last) α (Whole l k last) (fun rho => .inl (ora l k last (.a rho))) fun _ r =>
  (r.bind (·.1)).elim 0 (·.1.1)
/-- The layer from the game of digests to the flat game. -/
abbrev toFlat := OnKeys.others (family l k last).B k.A (telling G) k.nb (family l k last).route (family l k last).Λ (fun _ => [])
  (family l k last).ask 0
/-- The layer from the part of the proof for keys whose first honest party stands at place `x` to its engine. -/
abbrev toCoins (x : Fin 128) :=
  CrsLayer.plain (F := ProtocolLayer.face G) (α := α) (but x) sidOf (fun no => (recOf no).run) k.nb
/-- The layers from the adversary to the game of digests with SHAKE128. -/
abbrev ahead := (taking l k last).comp ((toKeys l k last).comp (toAsks l k last))
variable (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (name : (ℕ → ℕ) → α → α)
variable {l k last} (A : Player l k last)
/-- The adversary of the game with pairwise keys. -/
def taken := (taking l k last).run A
/-- The adversary of the game of digests on whole matrices. -/
def keyless := (toMat l k last).run ((ahead l k last).run A)
/-- The adversary of the flat game. -/
def hashless := (toFlat l k last).run (keyless A)
/-- The adversary of the part of the proof for keys whose first honest party stands at place `x`. -/
def lined (x : Fin 128) := (Listed.apart l k.nb (idle x) x name).run (hashless A)
/-- The adversary of the engine in the part of the proof for place `x`. -/
def coinless (x : Fin 128) := (toCoins k x).run (lined idle name A x)
/-- The adversary of the ideal preprocessing F_prep in the part of the proof for place `x`. -/
def boxed (x : Fin 128) : CheckKeys.Caller G (Names G) (Store (but x) (eng G)) α := (keeping (Keyed G (but x)) α).run
  ((Engine.Shared.simulator (F := coordinator (Keyed G (but x))) (naming (but x) (eng G)) (rules G k.nb)).run (coinless idle name A x))

/-- The adversary of the encapsulation scheme at slot `c`. -/
def forKem (c : Pairwise.OnHosts.Slot k.N) := (toKem k.K (code l k last) k.nb (through k.base) (seen l k last) c).run (taken A)
/-- The adversary for the ciphertexts between honest parties, drawn ahead. -/
def forTable := (toTable k.K (code l k last) k.nb (through k.base) (seen l k last)).run (taken A)
/-- The adversary for the pairwise keys. -/
def forPair := (toPair k.K (code l k last) k.nb (through k.base) (seen l k last)).run (taken A)
/-- The terms of the pairwise keys. They are the failures and clashes of key encapsulation, the CCA term of each slot, two
PRF terms, n_b / 2^256, and two searches for a collision of the hash. -/
def links : ℝ := Fintype.card (Pairwise.OnHosts.Slot k.N) * k.K.fail + #{p : Pairwise.OnHosts.Slot k.N × Pairwise.OnHosts.Slot k.N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * k.K.clash +
  ∑ c : Pairwise.OnHosts.Slot k.N, k.K.cca (forKem A c) + prf k.f (coded k.A (forTable A)) + prf k.f (coded k.A (forPair A)) +
  k.nb / 2 ^ 256 + OnHosts.coll k.A (forTable A) +
  OnHosts.coll k.A (forPair A)
/-- The third search for a collision of the hash, run by `keyless`. -/
def chains : ℝ := finds (family l k last).B k.A (telling G) k.nb (family l k last).route (family l k last).Λ (fun _ => []) (keyless A)
variable (x : Fin 128)
/-- The share of the lattice commitment in the trapdoor term, in the part of the proof for place `x`. -/
def pledged : ℝ := trapdoorTerm (but x) sidOf (fun no => (recOf no).run) (booked false last) (rules G k.nb) (lined idle name A x)
def engine (y : ℝ) : ℝ :=
  let E := coordinated (pulled (booked false last) Store.ring (withTrapdoors (but x))); let ν := naming (but x) (eng G)
  trapdoorTerms ν (rules G k.nb) E (coinless idle name A x) + soundnessError k.nb +
    factor k.nb * (hidingTerms ν (rules G k.nb) E (coinless idle name A x) + y)
variable (v : Gains) (M : ℕ)
def side (y : ℝ) : ℝ := let u := split v M k
  (√(engine idle name A x y + (pledged idle name A x + swapping (eng G) k.nb + G.coins * max 0 (u.freshE 1 (48 * M + 300) 1 (1 / 2 ^ 512)) +
      max 0 (u.freshE 1 (24 * M + 150) (3 * k.nb) (1 / 2 ^ 512)) + (G.coins ^ 2 + 9 * k.nb ^ 2) / 2 ^ 512)) +
    (G.coins * max 0 (u.freshX 1 (48 * M + 300) 1 (1 / 2 ^ 512)) + max 0 (u.freshX 1 (24 * M + 150) (3 * k.nb) (1 / 2 ^ 512)))) ^ 2
def total (y : Fin 128 → ℝ) : ℝ := chains A + k.nb ^ 2 / 2 ^ 512 + ∑ x ∈ Lines.lines l, side idle name A x v M (y x)
def Within (y : Fin 128 → ℝ) : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) g, (m.seeded g).chance A ≤
  Draws.seeds g (m.solver.run A) + links A +
    plusShort (front v M k) (30 * ((21546 + 7 * (2 * M + 11)) * (2 * M + 12))) (total idle name A v M y)

variable (l k last)
def Against (claim : Player l k last → Gains → ℕ → Prop) : Prop :=
  (∀ A v M, v.Bounds (mark l k last) A → Sends (mark l k last) A M → claim A v M) ∧
  (∀ A q M, (∀ i, Law.Calls (mark l k last) (A i) q) → Sends (mark l k last) A M → claim A (Gains.counted q) M) ∧
  ∀ (F : Machine l k last) q d h M, F.Caps (mark l k last) 1 q d h → Sends (mark l k last) F.shadow M →
    claim F.shadow (Gains.quantum q d h) M

variable {l k last}
/-- The terms of the part for place `x` that name a hard problem. They are the share of the lattice commitment in the
trapdoor term, and the trapdoor and hiding terms of the engine without their terms on lengths and tails. -/
def named (A : Player l k last) (x : Fin 128) : ℝ :=
  let E := coordinated (pulled (booked false last) Store.ring (withTrapdoors (but x))); let ν := naming (but x) (eng G); let ρ := rules G k.nb
  pledged idle name A x + (trapdoorTerms ν ρ E (coinless idle name A x) - 128 * ν.cover.card / 2 ^ 294 +
    (hidingTerms ν ρ E (coinless idle name A x) - k.nb * 2 ^ (-135 : ℝ)))
/-- The sum of `links`, `chains`, and `named` over all parts. -/
def priced (A : Player l k last) : ℝ := links A + chains A + ∑ x ∈ Lines.lines l, named idle name A x
/-- A quantum adversary with at most 2^76 messages and at most 2^258 slots, layers and classical calls in all. If `e` is a
number, the adversary also lies in the range for that number. -/
def Capped (F : Machine l k last) (e : Option ℝ) : Prop :=
  ∃ n d h M, F.Caps (mark l k last) 1 n d h ∧ Sends (mark l k last) F.shadow M ∧ M ≤ 2 ^ 76 ∧ n + d + h ≤ 2 ^ 258 ∧
    ∀ x ∈ e, Ranged (mark l k last) F.shadow n d h x
/-- For each marking of draws, the chance of a win of `F` is bounded by a sum. The sum is the term on keys of draws, plus
0.83 · 2^-65 + `e` for each of `l.val + 1` parts, plus 1.001 times the sum of the priced terms and the terms `T` of
the parts. -/
def Close (F : Machine l k last) (e : ℝ) (T : Fin 128 → ℝ) : Prop := ∀ (ι L : Type) (m : Draws.Marking ι L (game l k last)) g,
  (m.seeded g).chance F.shadow ≤ Draws.seeds g (m.solver.run F.shadow) + (l.val + 1) * (0.83 / 2 ^ 65 + e) +
    1.001 * (priced idle name F.shadow + ∑ x ∈ Lines.lines l, T x)
end MoulinUnaided.Whole.Real.Listed
