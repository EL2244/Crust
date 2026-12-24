import Rime.Proof.IdentityClaims
import Rime.Proof.Shake.Spec
import Rime.Reasons.Statement.Reductions
/-! # Rime with reasons: the claims

The bounds come in two steps. The claims under Shown carry Same, Rare, Relayed, Least, the bounds and Lifts of
Rime.Proof.Claims to the game with the tell secrets, in which a failed reply or Recover shows secret values. Their
right sides are those of Rime.Proof.Claims, Rime.Proof.IdentityClaims, Rime.Proof.Shake.Spec and
Rime.Proof.Identity.MoreClaims, with the layer down that passes these values up. Follows says that the game with
reasons is that game under explain, so each reason is a function of the values shown, of public values and of the
oracles. Costs counts the calls that explain makes for it. Three Each joins both steps for gains, counted calls and
quantum adversaries, on typed points, on bytes, on both hashes and on whole streams of both hashes. The party with the
fewest runs, Printed and Closed stand on both hashes alone. Closed is the bound with numbers, with the unit ε of
Rime.Statement unchanged. Forgets says that an adversary that reads no reason has its chance in Rime.Model.Game. Each
bound holds for two notions for the identity keys.

*Limits.* The premises and limits of those four files hold here, and three more. The adversary that explain makes of a
quantum adversary has a cap on its classical calls on all branches only if the cap on moves holds on all branches, and
Shown.Lifts asks for that cap. So a quantum bound of this file ends at named solvers when it is read at the adversary
that Trims of Rime.Reasons.Statement cuts at the cap on moves. On whole streams the solvers below explain are named in
Rime.Reasons.Statement.Streams, in rows that claim no program with one call a slot. Bound sessions and recovery data
of other descriptions have no game with reasons. -/
open Rime.Model Rime.Model.Closed Rime.Model.Identity
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {D : Type}

/-- The notion for the identity keys: rnd named by the forger, or EUF-CMA of the hedged signer, which gives up with a
chance of at most δ, where d is the signature that a forger returns when it has none. -/
inductive Notion (L : Scheme)
  /-- The game for identity keys in which the forger names rnd. -/
  | named
  /-- EUF-CMA of the signer that draws rnd itself. -/
  | hedged (δ : ℝ) (d : L.Sig)
/-- The premise of the notion: none with named rnd, and else that δ ≥ 0 bounds the chance that the signer gives up. -/
def Notion.Ok {L : Scheme} : Notion L → Prop | .named => True | .hedged δ _ => Rarely L δ
section
variable (m : Notion W.identity) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (y : Choice) (c : Win)
/-- The terms of the inner game on typed points, for key generation, sessions and the ideal box, under the notion m. -/
def terms (A : Rime.Attacker (signer ρ W)) (v : Gains) (N : ℕ) : ℝ := match m with
  | .named => Bound.termsMasked solvers U y c dl A v N
  | .hedged δ d => Identity.termsMasked δ d U y c dl A v N
/-- The same terms for an adversary that reads the streams of SHAKE128. -/
def wide (A : Wide.Attacker (signer ρ W)) (v : Gains) (N : ℕ) : ℝ := match m with
  | .named => Wide.whole _ (Share.work ρ) U dl (masked U y) c A v N
  | .hedged δ d => Identity.wide _ δ d (Share.work ρ) U dl (masked U y) c A v N
/-- The terms for inputs of FIPS 204's hash that begin like Rime's prefixes, under the notion m. -/
def heading (A : Rime.Attacker (signer ρ W)) (v : Gains) (N : ℕ) : ℝ := match m with
  | .named => Whole.heading A v (2 * calls (setting ρ W) (Share.work ρ) N)
  | .hedged δ d => Identity.heading _ δ d (Share.work ρ) A v N
end

/-- The adversary on both hashes, in the world that counts the runs of the party h. -/
def moved {w : Encoding.Wire (setting ρ W)} (h : Fin ρ.n) (A : Player (both (code w)) D (Output ρ W)) :
    Player (both (code (wire h w))) D (Output ρ (counting W h)) := move h A
section
variable (C : Whole.Coding (signer ρ W)) (D : Type)
/-- The answers below toSpots: a stream at an input of ExpandA, and else the answers on the face bytes with whole streams,
where no call asks for a whole matrix. -/
abbrev Spots := Wide.Ask.Reply (Replies (bytes C true) D) (ok := Shake.Plain)
/-- The layer that sends the inputs of ExpandA below and answers the other inputs of SHAKE128 from a random table of its
own. It finds the parts of an input by choice, on public bytes. Calls of SHAKE256 and moves pass on. -/
def toSpots : Layer (Keys ρ W) (Replies (Shake.full C) D) (Output ρ W) (Keys ρ W) (Spots C D) (Output ρ W) where
  σ := Unit
  Z := Bytes
  V _ := Wide.Stream
  ν _ := unif _
  first vk := pure (vk, ())
  host
    | .inl (.inl y), s => if h : ∃ p, Shake.spot p = y then .ask (.inl (.x h.choose)) fun r => .ret (r, s)
        else .ask (.inr y) fun r => .ret (r, s)
    | .inl (.inr y), s => .ask (.inl (.send (.inl (.o y)) nofun)) fun r => .ret (r, s)
    | .inr y, s => .ask (.inl (.send (.inr y) nofun)) fun r => .ret (r, s)
  last f _ := pure f
/-- The layer that answers a call for a stream of ExpandA from the whole matrix. It asks for the matrix, and writes the
entry into a stream from a random table of its own. -/
abbrev toMat := Wide.narrow (Keys ρ W) (Replies (bytes C true) D) (Output ρ W) Shake.Plain (fun rho => .inl (.a rho)) fun _ A => A
variable {C D}
/-- The adversary on whole streams of both hashes, as one on the face bytes with whole streams. -/
def narrowed (A : Player (Shake.full C) D (Output ρ W)) : Player (bytes C true) D (Output ρ W) :=
  (toMat C D).run ((toSpots C D).run A)
end
/-- The adversary that stops with the output d in place of an oracle call past the qH-th. -/
def capped {Φ : Face (signer ρ W)} (k : Model.Counts) (d : Output ρ W) (A : Player Φ D (Output ρ W)) : Player Φ D (Output ρ W) :=
  fun vk => Roster.Core.cut Sum.isLeft d (A vk) k.qH
/-- A quantum adversary on a face. Under Caps it calls the oracles in superposition, and its moves and their replies are
classical. -/
abbrev QuantumAdversary (Φ : Face (signer ρ W)) (D : Type) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ D) (Output ρ W)
/-- The form of a premise on an adversary and its gains. The first argument marks the oracle calls. -/
abbrev Premise := ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop
/-- The claim for any gains, for counted calls and for quantum adversaries. -/
def Three (E : Premise → Prop) : Prop :=
  E (fun o A v => Pos v ∧ v.Bounds o A) ∧ E (fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q) ∧
  E fun {I Q α R} o A v => ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h

namespace Shown
/-- With both switches on and the runs of the party h counted, an adversary wins the game that shows secrets at most as
often as it wins the inner game under down. The face is steady, returned identity signatures verify, and the caps of
the world cover the counts, with 2 qOff + 1 for offers (Counts.Under). -/
def Same : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (Φ : Face (signer ρ W)) (k : Model.Counts) weak (A : Player Φ ShownValues (Output ρ W)),
  Φ.Steady → Sound W → k.Under W →
  chance (secrets W) ⟨true, true⟩ Φ k False weak A ≤ (Model.below Φ (Model.claim weak)).chance ((down ρ W Φ.Rep).run A)
/-- On typed points, bytes and both hashes, the chance without the four checks on zero outputs is at most the chance with
them and the term zero. -/
def Rare : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Faces fun Φ : Face (signer ρ W) => ∀ e k least weak A (v : Gains) N,
  v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  chance (secrets W) ⟨false, e⟩ Φ k least weak A ≤ chance (secrets W) ⟨true, e⟩ Φ k least weak A + zero W v N
/-- Gains and counts of calls pass unchanged through down, and a move gives at most two messages. -/
def Relayed : Prop := ∀ (ρ : Row) (W : World ρ.n) (O : Type) (Rep : O → Type) A (v : Gains) N,
  (v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft ((down ρ W Rep).run A)) ∧
  (Sends Sum.isLeft A N → Sends Sum.isLeft ((down ρ W Rep).run A) (2 * N)) ∧
  ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft ((down ρ W Rep).run A i) q
/-- On both hashes, a win in which Q_g bounds the runs of some honest party is at most the sum, over the honest parties h,
of the wins in the worlds that count the runs of h. moved keeps gains and counts of moves. -/
def Least : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (w : Encoding.Wire (setting ρ W)) (A : Player (both (code w)) ShownValues (Output ρ W)),
  Wired w → (∀ x k weak, chance (secrets W) x _ k True weak A ≤
    ∑ h ∈ univ \ W.C, chance (secrets (counting W h)) x _ k False weak (moved h A)) ∧
  ∀ h, (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (moved h A)) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (moved h A) N
/-- The adversary of the inner game, from typed points. -/
def fromTyped (A : Player (typed (signer ρ W)) ShownValues (Output ρ W)) : Rime.Attacker (signer ρ W) := (toTyped ρ W).run ((down ρ W _).run A)
/-- The adversary of the inner game on typed points, from the face bytes. -/
def fromBytes {C : Whole.Coding (signer ρ W)} {whole : Bool} (A : Player (bytes C whole) ShownValues (Output ρ W)) : Rime.Attacker (signer ρ W) :=
  (Whole.toTyped C whole).run ((toBytes C whole).run ((down ρ W _).run A))
/-- The adversary of the inner game that reads the streams of SHAKE128, from both hashes. -/
def fromBoth {C : Whole.Coding (signer ρ W)} (A : Player (both C) ShownValues (Output ρ W)) : Wide.Attacker (signer ρ W) :=
  (Wide.toWide C).run ((toBoth C).run ((down ρ W _).run A))
section
variable (m : Notion W.identity) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (y : Choice) (weak : Bool) {w : Encoding.Wire (setting ρ W)}
/-- The right side for the party h on typed points: the term for zero outputs, and the terms of the inner game at 2 N
messages. -/
def onTyped (A : Player (typed (signer ρ W)) ShownValues (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + terms m U dl y (Model.claim weak) (fromTyped A) v (2 * N)
/-- The right side for the party h on the face bytes. It adds the terms for inputs of FIPS 204's hash that begin like
Rime's prefixes. -/
def onBytes {whole : Bool} (A : Player (bytes (code w) whole) ShownValues (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  let u := v.under (Whole.weight whole) 0
  zero W v N + (terms m U dl y (Model.claim weak) (fromBytes A) u (2 * N) + heading m (fromBytes A) u (2 * N))
/-- The right side for the party h on both hashes. All but the term for zero outputs stands under one use of hiding, for
streams of SHAKE128 that run out. -/
def onBoth (A : Player (both (code w)) ShownValues (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + Wide.hidden v (30 * calls (setting ρ W) (Share.work ρ) (2 * N)) (wide m U dl y (Model.claim weak) (fromBoth A) v (2 * N) +
    heading m ((Wide.toMat _).run (fromBoth A)) (v.under (· + 1) 0) (2 * N))
/-- The sum of these right sides over the honest parties. -/
def onFewest (A : Player (both (code w)) ShownValues (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, onBoth (W := counting W h) m U dl y weak (moved h A) v N
/-- The right side for the party h on whole streams of both hashes: onBytes at the narrowed adversary, under one use of
hiding for streams that run out. -/
def onFull (A : Player (Shake.full (code w)) ShownValues (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  Wide.hidden (Shake.spotted v) (30 * calls (setting ρ W) (Share.work ρ) N)
    (onBytes m U dl y weak (narrowed A) ((Shake.spotted v).under (· + 1) 0) N)
end
/-- The bounds for the adversaries and gains that meet P, at N moves, for both notions and both wins. On each face Q_g
bounds the runs of the party h, and on both hashes also those of some honest party. -/
def Each (P : Premise) : Prop :=
  EachMasked fun ρ W U dl y => ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) weak (v : Gains) N, m.Ok → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance (secrets W) x (typed _) k False weak A ≤ onTyped m U dl y weak A v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (secrets W) x (bytes (code w) whole) k False weak A ≤ onBytes m U dl y weak A v N) ∧
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (secrets W) x (both (code w)) k False weak A ≤ onBoth m U dl y weak A v N ∧
      chance (secrets W) x (both (code w)) k True weak A ≤ onFewest m U dl y weak A v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (secrets W) x (Shake.full (code w)) k False weak A ≤ onFull m U dl y weak A v N
/-- The layers L run the adversary once under a host that is pointwise on oracle calls. They make of a quantum adversary F
the one whose tree is F's tree under the same host (Hosted.tree), with F's registers, first vector, acts and counts. -/
def Lifted {Φ : Face (signer ρ W)} {I Q α : Type} {R : Q → Type} (o : Q → Bool) (e : Φ.O → Q) (back : (z : Φ.O) → R (e z) → Φ.Rep z)
    (L : Player Φ ShownValues (Output ρ W) → I → Prog Q R α) : Prop :=
  ∃ (σ : Type) (inp : I → Keys ρ W) (s₀ : σ) (host : (x : Φ.O ⊕ Move ρ W) → σ → Prog Q R (Replies Φ ShownValues x × σ))
    (fin : Output ρ W → σ → Prog Q R α), (∀ A i, L A i = (A (inp i)).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft o 1 host ∧ ∀ (F : QuantumAdversary Φ ShownValues) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : _root_.Quantum.Attacker I Q R α := ⟨F.S, F.start, fun i => Hosted.tree host fin (F.tree (inp i)) s₀⟩
    F'.shadow = L F.shadow ∧ F'.Caps o 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (e z) r = enc (.inl z) (back z r)) →
      F.Usual Sum.isLeft enc q d h → F'.Usual o enc' q d h
/-- The layers from the game that shows secrets to the inner game lift to quantum adversaries: on typed points, on bytes
and on both hashes, with the step to the world that counts the runs of another party. The layers of narrowed read
random functions of their own, and Rime.Reasons.Statement.Streams has their rows. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n),
  Lifted (Φ := typed (signer ρ W)) Call.isOra .ora (fun _ r => r) fromTyped ∧
  ∀ w : Encoding.Wire (setting ρ W), (∀ whole, Lifted (Φ := bytes (code w) whole) Whole.Ask.isOra .hash (fun _ r => r)
    fun A => (toBytes _ whole).run ((down ρ W _).run A)) ∧
  Lifted (Φ := both (code w)) (Wide.Ask.isOra Whole.Ask.isOra)
    (fun | .inl p => .x p | .inr y => .send (.hash (.o y)) fun _ h => by cases h) (fun | .inl _, r => r | .inr _, r => r)
    (fun A => (toBoth _).run ((down ρ W _).run A)) ∧
  ∀ h, Lifted (Φ := both (code w)) Sum.isLeft .inl (fun _ r => r) (moved h)
/-- The claims for the game that shows secrets. -/
def Claims : Prop := Same ∧ Rare ∧ Relayed ∧ Least ∧ Three Each ∧ Lifts
end Shown

/-- The faces, each with the way in which an adversary reads a point there and a cap on the calls that this takes. -/
def Readers (P : (Φ : Face (signer ρ W)) → ((z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) → ℕ → Prop) : Prop :=
  P (typed _) (fun z => call z) 1 ∧ ∀ w, Wired w → (∀ whole, P (bytes (code w) whole) (code w).text 1) ∧
    P (both (code w)) (readBoth (code w)) 30 ∧ P (Shake.full (code w)) (Shake.text (code w)) 30
/-- For each verdict on the output and the state, an adversary has the same chance in the game with reasons as explain
gives it in the game that shows secrets. -/
def Follows : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Readers fun (Φ : Face (signer ρ W)) read _ => ∀ (x : Tests) (α : Type)
  (last : α → Model.State ρ W → Prog Φ.Z Φ.V Bool) (A : Player Φ (Option Why) α),
  (Game.on Φ.ν (setup.via Φ.text) (host (reasons W) x Φ) last).chance A =
    (Game.on Φ.ν (setup.via Φ.text) (host (secrets W) x Φ) last).chance (explain read A)
/-- A cap on the calls that explain makes itself for N moves, where a point takes at most κ calls. -/
def own (W : World ρ.n) (κ N : ℕ) : ℕ := κ * calls (setting ρ W) (Share.work ρ) N
/-- explain keeps the count N of moves and adds at most own calls, for counted calls and for gains. -/
def Costs : Prop := ∀ (ρ : Row) (W : World ρ.n), Readers fun (Φ : Face (signer ρ W)) read κ =>
  ∀ (A : Player Φ (Option Why) (Output ρ W)) N, Sends Sum.isLeft A N → Sends Sum.isLeft (explain read A) N ∧
    (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (explain read A i) (q + own W κ N)) ∧
    ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (own W κ N)).Bounds Sum.isLeft (explain read A)
/-- explain makes of a quantum adversary F the one whose tree is F's tree under explains, which is pointwise on oracle
calls. It has F's registers, first vector, acts, slots and layers, and at most own N more classical calls for N moves.
The cap on classical calls asks that the cap on moves holds on all branches. If it holds on the branches that can
happen, the cap on calls holds on these, and Trims of Rime.Reasons.Statement cuts the others. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n), Readers fun (Φ : Face (signer ρ W)) read κ =>
  Law.Pointwise Sum.isLeft Sum.isLeft 1 (explains read) ∧ ∀ (F : QuantumAdversary Φ (Option Why)) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : QuantumAdversary Φ ShownValues := ⟨F.S, F.start, fun vk => Hosted.tree (explains read) (fun a _ => .ret a) (F.tree vk) (opened vk)⟩
    F'.shadow = explain read F.shadow ∧ F'.Meets (fun _ => false) (Law.Plain Sum.isLeft · 1) q d 0 ∧
    (∀ N, Sends Sum.isLeft F.shadow N → ∀ i, (F'.tree i).Live Sum.isLeft F.start (h + own W κ N)) ∧
    ∀ N, Sends Sum.isLeft (fun i => (F.tree i).skel) N →
      Sends Sum.isLeft (fun i => (F'.tree i).skel) N ∧ F'.Caps Sum.isLeft 1 q d (h + own W κ N) ∧
      ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
        F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d (h + own W κ N)
/-- For each tell, on a steady face (countable answers, read with no draw), an adversary that reads no second part has its
chance in Rime.Model.Game. -/
def Forgets : Prop := ∀ (ρ : Row) (W : World ρ.n) (D : Type) (τ : Tell ρ W D) (Φ : Face (signer ρ W)) x k least weak A, Φ.Steady →
  chance τ x Φ k least weak (forget D A) = Model.chance x Φ k least weak A ∧
  printed τ x Φ k least weak (forget D A) = Model.printed x Φ k least weak A
/-- The game answers an oracle call by one call of a random oracle, with no draw and no change of state. -/
def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Readers fun (Φ : Face (signer ρ W)) _ _ => ∀ (D : Type) (τ : Tell ρ W D) x k least weak o,
  ∃ (z : Φ.Z) (m : Φ.V z → Φ.Rep o), ∀ s, (game τ x Φ k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)

section
variable (m : Notion W.identity) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (y : Choice) (weak : Bool) {w : Encoding.Wire (setting ρ W)}
/-- The right side with reasons on typed points: that of the game that shows secrets, at the adversary that explain makes
and at gains that count the calls of explain too. -/
def onTyped (A : Player (typed (signer ρ W)) (Option Why) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  Shown.onTyped m U dl y weak (explain (fun z => call z) A) (v.under id (own W 1 N)) N
/-- The same on the face bytes. -/
def onBytes {whole : Bool} (A : Player (bytes (code w) whole) (Option Why) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  Shown.onBytes m U dl y weak (explain (code w).text A) (v.under id (own W 1 N)) N
/-- The same on both hashes, where a point takes up to 30 calls. -/
def onBoth (A : Player (both (code w)) (Option Why) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  Shown.onBoth m U dl y weak (explain (readBoth (code w)) A) (v.under id (own W 30 N)) N
/-- The same on both hashes, as a sum over the honest parties. -/
def onFewest (A : Player (both (code w)) (Option Why) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  Shown.onFewest m U dl y weak (explain (readBoth (code w)) A) (v.under id (own W 30 N)) N
/-- The same on whole streams of both hashes. -/
def onFull (A : Player (Shake.full (code w)) (Option Why) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  Shown.onFull m U dl y weak (explain (Shake.text (code w)) A) (v.under id (own W 30 N)) N
end
/-- The bounds of Shown.Each, for the game with reasons. -/
def Each (P : Premise) : Prop :=
  EachMasked fun ρ W U dl y => ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) weak (v : Gains) N, m.Ok → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance (reasons W) x (typed _) k False weak A ≤ onTyped m U dl y weak A v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (reasons W) x (bytes (code w) whole) k False weak A ≤ onBytes m U dl y weak A v N) ∧
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (reasons W) x (both (code w)) k False weak A ≤ onBoth m U dl y weak A v N ∧
      chance (reasons W) x (both (code w)) k True weak A ≤ onFewest m U dl y weak A v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (reasons W) x (Shake.full (code w)) k False weak A ≤ onFull m U dl y weak A v N
/-- The win with the count qH of the adversary's oracle calls, on both hashes. -/
def Printed : Prop := EachMasked fun ρ W U dl y => ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) weak N, m.Ok → x.Ok ρ → k.Under W →
  ∀ w, Wired w → ∀ A d, Sends Sum.isLeft A N →
  printed (reasons W) x (both (code w)) k True weak A ≤ onFewest m U dl y weak (capped k d A) (Gains.counted k.qH) N

section
open Rime Rime.Model.Closed
variable {w : Encoding.Wire (setting ρ W)}
/-- The adversary of the inner game, in the world that counts the runs of the party h. -/
def innerAt (h : Fin ρ.n) (A : Player (both (code w)) (Option Why) (Output ρ W)) : Inner ρ (counting W h) :=
  Shown.fromBoth (moved h (explain (readBoth (code w)) A))
/-- The adversary of the inner game, in the world itself. -/
def direct (A : Player (both (code w)) (Option Why) (Output ρ W)) : Inner ρ W := Shown.fromBoth (explain (readBoth (code w)) A)
/-- The numbers a cover the advantages of the named reductions around B, with the identity keys under the notion m. -/
def Covers (m : Notion W.identity) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (weak : Bool) (B : Inner ρ W) (ε : ℝ) (a : Advantages) : Prop :=
  match m with | .named => Closed.Covers U dl weak B ε a | .hedged _ d => Identity.Covers d U dl weak B ε a
/-- What the step to the hedged notion adds to the side of a party. It is 0 with named rnd. -/
def added (m : Notion W.identity) (N : ℕ) (ε : ℝ) : ℝ := match m with | .named => 0 | .hedged δ _ => Identity.added ρ W N δ ε
/-- The bound with numbers, for classical adversaries on both hashes. The first part has Q_g bound the runs of some honest
party, and the second those of the party h. -/
def Closed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Capped W →
  ∀ (m : Notion W.identity) (x : Tests) (k : Model.Counts) weak q N w (A : Player (both (code w)) (Option Why) (Output ρ W)), m.Ok → x.Ok ρ →
    k.Under W → Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) m U dl weak (innerAt h A) ε (a h)) →
      chance (reasons W) x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W weak ε (a h) + added m N ε)) ∧
    ∀ a, Covers m U dl weak (direct A) ε a → chance (reasons W) x _ k False weak A ≤ Closed.side ρ W weak ε a + added m N ε
end
/-- All claims of this file. -/
def Claims : Prop := Shown.Claims ∧ Follows ∧ Costs ∧ Lifts ∧ Forgets ∧ Host ∧ Three Each ∧ Printed ∧ Closed
end Rime.Reasons
