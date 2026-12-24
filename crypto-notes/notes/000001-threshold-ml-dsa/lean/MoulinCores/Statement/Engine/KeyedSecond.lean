import MoulinCores.Statement.Engine.Keyed
import MoulinCores.Statement.Engine.SpecifiedSecond

/-! # Serac on keys: the second kind

The game of `Engine/SpecifiedSecond`, where the steps after the message read keys after section 6 of specs/serac.md, with the differences below and in
`Engine/Keyed`. A signer adds a pad with
each other sender, corrupt ones among them, under its layer keys. The keys and blinds of Release are sums of pieces, which a signer reads from its
seeds under the name of the view. Nobody names points for these. The adversary cannot read the labels of these steps under keys of honest parties.

**Model.** One value of `pad` joins the streams of one round (`stage` and `mask`, or `release-pad` and `response`), read as residues. Its PRF term holds the
chance that such a stream runs out. `digest` stands for the chain of digests `d`, and `name` for the name of a release. Both are fixed functions. The bound
pays for equal values on two titles under which honest signers have sent. Since weights, wraps and locks keep the view as their label, collisions with
views that only the adversary hashes and calls that hold a later digest are not priced, and weights are still refused until a pass. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open SeedEngine.Specified (Dealing goal Counted Top)
open SeedEngine.Setup.Setting (Hedging freshOpens freshSimulator)
open GyreHelped.Links (eachOf)
open MoulinCores.Wire (Label Tested Rings Last With look)
open Frame.Supply (Port Post Wired moves quiet)
namespace Keyed
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}

section Own
variable {R : Rings p} {D : Type}
/-- The use of a pad. -/
inductive Use | top | stage (s : ℕ) | release
variable (p D) in
/-- What a pad reads beside its key: the pair, the use, and in `D` the digest with the crew. -/
abbrev Pad := Sym2 p.Party × Use × D
variable (R) in
abbrev Pad.Val : Pad p D → Type
  | (_, .top, _) => Place × Fin R.digits → R.Digit | (_, .stage _, _) => Vec 6 Fq × Fp | (_, .release, _) => Last R
instance : (z : Pad p D) → Fintype (z.Val R) | (_, .top, _) | (_, .stage _, _) | (_, .release, _) => inferInstance
instance : (z : Pad p D) → Nonempty (z.Val R) | (_, .top, _) | (_, .stage _, _) | (_, .release, _) => ⟨0⟩
instance : Fintype R.Secrets := inferInstance
instance : AddCommGroup R.Secrets := inferInstance
variable (D) in
/-- A view as a digest reads it: the last digests of the batch of the attempt and of the pool of the kit, and the rest of the label. -/
abbrev Title := Option D × Option D × Label
variable (p) in
/-- The title of a label, for a signer that holds the last digests `g` of its batches. The kit enters with the last stage. -/
def title (g : ℕ → Option D) : Label → Title D
  | .top a m => (g a.1, none, .top (0, a.2) m)
  | .stage a s v => (g a.1, if s = p.last then g v.kit.1 else none, .stage (0, a.2) s { v with kit := (0, v.kit.2) })
  | .release a v => (g a.1, g v.kit.1, .release (0, a.2) { v with kit := (0, v.kit.2) })
/-- The pad of a pair for a label with the digest `d`, from a function `f` on pads. -/
def padFor.{u} {m : Type → Type u} (f : (z : Pad p D) → m (z.Val R)) (a : Sym2 p.Party) (d : D) : (l : Label) → m (l.Msg R)
  | .top .. => f (a, .top, d) | .stage _ s _ => f (a, .stage s, d) | .release .. => f (a, .release, d)
/-- The term of `j` among the senders `O`, on its points `x` and the pieces `P` of its seeds. A key runs over the sets without its keeper and lies in the first
slot. A blind runs over all sets, in each slot from the same pieces. -/
def term (c : p.Crew) (holds : R.Holds) (lead : High) (x : R.Values) (y : Vec 5 Fq) (P : Sets p.Party p.f → R.Secrets) (χ : R.Weights)
    (j : p.Party) : (l : Label) → Finset p.Party → l.Msg R := fun l O =>
  let W (t : Tested) (a : R.Slot) (O : Finset p.Party) := (R.pts t).weight (R.slot t a) O j
  let mine := holds.zip x fun t h x => W t h.1 O * x
  match l with
  | .top .. => fun e => R.prTop (mine.top e)
  | .stage _ _ v => (fun i => R.prLow (mine.low v.chal i), R.prMask (mine.masked v.chal))
  | .release _ v => (fun t n =>
      let S := p.signers c
      let blind (u : Tested) (a : R.Slot) := W u a S * (R.pts u).point (R.slot u a) (fun U => (P U u n).2) j
      W t default S * (R.pts t).point (R.slot t default) (without (R.keeper c n) fun U => (P U t n).1) j +
        R.wires χ lead v (holds.zip x fun u h x => blind u h.1 * x) (holds.zip 1 fun u h _ => blind u h.1) t,
      y + mine.shift v.chal)
/-- The message of `j` under the label `l`. It gets its pad with `i` from `pad i` and the pieces of a seed from `seed`. A keeper adds wrap and lock under the
sums of its pieces. -/
def send {Q : Type} {A : Q → Type} (c : p.Crew) (holds : R.Holds) (lead : High) (x : R.Values) (y : Vec 5 Fq) (j : p.Party) :
    (l : Label) → (p.Party → With (R := R) Q A (l.Msg R)) → (Sets p.Party p.f → With (R := R) Q A R.Secrets) → With (R := R) Q A (l.Msg R) :=
  let padded (l : Label) (pad : p.Party → With (R := R) Q A (l.Msg R)) (P χ) : With (R := R) Q A (l.Msg R) := do
    let pads ← each p.N fun i => if i = j then pure 0 else pad i
    pure (l.gather c j fun O => term c holds lead x y P χ j l O + ∑ i ∈ O.erase j, signed j i (pads i))
  fun
  | .release a v, pad, seed => do
    let P ← eachOf fun U : Sets p.Party p.f => if j ∈ U.1 then pure 0 else seed U
    let m ← padded (.release a v) pad P (← look (.hash (.weights a v)))
    if h : ∃ n, R.keeper c n = j then do
      let κ (u : Tested) := ∑ U : Sets p.Party p.f with j ∉ U.1, (P U u h.choose).1
      let wrap : Fin (p.f + 1) → R.Λ .pass ← look (.hash (MoulinCores.Wire.wrapAt a v j κ)); let lock : Vec 5 Fq ← look (.hash (.lock a v j κ))
      pure (update m.1 .pass (m.1 .pass + wrap), m.2 + lock)
    else pure m
  | l, pad, _ => padded l pad 0 (Classical.arbitrary _)
/-- The points of `C⁺` on keys and blinds, and the keys of keepers in `C⁺`, from the pieces `P` of known seeds. -/
def marks (c : p.Crew) (P : Sets p.Party p.f → R.Secrets) : R.Marks := fun t n =>
  let k := without (R.keeper c n) fun U => (P U t n).1
  (∑ U, k U, (default, (R.pts t).point (R.slot t default) k), fun a => (R.pts t).point (R.slot t a) fun U => (P U t n).2)
/-- The pads of `j` with the corrupt senders. -/
def known (C : Finset p.Party) (c : p.Crew) (j : p.Party) (l : Label) (pad : p.Party → l.Msg R) : l.Msg R :=
  l.gather c j fun O => ∑ i ∈ O.erase j ∩ C, signed j i (pad i)
end Own

/-- Layer keys, the labels of releases with the pieces that a seed gives there, the function for pads, and the two digests. -/
structure Later extends K.Layer where
  release : F.Dg ↪ K.streams.Other
  pieces : (d : F.Dg) → K.streams.long.Out (release d) → F.rings.Secrets
  pad : Key → (z : Pad p (F.Dg × p.Crew)) → z.Val F.rings
  (digest name : Title F.Dg → F.Dg)
variable {K} (L : Later K)
/-- A uniform stream gives a uniform layer key, and pieces within `δ` of uniform. -/
structure Later.Ok (δ : ℝ) : Prop where
  cut : (unif _).map L.cut = unif L.Key
  pieces : ∀ d, statDist ((unif _).map (L.pieces d)) (unif _) ≤ δ
/-- The labels of the steps after the message. -/
def Later.own : Set K.streams.Other := insert L.label (Set.range L.release)

/-! ## The game -/
/-- The answers to the calls of honest code: those of the ports, and a pad under a key. -/
abbrev Later.Ans (RB : B → Type) : K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew) → Type := Two (Port.Ans RB) fun z => z.2.Val F.rings
variable (B RB) in
abbrev Code := F.Code (K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew)) (L.Ans RB)
def outer (x : Prog (K.Port B) (Port.Ans RB) α) : Code B RB L α := Frame.port (x.via fun c => call (R := L.Ans RB) (.inl c))
/-- The memory of `Engine/Game`, the layer keys, and the titles under which a signer has sent. -/
structure Home extends F.Home C C' where
  keys : p.Party → Option (p.Party → L.Key) := fun _ => none
  log : List (Title F.Dg) := []
/-- The signer that sends on a call. -/
def sender : MoulinCores.Call p → Option p.Party | .act _ (.top _ j _) | .act _ (.open _ j _) | .act _ (.release _ j) => some j | _ => none
variable (K B RB) in
/-- The moves of `Engine/Game`, whose marks are not read, and one more: a party derives its layer keys. -/
abbrev Player := Prog (Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party)
  (Two (fun _ => Out) (Two (Frame.Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB) fun _ => Prop))
variable (ν : Vec 5 Short → PMF Pair) (N : Counts)
/-- One move under a key. A signer sends after the message only if it holds its layer keys. -/
def turn (key : Key) : (x : F.Turn (K.Post B) ⊕ p.Party) → Home L →
    Code B RB L (Two (Frame.Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB) (fun _ => Prop) x × Home L)
  | .inr j, s => if s.keys j = none then (fun k => (k ≠ none, { s with keys := update s.keys j k })) <$> outer L (L.derive j)
    else pure (True, s)
  | .inl (.late x _), s => if Frame.Late x ∧ s.desk.Admits N x ∧ ∀ j, sender x = some j → s.keys j ≠ none then do
      let (r, Bk) ← (Book.step C N x s.desk.book).via fun | .inl z => Frame.hashed z | .inr z => pure z.refuse
      let (W, sends) := s.desk.note (fun _ => default) (Frame.unmarked _) Bk x r
      let s := { s with desk := W }
      match sends.bind fun m => (Bk.requests[m.2.attempt.1]?).map (m, ·) with
      | some ((j, l), req) => do
        let a := l.attempt; let t := title p (fun n => (s.results j n).map (·.digest)) l; let k := (s.keys j).getD (Classical.arbitrary _)
        let m ← send req.crew (s.slots req a l.kit) (s.lead j a) (s.points key j a (req.nonce a.2) l.kit) (s.noise a j) j l
          (fun i => padFor (m := Code B RB L) (fun z => Frame.port (call (R := L.Ans RB) (.inr (k i, z)))) s(j, i) (L.digest t, req.crew) l)
          fun U => (·.elim 0 (L.pieces _)) <$> outer L (K.read j (.inl U) (L.release (L.name t)))
        pure ((r, some ⟨l, m⟩), { s with log := t :: s.log })
      | none => pure ((r, none), s)
    else pure ((MoulinCores.Wire.Call.refuse x, none), s)
  | .inl x, s => (fun r => (r.1, { s with toHome := r.2 })) <$> (Frame.turnWith ν N (K.barring B RB L.own) key x s.toHome).via fun
      | .inl (.inl c) => outer L (call c) | .inl (.inr z) => Frame.hashed z | .inr z => look z
/-- The run. It tells whether the adversary has forged, and lists the titles. -/
def run (P : Opened → Player K B RB (Bytes × Sig)) : Prog (K.Port B ⊕ L.Key × Pad p (F.Dg × p.Crew)) (L.Ans RB) (Prop × List (Title F.Dg)) :=
  aside (fun _ => unif Out) <| aside MoulinCores.Wire.Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
    let ((msg, σ), s) ← (P w).serve (σ := Home L) (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn L ν N key x s) {}
    pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed, s.log)
/-- **The game,** with all pads from their keys. -/
def game (P : Opened → Player K B RB (Bytes × Sig)) : Prog (K.Port B) (Port.Ans RB) Prop :=
  Prod.fst <$> (run L ν N P).via fun | .inl c => call c | .inr z => pure (L.pad z.1 z.2)

/-! ## Solvers and finders -/
variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB)
/-- The run in the ideal world, with a result `out`. A pad of two honest holders is a call. -/
def bare (out : Prop × List (Title F.Dg) → Prop) (P : Opened → Player K B RB (Bytes × Sig)) :
    Prog ((F.setting C C').Both ⊕ Pad p (F.Dg × p.Crew)) (Two (Both.Ans _) (Pad.Val F.rings)) Prop :=
  out <$> K.exposed X opens Z ((run L ν N P).via fun
    | .inl c => call (R := Two (Port.Ans RB) (Pad.Val F.rings)) (.inl c)
    | .inr z => if z.2.1 ∈ quiet C then call (R := Two (Port.Ans RB) (Pad.Val F.rings)) (.inr z.2) else pure (L.pad z.1 z.2))
/-- What the steps after the message cost beside the error of set-up and engine, which holds the reads of layer keys and of seeds: one PRF term for each pair of honest holders, the chance of two titles with one digest or name when these pads are random, and
`δ` for each of `r` calls of Release. A solver runs the functionality itself. The event reads `name` on all titles, though only a Release uses it. So `name` must be
extended to titles of Top and of stages with few collisions: one that is constant there meets the event with two Tops. -/
def error (P : Opened → Player K B RB (Bytes × Sig)) (r : ℕ) (δ : ℝ) : ℝ :=
  ∑ a ∈ quiet C, SeedEngine.Keyed.prf (func X.profile X.matching) L.pad (SeedEngine.Keyed.toKey L.pad (·.1) ∅ (quiet C) a (bare X L ν N opens Z Prod.fst P)) +
    (func X.profile X.matching).Pr (aside (fun z : Pad p (F.Dg × p.Crew) => unif (z.Val F.rings))
      (bare X L ν N opens Z (fun o => ∃ t ∈ o.2, ∃ t' ∈ o.2, t ≠ t' ∧ (L.digest t = L.digest t' ∨ L.name t = L.name t')) P)) + r * δ

/-! ## The adversary of the functionality -/
variable (F C C') in
/-- What it notes beside `Track`: who holds layer keys, and the stage and view of each signer. -/
structure Notes extends F.Track C C' where
  keyed : Set p.Party := ∅
  view : Name → p.Party → ℕ × View := fun _ _ => (0, { msg := [] })
/-- The notes after a step with the reply `r` and the message `m`. -/
def Notes.step (t : Notes F C C') : (x : MoulinCores.Call p) → x.Reply → Option Label → Notes F C C'
  | .act n (.open i j _), _, some (.stage _ s v) => { t with view := update t.view (n, i) (update (t.view (n, i)) j (s, v)) }
  | .act n (.tell i j ψ D), some _, _ => let (s, v) := t.view (n, i) j
    { t with view := update t.view (n, i) (update (t.view (n, i)) j (s, { v with low := fun l => if p.stage (p.slot l) = s then ψ l else v.low l, mask := D })) }
  | _, _, _ => t
/-- The adversary of the functionality. It runs `stack` as `Supply.through` does. It names the marks of a Release from the known seeds, and adds the pads with
corrupt senders to each message. -/
def through (P : Player K B RB α) : F.RunPlayer C C' α := do
  let ask := call (R := Two (fun _ => Out) (Frame.Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C'))))
  let w ← sample (K.lots Z)
  let down {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : K.Memory Z × Notes F C C') : F.RunPlayer C C' (β × K.Memory Z × Notes F C C') :=
    (fun r => (r.1.1, r.1.2, { s.2 with toTrack := r.2 })) <$> (x.serve (K.stack X opens Z w) s.1).serve (fun c t => (fun a => (a, t.see c a)) <$>
      moves (fun j => ask (.inr (.draw j))) (fun j x => ask (.inr (.start j x))) (fun c => ask (.inr (.engine c))) c) s.2.toTrack
  Prod.fst <$> P.serve (σ := K.Memory Z × Notes F C C') (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.inl (.hash z)), s => (·, s) <$> ask (.inr (.hash z))
    | .inr (.inl (.key a b)), s => (·, s) <$> ask (.inr (.key a b))
    | .inr (.inl (.fail j n)), s => (·, s) <$> ask (.inr (.fail j n))
    | .inr (.inl (.draw j)), s => down (call (R := Port.Ans RB) (.draw j)) s
    | .inr (.inl (.start j x)), s => down (K.run (.start j x 0)) s
    | .inr (.inl (.engine z)), s => down ((K.barring B RB L.own).pass z) s
    | .inr (.inl (.collect j m)), s => (fun ok : Prop => (ok, if ok then
        (s.1, { s.2 with toTrack := s.2.pass j m }) else s)) <$> ask (.inr (.collect j m))
    | .inr (.inr j), s => (fun r => (r.1 ≠ none, r.2.1, if r.1 = none then r.2.2 else { r.2.2 with keyed := insert j r.2.2.keyed })) <$> down (L.derive j) s
    | .inr (.inl (.late x _)), (s, t) => if ∀ j, sender x = some j → j ∈ t.keyed then do
        let named : F.rings.Marks := match x with
          | .act n (.release i j) => let d := L.name (title p (t.digest j) (.release (n, i) (t.view (n, i) j).2))
            t.orders[n]?.elim (Frame.unmarked _) fun o => marks o.crew fun U =>
              if U = C' then 0 else L.pieces d (K.known Z w s (.inl U) (L.release d))
          | _ => Frame.unmarked _
        let (r, m) : x.Reply × Option (MoulinCores.Wire.Message F.rings) ← ask (.inr (.late x named))
        let padded (j : p.Party) (m : MoulinCores.Wire.Message F.rings) : MoulinCores.Wire.Message F.rings :=
          ⟨m.1, m.2 + t.orders[m.1.attempt.1]?.elim 0 fun o => known C o.crew j m.1 fun i => padFor (m := Id)
            (L.pad (L.cut (K.known Z w s (.inr (.inl s(j, i))) L.label))) s(j, i) (L.digest (title p (t.digest j) m.1), o.crew) m.1⟩
        pure ((r, (sender x).bind fun j => m.map (padded j)), s, t.step x r (m.map (·.1)))
      else pure ((MoulinCores.Wire.Call.refuse x, none), s, t)) (K.first Z w, {})
/-- The counts of `Supply.Calls`, with `c` moves that derive layer keys, and `r` calls of Release among the `m` moves. -/
structure Calls (P : Player K B RB α) (h h' u m n b c r : ℕ) : Prop where
  hash : P.Calls Sum.isLeft h
  late : P.Calls (fun | .inr (.inl (.hash _)) => true | _ => false) h'
  raw : P.Calls (fun | .inr (.inl (.engine z)) => z.hashes | _ => false) u
  moves : P.Calls (fun | .inl _ | .inr (.inl (.hash _)) | .inr (.inr _) => false | .inr (.inl (.engine z)) => z.steps | _ => true) m
  starts : P.Calls (fun | .inr (.inl (.start ..)) => true | .inr (.inl (.engine z)) => z.reads | _ => false) n
  names : Few (fun c (r : Two (fun _ => Out) (Two (Frame.Turn.Reply _ _) fun _ => Prop) c) => match c, r with
    | .inr (.inl (.start _ x)), some _ => some x | _, _ => none) b P ∅
  derives : P.Calls (fun | .inr (.inr _) => true | _ => false) c
  releases : P.Calls (fun | .inr (.inl (.late (.act _ (.release ..)) _)) => true | _ => false) r
/-- At most `q` messages and looks of the set-up in the class `o`. -/
def Sends (P : Player K B RB α) (o : B ⊕ K.setup.Look → Bool) (q : ℕ) : Prop := P.Calls (fun | .inr (.inl (.engine z)) => z.sends o | _ => false) q
variable (p) in
/-- The reads of keys by honest signers: one for each holder in a derivation, and one for each seed in a Release. Each read counts as a move and as a new
label, though one read of a Release is under the hidden seed. At 17 of 25 a Release counts as `2^20` moves, so the caps of `ErrorsAtSize` allow fewer than `2^96` calls of
Release. With AES each of these labels costs the square of the longest stream. At an assumed length of `2^20` blocks for each of three parts, one
Release costs over `2^-68` and an attempt that 17 honest signers release `2^-63.3`, where section 6 of proofs/serac.md gives `2^-110`. The squares are then over
`2^-32` at `2^32` such attempts
and pass 1 at `2^64`, under the cap of `2^65`. At `2^19` blocks for each of three parts they pass 1 at `2^70` calls of Release, and the releases of
`2^65` such attempts stay under 1. So, beside the terms of solvers and the chance of a shared
digest, the bound is shown small at the caps only with no cipher. -/
def reads (c r : ℕ) : ℕ := c * p.N + r * p.N.choose p.f
/-- The adversary of `game` around all translators. -/
def forging (P : Opened → Player K B RB (Bytes × Sig)) : Adversary p (Bytes × Sig) :=
  MoulinCores.Wire.translate C C'.1 N (MoulinCores.Wire.moving roundings (feigning fun w => Frame.translate N X (through X L opens Z (P w))))
end Keyed
open Keyed

/-- **From keys to ideal pads.** In the ideal world the game on keys is won at most as often as the game of `Engine/Joined` on the functionality, at the written
adversary, plus `error`. -/
def KeysToRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (L : Later K)
  (N : Counts) (ν : Vec 5 Short → PMF Pair) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (P : Opened → Player K B RB (Bytes × Sig))
  (h h' u m n b c r : ℕ) (ε δ : ℝ), p.Ok → C ⊆ C'.1 → F.rings.Ok ε → L.Ok δ → (∀ w, Calls (P w) h h' u m n b c r) →
  goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (Keyed.game L ν N P)) ≤
    (func X.profile X.matching).Pr (Frame.playShown ν N (F.runPorts C C') fun w => through X L opens Z (P w)) + error X L ν N opens Z P r δ
/-- **The counts.** The reads of honest signers join the moves and the starts. A solver asks its challenge at most once for each move, and all translators call
`H` and the game on messages as in `SpecifiedCalls`. The calls of a solver to the functionality and those of the run for a shared digest are not counted. -/
def KeyedCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (L : Later K)
  (N : Counts) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (h h' u m n b c r : ℕ),
  (∀ ν (P : Opened → Player K B RB (Bytes × Sig)), (∀ w, Calls (P w) h h' u m n b c r) →
    let G := K.joint (Keyed.game L ν N P); let m₁ := m + reads p c r
    Counted G { hashes := 0, steps := m₁, salts := m₁, tests := m₁, names := b } u m₁ ∧
      G.Calls (Top.mark Specified.Streaming.Act.brings) (n + reads p c r) ∧
      (∀ o q, (∀ w, Sends (P w) o q) → G.Calls (fun | .inl c => o c | _ => false) q) ∧
      ∀ a, (SeedEngine.Keyed.toKey L.pad (·.1) ∅ (quiet C) a (Keyed.bare X L ν N opens Z Prod.fst P)).Calls Sum.isRight m) ∧
  ∀ (α : Type) (P : Player K B RB α), Calls P h h' u m n b c r → (Frame.translate N X (through X L opens Z P)).Calls (h + 4 * m) h' (F.perMove * m)
/-- **The bound on keys, from the set-up on.** On a KEM and on keys from a dealer, the chance of a forgery is at most the error of set-up and engine, the price
of the keys after the message, and `joinedBound` at the written forger. -/
def OnKeys : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (L : Later K) (N : Counts)
  (d : Chains) (z : Specified.Sizes) (h h' u m n b c r : ℕ) (ε δ a : ℝ), d.Serve p N → Joined X z.k → K.Ok X z → F.rings.Ok ε → L.Ok δ →
  let m' := F.perMove * m; let m₁ := m + reads p c r; let n₁ := n + reads p c r
  let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a ((h' + m') * ε) (endTerm C N A (h + 4 * m + 4 * m') (2 * m'))
  let counted (A : Adversary p (Bytes × Sig)) := ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 12 * m')
  (∀ (W : K.setup.Wiring) (D : Hedging W) (P : Opened → Player K (K.Wired D) (Wired.Ans K D) (Bytes × Sig)) (q q' : ℕ),
    (∀ w, Calls (P w) h h' u m n b c r ∧ Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) q ∧
      Sends (P w) (fun | .inl (.inr _) => true | _ => false) q') →
    let G := Keyed.game L d.draw N P; let A := forging X L N (freshOpens D) (freshSimulator D) P
    K.onKem X D G ≤ K.kemError X z u m₁ n₁ b D G q q' + error X L d.draw N (freshOpens D) (freshSimulator D) P r δ + ends A ∧ counted A) ∧
  ∀ (D : Dealing K.setup) (P : Opened → Player K D.Post Dealing.Post.Ans (Bytes × Sig)) (e q : ℕ),
    (∀ w, Calls (P w) h h' u m n b c r ∧ Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
      Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) q) →
    let G := Keyed.game L d.draw N P; let A := forging X L N Dealing.Post.opens (Specified.dealtSimulator D) P
    K.onDeal X D G ≤ K.dealError X z u m₁ n₁ b D G e q + error X L d.draw N Dealing.Post.opens (Specified.dealtSimulator D) P r δ + ends A ∧ counted A

end MoulinCores.Run
