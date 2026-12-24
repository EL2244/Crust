import MoulinCores.Statement.Engine.Keyed
import MoulinCores.Statement.Engine.SpecifiedFirst

/-! # Serac on keys: the first kind

The game of `Engine/SpecifiedFirst`, where deposits and the steps after the message read keys after sections 4 and 6 of specs/serac.md, with the
differences below and in `Engine/Keyed`. Pads and hand pads come from layer keys, also toward corrupt parties. The keys of an answer come from the signer's own key. Blinds, screens and factors are sums of
pieces in the streams of the pool, which a party reads at its pass. Nobody names points for them.

**Model.** As for the second kind, one value of `pad` joins the streams of one round or of one deposit, `digest` is a fixed function that stands for the
chain of digests (`vw'` for an answer), and wraps and locks keep the labels of `Wire/First`. The bound pays for equal values on two titles under
which honest signers have sent. Since wraps and locks keep the view as their label, collisions with views that only the adversary hashes and calls that
hold a later digest are not priced. An own key is uniform, where the specification hashes 32 fresh bytes. It is drawn when the party derives its layer
keys, and it serves the keys of an answer alone. The specification also hashes it into the seed of the noise, which is not covered. The key, the tag keys and each `σ_v` still come from an ideal dealer. Deposits keep the form of `Wire/First`, with 256 places for `Γ` and 64
for the cells. -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open SeedEngine.Specified (Dealing goal Counted Top)
open SeedEngine.Setup.Setting (Hedging freshOpens freshSimulator)
open MoulinCores.Wire (Rings Tested)
open MoulinCores.Wire.First (Label Lot Twin Tag Named Products With look cover joined tagOf tagKey twinWeight testing)
open Frame.Supply (Port Post Wired moves quiet)
namespace Keyed
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C')
  {B α : Type} {RB : B → Type}

section Own
variable {R : Rings p} {D : Type}
/-- The use of a pad among signers. -/
inductive Use | top | stage (s : ℕ) | open | answer
variable (p D) in
/-- What a key is asked for: the pad of a pair in a round, the hand pad from a helper toward a signer, or the two keys of an answer. A hand pad names the last
digests of the pool and of a batch of nonces, and the kind and index of the item. Pads read the crew. -/
inductive Pad
  | round (a : Sym2 p.Party) (u : Use) (c : p.Crew) (d : D) | hand (helper signer : p.Party) (c : p.Crew) (pool batch : Option D) (y : Lot)
  | own (j : p.Party) (d : D)
variable (R) in
abbrev Pad.Val : Pad p D → Type
  | round _ .top .. => Place × Fin R.digits → R.Digit | round _ (.stage _) .. => Vec 6 Fq × Fp × (p.Party → Tag R) | round _ .open .. => Twin R
  | round _ .answer .. => (p.Party → R.Λ .mask) × (p.Party → R.Λ .pass) × Vec 5 Fq | hand _ _ _ _ _ y => y.Msg R | own .. => Twin R
instance : (z : Pad p D) → Fintype (z.Val R)
  | .round _ .top .. | .round _ (.stage _) .. | .round _ .open .. | .round _ .answer .. | .hand _ _ _ _ _ (.pool _) | .hand _ _ _ _ _ (.kit _)
  | .hand _ _ _ _ _ (.nonce _) | .own .. => inferInstance
instance : (z : Pad p D) → Nonempty (z.Val R)
  | .round _ .top .. | .round _ (.stage _) .. | .round _ .open .. | .round _ .answer .. | .hand .. | .own .. => ⟨0⟩
/-- The key that is asked: the layer key of a pair, or an own key. -/
def Pad.key : Pad p D → Sym2 p.Party ⊕ p.Party | round a .. => .inl a | hand j l .. => .inl s(j, l) | own j _ => .inr j
/-- The layer keys of two honest holders, and the own keys of honest holders. -/
def hidden (C : Finset p.Party) : Finset (Sym2 p.Party ⊕ p.Party) := (quiet C).disjSum Cᶜ
variable (R D) in
/-- A view as a digest reads it, as for the second kind. -/
abbrev Title := Option D × Option D × Label R
/-- The title of a label, for a signer that holds the last digests `g` of its batches. -/
def title (g : ℕ → Option D) : Label R → Title R D
  | .top a m => (g a.1, none, .top (0, a.2) m)
  | .stage a s v => (g a.1, if s = p.last then g v.kit.1 else none, .stage (0, a.2) s { v with kit := (0, v.kit.2) })
  | .open a v => (g a.1, g v.kit.1, .open (0, a.2) { v with kit := (0, v.kit.2) })
  | .answer a v e => (g a.1, g v.kit.1, .answer (0, a.2) { v with kit := (0, v.kit.2) } e)
/-- The pad of a pair for a label with the crew `c` and the digest `d`, from a function `f` on pads. -/
def padFor.{u} {m : Type → Type u} (f : (z : Pad p D) → m (z.Val R)) (a : Sym2 p.Party) (c : p.Crew) (d : D) : (l : Label R) → m l.Msg
  | .top .. => f (.round a .top c d) | .stage _ s _ => f (.round a (.stage s) c d) | .open .. => f (.round a .open c d) | .answer .. => f (.round a .answer c d)
/-- The hand pad from `j` toward `l` for a lot of the pool `n` with the crew `c`, for a party that holds the last digests `g`. -/
def handFor.{u} {m : Type → Type u} (f : (z : Pad p D) → m (z.Val R)) (j l : p.Party) (c : p.Crew) (g : ℕ → Option D) (n : ℕ) : (y : Lot) → m (y.Msg R)
  | .pool _ => f (.hand j l c (g n) none (.pool 0)) | .kit κ => f (.hand j l c (g n) none (.kit (0, κ.2)))
  | .nonce ν => f (.hand j l c (g n) (g ν.1) (.nonce (0, ν.2)))
/-- The points of one party on the blinds in each slot, on the screens of a kit and on its factors. -/
structure Held (R : Rings p) where (blind : R.Slot → Twin R) (screen : Twin R) (factor : p.Party → Twin R)
/-- The points of `j`, from the pieces `P` of the blinds, screens and factors. -/
def held (P : Sets p.Party p.f → Twin R × Twin R × (p.Party → Twin R)) (j : p.Party) : Held R :=
  let at' (a : R.Slot) (g : Sets p.Party p.f → Twin R) : Twin R :=
    ((R.pts .mask).point (R.slot .mask a) (fun U => (g U).1) j, (R.pts .pass).point (R.slot .pass a) (fun U => (g U).2) j)
  ⟨fun a => at' a fun U => (P U).1, at' default fun U => (P U).2.1, fun i => at' default fun U => (P U).2.2 i⟩
/-- The weighted products of `j` among the panel `O`. -/
def products (O : Finset p.Party) (holds : R.Holds) (b : Held R) (x : R.Values) (j : p.Party) : Products R :=
  let blind (a : R.Slot) := twinWeight O j a * b.blind a
  { outputs := holds.zip x fun t h x => match t, h, x with | .mask, h, x => (blind h.1).1 * x | .pass, h, x => (blind h.1).2 * x | _, _, _ => 0
    one := blind default, screened i := twinWeight O j default * b.factor i * b.screen }
/-- The part of a term that holds the hand pads. -/
def handed (hand : Products R) : (l : Label R) → l.Msg
  | .open _ v => -hand.weigh v | .answer .. => (fun i => -(hand.screened i).1, fun i => -(hand.screened i).2, 0) | _ => 0
/-- The term of `j` among the senders `O` with no hand pad, as `ownTerm` on the points `b`. Here `σ i k` are its weighted points of the values `σ_i`. -/
def term (c : p.Crew) (holds : R.Holds) (b : Held R) (σ : Finset p.Party → p.Party → Fin 256 → R.Λ .low) (x : R.Values) (ζ : p.Party → Tag R) (y : Vec 5 Fq)
    (ξ : Twin R) (j : p.Party) : (l : Label R) → Finset p.Party → l.Msg := fun l O =>
  let L (t : Tested) (a : R.Slot) := (R.pts t).weight (R.slot t a) O j
  let mine := holds.zip x fun t h x => L t h.1 * x; let own := products (panel c) holds b x j
  match l with
  | .top .. => fun e => R.prTop (mine.top e)
  | .stage _ _ v => (fun i => R.prLow (mine.low v.chal i), R.prMask (mine.masked v.chal), fun i =>
      (L .low default * (ζ i).1 + ∑ k, v.chal k * σ O i k, L .top default * (ζ i).2))
  | .open _ v => own.weigh v - twinWeight O j default * b.screen
  | .answer _ v e =>
    let toward (i : p.Party) : Twin R := e * twinWeight O j default * b.factor i + own.screened i + if i = j then ξ else 0
    (fun i => (toward i).1, fun i => (toward i).2, y + mine.shift v.chal)
/-- The message of `j` under `l`, on a nonce `ν`, before it keeps its own entry. It gets its pad with `i` from `pad i`, the hand pads of helper `i` from `hand i` and
its keys from `keys`. Only Open and Answer read hand pads, and only Answer reads keys. -/
def send {Q : Type} {A : Q → Type} (c : p.Crew) (t : Twin R → (l : Label R) → Finset p.Party → l.Msg) (ν : Name) (j : p.Party) (l : Label R)
    (pad : p.Party → With (R := R) Q A l.Msg) (hand : p.Party → (y : Lot) → With (R := R) Q A (y.Msg R)) (keys : With (R := R) Q A (Twin R)) :
    With (R := R) Q A l.Msg := do
  let from' (y : Lot) : With (R := R) Q A (y.Msg R) := (fun h => ∑ i, h i) <$> each p.N fun i => if i ∈ panel c \ p.signers c then hand i y else pure 0
  let h : l.Msg ← if l matches .top .. | .stage .. then pure 0 else do
    pure (handed (joined (← from' (.pool l.kit.1)) (← from' (.kit l.kit)) (← from' (.nonce ν))) l)
  let ξ : Twin R ← match l with | .answer .. => keys | _ => pure 0
  let pads ← each p.N fun i => if i = j then pure 0 else pad i
  cover c ξ j l (l.gather c j fun O => t ξ l O + h + ∑ i ∈ O.erase j, signed j i (pads i))
/-- What the pads and hand pads with corrupt parties add to a message. -/
def known (C : Finset p.Party) (c : p.Crew) (ν : Name) (j : p.Party) (l : Label R) (pad : p.Party → l.Msg) (hand : p.Party → (y : Lot) → y.Msg R) : l.Msg :=
  let from' (y : Lot) := ∑ i ∈ (panel c \ p.signers c) ∩ C, hand i y
  l.gather c j fun O => handed (joined (from' (.pool l.kit.1)) (from' (.kit l.kit)) (from' (.nonce ν))) l + ∑ i ∈ O.erase j ∩ C, signed j i (pad i)
end Own

/-- Layer keys, the function under layer keys and own keys, and the digest. -/
structure Later extends K.Layer where
  pad : Key → (z : Pad p F.Dg) → z.Val F.rings
  digest : Title F.rings F.Dg → F.Dg
variable {K} (L : Later K)

/-! ## The game -/
/-- The answers to the calls of honest code: those of the ports, and a value under a key. -/
abbrev Later.Ans (RB : B → Type) : K.Port B ⊕ L.Key × Pad p F.Dg → Type := Two (Port.Ans RB) fun z => z.2.Val F.rings
variable (B RB) in
abbrev Code := First.Code F (K.Port B ⊕ L.Key × Pad p F.Dg) (L.Ans RB)
def outside (x : Prog (K.Port B) (Port.Ans RB) α) : Code B RB L α := port (x.via fun c => call (R := L.Ans RB) (.inl c))
def under (k : L.Key) (z : Pad p F.Dg) : Code B RB L (z.Val F.rings) := port (call (R := L.Ans RB) (.inr (k, z)))
/-- The pieces of the blinds of a pool, and of the screens and factors of its kit with the index `i`. -/
def ofKit (x : F.Pool) (i : ℕ) : Twin F.rings × Twin F.rings × (p.Party → Twin F.rings) := (x.1, if h : i < F.most then x.2 ⟨i, h⟩ else 0)
/-- The memory of `Engine/First/Game`, the layer keys with the own key, the pieces that a party has read at its pass of a batch, and the titles. -/
structure Home extends First.Home F C C' where
  keys : p.Party → Option ((p.Party → L.Key) × L.Key) := fun _ => none
  pool : p.Party → ℕ → Sets p.Party p.f → Option F.Pool := fun _ _ _ => none
  log : List (Title F.rings F.Dg) := []
namespace Home
variable {L} (s : Home L)
/-- The points of `j` for the kit `κ`. -/
def points (j : p.Party) (κ : Name) : Held F.rings := held (fun U => (s.pool j κ.1 U).elim 0 (ofKit · κ.2)) j
/-- The message of signer `j` under a label, and the memory with its title. -/
def send (key : Key) (r : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) : Code B RB L (l.Msg × Home L) := do
  let a := l.attempt; let ν := r.nonce a.2; let κ := l.kit; let c := (desk s.base.toFront s.more).crew r l
  let g (n : ℕ) := (s.base.results j n).map (·.digest); let d := L.digest (title g l); let k := (s.keys j).getD (Classical.arbitrary _)
  let T := tagKey C'.1 s.more.key.tagKey (← look .tagKeys)
  let σ (O : Finset p.Party) (i : p.Party) (n : Fin 256) := let h := s.more.key.sigma i n
    F.F.pts.weight (F.F.slot h.1) O j * F.rings.pointOf C'.1 j .low h (-16 * (tagOf (T i) 0 (scale (n := 6) (Pi.single n 1) fun x => F.embQ (key.2.2 x))).1)
  let m ← Keyed.send panel c (fun ξ => term panel c (s.base.slots r a κ) (s.points j κ) σ (s.base.points key j a ν κ) (s.masks j a) (s.base.noise a j) ξ j) ν j l
    (fun i => padFor (m := Code B RB L) (under L (k.1 i)) s(j, i) c d l) (fun i => handFor (m := Code B RB L) (under L (k.1 i)) i j c g κ.1)
    (under L k.2 (.own j d))
  pure (m, { s with log := title g l :: s.log })
end Home
/-- The signer that sends on a call. -/
def sender : MoulinCores.Call p → Option p.Party | .act _ (.top _ j _) | .act _ (.open _ j _) | .act _ (.release _ j) => some j | _ => none
variable (K B RB) in
/-- The moves of `Engine/First/Game`, whose named points at passes and deposits are not read, and one more: a party derives its layer keys and draws its own key. -/
abbrev Caller := Prog (Bytes ⊕ Turn F (K.Post B) ⊕ p.Party)
  (Two (fun _ => Out) (Two (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB) fun _ => Prop))
variable (ν : Vec 5 Short → PMF Pair) (N : Counts)
/-- A move of `Engine/First/Game`, where the adversary's reads under the label of layer keys are refused. -/
def plain (key : Key) (x : Turn F (K.Post B)) (s : Home L) : Code B RB L (x.Reply (F.Dg × (p.Party → F.Mac)) (fun z => z.port.Ans RB) × Home L) :=
  (fun r => (r.1, { s with toHome := r.2 })) <$> (First.turn panel N ν { Supplied.ports K B RB with toPorts := K.barring B RB {L.label} } key x s.toHome).via fun
    | .inl (.inl c) => outside L (call c) | .inl (.inr z) => outer (.inr z) | .inr z => look z
/-- One move under a key. A party deposits and sends after the message only if it holds its keys. -/
def turn (key : Key) : (x : Turn F (K.Post B) ⊕ p.Party) → Home L →
    Code B RB L (Two (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB) (fun _ => Prop) x × Home L)
  | .inr j, s => if s.keys j = none then do
      let k ← outside L (L.derive j); let own ← sample (unif L.Key)
      pure (k ≠ none, { s with keys := update s.keys j (k.map (·, own)) })
    else pure (True, s)
  | .inl (.collect j m _), s => do
    let (ok, s') : Prop × Home L ← plain panel L ν N key (.collect j m fun _ => {}) s
    let n := ((s.more.helping s.base.toFront j m).or (s.base.runs j m)).getD 0
    if ok then
      let x : Option (Sets p.Party p.f → Option F.Pool) ← outside L (K.run (.peek j m true))
      pure (ok, { s' with pool := update s'.pool j (update (s'.pool j) n (x.getD fun _ => none)) })
    else pure (ok, s')
  | .inl (.deposit j y _), s => if h : s.keys j ≠ none ∧ ∃ c, Deposits panel C s.base.toFront s.more j y c then do
      let c := h.2.choose; let (n, κ) := lot (desk s.base.toFront s.more) y; let k := (s.keys j).getD (Classical.arbitrary _)
      let pads ← each p.N fun l => if l ∈ p.signers c then
        handFor (m := Code B RB L) (under L (k.1 l)) j l c (fun n => (s.helped j n).map (·.digest)) κ.1 y else pure 0
      pure (some ((products (panel c) (s.base.slots ⟨.kits, c, 0, 0, fun _ _ => none⟩ 0 κ) (s.points j κ)
        (Frame.Home.points { s.base with results := s.helped } key j 0 n κ) j).part y + ∑ l, pads l),
        { s with more := { s.more with deposited := insert (j, y) s.more.deposited } })
    else pure (none, s)
  | .inl (.answer a j e), s => match s.base.desk.book.releases a j, s.base.desk.book.requests[a.1]? with
    | some v, some r => if (a, j) ∈ s.more.answered then pure (none, s) else
      (fun m => (some m.1, { m.2 with more := { s.more with answered := insert (a, j) s.more.answered } })) <$> s.send panel key r j (.answer a v e)
    | _, _ => pure (none, s)
  | .inl (.late x reply), s => let W := desk s.base.toFront s.more
    if Frame.Late x ∧ W.Admits N x ∧ ∀ j, sender x = some j → s.keys j ≠ none then do
      let (r, Bk) ← (Book.step C N x W.book).via fun | .inl z => outer (.inr z) | .inr z => pure z.refuse
      let (W', sends) := W.note (fun _ => {}) 0 Bk x r
      let s := { s with base := { s.base with desk := { s.base.desk with book := Bk, tested := W'.tested } } }
      match sends.bind (fun m => (Bk.requests[m.2.attempt.1]?).map (m, ·)), testing Bk x r with
      | some ((j, l), req), _ => do
        let (m, s) ← s.send panel key req j l
        let kept := match l, m with | .stage a .., m => update s.kept a (update (s.kept a) j (m.2.2 j)) | _, _ => s.kept
        pure ((r, some ⟨l, l.shown j m⟩, False), { s with kept })
      | none, some (a, j, v) => do
        let T := tagKey C'.1 s.more.key.tagKey (← look .tagKeys) j; let e := s.shown j a.1
        let ok := reply + s.kept a j + replies e a.2 j = tagOf T (fun y => F.rings.upTop (F.rings.digitsOf (s.base.lead j a) v.top y))
          fun i => F.embQ (v.low i - moved e a.2 i)
        pure ((r, none, ok), { s with more := { s.more with checked := if ok then insert (a, j) s.more.checked else s.more.checked } })
      | none, none => pure ((r, none, False), s)
    else pure ((MoulinCores.Wire.Call.refuse x, none, False), s)
  | .inl x, s => plain panel L ν N key x s
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y)
/-- The run. It tells whether the adversary has forged, and lists the titles. -/
def run (P : Y → Caller K B RB (Bytes × Sig)) : Prog (K.Port B ⊕ L.Key × Pad p F.Dg) (L.Ans RB) (Prop × List (Title F.rings F.Dg)) :=
  aside (fun _ => unif Out) <| aside MoulinCores.Wire.First.Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (show' key.2.1)
    let ((msg, σ), s) ← (P w).serve (σ := Home L) (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel L ν N key x s) {}
    pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk msg σ) ∧ s.base.desk.book.key ≠ none ∧ msg ∉ s.base.desk.book.signed, s.log)
/-- **The game,** with all values from their keys. -/
def game (P : Y → Caller K B RB (Bytes × Sig)) : Prog (K.Port B) (Port.Ans RB) Prop :=
  Prod.fst <$> (run panel L ν N show' P).via fun | .inl c => call c | .inr z => pure (L.pad z.1 z.2)

/-! ## Solvers and finders -/
variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB)
/-- The run in the ideal world, with a result `out`. A value under a hidden key is a call. -/
def bare (out : Prop × List (Title F.rings F.Dg) → Prop) (P : Y → Caller K B RB (Bytes × Sig)) :
    Prog ((F.setting C C').Both ⊕ Pad p F.Dg) (Two (Both.Ans _) (Pad.Val F.rings)) Prop :=
  out <$> K.exposed X opens Z ((run panel L ν N show' P).via fun
    | .inl c => call (R := Two (Port.Ans RB) (Pad.Val F.rings)) (.inl c)
    | .inr z => if z.2.key ∈ hidden C then call (R := Two (Port.Ans RB) (Pad.Val F.rings)) (.inr z.2) else pure (L.pad z.1 z.2))
/-- What deposits and the steps after the message cost beside the error of set-up and engine, which holds the reads of layer keys: one PRF term for each pair of honest holders and for each honest holder, and the chance of two titles with one digest when
these values are random. A solver runs the functionality itself. -/
def error (P : Y → Caller K B RB (Bytes × Sig)) : ℝ :=
  ∑ a ∈ hidden C, SeedEngine.Keyed.prf (func X.profile X.matching) L.pad
      (SeedEngine.Keyed.toKey L.pad Pad.key ∅ (hidden C) a (bare panel X L ν N show' opens Z Prod.fst P)) +
    (func X.profile X.matching).Pr (aside (fun z : Pad p F.Dg => unif (z.Val F.rings))
      (bare panel X L ν N show' opens Z (fun o => ∃ t ∈ o.2, ∃ t' ∈ o.2, t ≠ t' ∧ L.digest t = L.digest t') P))

/-! ## The adversary of the functionality -/
variable (F C C') in
/-- What it notes beside `Track`: the requests and passes of helpers, who holds keys, the view of each Open, and what known pads add to a kept entry. -/
structure Notes extends F.Track C C' where
  more : More F := {}
  keyed : Set p.Party := ∅
  opened : Name → p.Party → View := fun _ _ => { msg := [] }
  kept : Name → p.Party → Tag F.rings := 0
namespace Notes
variable (t : Notes F C C')
/-- The points of `C⁺` on the blinds, screens and factors of batch `n`, from the known streams under its name. -/
def points (n i : ℕ) : Named F.rings := match t.orders[n]?, t.name n, t.known with
  | some o, some rid, some k =>
    let b := held fun U => if U = C' then 0 else ofKit (k (o.program' (X.layout o)) rid U).1.pool i
    { blind a l := (b l).blind a, screen l := (b l).screen, factor v l := (b l).factor v }
  | _, _, _ => {}
/-- What known pads add to the message of `j` under `l`, where `k i` gives the values under the layer key of `j` and `i`. -/
def added (k : p.Party → (z : Pad p F.Dg) → z.Val F.rings) (j : p.Party) (l : Label F.rings) : l.Msg :=
  t.desk.book.requests[l.attempt.1]?.elim 0 fun r => let c := (desk t.toFront t.more).crew r l
    known panel C c (r.nonce l.attempt.2) j l (fun i => padFor (m := Id) (k i) s(j, i) c (L.digest (title (t.digest j) l)) l)
      fun i => handFor (m := Id) (k i) i j c (t.digest j) l.kit.1
/-- The notes after `j` has sent under `l` with the known part `y`. -/
def sent (j : p.Party) : (l : Label F.rings) → l.Msg → Notes F C C'
  | .stage a .., y => { t with kept := update t.kept a (update (t.kept a) j (y.2.2 j)) }
  | .open a v, _ => { t with opened := update t.opened a (update (t.opened a) j v) }
  | _, _ => t
end Notes
/-- The adversary of the functionality. It runs `stack` as `Supplied.relayed` does. It names the points of blinds, screens and factors from the known streams,
adds the pads with corrupt parties to each message and deposit, and moves the reply of Check by the known part of the kept entry. -/
def through (P : Caller K B RB α) : RunPlayer F C C' α := do
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C'))))
  let w ← sample (K.lots Z)
  let down {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : K.Memory Z × Notes F C C') : RunPlayer F C C' (β × K.Memory Z × Notes F C C') :=
    (fun r => (r.1.1, r.1.2, { s.2 with toTrack := r.2 })) <$> (x.serve (K.stack X opens Z w) s.1).serve (fun c t => (fun a => (a, t.see c a)) <$>
      moves (fun j => ask (.inr (.draw j))) (fun j x => ask (.inr (.start j x))) (fun c => ask (.inr (.engine c))) c) s.2.toTrack
  let key (s : K.Memory Z) (j i : p.Party) := L.pad (L.cut (K.known Z w s (.inr (.inl s(j, i))) L.label))
  Prod.fst <$> P.serve (σ := K.Memory Z × Notes F C C') (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.inl (.hash z)), s => (·, s) <$> ask (.inr (.hash z))
    | .inr (.inl (.key d)), s => (·, s) <$> ask (.inr (.key d))
    | .inr (.inl (.fail j n)), s => (·, s) <$> ask (.inr (.fail j n))
    | .inr (.inl (.draw j)), s => down (call (R := Port.Ans RB) (.draw j)) s
    | .inr (.inl (.start j x)), s => (fun r => (r.1, r.2.1, if Option.isSome r.1 then { r.2.2 with more := s.2.more.start s.2.toFront j x } else r.2.2)) <$>
        down (K.run (.start j x 0)) s
    | .inr (.inl (.engine z)), s => down ((K.barring B RB {L.label}).pass z) s
    | .inr (.inr j), s => (fun r => (r.1 ≠ none, r.2.1, if r.1 = none then r.2.2 else { r.2.2 with keyed := insert j r.2.2.keyed })) <$> down (L.derive j) s
    | .inr (.inl (.collect j m _)), (s, t) => (fun ok : Prop => (ok, s, if ok then match t.more.helping t.toFront j m with
        | some n => { t with toTrack := t.take j m n, more := { t.more with taken := insert (j, n) t.more.taken } }
        | none => { t with toTrack := t.pass j m } else t)) <$> ask (.inr (.collect j m (t.points X ((t.runs j m).getD 0))))
    | .inr (.inl (.deposit j y _)), (s, t) => if j ∈ t.keyed then
        let pad (c : p.Crew) (l : p.Party) : y.Msg F.rings := handFor (m := Id) (key s j l) j l c (t.digest j) (lot (desk t.toFront t.more) y).2.1 y
        let more : y.Msg F.rings := t.desk.book.requests[y.batch]?.elim 0 fun r => ∑ l ∈ p.signers r.crew ∩ C, pad r.crew l
        (fun d : Option (y.Msg F.rings) => (d.map (· + more), s, t)) <$> ask (.inr (.deposit j y (t.points X y.batch)))
      else pure (none, s, t)
    | .inr (.inl (.answer a j e)), (s, t) => (fun m : Option (Label.answer a (t.opened a j) e).Msg =>
        (m.map (· + t.added panel L (key s j) j (.answer a (t.opened a j) e)), s, t)) <$> ask (.inr (.answer a j e))
    | .inr (.inl (.late x reply)), (s, t) => if ∀ j, sender x = some j → j ∈ t.keyed then do
        let (r, m, ok) : x.Reply × Option ((l : Label F.rings) × l.Msg) × Prop ←
          ask (.inr (.late x (reply + match x with | .act n (.tell i j ..) => t.kept (n, i) j | _ => 0)))
        match sender x, m with
        | some j, some ⟨l, m⟩ => let y := t.added panel L (key s j) j l; pure ((r, some ⟨l, m + l.shown j y⟩, ok), s, t.sent j l y)
        | _, m => pure ((r, m, ok), s, t)
      else pure ((MoulinCores.Wire.Call.refuse x, none, False), s, t)) (K.first Z w, {})
/-- The counts of `Supplied.Calls`, with `c` moves that derive keys. -/
structure Calls (P : Caller K B RB α) (h h' u m n b c : ℕ) : Prop where
  hash : P.Calls Sum.isLeft h
  late : P.Calls (fun | .inr (.inl (.hash _)) => true | _ => false) h'
  raw : P.Calls (fun | .inr (.inl (.engine z)) => z.hashes | _ => false) u
  moves : P.Calls (fun | .inl _ | .inr (.inl (.hash _)) | .inr (.inr _) => false | .inr (.inl (.engine z)) => z.steps | _ => true) m
  starts : P.Calls (fun | .inr (.inl (.start ..)) => true | .inr (.inl (.engine z)) => z.reads | _ => false) n
  names : Few (fun c (r : Two (fun _ => Out) (Two (Turn.Reply _ _) fun _ => Prop) c) => match c, r with
    | .inr (.inl (.start _ x)), some _ => some x | _, _ => none) b P ∅
  derives : P.Calls (fun | .inr (.inr _) => true | _ => false) c
/-- At most `q` messages and looks of the set-up in the class `o`. -/
def Sends (P : Caller K B RB α) (o : B ⊕ K.setup.Look → Bool) (q : ℕ) : Prop := P.Calls (fun | .inr (.inl (.engine z)) => z.sends o | _ => false) q
/-- The adversary of `game` around all translators. -/
def forging (P : Opened → Caller K B RB (Bytes × Sig)) : Adversary p (Bytes × Sig) := MoulinCores.Wire.First.translate panel C C'.1 N
  (MoulinCores.Wire.First.moving roundings (feigning fun w => translate panel N X (through panel X L opens Z (P w))))
end Keyed
open Keyed

/-- **From keys to ideal values.** In the ideal world the game on keys is won at most as often as the game of `Engine/First/Game` on the functionality, at the
written adversary, plus `error`. -/
def KeysToRuns : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (L : Later K) (N : Counts) (ν : Vec 5 Short → PMF Pair) (Y : Type) (show' : Vec 5 ℤ → PMF Y) (B : Type) (RB : B → Type) opens
  (Z : K.setup.Simulator B RB) (P : Y → Keyed.Caller K B RB (Bytes × Sig)) (k : ℕ) (ε : ℝ), Tagged panel X k → MoulinCores.Wire.First.Ok F.rings panel ε →
  (unif _).map L.cut = unif L.Key →
  goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (Keyed.game panel L ν N show' P)) ≤
    onRuns panel N ν X show' (fun w => Keyed.through panel X L opens Z (P w)) + error panel X L ν N show' opens Z P
/-- **The counts.** The reads of layer keys join the moves and the starts. A solver asks its challenge at most four times for each move, and all translators
call `H` and the game on messages as in `SpecifiedCalls`. The calls of a solver to the functionality and those of the run for a shared digest are not counted. -/
def KeyedCalls : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (L : Later K) (N : Counts) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (h h' u m n b c : ℕ),
  (∀ ν (Y : Type) (show' : Vec 5 ℤ → PMF Y) (P : Y → Keyed.Caller K B RB (Bytes × Sig)), (∀ w, Keyed.Calls (P w) h h' u m n b c) →
    let G := K.joint (Keyed.game panel L ν N show' P); let m₁ := m + c * p.N
    Counted G { hashes := 0, steps := m₁, salts := m₁, tests := m₁, names := b } u m₁ ∧
      G.Calls (Top.mark Specified.Streaming.Act.brings) (n + c * p.N) ∧
      (∀ o q, (∀ w, Keyed.Sends (P w) o q) → G.Calls (fun | .inl c => o c | _ => false) q) ∧
      ∀ a, (SeedEngine.Keyed.toKey L.pad Pad.key ∅ (hidden C) a (Keyed.bare panel X L ν N show' opens Z Prod.fst P)).Calls Sum.isRight (4 * m)) ∧
  ∀ (α : Type) (P : Keyed.Caller K B RB α), Keyed.Calls P h h' u m n b c →
    (translate panel N X (Keyed.through panel X L opens Z P)).Calls (h + 4 * m) h' (F.perMove * m)
/-- **The bound on keys, from the set-up on,** as for the second kind, with the term for messages of the first kind. -/
def OnKeys : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (L : Later K) (N : Counts) (d : Chains) (z : Specified.Sizes) (h h' u m n b c : ℕ) (ε a : ℝ), d.Serve p N → Tagged panel X z.k →
  K.Ok X z → MoulinCores.Wire.First.Ok F.rings panel ε → (unif _).map L.cut = unif L.Key →
  let m' := F.perMove * m; let m₁ := m + c * p.N; let n₁ := n + c * p.N
  let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a ((h' + 4 * m') * ε) (endTerm C N A (h + 4 * m + 4 * m') m')
  let counted (A : Adversary p (Bytes × Sig)) := ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 8 * m')
  (∀ (W : K.setup.Wiring) (D : Hedging W) (P : Opened → Keyed.Caller K (K.Wired D) (Wired.Ans K D) (Bytes × Sig)) (q q' : ℕ),
    (∀ w, Keyed.Calls (P w) h h' u m n b c ∧ Keyed.Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) q ∧
      Keyed.Sends (P w) (fun | .inl (.inr _) => true | _ => false) q') →
    let G := Keyed.game panel L d.draw N opened P; let A := Keyed.forging panel X L N (freshOpens D) (freshSimulator D) P
    K.onKem X D G ≤ K.kemError X z u m₁ n₁ b D G q q' + error panel X L d.draw N opened (freshOpens D) (freshSimulator D) P + ends A ∧ counted A) ∧
  ∀ (D : Dealing K.setup) (P : Opened → Keyed.Caller K D.Post Dealing.Post.Ans (Bytes × Sig)) (e q : ℕ),
    (∀ w, Keyed.Calls (P w) h h' u m n b c ∧ Keyed.Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
      Keyed.Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) q) →
    let G := Keyed.game panel L d.draw N opened P; let A := Keyed.forging panel X L N Dealing.Post.opens (Specified.dealtSimulator D) P
    K.onDeal X D G ≤ K.dealError X z u m₁ n₁ b D G e q + error panel X L d.draw N opened Dealing.Post.opens (Specified.dealtSimulator D) P + ends A ∧ counted A

end MoulinCores.Run.First
