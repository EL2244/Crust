import DealtWrap.Protocol.Statement
import SealedScalar.Proof.Hidden
import Common.Tools.Mean
/-! # A state of the simulator, and the states of the protocol that it stands for -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open SealedScalar (Moves)
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable (S : Setting)

/-- What stays fixed in a run: the hash, the seed with its matrix, the key and all points of its sharing. -/
structure Ctx where (H : Bytes → Out) (a₀ : Rho × Mat) (s : Pair) (points : Party S → Vec 5 Fq)
/-- The dealer's draw for an attempt: the masks, `ξ` and the digits. -/
abbrev Coins := (Vec 5 (Fin 576) × Vec 6 (Fin 18)) × Vec 5 (ZMod M) × Vec 6 (ZMod 16)
def Coins.masks (w : Coins) : Pair := (fun i => -288 + (w.1.1 i).val, fun i => -9 + (w.1.2 i).val)
def Coins.drawn (A : Mat) (w : Coins) : Drawn := .of A (Gyre.Online.maskSample A w.masks) w.2.1 w.2.2
abbrev Real := State S × Table S
/-- The simulator, the state of the game below it, and the draw of each settled attempt, which nobody reads. -/
abbrev Ideal := Sim S × form.State × (Slot S → Option Coins)
variable {S} (g : Ctx S)
abbrev Ctx.A := g.a₀.2
abbrev Ctx.t := image g.a₀.2 g.s
/-- What the proof uses of the fixed values. -/
structure Ctx.Good : Prop where
  valid : S.Valid
  short : size g.s.1 ≤ 4 ∧ size g.s.2 ≤ 4
  alone : S.loads → ¬ Second g.A g.s
  joins : ∀ members : Finset (Party S), #members = S.T → ∑ i ∈ members, weight members i • g.points i = modq g.s.1
/-- What Sign gives on a message and a draw. -/
def Ctx.signed (msg : Bytes) (w : Coins) : Shown × Option Sig :=
  let mu := muOf g.H g.a₀ g.t msg; let d := w.drawn g.A; let c := cOf g.H mu d.w1; let v := d.view .V g.s c
  if Passes .V g.A g.t c v then ((v, some w.masks.1), some (signature g.A g.t (ctOf g.H mu d.w1) c v w.masks.1)) else ((v, none), none)

/-! ## The two hosts -/
/-- The random oracle, with its table. -/
abbrev tab : (z : Oracle S) → Table S → PMF (z.Answer × Table S) := (Env.random Oracle.law).answer
/-- The game below the simulator, which notes its draw under the attempt `a`. -/
def low (a : Option (Slot S)) : (y : Empty ⊕ form.Ask) → form.State × (Slot S → Option Coins) →
    PMF (Two (fun _ => Unit) Form.Ask.Reply y × form.State × (Slot S → Option Coins))
  | .inl y, _ => y.elim
  | .inr (.sign k msg), (st, gh) => (unif Coins).map fun w =>
    let mu := muOf g.H g.a₀ g.t msg; let d := w.drawn g.A; let c := cOf g.H mu d.w1; let v := d.view k g.s c
    let r : Shown × Option Sig := if Passes k g.A g.t c v then
      ((v, some w.masks.1), some (signature g.A g.t (ctOf g.H mu d.w1) c v w.masks.1)) else ((v, none), none)
    (r.1, ⟨(msg, r.2) :: st.log, st.held⟩, a.elim gh fun a => update gh a (some w))
  | .inr (.spoil k), (st, gh) => (unif Coins).map fun w => let d := w.drawn g.A
    (early k (d.view k g.s 0), ⟨st.log, st.held ++ [some fun c : Fin 256 → ℤ => late k (d.view k g.s c)]⟩, a.elim gh fun a => update gh a (some w))
  | .inr (.name i c), (st, gh) => .pure ((st.held[i]?.join).map (· c), ⟨st.log, st.held.set i none⟩, gh)
def Call.slot : Call S → Option (Slot S) | .first _ r => some r.slot | _ => none
def realHost (x : Call S) : Real S → PMF (x.Reply × Real S) := under tab (answer g.H g.a₀ g.s g.points) x
def idealHost (x : Call S) : Ideal S → PMF (x.Reply × Ideal S) := under (low g x.slot) (simulate g.H g.a₀ g.t g.points) x
/-- A read on either side changes the table alone. -/
def realRead (z : Oracle S) (u : Real S) : PMF (z.Answer × Real S) := (tab z u.2).map fun r => (r.1, u.1, r.2)
def idealRead (z : Oracle S) (j : Ideal S) : PMF (z.Answer × Ideal S) :=
  (tab z j.1.table).map fun r => (r.1, { j.1 with table := r.2 }, j.2)

/-! ## Hidden values -/
variable (S)
/-- For a set: the sums of the free values, and each party's share. Some parts are not read. -/
abbrev SetHid := SetFree × (Party S → SetShare)
/-- For an attempt: `κ` and the draw, and each party's shares of `k_w` and `R`. -/
abbrev TryHid := (K × Coins) × (Party S → Bits × K)
abbrev Hid := (SetNo S → SetHid S) × (Slot S → TryHid S)
/-- All that fixes the shares of one set. -/
structure Ring where (G : Group S) (vector : Party S → Option (Vec 5 Fq)) (hs : SetHid S)
variable {S}
/-- A share of a set with the value `κ` in the place of `κ_S`. -/
def SetShare.withKey (σ : SetShare) (κ : Nine) : SetShare := ((σ.1.1, σ.1.2.1, σ.1.2.2.1, κ, σ.1.2.2.2.2), σ.2)
namespace Ring
variable (p : Ring S)
/-- A share with no part of `κ_S`. Its part of `r` follows from the message of step 1, and its part of the key is the simulator's. -/
def bare (i : Party S) : SetShare := let σ := p.hs.2 i
  ((σ.1.1, σ.1.2.1, p.G.point i - weight p.G.members i • g.points i, 0, σ.1.2.2.2.2), σ.2.1, p.G.key i, σ.2.2.2)
/-- The part of `κ_S` follows from the message of step 2 once that is sent. -/
def raw (i : Party S) : SetShare :=
  (p.bare g i).withKey ((p.vector i).elim (p.hs.2 i).1.2.2.2.1 fun D => p.G.check i - check g.A g.t D (p.bare g i))
/-- All shares but the star's, with the corrections. -/
def others : SetShare := p.G.outside + ∑ i ∈ (honest p.G.members).erase p.G.star, p.raw g i
/-- The true values, with `κ` as `κ_S`. -/
def totalAt (κ : Nine) : SetShare :=
  let f : SetFree := (p.hs.1.1, p.hs.1.2.1, p.G.D - 4 - modq g.s.1, κ, p.hs.1.2.2.2.2)
  (f, setValues p.G.holds g.A g.s f)
/-- `κ_S`. -/
def key : Nine := (p.vector p.G.star).elim p.hs.1.2.2.2.1 fun D =>
  p.G.check p.G.star + check g.A g.t D (p.others g) - check g.A g.t D (p.totalAt g 0)
def total : SetShare := p.totalAt g (p.key g)
def share (i : Party S) : SetShare := if i = p.G.star then p.total g - p.others g else p.raw g i
def real : Signers S := ⟨p.G.members, p.G.holds, (p.total g).1, p.G.dg, p.share g⟩
end Ring

variable (S) in
/-- All that fixes the shares of one stored attempt. -/
structure Spot where (ring : Ring S) (x : Stored S) (recs : Party S → Option (Record S)) (w : Coins) (ht : TryHid S)
namespace Spot
variable (p : Spot S)
/-- The share of `k_w` is the message of step 1 once that is sent. -/
def part (i : Party S) : Bits := if (p.recs i).isSome then p.x.key i else (p.ht.2 i).1
def kw : Bits := p.x.outside.1.1 + ∑ i ∈ honest p.ring.G.members, p.part i
def bare (i : Party S) : TryShare := ((p.part i, p.x.xi i), 0)
/-- The share of `R` follows from the lock once that is sent. -/
def mask (i : Party S) : K := match p.recs i with
  | some ⟨r, rq, .locked c psi⟩ => p.x.sent i - lock (p.ring.vector i) rq r.dg c psi (p.ring.raw g i) (p.bare i)
  | _ => (p.ht.2 i).2
def raw (i : Party S) : TryShare := ((p.part i, p.x.xi i), p.mask g i)
def others : TryShare := p.x.outside + ∑ i ∈ (honest p.ring.G.members).erase p.ring.G.star, p.raw g i
/-- The true values, with `κ` as the release key. -/
def totalAt (κ : K) : TryShare := ((p.kw, p.w.2.1), κ + onVec p.ring.hs.1.1 p.w.2.1 + onDig p.ring.hs.1.2.1 p.x.dg)
/-- `κ`. -/
def key : K := match p.recs p.ring.G.star with
  | some ⟨r, rq, .locked c psi⟩ => let D := p.ring.vector p.ring.G.star
    p.x.sent p.ring.G.star + lock D rq r.dg c psi (p.ring.others g) (p.others g) - lock D rq r.dg c psi (p.ring.total g) (p.totalAt 0)
  | _ => p.ht.1.1
def share (i : Party S) : TryShare := if i = p.ring.G.star then p.totalAt (p.key g) - p.others g else p.raw g i
def real : Entry S := ⟨p.share g, p.x.dg, p.w.masks.1, p.w.drawn g.A⟩
end Spot
/-- The texts of `w₁` and of `⌊V/16⌋`. -/
def Coins.textW (A : Mat) (w : Coins) : Text 1536 4 := .of 4 fun j => ((w.drawn A).w1 j).val
def Coins.textV (A : Mat) (w : Coins) : Text 1536 19 := .of 19 fun j => ((w.drawn A).V j).val / 16

namespace Ideal
variable (j : Ideal S) (h : Hid S)
def ring (n : SetNo S) : Option (Ring S) := (j.1.sets n).map fun G => ⟨G, j.1.log.vector n, h.1 n⟩
/-- The draw of an attempt is hidden until the attempt is settled. -/
def spot (a : Slot S) : Option (Spot S) := (j.ring h a.1).bind fun r => (j.1.stores a).map fun x =>
  ⟨r, x, j.1.log.records a, (j.2.2 a).getD (h.2 a).1.2, h.2 a⟩
/-- The values that the dealer has read from `G` at points that the simulator does not know, or has set. -/
def dealt : Table S
  | .padW a k => (j.spot h a).bind fun p => if k = p.kw then some (p.x.ctW - p.w.textW g.A) else none
  | .padV a k => (j.spot h a).bind fun p => if k = p.kw then some (p.x.ctV - p.w.textV g.A) else none
  | .dig a k ct d => (j.spot h a).bind fun p => if k = p.kw ∧ ct = p.x.ctW ∧ d = p.x.dgV then some p.x.dg else none
  | .stream a κ => (j.spot h a).bind fun p => if κ = p.key g then some p.w.masks.1 else none
  | .tag n κ => (j.ring h n).bind fun p => if ¬ p.G.holds ∧ κ = p.key g then some p.G.dg else none
  | _ => none
/-- The state of the protocol for the hidden values `h`. -/
def real : Real S := (⟨fun n => (j.ring h n).map (·.real g), fun a => (j.spot h a).map (·.real g), j.1.log⟩,
  fun z => (j.dealt g h z).or (j.1.table z))
def reals : PMF (Real S) := (unif (Hid S)).map (j.real g)
end Ideal

/-! ## The invariant -/
/-- The value of a table at a point whose answer is a digest of 64 bytes. -/
def Table.value (T : Table S) : Oracle S → Option Dig
  | .digV a ct => T (.digV a ct) | .dig a k ct d => T (.dig a k ct d) | .request r => T (.request r) | _ => none
/-- The points whose digests bind the adversary. The simulator sets none of them. -/
def Oracle.Binds : Oracle S → Prop | .digV .. | .request _ => True | _ => False
/-- The digests that a new value must miss. -/
def Sim.Taken (σ : Sim S) : Set Dig := {d | (∃ z, σ.table.value z = some d) ∨ ∃ a, ∃ x ∈ σ.stores a, x.dg = d}
/-- All honest members hold the true vector. -/
def Loaded (l : Log S) (n : SetNo S) (G : Group S) : Prop := ∀ i ∈ honest G.members, l.vector n i = some G.D
/-- All honest members have sent the lock on one view with the true `ψ`. -/
def Done (G : Group S) (x : Stored S) (recs : Party S → Option (Record S)) (r : Request S) (rq : Dig) (c : Fin 256 → ℤ) : Prop :=
  ∀ i ∈ honest G.members, recs i = some ⟨r, rq, .locked c x.psi⟩
/-- The facts on a set. -/
structure SetInv (σ : Sim S) (n : SetNo S) (G : Group S) : Prop where
  star : G.star ∈ honest G.members
  size : #G.members = S.T
  loads : G.holds ∨ S.loads
  sum : G.D = 4 + ∑ i ∈ honest G.members, G.point i + ∑ i ∈ G.members ∩ S.corrupt, weight G.members i • g.points i + G.outside.1.2.2.1
  set : ¬ G.holds → Loaded σ.log n G →
    σ.table (.tag n (∑ i ∈ honest G.members, G.check i + check g.A g.t G.D G.outside)) = some G.dg
  shut : ¬ G.holds → ¬ Loaded σ.log n G → ∀ κ, σ.table (.tag n κ) ≠ some G.dg
/-- The facts on a stored attempt. -/
structure TryInv (j : Ideal S) (a : Slot S) (G : Group S) (x : Stored S) : Prop where
  digV : j.1.table (.digV a x.ctV) = some x.dgV
  shut : ¬ j.1.log.All (honest G.members) a (fun _ => True) → ∀ k ct d, j.1.table (.dig a k ct d) ≠ some x.dg
  opened : j.1.log.All (honest G.members) a (fun _ => True) → ∃ w ∈ j.2.2 a,
    let kw := x.outside.1.1 + ∑ i ∈ honest G.members, x.key i
    j.1.table (.padW a kw) = some (x.ctW - w.textW g.A) ∧ j.1.table (.padV a kw) = some (x.ctV - w.textV g.A) ∧
      ∀ k ct d, j.1.table (.dig a k ct d) = some x.dg ↔ k = kw ∧ ct = x.ctW ∧ d = x.dgV
  waiting : x.settled = none → j.2.2 a = none ∧ ∀ y ∈ j.1.log.records a G.star, y.req.dg = x.dg ∧ y.step = .opened
  signed : ∀ y, x.settled = some (.signed y) → ∃ msg, ∃ w ∈ j.2.2 a, j.1.log.All (honest G.members) a (· = ⟨msg, a, x.dg⟩) ∧
    y = (g.signed msg w).1 ∧ let d := w.drawn g.A; let c₀ := cOf g.H (muOf g.H g.a₀ g.t msg) d.w1
    ∀ z ∈ j.1.log.records a G.star,
      (∀ k dgV w1 c, z.step = .picked k dgV w1 c →
        k = x.outside.1.1 + ∑ i ∈ honest G.members, x.key i ∧ dgV = x.dgV ∧ w1 = d.w1 ∧ c = c₀ ∧ x.psi = y.1.2.1) ∧
      ∀ c psi, z.step = .locked c psi → c = c₀ ∧ x.psi = y.1.2.1 ∧ Test g.A g.t c d.w1 psi fun i => (d.V i).val / 16
  spoiled : ∀ n e, x.settled = some (.spoiled n e) → n < j.2.1.held.length ∧ (∀ msg, ¬ j.1.log.All (honest G.members) a (· = ⟨msg, a, x.dg⟩)) ∧
    ((∃ z ∈ j.1.log.records a G.star, z.req.dg ≠ x.dg) ∨ j.1.log.All (honest G.members) a fun _ => True) ∧
    ∃ w ∈ j.2.2 a, let d := w.drawn g.A
      e = early .V (d.view .V g.s 0) ∧ ∀ z ∈ j.1.log.records a G.star,
        (z.step = .opened → j.2.1.held[n]? = some (some fun c : Fin 256 → ℤ => late .V (d.view .V g.s c))) ∧
        ∀ c, ((∃ k dgV w1, z.step = .picked k dgV w1 c) ∨ ∃ psi, z.step = .locked c psi) → x.psi = (d.view .V g.s c).2.1
  released : ∀ r rq c v mask, Done G x (j.1.log.records a) r rq c → x.settled = some (.signed (v, some mask)) →
    j.1.table (.stream a (∑ i ∈ honest G.members, x.sent i + lock G.vector rq r.dg c x.psi G.outside x.outside)) = some mask
/-- `N` bounds all reads, and `n` of them are left. -/
structure Inv (N n : ℕ) (j : Ideal S) : Prop where
  room : j.1.Taken.encard + n ≤ N
  apart : ∀ z z' d, z.Binds → z'.Binds → j.1.table.value z = some d → j.1.table.value z' = some d → z = z'
  sets : ∀ n, ∀ G ∈ j.1.sets n, SetInv g j.1 n G
  vectors : ∀ n i, ∀ D ∈ j.1.log.vector n i, (∀ l, 8 ≤ (D l).val) ∧ ∃ G ∈ j.1.sets n, i ∈ honest G.members ∧ ¬ G.holds
  ready : ∀ n, ∀ i ∈ j.1.log.ready n, ∃ G ∈ j.1.sets n, i ∈ honest G.members ∧ ¬ G.holds ∧ Loaded j.1.log n G
  stores : ∀ a, j.1.stores a ≠ none → j.1.sets a.1 ≠ none
  unstored : ∀ a, j.1.stores a = none → j.2.2 a = none
  records : ∀ a i, ∀ x ∈ j.1.log.records a i, j.1.stores a ≠ none ∧ x.req.slot = a ∧ j.1.table (.request x.req) = some x.rq ∧
    (∀ G ∈ j.1.sets a.1, i ∈ honest G.members ∧ (G.holds ∨ i ∈ j.1.log.ready a.1)) ∧
    ∀ c, ((∃ k dgV w1, x.step = .picked k dgV w1 c) ∨ ∃ psi, x.step = .locked c psi) → ∃ o, c = sampleInBall o
  tries : ∀ a, ∀ G ∈ j.1.sets a.1, ∀ x ∈ j.1.stores a, TryInv g j a G x
  spoils : j.1.spoils = j.2.1.held.length
  places : ∀ a a' n e e', ∀ x ∈ j.1.stores a, ∀ x' ∈ j.1.stores a', x.settled = some (.spoiled n e) →
    x'.settled = some (.spoiled n e') → a = a'
  log : ∀ e ∈ j.2.1.log, ∃ a, ∃ G ∈ j.1.sets a.1, ∃ x ∈ j.1.stores a, ∃ w ∈ j.2.2 a,
    j.1.log.All (honest G.members) a (· = ⟨e.1, a, x.dg⟩) ∧ e.2 = (g.signed e.1 w).2
theorem Inv.mono {g : Ctx S} {N} (n m : ℕ) (j : Ideal S) (l : n ≤ m) (i : Inv g N m j) : Inv g N n j :=
  { i with room := le_trans (by gcongr) i.room }

/-! ## The potential and the costs -/
/-- A point that was read before the dealer drew the value that it may meet. -/
def Sim.Early (σ : Sim S) : Oracle S → Prop
  | .padW a _ | .padV a _ | .dig a .. | .stream a _ => σ.stores a = none
  | .tag n _ => σ.sets n = none
  | _ => False
variable (S) in
/-- The chance that one read meets a hidden value. -/
def guess : ℝ≥0∞ := 2⁻¹ ^ 256 + if S.loads then ((q : ℝ≥0∞) ^ 9)⁻¹ else ((M : ℝ≥0∞) ^ 11)⁻¹
def Ψ (j : Ideal S) : ℝ≥0∞ := {z | j.1.table z ≠ none ∧ j.1.Early z}.encard * guess S
variable (S) in
def δ (N : ℕ) : ℝ≥0∞ := guess S + N * 2⁻¹ ^ 512
def Call.cost (x : Call S) : ℕ := if x.isOracle then 1 else 5
/-- The claim on one move. -/
abbrev Step₀ (N : ℕ) {β : Type} (c : ℕ) (a : Real S → PMF (β × Real S)) (a' : Ideal S → PMF (β × Ideal S)) : Prop :=
  Moves (Ideal.reals g) (Inv g N) Ψ (δ S N) c a a'
/-- One read of an oracle. -/
def Reads : Prop := ∀ (S : Setting) (g : Ctx S) N z, g.Good → Step₀ g N 1 (realRead z) (idealRead z)
/-- One call. -/
abbrev Answers (x : Call S) : Prop := ∀ (g : Ctx S) N, g.Good → Step₀ g N x.cost (realHost g x) (idealHost g x)
end DealtWrap.Protocol
