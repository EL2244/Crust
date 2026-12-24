import DealtWrap.LowFirst.Statement
import DealtWrap.Protocol.Proof.All
/-! # A state of the simulator, and the states of the protocol that it stands for -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open SealedScalar (Moves)
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable (S : Setting)

abbrev Real := State S × Table S
/-- The simulator, the state of the game below it, and the draw of each settled attempt, which nobody reads. -/
abbrev Ideal := Sim S × form.State × (Slot S → Option Coins)
variable {S} (g : Ctx S)
/-- What Sign gives on a message and a draw, in the kind `k`. -/
def signedAt (k : Kind) (msg : Bytes) (w : Coins) : Shown × Option Sig :=
  let mu := muOf g.H g.a₀ g.t msg; let d := w.drawn g.A; let c := cOf g.H mu d.w1; let v := d.view k g.s c
  if Passes k g.A g.t c v then ((v, some w.masks.1), some (signature g.A g.t (ctOf g.H mu d.w1) c v w.masks.1)) else ((v, none), none)

/-! ## The two hosts -/
/-- The random oracle, with its table. -/
abbrev tab : (z : Oracle S) → Table S → PMF (z.Answer × Table S) := (Env.random Oracle.law).answer
def Call.slot : Call S → Option (Slot S) | .first _ r => some r.slot | _ => none
def realHost (x : Call S) : Real S → PMF (x.Reply × Real S) := under tab (answer g.H g.a₀ g.s g.points) x
def idealHost (x : Call S) : Ideal S → PMF (x.Reply × Ideal S) := under (low g x.slot) (simulate g.H g.a₀ g.t g.points) x
/-- A read on either side changes the table alone. -/
def realRead (z : Oracle S) (u : Real S) : PMF (z.Answer × Real S) := (tab z u.2).map fun r => (r.1, u.1, r.2)
def idealRead (z : Oracle S) (j : Ideal S) : PMF (z.Answer × Ideal S) :=
  (tab z j.1.table).map fun r => (r.1, { j.1 with table := r.2 }, j.2)

/-! ## Hidden values -/
variable (S)
/-- All that fixes the shares of one set. -/
structure Ring where (G : Group S) (vector : Party S → Option (Vec 5 Fq)) (hs : SetHid S)
variable {S}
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
/-- The shares of `-A r`. -/
def lows (i : Party S) : Vec 6 Fq := if i = p.G.star then
  -g.A.app (p.G.D - 4 - modq g.s.1) - (p.G.lowOut + ∑ l ∈ (honest p.G.members).erase p.G.star, p.G.lows l) else p.G.lows i
def real : Signers S := ⟨p.G.members, p.G.holds, (p.total g).1, p.G.dg, p.share g, p.G.lowFirst, p.lows g⟩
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
/-- The share of the free key. That of the star is hidden until it leaves, in a part that its share of `R` does not read. -/
def free (i : Party S) : K := if i = p.ring.G.star ∧ ¬ p.x.opened then (p.ht.2 i).2 else (p.x.mores i).2
def kappa : K := p.x.more.2 + ∑ i ∈ honest p.ring.G.members, p.free i
def more (i : Party S) : More := (if i = p.ring.G.star then
  (p.w.drawn g.A).x - (p.x.more.1 + ∑ l ∈ (honest p.ring.G.members).erase p.ring.G.star, (p.x.mores l).1) else (p.x.mores i).1, p.free i)
def real : Entry S := ⟨p.share g, p.more g, p.x.dg, p.w.masks.1, p.w.drawn g.A⟩
end Spot

namespace Ideal
variable (j : Ideal S) (h : Hid S)
def ring (n : SetNo S) : Option (Ring S) := (j.1.sets n).map fun G => ⟨G, j.1.log.vector n, h.1 n⟩
/-- The draw of an attempt is hidden until the attempt is settled. -/
def spot (a : Slot S) : Option (Spot S) := (j.ring h a.1).bind fun r => (j.1.stores a).map fun x =>
  ⟨r, x, j.1.log.records a, (j.2.2 a).getD (h.2 a).1.2, h.2 a⟩
/-- The values that the dealer has read from `G` at points that the simulator does not know, or has set. -/
def dealt : Table S
  | .padW a k => (j.spot h a).bind fun p => if k = p.kw then some (p.x.ctW - p.w.textW g.A) else none
  | .padV a k => (j.spot h a).bind fun p => if k = p.kw ∧ ¬ p.ring.G.lowFirst then some (p.x.ctV - p.w.textV g.A) else none
  | .dig a k ct d => (j.spot h a).bind fun p => if k = p.kw ∧ ct = p.x.ctW ∧ d = p.x.dgV then some p.x.dg else none
  | .stream a κ => (j.spot h a).bind fun p => if κ = p.key g ∧ ¬ p.ring.G.lowFirst then some p.w.masks.1 else none
  | .padL a κ => (j.spot h a).bind fun p => if κ = p.key g ∧ p.ring.G.lowFirst then some (p.x.ctV - p.w.textV g.A) else none
  | .digL a κ ct => (j.spot h a).bind fun p => if (κ = p.key g ∧ p.ring.G.lowFirst) ∧ ct = p.x.ctV then some p.x.dgV else none
  | .mask a κ κ' => (j.spot h a).bind fun p => if (κ = p.key g ∧ p.ring.G.lowFirst) ∧ κ' = p.kappa then some p.w.masks.1 else none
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
  | .digV a ct => T (.digV a ct) | .dig a k ct d => T (.dig a k ct d) | .request r => T (.request r)
  | .digL a κ ct => T (.digL a κ ct) | _ => none
/-- The points whose digests bind the adversary. The simulator sets none of them. -/
def Oracle.Binds : Oracle S → Prop | .digV .. | .request _ => True | _ => False
/-- The digests that a new value must miss. -/
def Sim.Taken (σ : Sim S) : Set Dig := {d | (∃ z, σ.table.value z = some d) ∨ ∃ a, ∃ x ∈ σ.stores a, x.dg = d ∨ x.dgV = d}
/-- All honest members hold the true vector. -/
def Loaded (l : Log S) (n : SetNo S) (G : Group S) : Prop := ∀ i ∈ honest G.members, l.vector n i = some G.D
/-- All honest members have sent the lock on one view with the true `ψ`. -/
def Done (G : Group S) (x : Stored S) (recs : Party S → Option (Record S)) (r : Request S) (rq : Dig) (c : Fin 256 → ℤ) : Prop :=
  ∀ i ∈ honest G.members, recs i = some ⟨r, rq, .locked c x.psi⟩
/-- The sum of the locks, with what the coordinator adds. -/
def lockSum (G : Group S) (x : Stored S) (r : Request S) (rq : Dig) (c : Fin 256 → ℤ) : K :=
  ∑ i ∈ honest G.members, x.sent i + lock G.vector rq r.dg c x.psi G.outside x.outside
/-- The test of step 3 on a true attempt. -/
def Guard (lowFirst : Bool) (c : Fin 256 → ℤ) (d : Drawn) (psi : Vec 5 (ZMod M)) : Prop :=
  if lowFirst then Inside psi else Test g.A g.t c d.w1 psi fun i => (d.V i).val / 16
/-- The facts on a set. -/
structure SetInv (σ : Sim S) (n : SetNo S) (G : Group S) : Prop where
  star : G.star ∈ honest G.members
  size : #G.members = S.T
  loads : G.holds ∨ S.loads
  form : G.lowFirst → ¬ G.holds
  sum : G.D = 4 + ∑ i ∈ honest G.members, G.point i + ∑ i ∈ G.members ∩ S.corrupt, weight G.members i • g.points i + G.outside.1.2.2.1
  set : ¬ G.holds → Loaded σ.log n G →
    σ.table (.tag n (∑ i ∈ honest G.members, G.check i + check g.A g.t G.D G.outside)) = some G.dg
  shut : ¬ G.holds → ¬ Loaded σ.log n G → ∀ κ, σ.table (.tag n κ) ≠ some G.dg
/-- The facts on a stored attempt. -/
structure TryInv (j : Ideal S) (a : Slot S) (G : Group S) (x : Stored S) : Prop where
  digV : ¬ G.lowFirst → j.1.table (.digV a x.ctV) = some x.dgV
  shut : ¬ j.1.log.All (honest G.members) a (fun _ => True) → ∀ k ct d, j.1.table (.dig a k ct d) ≠ some x.dg
  opened : j.1.log.All (honest G.members) a (fun _ => True) → ∃ w ∈ j.2.2 a,
    let kw := x.outside.1.1 + ∑ i ∈ honest G.members, x.key i
    j.1.table (.padW a kw) = some (x.ctW - w.textW g.A) ∧ (¬ G.lowFirst → j.1.table (.padV a kw) = some (x.ctV - w.textV g.A)) ∧
      ∀ k ct d, j.1.table (.dig a k ct d) = some x.dg ↔ k = kw ∧ ct = x.ctW ∧ d = x.dgV
  waiting : x.settled = none → j.2.2 a = none ∧ ∀ y ∈ j.1.log.records a G.star, y.req.dg = x.dg ∧ y.step = .opened
  signed : ∀ y, x.settled = some (.signed y) → ∃ msg, ∃ w ∈ j.2.2 a, j.1.log.All (honest G.members) a (· = ⟨msg, a, x.dg⟩) ∧
    y = (signedAt g (kind G.lowFirst) msg w).1 ∧ let d := w.drawn g.A; let c₀ := cOf g.H (muOf g.H g.a₀ g.t msg) d.w1
    ∀ z ∈ j.1.log.records a G.star,
      (∀ k dgV w1 c, z.step = .picked k dgV w1 c →
        k = x.outside.1.1 + ∑ i ∈ honest G.members, x.key i ∧ dgV = x.dgV ∧ w1 = d.w1 ∧ c = c₀ ∧ x.psi = y.1.2.1) ∧
      ∀ c psi, z.step = .locked c psi → c = c₀ ∧ x.psi = y.1.2.1 ∧ Guard g G.lowFirst c d psi
  spoiled : ∀ n e, x.settled = some (.spoiled n e) → n < j.2.1.held.length ∧ (∀ msg, ¬ j.1.log.All (honest G.members) a (· = ⟨msg, a, x.dg⟩)) ∧
    ((∃ z ∈ j.1.log.records a G.star, z.req.dg ≠ x.dg) ∨ j.1.log.All (honest G.members) a fun _ => True) ∧
    ∃ w ∈ j.2.2 a, let d := w.drawn g.A
      e = early (kind G.lowFirst) (d.view (kind G.lowFirst) g.s 0) ∧ ∀ z ∈ j.1.log.records a G.star,
        (z.step = .opened → j.2.1.held[n]? = some (some fun c : Fin 256 → ℤ => late (kind G.lowFirst) (d.view (kind G.lowFirst) g.s c))) ∧
        ∀ c, ((∃ k dgV w1, z.step = .picked k dgV w1 c) ∨ ∃ psi, z.step = .locked c psi) → x.psi = (d.view .V g.s c).2.1
  released : ¬ G.lowFirst → ∀ r rq c v mask, Done G x (j.1.log.records a) r rq c → x.settled = some (.signed (v, some mask)) →
    j.1.table (.stream a (lockSum G x r rq c)) = some mask
  keeps : ∀ y, x.settled = some (.signed y) → ∀ w ∈ j.2.2 a, ∀ z ∈ j.1.log.records a G.star, z.step ≠ .opened →
    j.1.log.kept a G.star = (x.dgV, (w.drawn g.A).w1)
  sealed : G.lowFirst → ¬ (∃ r rq c y, Done G x (j.1.log.records a) r rq c ∧ x.settled = some (.signed y)) →
    ∀ κ ct, j.1.table (.digL a κ ct) ≠ some x.dgV
  unlocked : G.lowFirst → ∀ r rq c y, Done G x (j.1.log.records a) r rq c → x.settled = some (.signed y) → ∀ w ∈ j.2.2 a,
    j.1.table (.padL a (lockSum G x r rq c)) = some (x.ctV - w.textV g.A) ∧
      ∀ κ ct, j.1.table (.digL a κ ct) = some x.dgV ↔ κ = lockSum G x r rq c ∧ ct = x.ctV
  late : x.opened → ∃ z ∈ j.1.log.records a G.star, ∃ c psi, z.step = .locked c psi
  freed : x.opened → ∀ y, x.settled = some (.signed y) → ∃ r rq c, Done G x (j.1.log.records a) r rq c ∧ ∀ w ∈ j.2.2 a,
    j.1.table (.mask a (lockSum G x r rq c) (x.more.2 + ∑ i ∈ honest G.members, (x.mores i).2)) = some w.masks.1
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
    j.1.log.All (honest G.members) a (· = ⟨e.1, a, x.dg⟩) ∧ e.2 = (signedAt g (kind G.lowFirst) e.1 w).2
theorem Inv.mono {g : Ctx S} {N} (n m : ℕ) (j : Ideal S) (l : n ≤ m) (i : Inv g N m j) : Inv g N n j :=
  { i with room := le_trans (by gcongr) i.room }

/-! ## The potential and the costs -/
/-- A point that was read before the dealer drew the value that it may meet. -/
def Sim.Early (σ : Sim S) : Oracle S → Prop
  | .padW a _ | .padV a _ | .dig a .. | .stream a _ | .padL a _ | .digL a .. | .mask a .. => σ.stores a = none
  | .tag n _ => σ.sets n = none
  | _ => False
def Ψ (j : Ideal S) : ℝ≥0∞ := {z | j.1.table z ≠ none ∧ j.1.Early z}.encard * guess S
def Call.cost (x : Call S) : ℕ := if x.isOracle then 1 else 5
/-- The claim on one move. -/
abbrev Step₀ (N : ℕ) {β : Type} (c : ℕ) (a : Real S → PMF (β × Real S)) (a' : Ideal S → PMF (β × Ideal S)) : Prop :=
  Moves (Ideal.reals g) (Inv g N) Ψ (δ S N) c a a'
/-- One read of an oracle. -/
def Reads : Prop := ∀ (S : Setting) (g : Ctx S) N z, g.Good → Step₀ g N 1 (realRead z) (idealRead z)
/-- One call. -/
abbrev Answers (x : Call S) : Prop := ∀ (g : Ctx S) N, g.Good → Step₀ g N x.cost (realHost g x) (idealHost g x)
end DealtWrap.LowFirst
