import Sylvanite.Proof.Math.Uc.QDefs
import Sylvanite.Proof.Math.Final.IdealFn
/-! The two ideal worlds as programs that read one function on triples. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} (K : Kit S O)
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] (X : Final.Simulator M (rom Q' R') Leak) (lim : ℕ∞) {α : Type}

abbrev TProg (O : Type) := Comp Triple fun _ => O
abbrev ZQ (M : Model Q R) := (M.E ⊕ Q) ⊕ Call fun _ : Q => False
abbrev ZR (M : Model Q R) (Leak : Type) : ZQ M → Type := SumR (SumR M.RE R) (Call.Ans R Leak)

/-! ### The POPRF side -/

noncomputable def down : ∀ x : ((rom Q' R').E ⊕ Q') ⊕ Triple, Log Q' R' →
    TProg O (SumR (SumR (rom Q' R').RE R') (fun _ => Bytes) x × Log Q' R')
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), L => Comp.coin (ro (unif R') q L)
  | .inr p, L => (fun y => (K.bytes y, L)) <$> Comp.ask p

/-- A test passes at a point of an uncorrupt key that was neither given nor bought. -/
def Guess (b : Book) (f' : Final.Fn) : ∀ q : (M.E ⊕ Q) ⊕ Srv, SumR (SumR M.RE R) (Srv.Ans Leak) q → Prop
  | .inr (.check i t x _), r => r.2 = true ∧ i ∉ b.corrupt ∧ (i, t, x) ∉ b.given ∧ (i, t, x) ∉ f'.used
  | _, _ => False

/-- The state of the POPRF game, the table of the simulator's oracle, and whether a test was guessed. -/
abbrev PSt := (Book × X.σ × Final.Fn) × Log Q' R' × Prop

noncomputable def stepP (q : (M.E ⊕ Q) ⊕ Srv) (s : PSt X) :
    TProg O (SumR (SumR M.RE R) (Srv.Ans Leak) q × PSt X) :=
  (fun o => (o.1.1, o.1.2, o.2, s.2.2 ∨ Guess s.1.1 o.1.2.2.2 q o.1.1)) <$>
    (S.idealStepO X q s.1).sim (down K) s.2.1

/-- A newly announced point was announced or read before. -/
def Meet (b : Book) (f : Final.Fn) (old new : List Triple) : Prop :=
  ¬ new.Nodup ∨ ∃ p ∈ new, p ∉ old ∧ p.1 ∉ b.corrupt ∧ (p ∈ f.used ∨ p ∈ b.given ∨ p ∈ b.tested)

abbrev ZP := Outer S × PSt X × Prop

noncomputable def zP (q : ZQ M) (s : ZP (S := S) X) : TProg O (ZR M Leak q × ZP (S := S) X) :=
  (fun o => (o.1.1, o.1.2, o.2, s.2.2 ∨ Meet s.2.1.1.1 s.2.1.1.2.2 s.1.low.2 o.1.2.low.2)) <$>
    (wrapH (outer K lim) q s.1).sim (stepP K X) s.2.1

noncomputable def runP (Z : Env M (fun _ => False) Leak α) : TProg O (α × ZP (S := S) X) :=
  Z.sim (zP K X lim) ({}, (({}, X.init, {}), [], False), False)

def ZP.Bad (s : ZP (S := S) X) : Prop := s.1.Bad = true ∨ s.2.1.2.2 ∨ s.2.2

/-- Counts the purchases at points that no session announced; `cntS` counts the sessions whose response is known. -/
def cntU (used hides : List Triple) (i : ℕ) (t : Bytes) : ℕ :=
  used.countP fun p => (p.1, p.2.1) = (i, t) ∧ p ∉ hides
def cntS (c : Core S) (i : ℕ) (t : Bytes) : ℕ :=
  c.sessions.countP fun e => (e.2.i, e.2.tag) = (i, t) ∧ e.2.reply.isSome

/-- What holds between the environment's calls while no flag is up. -/
structure Inv₀ (o : Outer S) (b : Book) (fn : Final.Fn) : Prop where
  keys : o.core.keys.map (·.map Prod.snd) = o.f.keys
  nkeys : b.keys = o.f.keys.length
  corrupt : ∀ i, i ∈ b.corrupt ↔ i ∈ o.f.corrupt
  sess : ∀ j e, o.f.sessions[j]?.join = some e → ∃ w, o.core.sessions.lookup j = some w ∧
    o.f.owner e.ref = some w.i ∧ w.tag = e.tag ∧ w.req = e.req ∧ w.lens = e.inputs.map List.length ∧
    e.inputs.length = S.nOut ∧
    (e.isOpen → (w.reply.isSome ↔ o.f.served S.reqId w.i w.tag (S.reqId w.req)))
  nodup : (o.core.sessions.map Prod.fst).Nodup
  lt : ∀ e ∈ o.core.sessions, e.1 < o.f.sessions.length
  started : ∀ i t req r, o.f.keys[i]?.join = some r →
    ((o.core.find i t req).isSome ↔ o.f.started S.reqId r t (S.reqId req))
  seen : ∀ i t req, o.core.find i t req = none →
    (o.f.served S.reqId i t (S.reqId req) ↔ (i, t, S.reqId req) ∈ b.seen)
  unseen : ∀ i t req e, o.core.find i t req = some e → e.2.reply = none → (i, t, S.reqId req) ∉ b.seen
  points : ∀ e ∈ o.core.sessions, ∀ x ∈ e.2.xs, (e.2.i, e.2.tag, x) ∈ o.low.2
  paid : S.Paid b fn
  spent : ∀ i ∉ b.corrupt, ∀ t, S.nOut * cntS o.core i t ≤
    fn.used.countP fun p => (p.1, p.2.1) = (i, t) ∧ p ∈ o.low.2
  safe : ∀ i ∉ b.corrupt, ∀ t, cntU fn.used o.low.2 i t + S.nOut * cntS o.core i t ≤ S.nOut * b.cnt i t

abbrev ZP.Inv₀ (s : ZP (S := S) X) : Prop := Wrap.Inv₀ s.1 s.2.1.1.1 s.2.1.1.2.2

/-! ### The side of the functionality -/

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (v : Bool)

noncomputable abbrev Wr : World Q R O := World.rom Q R K.bytes

/-- The triple for which a point stands. -/
def back : Point → Triple
  | (.own i, a) => (i, a)
  | (.other r _, a) => (r.length, a)

noncomputable def up : ∀ x : (Wr K).M.E ⊕ (Q ⊕ Point), Log Q R × List Point →
    TProg O (SumR (Wr K).M.RE (SumR R fun _ => O) x × (Log Q R × List Point))
  | .inl e, _ => e.elim
  | .inr (.inl q), s => (fun o => (o.1, o.2, s.2)) <$> Comp.coin (ro (unif R) q s.1)
  | .inr (.inr n), s => (·, s.1, n :: s.2) <$> Comp.ask (back n)

noncomputable def idealH : ∀ q : ZQ M, (lifted (W := Wr K) K X).σ × Fn →
    (Wr K).M.Prog (ZR M Leak q × ((lifted (W := Wr K) K X).σ × Fn))
  | .inl q, s => sim (lifted K X) (.inl q) s
  | .inr q, s => functionality S (lifted K X) v lim q s

abbrev ZU := ((Core S × Inner (O := O) X) × Fn) × (Log Q R × List Point)

noncomputable def zU (q : ZQ M) (s : ZU (S := S) (O := O) X) :
    TProg O (ZR M Leak q × ZU (S := S) (O := O) X) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (idealH K X lim v q s.1).sim (up K) s.2

noncomputable def runU (Z : Env M (fun _ => False) Leak α) : TProg O (α × ZU (S := S) (O := O) X) :=
  Z.sim (zU K X lim v) ((({}, (X.init, []), {}), {}), [], [])

/-- Two points that were read stand for one triple. -/
def Twice (u : List Point) : Prop := ∃ a ∈ u, ∃ b ∈ u, a ≠ b ∧ back a = back b

end Sylvanite.Final.Uc.Wrap
