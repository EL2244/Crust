import Potluck.Spec.QuantumSign
import Potluck.Quantum.SignFresh
import Potluck.Quantum.Advance
import Potluck.Single.DetachBase
import Faest.QProof.TreeMuQCl
/-! The games between the real signer and `withoutSign`. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat} {α : Type}

abbrev Run (C : Ctx) (d : Nat) := QProg C.PreSig C.P.M d (Bits × Bits)

/-- `QPreBounded` for one program. -/
def Bnd (B : QProg C.PreSig C.P.M d α) (q qs qp : Nat) : Prop :=
  (∀ t, B.AtMost (Ctx.PreQ.isRO t) (·.tag = t) q) ∧ B.AtMost Ctx.PreQ.isSign (fun _ => false) qs ∧
    B.AtMost Ctx.PreQ.isPre (fun _ => false) qp

/-- No pair `(msg, ρ)` is asked twice, or is in `l`. -/
def Once : QProg C.PreSig C.P.M d α → List (Bits × C.Key) → Prop
  | .pure _, _ => True
  | .unif _ k, l => ∀ i, Once (k i) l
  | .gate _ _ k, l => Once k l
  | .measure _ k, l => ∀ r, Once (k r) l
  | .qquery _ _ _ k, l => Once k l
  | .query (.sign msg ρ) k, l => (msg, ρ) ∉ l ∧ ∀ r, Once (k r) ((msg, ρ) :: l)
  | .query (.ro _) k, l => ∀ r, Once (k r) l
  | .query .pre k, l => ∀ r, Once (k r) l
  | .query (.fin _ _) k, l => ∀ r, Once (k r) l

/-- Games 1 and 2 for the presignatures, with the real signer inside the forger. -/
def keyed (w strong : Bool) (A : C.QPreForger) (qp : Nat) : QProg C.O C.P.M A.d Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => advance C w strong (withSigner C strong A kp.1) qp kp.1 kp.2

/-- A signature, and points to overwrite. -/
abbrev Signer (C : Ctx) := Bits → C.Key → Prog C.O (Option (Signature C.P) × Cache C.P.M)

variable (strong : Bool) (k : C.Key) (pk : PK C.P)

def realSigner : Signer C := fun msg ρ => (C.sign' k pk msg ρ).bind fun σ => .pure (σ, [])

def lazySigner (w : Bool) : Signer C := fun msg _ =>
  (C.digest pk msg).bind fun mu => (C.freshPresig k pk).bind fun p => (session C w p).fin mu

/-- A program that reads the overwritten oracle. -/
abbrev through (s : Live C) (p : Prog C.O α) : Prog C.O α := p.lift (S := C.O) (askOver C (s.prog.lookup ·))

def serve (sg : Signer C) (ss : List (Session C)) : (q : C.PreQ) → Live C → Prog C.O (C.PreSig.R q × Live C)
  | .sign msg ρ, s => (through s (sg msg ρ)).bind fun r =>
    .pure (r.1, { s with signed := (msg, r.1) :: s.signed, prog := r.2 ++ s.prog })
  | .ro x, s => oracles C pk ss (.ro x) s
  | .pre, s => oracles C pk ss .pre s
  | .fin j msg, s => oracles C pk ss (.fin j msg) s

def worldOn (sg : Signer C) (ss : List (Session C)) (B : Run C d) (s : Live C) : QProg C.O C.P.M d Bool :=
  (B.simulate (serve pk sg ss) (fun s q => s.prog.lookup q) s).bind fun r => .ofProg (wins C strong pk r)

/-- The presignatures are finished as in Game 2, and `sg` signs. -/
def world (sg : Signer C) (qp : Nat) (B : Run C d) : QProg C.O C.P.M d Bool :=
  (QProg.ofProg (vec (C.freshPresig k pk) qp)).bind fun ps => worldOn strong pk sg (ps.toList.map (session C true)) B {}

/-- Two presignatures have the same second challenge. -/
def blockClash : Rat :=
  probROM ((C.freshPresig k pk).bind fun p => (C.freshPresig k pk).bind fun p' => .pure (p.pub.ch2 == p'.pub.ch2))

/-! ### The signer's coins as an oracle -/

abbrev Req (C : Ctx) := C.Mu × C.Key
abbrev Coin (C : Ctx) := C.Key × BitVec 128
abbrev KS (C : Ctx) := KSig C.P.M (Req C) (Coin C)

def up (p : Prog C.O α) : Prog (KS C) α := p.lift (S := C.O) fun q => ask (S := KS C) (.inl q)

theorem up_lift (g) (p : Prog C.O α) : (up p).lift (S := KS C) (coinsBy g) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => exact congrArg (Prog.query (S := C.O) q) (funext ih)

def q7 (s mu : C.Mu) : Query := ⟨.H7, toBits s ++ toBits mu⟩

/-- The coins, given the answer of `H₃`. -/
def fromSeed (x : Req C) (a : C.Ans) : Prog C.O (Coin C) :=
  (ask (S := C.O) (q7 ((a.setWidth (3 * C.P.lam)).extractLsb' C.P.lam (2 * C.P.lam)) x.1)).bind fun b =>
    .pure ((a.setWidth (3 * C.P.lam)).extractLsb' 0 _, b.setWidth 128)
def hashed (x : Req C) : Prog C.O (Coin C) := (ask (S := C.O) (q3 k pk x)).bind (fromSeed x)
def seeded (x : Req C) : Prog C.O (Coin C) := (bits _).bind (fromSeed x)
def uniform (_ : Req C) : Prog C.O (Coin C) := (bits _).bind fun r => (bits _).bind fun iv => .pure (r, iv)

/-- The digests of the messages signed so far, and whether two of them have met. -/
structure Guard (C : Ctx) where
  live : Live C := {}
  seen : List (Bits × C.Mu) := []
  bad : Bool := false

def coinOr (ss : List (Session C)) : (q : C.PreQ) → Guard C → Prog (KS C) (C.PreSig.R q × Guard C)
  | .sign msg ρ, g => (up (C.digest pk msg)).bind fun mu =>
    if g.bad || g.seen.any (fun e => e.2 == mu && e.1 != msg) then .pure (none, { g with bad := true })
    else (ask (S := KS C) (.inr (mu, ρ))).bind fun (c : Coin C) => (up (through g.live (body k pk mu c.1 c.2))).bind fun σ =>
      .pure (σ, { g with live := { g.live with signed := (msg, σ) :: g.live.signed }, seen := (msg, mu) :: g.seen })
  | .ro x, g => (up (oracles C pk ss (.ro x) g.live)).bind fun r => .pure (r.1, { g with live := r.2 })
  | .pre, g => (up (oracles C pk ss .pre g.live)).bind fun r => .pure (r.1, { g with live := r.2 })
  | .fin j msg, g => (up (oracles C pk ss (.fin j msg) g.live)).bind fun r => .pure (r.1, { g with live := r.2 })

def guardedOn (ss : List (Session C)) (B : Run C d) (g : Guard C) : QProg (KS C) C.P.M d Bool :=
  (B.simulate (coinOr k pk ss) (fun g q => g.live.prog.lookup q) g).bind fun r =>
    if r.2.bad then .pure false else .ofProg (up (wins C strong pk (r.1, r.2.live)))

/-- `world`, lost if two signed messages have one digest. -/
def guarded (qp : Nat) (B : Run C d) : QProg (KS C) C.P.M d Bool :=
  (QProg.ofProg (up (vec (C.freshPresig k pk) qp))).bind fun ps => guardedOn strong k pk (ps.toList.map (session C true)) B {}

def muOf (H : Fn C.P.M) (msg : Bits) : C.Mu := (H ⟨.H20, C.z0 pk msg⟩).setWidth _
theorem ev_digest (H msg f) : (C.digest pk msg).ev H f = f (muOf pk H msg) := rfl

theorem ev_sign (H msg ρ f) : (C.sign' k pk msg ρ).ev H f =
    (hashed k pk (muOf pk H msg, ρ)).ev H fun c => (body k pk (muOf pk H msg) c.1 c.2).ev H f := by
  simp only [Single.Detach.sign_eq, Single.Detach.signPost, hashed, fromSeed, ev_bind, ev_digest, Ctx.ev_hash, ask, Prog.ev, q3, q7]

theorem det_noCoin {P} {p : Prog C.O α} (h : Det P p) : NoCoin p := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact h
  | query q k ih => exact fun r => ih r (h.2 r)

theorem det_zero {V : Query → Bool} (hV : ∀ q, Other q → V q = false) {p : Prog C.O α} (h : Det Other p) : p.AtMost V 0 := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact h.elim
  | query q k ih => simp only [Prog.AtMost, hV q h.1, Bool.false_eq_true, ite_false]; exact fun r => ih r (h.2 r)

theorem via_count {P : C.PreQ → Bool} {V n} (h : ∀ x, P (.ro x) = V x) {p : Prog C.O α} (hp : p.AtMost V n) : (viaRO C p).AtMost P n :=
  Prog.AtMost.lift (S := C.O) (fun q => h q ▸ atMost_ask (S := C.PreSig) (.ro q)) hp

theorem keys_le {f g : C.Key × PK C.P → Rat} {a e : Rat} (h : ∀ kp, C.validKey kp.2 kp.1 = true → f kp ≤ a * g kp + e) :
    (C.keyGen (S := Sig.empty)).expect f ≤ a * (C.keyGen (S := Sig.empty)).expect g + e := by
  have := expect_mono_on (Ctx.keyGen_valid (C := C) (S := Sig.empty)) h
  rwa [expect_add, expect_mul_left, expect_const] at this

end Faest.Quantum.Sign
