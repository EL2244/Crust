import Meta.Fwd
import Sylvanite.Spec.Traced.Final.Complete
import Sylvanite.Proof.Leak.Final.Traced
import Meta.Simulate
import Meta.Instrument
import Sylvanite.Proof.Leak.Final.Watch
import Sylvanite.Spec.Traced.Views
import Sylvanite.Proof.Leak.Code.Api
/-! Simulators of the calls on keys, in the form that keeps the rest of the tape. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Leak.Keys
set_option maxHeartbeats 0
set_option maxRecDepth 100000

sim_theorem seed_of : ∀ s s', lenS s = lenS s' → F Top (api.seed_of s)
  (Of.sylvanite_core.api.seed_of.tr s) (Of.sylvanite_core.api.seed_of.sim s')

sim_theorem same_bytes : ∀ a a' b b', RSlice Top a a' → RSlice Top b b' → F Eq (api.same_bytes a b)
  (Of.sylvanite_core.api.same_bytes.tr a b) (Of.sylvanite_core.api.same_bytes.sim a' b')

sim_theorem erase_bytes : ∀ a a', RSlice Top a a' → F Top (erase.bytes a)
  (Of.sylvanite_core.erase.bytes.tr a) (Of.sylvanite_core.erase.bytes.sim a')

sim_theorem key_ref : ∀ s s', shapeServer s = shapeServer s' → F Top (api.Server.key_ref s)
  (Of.sylvanite_core.api.Server.key_ref.tr s) (Of.sylvanite_core.api.Server.key_ref.sim s')

sim_theorem to_bytes : ∀ s s', shapeServer s = shapeServer s' → F Top (api.Server.to_bytes s)
  (Of.sylvanite_core.api.Server.to_bytes.tr s) (Of.sylvanite_core.api.Server.to_bytes.sim s')

sim_theorem evaluation_key : ∀ s s', shapeServer s = shapeServer s' → F Top (api.Server.evaluation_key s)
  (Of.sylvanite_core.api.Server.evaluation_key.tr s) (Of.sylvanite_core.api.Server.evaluation_key.sim s')

sim_theorem load_ek : ∀ id b b', lenS b = lenS b' → F Top (api.Evaluator.load id b)
  (Of.sylvanite_core.api.Evaluator.load.tr id b) (Of.sylvanite_core.api.Evaluator.load.sim id b')

sim_theorem generate : ∀ (p : PairF) id a a', F (RRes (RProd (RVec Top) (RVec Top)) Eq) (@api.generate p.left id a)
  (@Of.sylvanite_core.api.generate.tr p.left p.d id a) (@Of.sylvanite_core.api.generate.sim p.right p.d' p.sd id a')

sim_theorem keygen : ∀ (p : PairF) cx a a', F Top (@keygen.generate p.left cx a)
  (@Of.sylvanite_core.keygen.generate.tr p.left p.d cx a) (@Of.sylvanite_core.keygen.generate.sim p.right p.d' p.sd cx a')

sim_theorem load : ∀ (p : PairF) id b b', lenS b = lenS b' → F Top (@api.Server.load p.left id b)
  (@Of.sylvanite_core.api.Server.load.tr p.left p.d id b) (@Of.sylvanite_core.api.Server.load.sim p.right p.d' p.sd id b')

theorem bindK {α β : Type} {R : Rel α} {S : Rel β} {m t s a} {k : α → Result β} {u : α → Trace} {k' : α → Sim β}
    (e : m = .ok a) (j : F R m t s) (h : ∀ b, R a b → F S (k a) (u a) (k' b)) :
    F S (m >>= k) (Tr.seq t m u) (Sim.bind s k') := by
  refine F.bind (R := fun x y => x = a ∧ R x y) (fun x q ex => ?_) fun x y r => r.1 ▸ h y (r.1 ▸ r.2)
  obtain ⟨b, h1, h2⟩ := j x q ex
  exact ⟨b, h1, Result.ok_injective (ex.symm.trans e), h2⟩

theorem leaf {α : Type} {R : Rel α} {a b} (r : R a b) : F R (.ok a) [.op] (Sim.prim (.ok b) [.op]) :=
  F.prim (J.ok rfl r) rfl fun _ _ => ⟨_, rfl⟩

variable (p : PairF) {s s' : api.Server} (hs : shapeServer s = shapeServer s')
include hs

theorem releases {pk r v} (pk') (er : s.key_ref = .ok r) (ev : @api.PublicKey.validate p.left s.cx.s.id pk r = .ok v) :
    F Eq (@api.Server.releases p.left s pk) (@Of.sylvanite_core.api.Server.releases.tr p.left p.d s pk)
      (@Of.sylvanite_core.api.Server.releases.given
        (Sim.given v (@Of.sylvanite_core.api.PublicKey.validate.tr p.left p.d s.cx.s.id pk r)) p.right p.d' p.sd s' pk') := by
  refine F.public_slice (F.call (bindK er (F.call (key_ref s s' hs)) fun b _ => F.bindLift (F.public_slice ?_)))
  refine bindK (R := Eq) ev (F.call (F.given _ fun a e => Result.ok_injective (e.symm.trans ev))) ?_
  rintro _ rfl
  cases v <;> exact F.arm _ (leaf rfl)

theorem public_key {a pk r v} (ea : api.seed_of s.sk.deref = .ok a)
    (eg : @api.generate p.left s.cx.s.id a = .ok (.Ok (pk, s.sk)))
    (es : api.same_bytes s.sk.deref s.sk.deref = .ok true) (er : s.key_ref = .ok r)
    (ev : @api.PublicKey.validate p.left s.cx.s.id pk.deref r = .ok v)
    (el : @api.Server.releases p.left s pk.deref = .ok true) :
    F Top (@api.Server.public_key p.left s) (@Of.sylvanite_core.api.Server.public_key.tr p.left p.d s)
      (@Of.sylvanite_core.api.Server.public_key.given
        (Sim.given v (@Of.sylvanite_core.api.PublicKey.validate.tr p.left p.d s.cx.s.id pk.deref r)) p.right p.d' p.sd s') := by
  have hc : s.cx = s'.cx := congrArg Prod.fst hs
  have hk : RVec Top s.sk s'.sk := lenV.rel (congrArg (·.2.2.2.2.2.1) hs)
  refine bindK ea (F.call (seed_of _ _ (PR.alloc.vec.Vec.deref hk).length_eq)) fun b _ => ?_
  refine bindK eg (F.call (F.castR (by rw [hc]) (generate p _ a b))) ?_
  rintro (⟨pk', sk'⟩ | _) h
  swap; · exact h.elim
  refine F.arm _ ?_
  dsimp only [uncurry]
  refine bindK es (F.call (same_bytes _ _ _ _ (PR.alloc.vec.Vec.deref h.2) (PR.alloc.vec.Vec.deref hk))) ?_
  rintro _ rfl
  refine bindK (R := fun x y => RSlice Top x.1 y.1) rfl
    (F.prim (J.lift rfl (PR.alloc.vec.Vec.deref_mut h.2).1) rfl fun _ _ => ⟨_, rfl⟩) ?_
  intro y hy
  dsimp only [uncurry]
  refine F.bind (F.call (erase_bytes _ _ hy)) fun _ _ _ => ?_
  simp only [if_true]
  refine F.arm _ (bindK el (F.call (releases p hs _ er ev)) ?_)
  rintro _ rfl
  simp only [if_true]
  exact F.arm _ (leaf trivial)

theorem public_key_ok {pk r v} (e : @api.Server.public_key p.left s = .ok (.Ok pk)) (er : s.key_ref = .ok r)
    (ev : @api.PublicKey.validate p.left s.cx.s.id pk.deref r = .ok v) :
    F Top (@api.Server.public_key p.left s) (@Of.sylvanite_core.api.Server.public_key.tr p.left p.d s)
      (@Of.sylvanite_core.api.Server.public_key.given
        (Sim.given v (@Of.sylvanite_core.api.PublicKey.validate.tr p.left p.d s.cx.s.id pk.deref r)) p.right p.d' p.sd s') := by
  unfold api.Server.public_key at e
  obtain ⟨a, ea, e⟩ := bind_eq_ok e
  obtain ⟨⟨pk', sk⟩ | _, eg, e⟩ := bind_eq_ok e
  swap; · cases Result.ok_injective e
  dsimp only [uncurry] at e
  obtain ⟨same, es, e⟩ := bind_eq_ok e
  obtain ⟨_, -, e⟩ := bind_eq_ok e
  dsimp only [uncurry] at e
  obtain ⟨_, -, e⟩ := bind_eq_ok e
  have no : ∀ {x : Result (Slice U8 × (Slice U8 → alloc.vec.Vec U8))}, (x >>= uncurry fun s _ => erase.bytes s >>= fun _ =>
      Result.ok (core.result.Result.Err error.ApiError.Fault)) ≠ .ok (.Ok pk) := fun e => by
    obtain ⟨_, -, e⟩ := bind_eq_ok e
    obtain ⟨_, -, e⟩ := bind_eq_ok e
    cases Result.ok_injective e
  cases same
  · exact (no e).elim
  obtain ⟨b, el, e⟩ := bind_eq_ok e
  cases b
  · exact (no e).elim
  cases Result.ok_injective e
  obtain rfl : sk = s.sk := deref_inj (by simpa [LeakCode.same_bytes_eq] using es)
  exact public_key p hs ea eg es er ev el

end Sylvanite.Leak.Keys
