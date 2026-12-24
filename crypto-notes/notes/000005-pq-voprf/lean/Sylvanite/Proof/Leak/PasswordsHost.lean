import Sylvanite.TCB.Traces.PasswordsHost
import Sylvanite.Proof.Leak.Passwords
import Meta.Instrument
/-!
The contracts of Proof/Leak/Passwords hold for the library's host, written here after `Local` in
code/sylvanite/src/passwords/mod.rs (not translated), given the generator and Argon2id; and for stores in memory.
-/
open sylvanite_core sylvanite_pw sylvanite_core.Shipped Aeneas Aeneas.Std
namespace Sylvanite.Leak
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
def single (x : Slice U8) : alloc.vec.Vec (alloc.vec.Vec U8) := .from [⟨x⟩] (by simp; scalar_tac)
theorem PR.Sylvanite.Leak.single {a b : Slice U8} (h : RSlice Top a b) : RVec (RVec Top) (single a) (single b) := by
  simp only [RVec, Leak.single, alloc.vec.Vec.from_val]
  exact .cons h .nil

/-- `m`, with `f` applied to the result. -/
theorem F.map {α β} {R : Rel α} {S : Rel β} {m t s} (f g : α → β) (h : F R m t s) (k : ∀ a b, R a b → S (f a) (g b)) :
    F S (m >>= fun a => .ok (f a)) t (s.bind fun b => .prim (.ok (g b)) []) := fun c p e => by
  obtain ⟨a, e1, e2⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective e2
  obtain ⟨b, hb, r⟩ := h a p e1
  exact ⟨g b, by simp [Sim.bind, Sim.prim, hb], k a b r⟩

def okOpt {α ε} : core.result.Result α ε → Option α | .Ok a => some a | .Err _ => none
theorem okOpt.rel {α β ε W} {v : α → W} {S : Rel β} {a b : core.result.Result α ε} (f g : α → Option β)
    (h : okView v a = okView v b) (k : ∀ x y, v x = v y → ROpt S (f x) (g y)) : ROpt S ((okOpt a).bind f) ((okOpt b).bind g) := by
  cases a <;> cases b <;> simp only [okView, Sum.inl.injEq, reduceCtorEq] at h
  · exact k _ _ h
  · trivial

namespace Pw
/-- Assumed of Argon2id: it shows whether it failed and `shows`, the addresses of its data-dependent passes. -/
structure Argon where
  hard : stretch.Stretch → Slice U8 → Slice U8 → Result (Res Bytes)
  d : stretch.Stretch → Slice U8 → Slice U8 → Trace
  sd : stretch.Stretch → Slice U8 → Slice U8 → Sim (Res Bytes)
  shows : stretch.Stretch → Slice U8 → Slice U8 → List (List ℕ)
  sim : ∀ c s s' x x', RSlice Top s s' → RSlice Top x x' → F (RRes (RVec Top) Eq) (hard c s x) (d c s x) (sd c s' x')
  marks : ∀ c s x, pubs (d c s x) = shows c s x

/-- The assumption can be met with nothing shown. -/
def Argon.copy : Argon where
  hard _ _ x := .ok (.Ok ⟨x⟩)
  d _ _ _ := []
  sd _ _ x := .prim (.ok (.Ok ⟨x⟩)) []
  shows _ _ _ := []
  sim _ _ _ _ _ _ h := F.prim (J.ok rfl h) rfl (Ok.ofTotal _ (Total.ok _))
  marks _ _ _ := rfl

sim_theorem lengths : ∀ k, F Eq (refs.lengths k) (Of.sylvanite_pw.refs.lengths.tr k) (Of.sylvanite_pw.refs.lengths.sim k)

abbrev Api (α : Type) := core.result.Result α error.ApiError
def first (v : alloc.vec.Vec (Array U8 num(digestBytes)#usize)) : Option Bytes := v.val.head?.map fun a => ⟨a.to_slice⟩

noncomputable def Host.local (r : Rand) (a : Argon) {K St Sk U V W : Type} (key : K → U) (state : St → V) (secret : Sk → W)
    (blind : K → Slice U8 → Slice U8 → r.Self → Result (Api (Bytes × St) × r.Self)) (tb : K → _ → _ → _ → Trace) (sb : K → Slice U8 → _ → r.Self → Sim _)
    (hb : ∀ k t x x' h h', lenS x = lenS x' → F (fun a b => okView (fun v => (lenV v.1, state v.2)) a.1 =
      okView (fun v => (lenV v.1, state v.2)) b.1) (blind k x t h) (tb k x t h) (sb k x' t h'))
    (fin : K → St → Slice U8 → Result (Api (alloc.vec.Vec (Array U8 num(digestBytes)#usize)) × St)) (tf : K → _ → _ → Trace) (sf : K → _ → _ → Sim _)
    (hf : ∀ k k' s s' b, key k = key k' → state s = state s' →
      F (fun a b => okView lenV a.1 = okView lenV b.1) (fin k s b) (tf k s b) (sf k' s' b))
    (ans : Sk → Slice U8 → Slice U8 → Result (Api Bytes)) (ta : Sk → _ → _ → Trace) (sa : Sk → _ → _ → Sim _)
    (ha : ∀ k k' t b, secret k = secret k' → F (fun a b => okView lenV a = okView lenV b) (ans k b t) (ta k b t) (sa k' b t)) :
    Host :=
  let drawn (x : Option Bytes × r.Self) : Res Bytes × r.Self := (x.1.elim (.Err .Host) .Ok, x.2)
  let asked (k : K) (x : Api (Bytes × St) × r.Self) := ((okOpt x.1).bind fun v => some (v.1, k, v.2), x.2)
  let opened (h : r.Self) (x : Api (alloc.vec.Vec (Array U8 num(digestBytes)#usize)) × St) := ((okOpt x.1).bind first, h)
  let answered (h : r.Self) (x : Api Bytes) := ((okOpt x).bind some, h)
  { Self := r.Self, Key := K, State := K × St, Secret := Sk, V := U × V, W := W
    inst := {
      rand := fun h n => r.inst.draw h n >>= fun x => .ok (drawn x)
      hard := fun h c s x => a.hard c s x >>= fun y => .ok (y, h)
      shape := fun _ k => refs.lengths k
      blind := fun h k t x => blind k x t h >>= fun y => .ok (asked k y)
      finalize := fun h s b => fin s.1 s.2 b >>= fun y => .ok (opened h y)
      evaluate := fun h k t b => ans k b t >>= fun y => .ok (answered h y) }
    d := (r.d.1, fun _ => a.d, fun _ k => Of.sylvanite_pw.refs.lengths.tr k, fun h k t x => tb k x t h,
      fun _ s b => tf s.1 s.2 b, fun _ k t b => ta k b t, ())
    sd := (fun h n => (r.sd.1 h n).bind fun x => .prim (.ok (drawn x)) [],
      fun h c s x => (a.sd c s x).bind fun y => .prim (.ok (y, h)) [],
      fun _ k => Of.sylvanite_pw.refs.lengths.sim k,
      fun h k t x => (sb k x t h).bind fun y => .prim (.ok (asked k y)) [],
      fun h s b => (sf s.1 s.2 b).bind fun y => .prim (.ok (opened h y)) [],
      fun h k t b => (sa k b t).bind fun y => .prim (.ok (answered h y)) [], ())
    state := Prod.map key state
    secret := secret
    rand := fun h h' n n' e => (r.draw h h' n n' e).map _ _ fun ⟨x, _⟩ ⟨y, _⟩ q => by
      refine ⟨?_, trivial⟩
      cases x <;> cases y <;> first | exact q.1.elim | rfl | exact q.1
    hard := fun h h' c _ s s' x x' e p q => by
      subst e; exact (a.sim c s s' x x' p q).map (·, h) (·, h') fun _ _ q => ⟨q, trivial⟩
    shape := fun _ _ k _ e => by subst e; exact lengths k
    blind := fun h h' k _ t _ x x' e e' p => by
      subst e e'
      exact (hb k t x x' h h' p.length_eq).map (asked k) (asked k) fun _ _ q => ⟨okOpt.rel _ _ q fun _ _ w =>
        ⟨lenV.rel (Prod.mk.inj w).1, Prod.ext rfl (Prod.mk.inj w).2⟩, trivial⟩
    finalize := fun h h' s s' b _ p e => by
      subst e
      refine (hf _ _ _ _ b (congrArg Prod.fst p) (congrArg Prod.snd p)).map (opened h) (opened h') fun _ _ q =>
        ⟨okOpt.rel _ _ q fun x y w => ?_, trivial⟩
      unfold first lenV at *
      cases hx : x.val <;> cases hy : y.val <;> simp_all [ROpt]
      exact lenV.rel (by simp [lenV, alloc.vec.Vec.val, Array.to_slice])
    evaluate := fun h h' k k' t _ b _ p e e' => by
      subst e e'
      exact (ha k k' t b p).map (answered h) (answered h') fun _ _ q => ⟨okOpt.rel _ _ q fun _ _ w => lenV.rel w, trivial⟩ }

theorem same {α} (a : α) : F Eq (.ok a) [] (.prim (.ok a) []) := F.prim (J.refl _ _) rfl (Ok.ofEq rfl)

def Cache.memory : Cache where
  Self := Slice U8 → Option Bytes
  inst := ⟨fun s i => .ok (s i)⟩
  d := (fun _ _ => [], ())
  sd := (fun s i => .prim (.ok (s i)) [], ())
  get _ _ _ _ e e' := by subst e e'; exact same _
  quiet _ _ := rfl

open Classical in
noncomputable def Table.memory : Table where
  Self := Slice U8 → Array U64 2#usize × Bool
  inst := ⟨fun s i => .ok (s i, s), fun s i x c => .ok (.Ok (), Function.update s i (x, c))⟩
  d := (fun _ _ => [], fun _ _ _ _ => [], ())
  sd := (fun s i => .prim (.ok (s i, s)) [], fun s i x c => .prim (.ok (.Ok (), Function.update s i (x, c))) [], ())
  read _ _ _ _ e e' := by subst e e'; exact same _
  write _ _ _ _ _ _ _ _ e1 e2 e3 e4 := by subst e1 e2 e3 e4; exact same _
  quiet _ _ _ _ := ⟨rfl, rfl⟩
end Pw

namespace Plain
sim_theorem host_blind : ∀ (r : Rand) (k : Key) (t x x' : Slice U8) (h h' : r.Self), lenS x = lenS x' →
  F (fun a b => okView (fun v => (lenV v.1, state v.2)) a.1 = okView (fun v => (lenV v.1, state v.2)) b.1)
    (scheme.blind_with inst r.inst k (single x) t h)
    (Of.sylvanite_core.scheme.blind_with.tr inst traces r.inst r.d k (single x) t h)
    (Of.sylvanite_core.scheme.blind_with.sim inst traces sims r.inst r.d r.sd k (single x') t h')
sim_theorem host_finalize : ∀ (k k' : Key) (s s' : State) (b : Slice U8), key k = key k' → state s = state s' →
  F (fun a b => okView lenV a.1 = okView lenV b.1) (inst.finalize k s b) (traces.2.2.2.2.2.1 k s b) (sims.2.2.2.2.2.1 k' s' b)
sim_theorem host_answer : ∀ (k k' : Secret) (t b : Slice U8), secret k = secret k' →
  F (fun a b => okView lenV a = okView lenV b) (inst.blind_evaluate k b t) (traces.2.2.2.2.2.2.2.2.2.2.2.2.1 k b t) (sims.2.2.2.2.2.2.2.2.2.2.2.2.1 k' b t)

/-- The host of code/sylvanite over api.rs. -/
noncomputable def host (r : Rand) (a : Pw.Argon) : Pw.Host := Pw.Host.local r a key state secret
  (fun k x t h => scheme.blind_with inst r.inst k (single x) t h) _ _ (fun k t x x' h h' => host_blind r k t x x' h h')
  inst.finalize _ _ host_finalize
  inst.blind_evaluate _ _ host_answer
end Plain

end Sylvanite.Leak
