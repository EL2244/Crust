import Stateless.Steps.Proof.Completes.Proofs
/-! # Links, replays and the coordinator on fixed answers -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Claims)

variable {P : Setup} {Q : Type} {R : Q → Type}

/-! ## Shapes -/

theorem shape_add (s : Sess) (n : ℕ) (x y : Place) (b b' : Body P) : shape s n x y (b + b') = shape s n x y b + shape s n x y b' := by
  simp only [shape, Body.bits, Body.levels, Body.coins, Body.hash, Body.pair, Body.mac, Body.tags,
    Prod.mk_add_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, funext_iff, Pi.add_apply]
  refine ⟨fun k i j => ?_, fun j p => ?_, ?_, ?_, ?_, ?_, fun k p => ?_⟩
  all_goals intros; split_ifs <;> simp

theorem shape_shape (s : Sess) (n : ℕ) (x y : Place) (b : Body P) : shape s n x y (shape s n x y b) = shape s n x y b := by
  simp only [shape, Body.bits, Body.levels, Body.coins, Body.hash, Body.pair, Body.mac, Body.tags,
    Prod.mk.injEq, funext_iff]
  refine ⟨fun k i j => ?_, fun j p => ?_, ?_, ?_, ?_, ?_, fun k p => ?_⟩
  all_goals intros; split_ifs <;> rfl

theorem shape_open (s : Sess) (n : ℕ) (x y : Place) (b pad : Body P) :
    shape s n x y (shape s n x y (b + pad) - pad) = shape s n x y b := by
  have := shape_add s n x y (shape s n x y (b + pad) - pad) pad
  rw [sub_add_cancel, shape_shape] at this
  exact (add_right_cancel ((shape_add s n x y b pad).symm.trans this)).symm

namespace Scene
variable (w : Scene P Q R)

/-! ## Links -/

/-- A message of steps 1 to 5 on its link. -/
def onLink (n : ℕ) (V : B64) (x y : Place) (b : Body P) : Wire P :=
  let pad : Body P := w.dr (.pad (w.s.party x) (w.s.party y) V)
  let c := Payload.sealed (shape w.s n x y (b + pad))
  (c, w.dr (.link (w.s.party x) (w.s.party y) V c))

theorem onLink_congr {n : ℕ} (V : B64) {x y : Place} {b b' : Body P} (e : shape w.s n x y b = shape w.s n x y b') :
    w.onLink n V x y b = w.onLink n V x y b' := by
  simp only [onLink]
  rw [shape_add, shape_add, e]

theorem res_encrypt (n : ℕ) (V : B64) (x y : Place) (b : Body P) :
    res w.o (encrypt w.h w.s n V x y (.sealed b)) = some (w.onLink n V x y b) := by
  simp only [encrypt, res_bind, res_map, w.dr_eq, Option.bind_some, Option.map_some]; rfl

theorem res_encrypt_six (n : ℕ) (V : B64) (x y : Place) (m : Claims) :
    res w.o (encrypt w.h w.s n V x y (.six m)) = some (.six m, w.dr (.link (w.s.party x) (w.s.party y) V (.six m))) := by
  simp only [encrypt, res_bind, res_pure, w.dr_eq, Option.bind_some]

theorem ev_decrypt (n : ℕ) (V : B64) (x y : Place) (b : Body P) :
    ev w.o (decrypt w.h w.s n V x y (w.onLink n V x y b)) = some (.sealed (shape w.s n x y b)) := by
  rw [decrypt, ev_bind, ev_lift, w.dr_eq, Option.bind_some, ev_bind, ev_need _ (by rfl), Option.bind_some]
  simp only [onLink]
  rw [ev_bind, ev_need _ (shape_shape ..), Option.bind_some, ev_bind, ev_lift, w.dr_eq, Option.bind_some, shape_open]
  rfl

/-- The slot of a message. -/
def slot (m : Option (Wire P)) : Option B64 := m.map fun x => w.ro (.slot x)
theorem res_slotOf (m : Option (Wire P)) : res w.o (slotOf w.h m) = some (w.slot m) := by
  cases m with
  | none => rfl
  | some x => rw [slotOf, res_map, w.ro_eq]; rfl

/-! ## Replays -/

/-- The state before reply 0. -/
def blank : Run P Unit := ⟨0, 0, 0, 0, 0, 0, fun _ => none, 0, 0, 0, 0, 0, 0, none, 0, fun _ => none, fun _ => none⟩
/-- Delivery `n` and the reply to it. -/
def step (y : Place) (x : Said P × Run P Unit) (d : Delivery P × ℕ) : OptionT (Prog Q R) (Said P × Run P Unit) := do
  let (inbox, V) ← openDelivery w.h w.s y d.2 d.1 x.2
  round w.h w.A w.s w.l w.g y (d.2 + 1) V inbox x.2
/-- The last round of a request, with the state after it. -/
def replay (y : Place) (ds : List (Delivery P)) : Option (Said P × Run P Unit) :=
  (ev w.o (round w.h w.A w.s w.l w.g y 0 (w.ro (.first w.l w.s.header)) (fun _ => none) blank)).bind fun x =>
    ev w.o (ds.zipIdx.foldlM (w.step y) x)

theorem replay_concat (y : Place) (ds : List (Delivery P)) (d : Delivery P) :
    w.replay y (ds ++ [d]) = (w.replay y ds).bind fun x => ev w.o (w.step y x (d, ds.length)) := by
  simp only [replay, List.zipIdx_append, List.foldlM_append, ev_bind, Option.bind_assoc, List.zipIdx_cons, List.zipIdx_nil,
    List.foldlM_cons, List.foldlM_nil, bind_pure, zero_add]

/-- The reply of place `y` on its deliveries. -/
def reply (ds : Place → List (Delivery P)) (y : Place) : Option (Reply P) :=
  ev w.o (rounds w.h w.A w.l ⟨w.s.party y, w.s, [], ds y⟩ y w.g)

/-- A fact with the cookie and the directed MACs of party `p`. -/
def report (p : Party) (f : Known) : Known × B32 × (Party → B32) :=
  (f, w.dr (.cookie p w.l f), fun j => if j = p then 0 else w.dr (.directed p j w.l f))

theorem reply_eq {ds : Place → List (Delivery P)} {y : Place} (hl : (ds y).length ≤ w.s.last y) {x : Said P × Run P Unit}
    (e : w.replay y (ds y) = some x) : w.reply ds y = some ⟨x.2.sent, x.1.facts.map (w.report (w.s.party y)), x.1.sig⟩ := by
  obtain ⟨x₀, e₀, e⟩ := Option.bind_eq_some_iff.1 e
  have macs (f : Known) := res_each w.o (fun j : Party => if j = w.s.party y then pure 0 else
    w.h.draw (.directed (w.s.party y) j w.l f)) (fun j => if j = w.s.party y then 0 else w.dr (.directed (w.s.party y) j w.l f))
    fun j => by split_ifs; exacts [rfl, w.dr_eq _]
  rw [reply, rounds, ev_bind, ev_need _ hl, Option.bind_some, ev_bind, ev_lift, w.ro_eq, Option.bind_some, ev_bind]
  erw [e₀]
  rw [Option.bind_some, ev_bind]
  erw [e]
  rw [Option.bind_some]
  dsimp only
  rw [ev_bind, ev_lift, res_mapM _ _ (w.report (w.s.party y)) _ fun f => by
    rw [res_bind, w.dr_eq, Option.bind_some, res_bind]; erw [macs]; rfl]
  rfl

theorem reply_of {ds : Place → List (Delivery P)} {y : Place} (hl : (ds y).length ≤ w.s.last y) {x : Said P × Run P Unit}
    (e : w.replay y (ds y) = some x) : ∃ m, w.reply ds y = some m ∧ m.out = x.2.sent ∧ m.reports.map Prod.fst = x.1.facts :=
  ⟨_, w.reply_eq hl e, rfl, by simp [Function.comp_def, report]⟩

theorem res_late {ds : Place → List (Delivery P)} {y : Place} (hl : w.s.last y < (ds y).length) :
    res w.o (rounds w.h w.A w.l ⟨w.s.party y, w.s, [], ds y⟩ y w.g).run = some none := by
  rw [rounds, need, if_neg (not_le.2 hl)]; rfl

/-! ## The coordinator -/

/-- The message from place `x` to place `y` in the replies on `ds`. -/
def outs (ds : Place → List (Delivery P)) (x y : Place) : Option (Wire P) := (w.reply ds x).bind fun m => m.out y
/-- The deliveries after `n` rounds. -/
def dels : ℕ → Place → List (Delivery P)
  | 0 => fun _ => []
  | n + 1 => fun y => dels n y ++ [⟨fun x => w.outs (dels n) x y, fun x y => w.slot (w.outs (dels n) x y)⟩]
theorem length_dels (n : ℕ) (y : Place) : (w.dels n y).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dels, ih]
/-- The views. -/
def V : ℕ → B64
  | 0 => w.ro (.first w.l w.s.header)
  | n + 1 => w.ro (.next (V n) fun x y => w.slot (w.outs (w.dels n) x y))
end Scene
end Stateless.Steps.Honest
