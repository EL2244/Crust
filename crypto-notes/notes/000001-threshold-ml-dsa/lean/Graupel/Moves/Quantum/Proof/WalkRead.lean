import Graupel.Moves.Proof.RareCcaForm
import Graupel.Moves.Quantum.Proof.WalkView
/-! # One read of the stores under any means, and the calls that read no capsule -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Common Common.Hop
open Function hiding eval
open Graupel.Reshare.Moves.Rare (Sealed Paired more marks aim)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z α : Type} {R : Z → Type} {n : L.Place → ℕ}

/-- The value under the name r, or in the public table. -/
def reading (m : Means L kem R) (v : Vault L kem) (k : Key) (x : PrfIn kem.CT) (r : Option (Label L kem.CT)) : Prog Z R x.Ans :=
  r.elim (m.pub k x) (m.secret v · k x)
/-- The means do not read the log. -/
def Unlogged (m : Means L kem R) : Prop := ∀ v g, m.secret (more v g) = m.secret v
section
variable {m : Means L kem R} (v : Vault L kem) (s : Seat L) (ek : Seat L → kem.EK) (u : Under kem.CT) (k : Key) (x : PrfIn kem.CT)
theorem ask_eq : v.ask m k x = (·, more v [.asked k x]) <$> reading m v k x (v.shown k x) := rfl
theorem peek_eq : v.peek m k x = reading m v k x (v.shown k x) := rfl
theorem supply_eq (a : Unlogged m) : supply m s ek (.prf u k x) v = (·, more v (marks v s u k x)) <$> reading m v k x (aim v s u k x) := by
  simp only [supply, Vault.read, aim, marks]
  rcases v.label s u with _ | h
  · simp only [ask_eq, Functor.map_map]; rfl
  · by_cases o : v.Hidden h
    · simp only [o, if_true, Option.filter, decide_true, Option.some_or]
      cases x <;> rfl
    · simp only [o, if_false, ask_eq, Functor.map_map, Option.filter, decide_false]
      exact congrArg _ (congrArg (fun f : _ → _ → (x : PrfIn kem.CT) → Prog Z R x.Ans => (v.shown k x).elim (m.pub k x) fun h => f h k x)
        (a v [.used h k x false]))
end
theorem unlogged_upTo (shut) (read : (z : Spot L kem.CT) → Prog Z R z.Ans) : Unlogged (upTo shut read) := fun _ _ => rfl
theorem unlogged_coined (i) (read : (z : Spot L kem.CT) → Prog Z R z.Ans) (coin) (t : Shell kem n) (now) : Unlogged (coined i read coin t now) :=
  fun _ _ => rfl
theorem unlogged_shelled {σ : Seeded kem} (pub) (t : Shell kem n) : Unlogged (shelled (σ := σ) pub t) := fun _ _ => rfl
theorem tabled_secret (read : (z : Spot L kem.CT) → Prog Z R z.Ans) (v : Vault L kem) (h k x) :
    (tabled read).secret v h k x = (place v.Inner h x).2 <$> read (place v.Inner h x).1 := by
  have : tabled read = Rare.Cca.routed read (tabled call) :=
    ((Rare.Cca.routed_tabled ..).trans (congrArg _ (funext fun z => Common.via_call ..))).symm
  rw [this]
  exact (congrArg (Prog.via read) (secret_eq v h k x)).trans ((Common.via_map ..).trans (congrArg _ (Common.via_call ..)))

/-! ## Calls that read no capsule -/
/-- A read at a place of the store, on an input that is no pair of capsules and no coins of a capsule. -/
def Bare : Need L CT → Prop
  | .prf (.sent ..) .. | .prf (.got _) .. | .prf _ _ (.pair ..) | .prf _ _ (.capsule ..) | .wrap .. | .unwrap _ => False
  | _ => True
def Only : Prog (Need L CT) Need.Ans α → Prop | .ret _ => True | .draw .. => False | .ask y k => Bare y ∧ ∀ a, Only (k a)
theorem Only.bind {β} {p : Prog (Need L CT) Need.Ans α} {f : α → Prog (Need L CT) Need.Ans β} (a : Only p) (b : ∀ y, Only (f y)) : Only (p >>= f) := by
  induction p with
  | ret y => exact b y
  | draw => exact a
  | ask y k ih => exact ⟨a.1, fun r => ih r (a.2 r)⟩
theorem only_each {N} {f : Fin N → Prog (Need L CT) Need.Ans α} (a : ∀ j, Only (f j)) : Only (each N f) := by
  induction N with
  | zero => trivial
  | succ N ih => exact (a 0).bind fun _ => (ih fun j => a j.succ).bind fun _ => trivial
/-- The calls of a machine that neither send nor open a capsule. -/
def Simple : KeyCall L CT → Prop | .send .. | .link .. => False | _ => True
theorem store_simple (F : Prims E L kem.CT) (i) {x : KeyCall L kem.CT} (o : Simple x) (g : Ring kem) :
    ∃ p : Prog (Need L kem.CT) Need.Ans (x.Ans × (Party → Key)), Only p ∧ ∀ g' : Ring kem, g'.hk = g.hk → g'.held = g.held → g'.made = g.made →
      store F i x g' = (fun y => (y.1, { g' with held := y.2 })) <$> p := by
  refine ⟨(fun y => (y.1, y.2.held)) <$> store F i x g, Only.bind ?_ fun _ => trivial, ?_⟩
  · rcases x with _ | me | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;> first | exact o.elim | exact ⟨trivial, fun _ => trivial⟩ | skip
    · by_cases h : me.val < 128 <;> simp only [store, h, ite_true, ite_false] <;> exact ⟨trivial, fun _ => trivial⟩
    · exact (only_each fun _ => by split; exacts [trivial, ⟨trivial, fun _ => trivial⟩]).bind fun _ => ⟨trivial, fun _ => trivial⟩
  · rintro ⟨dk, hk, held, sent, made⟩ rfl rfl rfl
    rcases x with _ | me | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;> first | exact o.elim | rfl | skip
    · by_cases h : me.val < 128 <;> simp only [store, h, ite_true, ite_false] <;> rfl
    · simp only [store, _root_.map_bind, Functor.map_map]
end Graupel.Reshare.Moves.Steady.Walk
