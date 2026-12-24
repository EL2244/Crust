import NistP.Models.Link.Replay
import Isa.Kernelize
import NistP.Arith.Poly
/-!
# The commands of `Replay.lean`, written for the kernel

Copies with recursors in the place of pattern matching, each proved equal to its original.  They have names of their own, below
`NistP.Link.Fast`.
-/
namespace NistP.Link
open NistP.FPoly NistP.Sched
open NistP.Arith (lit)

/-- The last two tests of `Job.accepts`. -/
def safeOn (S : Schedule) (n lo hi : Nat) (ranges : List Range) (α β : Int) (E : List Nat) : Bool :=
  covers lo hi (ranges.map fun r => (r.lo, r.hi)) && ranges.all fun r => S.accepts n r { α := α, β := β } E

namespace Fast

noncomputable def byLength {β : Type} (lt gt r : β) (a : Mon) : Mon → β :=
  List.rec (fun b => List.rec r (fun _ _ _ => lt) b) (fun _ _ ih b => List.rec gt (fun _ b _ => ih b) b) a

noncomputable def byOrder {β : Type} (lt eq gt : β) (a : Mon) : Mon → β :=
  List.rec (fun b => List.rec eq (fun _ _ _ => lt) b) (fun x a ih b => List.rec gt (fun y b _ =>
    Bool.rec (byLength lt gt (Bool.rec gt lt (Nat.ble x y)) a b) (ih b) (Nat.beq x y)) b) a

def choose {β : Type} (lt eq gt : β) : Nat → β
  | 0 => lt
  | 1 => eq
  | _ => gt

theorem byLength_eq {β : Type} (lt eq gt : β) (k : Nat) (h : Nat.beq k 1 = false) :
    ∀ a b, byLength lt gt (choose lt eq gt k) a b = choose lt eq gt (monCmp a b k)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: a, _ :: b => by rw [monCmp, h]; exact byLength_eq lt eq gt k h a b

theorem byOrder_eq {β : Type} (lt eq gt : β) : ∀ a b, byOrder lt eq gt a b = choose lt eq gt (monCmp a b 1)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | x :: a, y :: b => by
    have e : byOrder lt eq gt (x :: a) (y :: b) = Bool.rec (byLength lt gt (Bool.rec gt lt (Nat.ble x y)) a b)
      (byOrder lt eq gt a b) (Nat.beq x y) := rfl
    rw [e, monCmp]
    cases h : Nat.beq x y
    · have : Nat.blt x y = Nat.ble x y := by
        have := Nat.ne_of_beq_eq_false h
        rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.ble_eq]; omega
      rw [this]
      cases Nat.ble x y
      · exact byLength_eq lt eq gt 2 rfl a b
      · exact byLength_eq lt eq gt 0 rfl a b
    · exact byOrder_eq lt eq gt a b

noncomputable def NistP.FPoly.add.k (m : Nat) (p : Terms) : Terms → Terms :=
  List.rec (fun q => q) (fun s p ih q => List.rec (s :: p) (fun t q ihq => byOrder (s :: ih (t :: q))
    (lit (Nat.mod (Nat.add s.2 t.2) m) fun e => Bool.rec ((s.1, e) :: ih q) (ih q) (Nat.beq e 0)) (t :: ihq) s.1 t.1) q) p

theorem add_eq (m : Nat) : ∀ p q, add m p q = NistP.FPoly.add.k m p q
  | [], _ => rfl
  | (a, c) :: p, q => by
    rw [add]
    induction q with
    | nil => rfl
    | cons t q ih =>
      obtain ⟨b, d⟩ := t
      have e : NistP.FPoly.add.k m ((a, c) :: p) ((b, d) :: q) = byOrder ((a, c) :: NistP.FPoly.add.k m p ((b, d) :: q))
        (Bool.rec ((a, (c + d) % m) :: NistP.FPoly.add.k m p q) (NistP.FPoly.add.k m p q) (Nat.beq ((c + d) % m) 0))
        ((b, d) :: NistP.FPoly.add.k m ((a, c) :: p) q) a b := rfl
      rw [e, byOrder_eq, addHead, ih, add_eq m p q, add_eq m p (_ :: q)]
      cases Nat.beq ((c + d) % m) 0 <;> split <;> simp_all [choose] <;> split <;> simp_all

theorem NistP.FPoly.add.k_eq : NistP.FPoly.add.k = add := by
  funext m p q; exact (add_eq m p q).symm

open Lean Elab in
/-- `kernelize`, with names below `NistP.Link.Fast`. -/
elab "fast_copy " fs:ident* : command => Command.liftTermElabM do
  Isa.Kernelize.scope.set `NistP.Link.Fast
  for c in [``add, ``mulTerm, ``inv, ``monic, ``Alg.reduce, ``key, ``hashP, ``hashF, ``Alg.find, ``Alg.prodOf, ``Link.sub, ``lead,
      ``Alg.findOne, ``Alg.findTwo, ``splits, ``lookMon, ``Alg.redMon, ``Alg.pass, ``substMon] do
    Isa.Kernelize.smallCache.modify (·.insert c false)     -- not unfolded where they are used
  try
    for f in fs do
      withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <|
        Isa.Kernelize.kernelize (← realizeGlobalConstNoOverloadWithInfo f)
  finally Isa.Kernelize.scope.set .anonymous

fast_copy monMul key lookMon

noncomputable def scaleBy (m c : Nat) (f : Mon → Mon) (p : Terms) : Terms :=
  List.rec [] (fun t _ ih => lit (Nat.mod (Nat.mul c t.2) m) fun e => Bool.rec ((f t.1, e) :: ih) ih (Nat.beq e 0)) p

noncomputable def scale (m c : Nat) (p : Terms) : Terms :=
  List.rec [] (fun t _ ih => lit (Nat.mod (Nat.mul c t.2) m) fun e => Bool.rec ((t.1, e) :: ih) ih (Nat.beq e 0)) p

noncomputable def NistP.FPoly.mulTerm.k (m : Nat) (a : Mon) (c : Nat) (p : Terms) : Terms :=
  lit c fun c => List.rec (scale m c p) (fun x a _ => scaleBy m c (NistP.FPoly.monMul.k (x :: a)) p) a

theorem scaleBy_eq (m c : Nat) (a : Mon) (p : Terms) : scaleBy m c (monMul a) p = mulTerm m a c p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [mulTerm, ← ih]
    have e : scaleBy m c (monMul a) (t :: p) = Bool.rec ((monMul a t.1, c * t.2 % m) :: scaleBy m c (monMul a) p)
      (scaleBy m c (monMul a) p) (Nat.beq (c * t.2 % m) 0) := rfl
    rw [e]
    cases Nat.beq (c * t.2 % m) 0 <;> rfl

theorem NistP.FPoly.mulTerm.k_eq : NistP.FPoly.mulTerm.k = mulTerm := by
  funext m a c p
  rw [← scaleBy_eq, ← NistP.FPoly.monMul.k_eq]
  cases a with
  | nil => rw [NistP.FPoly.monMul.k_eq]; rfl
  | cons => rfl

noncomputable def NistP.Link.Alg.find.k (s : Alg) (a : Mon) : Option Terms :=
  lit (Nat.succ (NistP.Link.key.k a)) fun k => Option.rec none (fun l => NistP.Link.lookMon.k a l) (Isa.Sym.Trie.getR s.rels k)

theorem NistP.Link.Alg.find.k_eq : NistP.Link.Alg.find.k = Alg.find := by
  funext s a
  rw [NistP.Link.Alg.find.k, Arith.lit_eq, NistP.Link.key.k_eq, NistP.Link.lookMon.k_eq, Alg.find]
  show _ = match Isa.Sym.Trie.getR s.rels (key a + 1) with | none => none | some l => lookMon a l
  cases Isa.Sym.Trie.getR s.rels (key a + 1) <;> rfl

fast_copy Run.cmds Run.move Cfg.only Job.start Job.finish Spec.start Spec.finish safeOn stepsOf

end Fast

end NistP.Link
