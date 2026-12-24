import NistP.Kernel.Word
import NistP.Arith.SlpEquiv
/-! # Sums and multiples of polynomials, written for the kernel -/
namespace NistP.FPoly
open NistP.Arith (lit lit_eq rec_cond beq_true ble_true)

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
        rw [Bool.eq_iff_iff, Nat.blt_eq, ble_true]; omega
      rw [this]
      cases Nat.ble x y
      · exact byLength_eq lt eq gt 2 rfl a b
      · exact byLength_eq lt eq gt 0 rfl a b
    · exact byOrder_eq lt eq gt a b

noncomputable def add.k (m : Nat) (p : Terms) : Terms → Terms :=
  List.rec (fun q => q) (fun s p ih q => List.rec (s :: p) (fun t q ihq => byOrder (s :: ih (t :: q))
    (lit (Nat.mod (Nat.add s.2 t.2) m) fun e => Bool.rec ((s.1, e) :: ih q) (ih q) (Nat.beq e 0)) (t :: ihq) s.1 t.1) q) p

theorem add_eq (m : Nat) : ∀ p q, add m p q = add.k m p q
  | [], _ => rfl
  | (a, c) :: p, q => by
    rw [add]
    induction q with
    | nil => rfl
    | cons t q ih =>
      obtain ⟨b, d⟩ := t
      have e : add.k m ((a, c) :: p) ((b, d) :: q) = byOrder ((a, c) :: add.k m p ((b, d) :: q))
        (Bool.rec ((a, (c + d) % m) :: add.k m p q) (add.k m p q) (Nat.beq ((c + d) % m) 0))
        ((b, d) :: add.k m ((a, c) :: p) q) a b := rfl
      rw [e, byOrder_eq, addHead, ih, add_eq m p q, add_eq m p (_ :: q)]
      cases Nat.beq ((c + d) % m) 0 <;> split <;> simp_all [choose] <;> split <;> simp_all

theorem add.k_eq : add.k = add := by funext m p q; exact (add_eq m p q).symm

kernelize monMul

noncomputable def scaleBy (m c : Nat) (f : Mon → Mon) (p : Terms) : Terms :=
  List.rec [] (fun t _ ih => lit (Nat.mod (Nat.mul c t.2) m) fun e => Bool.rec ((f t.1, e) :: ih) ih (Nat.beq e 0)) p

noncomputable def scale (m c : Nat) (p : Terms) : Terms :=
  List.rec [] (fun t _ ih => lit (Nat.mod (Nat.mul c t.2) m) fun e => Bool.rec ((t.1, e) :: ih) ih (Nat.beq e 0)) p

noncomputable def mulTerm.k (m : Nat) (a : Mon) (c : Nat) (p : Terms) : Terms :=
  lit c fun c => List.rec (scale m c p) (fun x a _ => scaleBy m c (monMul.k (x :: a)) p) a

theorem scaleBy_eq (m c : Nat) (a : Mon) (p : Terms) : scaleBy m c (monMul a) p = mulTerm m a c p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [mulTerm, ← ih]
    have e : scaleBy m c (monMul a) (t :: p) = Bool.rec ((monMul a t.1, c * t.2 % m) :: scaleBy m c (monMul a) p)
      (scaleBy m c (monMul a) p) (Nat.beq (c * t.2 % m) 0) := rfl
    rw [e]
    cases Nat.beq (c * t.2 % m) 0 <;> rfl

theorem mulTerm.k_eq : mulTerm.k = mulTerm := by
  funext m a c p
  rw [← scaleBy_eq, ← monMul.k_eq]
  cases a with
  | nil => rw [monMul.k_eq]; rfl
  | cons => rfl

/-- Loops of `do` blocks stay as they are. -/
noncomputable def _root_.List.forIn'.loop.k := @List.forIn'.loop
theorem _root_.List.forIn'.loop.k_eq : @List.forIn'.loop.k = @List.forIn'.loop := rfl

initialize Isa.Kernelize.smallCache.modify fun c =>
  ((c.insert ``add false).insert ``mulTerm false).insert ``List.forIn'.loop false

run_cmd Isa.Kernelize.smallCache.modify fun c => (c.insert ``add false).insert ``mulTerm false

def substFrom {m : Nat} (d : List (FPoly m)) (lo hi : Nat) (c : Nat) : Mon → Terms
  | [] => [([], c)]
  | v :: a =>
      bif Nat.ble lo v && Nat.blt v hi then mul m (d.getD (v - lo) (var v)).t (substFrom d lo hi c a)
      else mulTerm m [v] 1 (substFrom d lo hi c a)

def substDrop {m : Nat} (defs : List (FPoly m)) (lo hi c : Nat) (a : Mon) : Terms := substFrom (defs.drop lo) lo hi c a

theorem substDrop_eq : @substDrop = @substMon := by
  funext m defs lo hi c a
  induction a with
  | nil => rfl
  | cons v a ih =>
    rw [substMon, ← ih]
    simp only [substDrop, substFrom]
    cases h : Nat.ble lo v
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        Nat.add_sub_cancel' (Nat.le_of_ble_eq_true h)]

kernelize substDrop

noncomputable def substMon.k := @substDrop.k
theorem substMon.k_eq : @substMon.k = @substMon := substDrop.k_eq.trans substDrop_eq

end NistP.FPoly
