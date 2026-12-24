import Glaze.Game.Quantum.Proof.Pool.Counts
import Glaze.Game.Quantum.Proof.Pool.Twin
import Glaze.Game.Quantum.Proof.Sessions.HopsSeeds
/-! # The first three worlds, cut at a small desk

Up to level 2 the bureau is a desk with four kinds of calls: a read of a public point, a read under the key of an honest pair, and the making and showing
of a commitment. All code above the desk is one caller, the same at each level. -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Foyer
open Common hiding Vec box
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Point)
open Sessions.Desks (Hid hid won)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)}

abbrev Keys (Γ : Setting) := Party Γ.ρ → Party Γ.ρ → B32
abbrev Floor (Γ : Setting) (Z : Type) := (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ
/-- The oracles of a world with true cells. -/
abbrev Spot (Γ : Setting) (Z : Type) := Floor Γ Z ⊕ Cell₂ Γ
abbrev Spot.Ans (V : Z → Type) : Spot Γ Z → Type := Two (Ground V) fun _ => Dig
abbrev Spot.law (ν : (z : Z) → PMF (V z)) : (y : Spot Γ Z) → PMF (y.Ans V) := Common.laws (Pool.laws ν) fun _ => Common.unif Dig
abbrev On (V : Z → Type) (Γ : Setting) := Prog (Spot Γ Z) (Spot.Ans V)
def spot (y : Spot Γ Z) : On V Γ (y.Ans V) := call y
def truth : (x : Call (Cell₂ Γ) (Label Γ × Dig) (Floor Γ Z)) → On V Γ (x.Reply Dig (Ground V))
  | .hash c => spot (.inr c) | .extract _ => pure none | .other x => spot (.inl x)
/-- A point under a pair key, without the key and the pair. -/
inductive Bare | pads (id : B32) (n : ℕ) | check (id : B32) (v : Dig) | mask (ct : Dig) (n : ℕ)
abbrev Bare.Ans : Bare → Type | pads .. => Coin | check .. => Ext | mask .. => Response
def Bare.law : (y : Bare) → PMF y.Ans | pads .. => Common.unif Coin | check .. => Common.unif Ext | mask .. => Common.unif Response
def Bare.point (k : B32) (a b : Party Γ.ρ) : Bare → Floor Γ Z
  | pads id n => .inr (.inr (.inl (.inr (.pads k id a b n)))) | check id v => .inr (.inr (.inl (.inr (.checkPad k id v a b))))
  | mask ct n => .inr (.inr (.inl (.inl (.mask k ct n))))
def Bare.value {k : B32} {a b : Party Γ.ρ} : (y : Bare) → Ground V (y.point k a b) → y.Ans | pads .., v | check .., v | mask .., v => v

/-! ## The desk -/
inductive Desk (C : Finset (Party Γ.ρ)) (Z : Type)
  | read (y : Floor Γ Z ⊕ Point Γ) | veil (h : Hid C) (y : Bare) | make (h : Label Γ) (x : Ext) | «show» (h : Label Γ)
abbrev Desk.Ans (V : Z → Type) : Desk C Z → Type
  | read y => Two (Ground V) (fun _ => Dig) y | veil _ y => y.Ans | make .. => Dig | «show» _ => B32
def Desk.isRead : Desk C Z → Bool | read _ => true | _ => false
structure Shelf (C : Finset (Party Γ.ρ)) where
  (salts : Label Γ → Option B32 := fun _ => none) (made : Label Γ → Option Dig := fun _ => none) (value : Label Γ → Ext := 0)
  (opened : Label Γ → Option (B32 × Ext × Dig) := fun _ => none) (veiled : Tab fun c : Hid C × Bare => c.2.Ans := fun _ => none)
def Shelf.commit (t : Shelf C) (h : Label Γ) (x : Ext) (salt : B32) : On V Γ Dig :=
  ((t.opened h).filter (·.1 = salt)).elim (spot (.inr (h, x, some salt))) fun y => if y.2.1 = x then pure y.2.2 else spot (.inr (h, x, none))
/-- The private cell of an honest pair. -/
def Shelf.hidden {Q : Type} {R : Q → Type} (t : Shelf C) (h : Hid C) (y : Bare) : Prog Q R (y.Ans × Shelf C) := (t.veiled (h, y)).elim
  ((fun v => (v, { t with veiled := update t.veiled (h, y) (some v) })) <$> sample y.law) fun v => pure (v, t)
/-- The desk of a level, where f holds the keys of honest pairs. -/
def desk (level : ℕ) (f : Hid C → B32) : (x : Desk C Z) → Shelf C → On V Γ (x.Ans V × Shelf C)
  | .read (.inl y), t => (·, t) <$> spot (.inl y)
  | .read (.inr p), t => (·, t) <$> t.commit p.1 p.2.1 p.2.2
  | .veil h y, t => if 1 ≤ level then t.hidden h y else (fun v => (y.value v, t)) <$> spot (.inl (y.point (f h) h.1.1 h.1.2))
  | .make h x, t => if 2 ≤ level then (fun v => (v, { t with made := update t.made h (some v), value := update t.value h x })) <$> sample (Common.unif Dig)
      else do let r ← cell t.salts h (sample (Common.unif B32)); (·, { t with salts := r.2 }) <$> t.commit h x r.1
  | .show h, t => (fun r => (r.1, { t with
      salts := r.2, opened := if 2 ≤ level then update t.opened h ((t.made h).map (r.1, t.value h, ·)) else t.opened })) <$>
      cell t.salts h (sample (Common.unif B32))

/-! ## The caller -/
abbrev At (V : Z → Type) (C : Finset (Party Γ.ρ)) := Prog (Desk C Z) (Desk.Ans V)
def tell (x : Desk C Z) : At V C (x.Ans V) := call x
def pub : (z : Ora₂ Γ) → At V C z.Ans
  | .tossCommit id i x => tell (.read (.inr ((0, id, i), 0, x)))
  | .checkCommit id i x => tell (.read (.inr ((1, id, i), 0, x)))
  | .shareCommit id i x salt => tell (.read (.inr ((2, id, i), x, salt)))
  | z => tell (.read (.inl (.inr (.inr (.inl (.inr z))))))
def session : (z : Ora Γ) → At V C z.Ans
  | .mask key ct n => tell (.read (.inl (.inr (.inr (.inl (.inl (.mask key ct n)))))))
  | z => tell (.read (.inl (.inl (.inr z))))
variable (K : Keys Γ)
def pair (a b : Party Γ.ρ) (y : Bare) (zero : y.Ans) : At V C y.Ans := if a = b then pure zero else
  if h : a ∉ C ∧ b ∉ C ∧ a ≠ b then tell (.veil (hid h) y) else y.value <$> tell (.read (.inl (y.point (K (min a b) (max a b)) (min a b) (max a b))))
/-- The calls of the coins and of the upper layer, at the desk. -/
def route : (x : PadOp Γ ⊕ Rest Γ) → At V C (Two (fun _ => Coin) Rest.Ans x)
  | .inl (id, a, b, n) | .inr (.inl (.known id a b n)) => pair K a b (.pads id n) 0
  | .inr (.inl (.ora z)) => session z
  | .inr (.inl (.pub z)) | .inr (.inr (.inr (.ask z))) => pub z
  | .inr (.inl (.key a b)) => pure (if a ∈ C ∨ b ∈ C then K (min a b) (max a b) else 0)
  | .inr (.inl (.mask a b ct n)) => pair K a b (.mask ct n) 0
  | .inr (.inl (.check id v a b)) => pair K a b (.check id v) 0
  | .inr (.inr (.inl (.ask z))) => tell (.read (.inr z))
  | .inr (.inr (.inl (.make h x))) => tell (.make h x)
  | .inr (.inr (.inl (.show h))) => tell (.show h)
  | .inr (.inr (.inl .seen)) => pure fun _ => none
  | .inr (.inr (.inr (.fix ..))) | .inr (.inr (.inr (.ready ..))) => pure ()
variable (Qa Qs Qr : ℕ)
def passed (x : Mid Γ) (s : Up Γ × CoinSt Γ) : At V C (x.Ans × Up Γ × CoinSt Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((upper C Qa Qr x s.1).serve (coinLayer C false) s.2).via (route K)
variable (C) in
/-- The step has the number that the party expects. -/
def Due (i : Party Γ.ρ) (p : Seat Γ) : In₂ Γ → Prop
  | .pool2 _ lines => i ∉ C ∧ p.step = 1 ∧ lines i = p.own | .pool3 .. => p.step = 2 | .pool4 .. => i ∉ C ∧ p.step = 3 | .pool5 .. => p.step = 4
  | .pool6 _ commits => i ∉ C ∧ p.step = 5 ∧ commits i = p.commit | .pool7 .. => p.step = 6 | _ => False
def lobby : (x : Mid Γ ⊕ Bytes) → Up Γ × CoinSt Γ → At V C (Two Mid.Ans (fun _ => Out) x × Up Γ × CoinSt Γ)
  | .inr y, s => (·, s) <$> tell (.read (.inl (.inl (.inl y))))
  | .inl (.ora₂ z), s => (·, s) <$> pub z
  | .inl (.pool i tr id x), s => (s.1.seats i id).elim (pure (none, s)) fun p =>
      if Due C i p x then passed K Qa Qr (.pool i tr id x) s else pure (none, s)
  | .inl x, s => passed K Qa Qr x s
abbrev Book (Γ : Setting) := Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)
def hosting (u : Setup Γ) : (x : Move (scheme₂ Γ) ⊕ Z) → Book Γ × Up Γ × CoinSt Γ → At V C (Two Move.Reply V x × Book Γ × Up Γ × CoinSt Γ)
  | .inl x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (calling C Qa Qs Qr u.key x s.1).serve (lobby u.2.2 Qa Qr) s.2
  | .inr z, s => (·, s) <$> tell (.read (.inl (.inr (.inl z))))
def ending (u : Setup Γ) (f : Forgery (types Γ)) (s : Book Γ × Up Γ × CoinSt Γ) : At V C Bool := (fun r => decide r.1) <$>
  (((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨s.1.1, fun i => (dealt u.key u.2.1 0 i, fun _ => none), {}⟩).via Hybrid.oracles).serve (lobby u.2.2 Qa Qr) s.2
variable (C) in
def opening (u : Setup Γ) : Book Γ × Up Γ × CoinSt Γ :=
  ((⟨(handed C u).1, C.toList.map .corrupt⟩, fun i => ({}, { key := u.2.1.heldBy i, pair := 0 })), {}, {})
variable (C V) in
/-- All code above the desk. -/
def above : _root_.Quantum.Code ((types Γ).Pub × (Party Γ.ρ → Option (scheme₂ Γ).State)) (Two (Move.Reply (S := scheme₂ Γ)) V) (Forgery (types Γ)) Unit
    (Desk.Ans (C := C) V) Bool where
  σ := Setup Γ × Book Γ × Up Γ × CoinSt Γ
  first _ := (fun u => (handed C u, u, opening C u)) <$> sample (setup Γ)
  host x s := (fun r => (r.1, s.1, r.2)) <$> hosting Qa Qs Qr s.1 x s.2
  last f s := ending Qa Qs Qr s.1 f s.2
variable (C) in
/-- The chance at the desk of a level, for the caller D. -/
def deskly (level : ℕ) (ν : (z : Z) → PMF (V z)) (D : At V C Bool) : ℝ≥0∞ :=
  mean (Common.unif (Hid C → B32)) fun f => won (Spot.law ν) (desk level f) (fun _ => True) D {}
variable (C V) in
/-- A commitment is made once, and shown only after it was made. -/
def duty : Sessions.Cutting.Duty (Desk.Ans (C := C) V) (Set (Label Γ)) where
  pre | .make h _, S => h ∉ S | .show h, S => h ∈ S | _, _ => True
  next | .make h _, S => insert h S | _, S => S
  fair _ _ := True

end Glaze.Game.Quantum.Pool.Foyer
