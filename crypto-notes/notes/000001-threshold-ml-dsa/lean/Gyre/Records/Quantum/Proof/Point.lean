import Gyre.Records.Quantum.Proof.Count
import Gyre.Late.Proof.ChainThrough
/-! # The simulator answers calls of the oracle pointwise, so the rule on hash chains passes through it -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Late.Chain (plain_bind)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The calls of digests and challenges of the late game. -/
def chainMark : Late.In (kinds p π) ⊕ Side p π → Bool | .inl x => Late.hashes (.inl x) | _ => false
/-- No draw, at most `j` calls, and at most `b` of them for digests and challenges. -/
def Point (c : Tabs p π α) (j b : ℕ) : Prop := Law.Plain (fun _ => true) c j ∧ c.Calls chainMark b
namespace Point
theorem pure (a : α) (j b) : Point (pure a : Tabs p π α) j b := ⟨trivial, trivial⟩
theorem bind {c : Tabs p π α} {f : α → Tabs p π β} {j j' k b} (h : Point c j 0) (hf : ∀ a, Point (f a) j' b) (l : j + j' ≤ k := by omega) :
    Point (c >>= f) k b := ⟨plain_bind h.1 (fun a => (hf a).1) l, h.2.bind_le (fun a => (hf a).2) (by omega)⟩
theorem mono {c : Tabs p π α} {j j' b b'} (h : Point c j b) (l : j ≤ j' := by omega) (l' : b ≤ b' := by omega) : Point c j' b' :=
  ⟨by simpa using plain_bind h.1 (f := Pure.pure) (n := 0) (fun _ => trivial) l, h.2.mono l'⟩
theorem map {c : Tabs p π α} {f : α → β} {j b} (h : Point c j b) : Point (f <$> c) j b :=
  ⟨plain_bind h.1 (n := 0) (fun _ => trivial) le_rfl, h.2.map⟩
theorem ite {c : Prop} [Decidable c] {a a' : Tabs p π α} {j b} (h : Point a j b) (h' : Point a' j b) : Point (if c then a else a') j b := by
  split <;> assumption
theorem dite {c : Prop} [Decidable c] {a : c → Tabs p π α} {a' : ¬ c → Tabs p π α} {j b} (h : ∀ u, Point (a u) j b) (h' : ∀ u, Point (a' u) j b) :
    Point (dite c a a') j b := by split; exacts [h _, h' _]
theorem late (x) : Point (late (p := p) (π := π) x) 1 (Late.hashes (.inl x)).toNat := ⟨⟨rfl, one_pos, fun _ => trivial⟩, .call _⟩
theorem side (x) : Point (side (p := p) (π := π) x) 1 0 := ⟨⟨rfl, one_pos, fun _ => trivial⟩, .call _⟩
theorem each {n} {f : Fin n → Tabs p π α} (h : ∀ i, Point (f i) 1 0) : Point (each n f) n 0 := by
  induction n with
  | zero => exact pure ..
  | succ n ih => rw [each_succ]; exact (h 0).bind (fun _ => (ih fun i => h i.succ).bind (j' := 0) (k := n) fun _ => pure ..)
theorem column (k sid d b i l) : Point (column (p := p) (π := π) k sid d b i l) (2 ^ 25) 0 := each fun _ => late _
theorem pub (x : In p π) : Point (pub x) (2 ^ 25) (hashes (.inl x)).toNat := by
  cases x
  case pad => simp only [Lifted.pub]; split; exacts [column .., (side _).mono]
  case hash | kappa | coin | stream => exact (late _).mono (by omega) le_rfl
  all_goals exact (side _).mono
theorem drawn (a) : Point (drawn (p := p) (π := π) a) 1 0 := (side _).map
theorem look (z ν honest all inlaid) (m : Mem p π) (x : In p π) :
    Point (look z ν honest all inlaid m x) (2 ^ 25 + 4) (hashes (.inl x)).toNat := by
  cases x
  case mask => exact ite (side _).mono (pub _).mono
  case give => exact ite (side _).map.mono (pub _).mono
  case kappa | half | tagKey | stream => exact ite ((drawn _).bind fun _ => ite (side _).map.mono (pub _)) (pub _).mono
  case tag => exact ite ((drawn _).bind fun _ => (side _).bind (k := 2 ^ 25 + 1) fun _ => ite (side _).mono (pub _)) (pub _).mono
  case pad k sid i l d b =>
    exact dite (fun _ => (drawn _).bind fun _ => (side _).bind (k := 2 ^ 25 + 3) fun _ => (drawn _).bind (k := 2 ^ 25 + 2) fun _ =>
      (side _).bind (k := 2 ^ 25 + 1) fun _ => ite (column ..) (pub (.pad k sid i l d b))) fun _ => (pub (.pad k sid i l d b)).mono (by omega) le_rfl
  case nonce => exact pure ..
  case coin d => exact (pub (.coin d)).mono (by omega) le_rfl
  case hash d => exact (pub (.hash d)).mono (by omega) le_rfl
end Point
theorem calls_service {Q : Type} {R : Q → Type} {o : Q → Bool} (z : Seeds p.N π) (x b n) :
    (service (Q := Q) (R := R) p.C True True z x b).Calls o n := by
  cases x <;> simp only [service, serveWith]
  case decaps => exact .map (by cases uniformKey .. <;> trivial)
  all_goals repeat' first | exact trivial | exact .map (Busy.closed' ..) | split
/-- At most `a` moves of the late game and `b` calls of its digests and challenges. -/
def Cost (c : Outer p π α) (a b : ℕ) : Prop :=
  c.Calls (Sum.elim Sum.isRight fun _ => false) a ∧ c.Calls (Sum.elim Late.hashes fun _ => false) b
namespace Cost
theorem pure (x : α) (a b) : Cost (pure x : Outer p π α) a b := ⟨trivial, trivial⟩
theorem bind {c : Outer p π α} {f : α → Outer p π β} {a b a' b' a'' b''} (h : Cost c a b) (hf : ∀ x, Cost (f x) a' b')
    (l : a + a' ≤ a'' := by omega) (l' : b + b' ≤ b'' := by omega) : Cost (c >>= f) a'' b'' :=
  ⟨h.1.bind_le (fun x => (hf x).1) l, h.2.bind_le (fun x => (hf x).2) l'⟩
theorem map {c : Outer p π α} {f : α → β} {a b} (h : Cost c a b) : Cost (f <$> c) a b := ⟨h.1.map, h.2.map⟩
theorem mono {c : Outer p π α} {a b a' b'} (h : Cost c a b) (l : a ≤ a' := by omega) (l' : b ≤ b' := by omega) : Cost c a' b' :=
  ⟨h.1.mono l, h.2.mono l'⟩
theorem ite {c : Prop} [Decidable c] {x y : Outer p π α} {a b} (h : Cost x a b) (h' : Cost y a b) : Cost (if c then x else y) a b := by
  split <;> assumption
theorem ideal (mv) (b) : Cost (ideal (p := p) (π := π) mv) 1 b := ⟨.call_one _, .call_zero rfl _⟩
theorem lift {c : Tabs p π α} {b} (h : c.Calls chainMark b) : Cost (lift c) 0 b :=
  ⟨Calls.via (o := fun _ => false) (k := 0) (m := 0) (by rintro (x | x) <;> exact .call_zero rfl _) (.none _ _),
    by simpa [Lifted.lift] using Calls.via (k := 1) (by rintro (x | x) <;> simpa using .call _) h⟩
theorem run (z) (m : Mem p π) {c : Code p π α} {n} (ν) (h : Busy c n) : Cost (run z m c ν) 0 n := lift (by
  simpa [inside] using Calls.serve (k := 1) (by
    rintro (x | x) b
    exacts [calls_service .., ((Point.look ..).2.mono (by simpa using Bool.toNat_le _)).map]) h _)
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem keysAt (x : Proc p π) (sid M) : Cost (Lifted.lift (keysAt x sid M)) 0 0 := lift ((Point.drawn _).2.bind (b := 0) fun _ _ => trivial)
theorem sample {γ : Type} {l : PMF γ} {f : γ → Outer p π α} {a b} (h : ∀ y, Cost (f y) a b) : Cost (Common.sample l >>= f) a b :=
  ⟨fun y => (h y).1, fun y => (h y).2⟩
theorem mimic [Inhabited π.kem.EK] (mv) (m : Mem p π) : Cost (mimic z enc mat Γ H E mv m) 1 (3 * busy p) := by
  have hb : 3 * (p.N * p.N) + 11 * p.N + 10 ≤ 3 * busy p := by unfold busy; nlinarith
  refine Cost.mono (a := 1) (b := 3 * (p.N * p.N) + 11 * p.N + 10) ?_ le_rfl hb
  have sh (mv : Move p π) (ν) {β} (f : _ → Outer p π β) {a b} (hf : ∀ x, Cost (f x) a b) :
      Cost (Lifted.run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m mv) m.state) ν >>= f) a (3 * (p.N * p.N) + 9 * p.N + 9 + b) :=
    (run z m ν ((Busy.sieve ..).bind fun _ => Busy.drive ..)).bind hf
  unfold Lifted.mimic; dsimp only
  simp only [LawfulMonad.bind_assoc, pure_bind]
  split
  · refine (sh _ _ _ (a := 1) (b := 1) fun _ => ?_).mono
    split; exacts [(ideal _ 0).bind fun _ => (run z _ _ (Busy.signOn ..)).bind (a'' := 0) (b'' := 1) fun _ => pure _ 0 0, pure ..]
  · refine (run z _ _ (Busy.welcome ..)).bind (a' := 1) (b' := p.N + 1) fun _ => ?_
    split
    swap; · exact pure ..
    refine (run z _ _ (Calls.each (a := 1) fun _ => Busy.elim _ fun _ => .bind (a := 0) (b := 1) (Busy.use _) fun _ =>
      .bind (b := 0) (Busy.ask _) fun _ => .pure _ 0)).bind (a' := 1) (b' := 1) fun _ => ?_
    exact (ideal _ 0).bind fun _ => ite (pure _ 0 1) ((run z _ _ (Busy.receipt ..)).bind fun _ => pure _ 0 0)
  · refine (run z _ _ (Busy.checkList ..)).bind (a' := 1) (b' := 3 * p.N + 1) fun _ => ?_
    split
    swap; · exact pure ..
    exact (keysAt ..).bind fun _ => sample fun _ => (run z _ _ (Busy.parcels ..)).bind (a'' := 1) (b'' := 3 * p.N + 1) fun _ =>
      (ideal _ 0).bind (a'' := 1) (b'' := 1) fun _ => (run z _ _ (Busy.signOn ..)).bind (a'' := 0) (b'' := 1) fun _ => pure _ 0 0
  · refine (sh _ _ _ (a := 1) (b := p.N * 2) fun _ => ?_).mono
    split
    swap; · exact pure ..
    exact ite (pure ..) (ite (ideal ..).map (ite ((run z _ _ (Calls.each (a := 2) fun _ => .ite (.pure _ _) <|
      (Busy.ask _).bind fun _ => (Busy.ask _).bind fun _ => .pure _ 0)).bind fun _ => (ideal _ 0).map) (pure ..)))
  · split; exacts [ite (ideal ..).map (pure ..), pure ..]
  · split
    swap; · exact pure ..
    refine ite ((run z _ _ (Busy.reach ..)).bind (a' := 1) (b' := 2 + (p.N * 1 + (p.N + 1))) fun _ => ?_)
      (ite ((ideal _ 0).bind fun _ => (run z _ _ ((Busy.sharing ..).bind fun _ => Calls.map (.ite (Busy.tagsOn ..) (.pure _ _)))).bind
        (a'' := 0) (b'' := 2 + p.N * 2) fun _ => pure _ 0 0) (pure ..))
    split
    swap; · exact pure ..
    exact (ideal _ 0).bind fun _ => (run z _ _ ((Busy.sharing ..).bind fun _ => (Busy.wrapped ..).bind fun _ => (Busy.signGifts ..).map)).bind
      (a'' := 0) (b'' := 2 + (p.N * 1 + (p.N + 1))) fun _ => pure _ 0 0
  · refine (sh _ _ _ (a := 1) (b := 0) fun _ => ?_).mono
    split; exacts [ite (pure ..) (ite (pure ..) ((ideal _ 0).bind fun _ => pure _ 0 0)), pure ..]
  iterate 7 exact (sh _ _ _ (a := 1) (b := 0) fun _ => ite (ideal ..).map (pure ..)).mono
  exact (sh _ _ _ (a := 1) (b := 0) fun _ => pure ..).mono
end Cost
end Gyre.Records.Typed.Lifted
