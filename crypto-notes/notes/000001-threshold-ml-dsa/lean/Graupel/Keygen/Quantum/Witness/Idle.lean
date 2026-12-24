import Graupel.Keygen.Quantum.Witness.Claim
import Common.Ladder.Witness.Forgery
/-! # A program that meets the premise of the sizes: it sends nothing and outputs a fixed value -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Claim.Witness
open Classical Function Common Common.Threshold Whole Links MoulinUnaided MoulinUnaided.EngineWire

/-! ## Programs that avoid a mark -/
section
variable {I Q α I' Q' α' β σ D D' ρ ρ' τ I'' : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {P : α → Prop}
/-- On each live path p makes no call that c marks, and its output meets P. -/
def Ends (c : Q → Bool) (P : α → Prop) (p : Prog Q R α) : Prop := Law.Spends c p 0 fun a _ => P a
theorem Ends.bind {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (u : Ends c P p) (v : ∀ a, P a → Ends c P' (f a)) : Ends c P' (p >>= f) := by
  induction p with
  | ret a => exact v a u
  | draw l k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨u.1, fun r => by have := u.2 r; rw [Nat.zero_sub] at this ⊢; exact ih r this⟩
theorem Ends.map {P' : β → Prop} {p : Prog Q R α} {f : α → β} (u : Ends c P p) (v : ∀ a, P a → P' (f a)) : Ends c P' (f <$> p) := u.bind v
theorem stop {a : α} (h : P a) : Ends c P (.ret a : Prog Q R α) := h
theorem ends_ask {x : Q} {k : R x → Prog Q R α} (h : c x = false) (u : ∀ r, Ends c P (k r)) : Ends c P (.ask x k) :=
  ⟨by rw [h]; rfl, fun r => by rw [Nat.zero_sub]; exact u r⟩
theorem ends_all (h : ∀ x, c x = false) (p : Prog Q R α) : Ends c (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ends_ask (h x) ih
theorem Ends.of_calls {p : Prog Q R α} (u : Law.Calls c p 0) : Ends c (fun _ => True) p := Law.calls_iff.1 u
theorem Ends.serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {B : σ → Prop} (h : ∀ x s, c x = false → B s → Ends c' (B ·.2) (g x s))
    {p : Prog Q R α} (u : Ends c P p) {s} (hs : B s) : Ends c' (fun r => P r.1 ∧ B r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact ⟨u, hs⟩
  | draw l k ih => exact fun b hb => ih b (u b hb) hs
  | ask x k ih =>
    have e : c x = false := by have := u.1; cases h : c x <;> simp_all
    exact (h x s e hs).bind fun r hr => ih r.1 (by have := u.2 r.1; rwa [Nat.zero_sub] at this) hr
theorem Ends.via {g : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, c x = false → Ends c' (fun _ => True) (g x)) {p : Prog Q R α} (u : Ends c P p) :
    Ends c' P (p.via g) := by
  induction p with
  | ret a => exact u
  | draw l k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih =>
    have e : c x = false := by have := u.1; cases h : c x <;> simp_all
    exact (h x e).bind fun r _ => ih r (by have := u.2 r; rwa [Nat.zero_sub] at this)
theorem Ends.aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (u : Ends (onBelow c) P p) :
    Ends c P (aside ν p) := by
  refine (Ends.serve (B := fun _ => True) (fun x s e _ => ?_) u trivial).map fun _ e => e.1
  rcases x with x | z
  · exact ends_ask e fun _ => trivial
  · simp only [Common.keeps]; split
    exacts [trivial, fun _ _ => trivial]
theorem Ends.support {p : Prog Q R α} (u : Ends c P p) (g : (x : Q) → σ → PMF (R x × σ)) (s) : ∀ r ∈ (lawWith g p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r m; cases (PMF.mem_support_pure_iff ..).1 m; exact u
  | draw l k ih => intro r m; obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (u b hb) s r m
  | ask x k ih =>
    intro r m; obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih y.1 (by have := u.2 y.1; rwa [Nat.zero_sub] at this) y.2 r m
theorem Ends.odds {c} {p : Prog Empty Nothing Bool} (u : Ends c (· = false) p) : odds p = 0 := by
  have : fixed (fun _ => ()) p true = 0 := by
    induction p with
    | ret a => cases u; exact PMF.pure_apply_of_ne _ _ nofun
    | draw l k ih => exact (PMF.apply_eq_zero_iff ..).2 fun m =>
        let ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (PMF.apply_eq_zero_iff ..).1 (ih b (u b hb)) m
    | ask x k ih => exact x.elim
  rw [Common.odds, this]; rfl
/-- While the program above avoids c, the layer keeps B and avoids c'. It turns an output in P into one in P'. -/
structure Mute (L : Layer I R α I' R' α') (c : Q → Bool) (c' : Q' → Bool) (B : L.σ → Prop) (P : α → Prop) (P' : α' → Prop) : Prop where
  first : ∀ j, Ends (onBelow c') (B ·.2) (L.first j)
  host : ∀ x s, c x = false → B s → Ends (onBelow c') (B ·.2) (L.host x s)
  last : ∀ a s, P a → B s → Ends (onBelow c') P' (L.last a s)
variable {L : Layer I R α I' R' α'} {B : L.σ → Prop} {P' : α' → Prop}
theorem Mute.run (u : Mute L c c' B P P') {A : I → Prog Q R α} (a : ∀ i, Ends c P (A i)) (j) : Ends c' P' (L.run A j) :=
  Ends.aside _ ((u.first j).bind fun y hy => (Ends.serve u.host (a y.1) hy).bind fun _ hr => u.last _ _ hr.1 hr.2)
/-- A layer with nothing marked below, whose last step passes false on. -/
theorem plain (L : Layer I R Bool I' R' Bool) (l : ∀ s, Ends (onBelow fun _ => false) (· = false) (L.last false s)) :
    Mute L c (fun _ => false) (fun _ => True) (· = false) (· = false) :=
  ⟨fun _ => ends_all (by rintro (_ | _) <;> rfl) _, fun _ _ _ _ => ends_all (by rintro (_ | _) <;> rfl) _, fun _ s e _ => e ▸ l s⟩
theorem mute_late {o no lost} {move : D → _} (f : ∀ j, Ends (onBelow c') (fun _ => True) (L.first j))
    (h : ∀ x s, Ends (onBelow c') (fun _ => True) (L.host x s)) :
    Mute (Tamper.late L o no lost move) Sum.isRight c' (·.1 = none) (fun _ => True) (· = lost) := by
  refine ⟨fun j => (f j).map fun _ _ => rfl, ?_, fun a s _ e => by simp only [Tamper.late, e]; exact rfl⟩
  rintro (x | d) s e hs
  · simp only [Tamper.late]; split
    exacts [(h x _).map fun _ _ => hs, hs]
  · cases e
theorem mute_solver {o no lost} {move : D → _} : Mute (Tamper.late L o no lost move) Sum.isRight (fun _ => false) (·.1 = none) (fun _ => True) (· = lost) :=
  mute_late (fun _ => ends_all (by rintro (_ | _) <;> rfl) _) fun _ _ => ends_all (by rintro (_ | _) <;> rfl) _
theorem ends_wider {Z : Type} {V : Z → Type} (p : Prog (Q' ⊕ Z) (Two R' V) β) :
    Ends (onBelow Sum.isRight) (fun _ => True) (p.via (Tamper.widen (D' := D'))) :=
  (ends_all (c := fun _ => false) (fun _ => rfl) p).via (by rintro (x | z) _ <;> exact ends_ask rfl fun _ => trivial)
theorem mute_wider {o no lost} {move : D → _} :
    Mute (Tamper.late (Tamper.wider L D') o no lost move) Sum.isRight Sum.isRight (·.1 = none) (fun _ => True) (· = lost) :=
  mute_late (fun _ => ends_wider _) fun _ _ => ends_wider _
theorem Mute.drawn (u : Mute L c c' B P P') {o no} {first : I'' → Prog _ _ (I × τ × L.σ)} {move : D → τ → L.σ → Prog _ _ (ρ × L.σ)}
    (f : ∀ j, Ends (onBelow c') (B ·.2.2) (first j)) (m : ∀ d t s, B s → Ends (onBelow c') (B ·.2) (move d t s)) :
    Mute (IdealKeygen.drawn L o no first move) (onBelow c) c' (B ·.2) P P' := by
  refine ⟨fun j => (f j).map fun _ e => e, ?_, fun a s => u.last a s.2⟩
  rintro (x | d) ⟨t, s⟩ e hs
  · simp only [IdealKeygen.drawn]; split
    exacts [(u.host x s e hs).map fun _ e => e, hs]
  · cases t
    exacts [hs, (m d _ s hs).map fun _ e => e]
theorem Mute.relayed [Nonempty ρ'] (u : Mute L c c' B P P') {o no shown} {up : ρ' → ρ} {store} (k : ∀ r s, B s → B (store r s)) :
    Mute (IdealKeygen.relayed (D := D) L o no shown up store) (onBelow c) (onBelow c') (B ·.2) P P' := by
  have w {β} {P : β → Prop} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) β} (v : Ends (onBelow c') P p) :
      Ends (onBelow (onBelow c')) P (p.via (IdealKeygen.widen (D := D) (ρ' := ρ'))) :=
    v.via (by rintro (x | z) e <;> exact ends_ask e fun _ => trivial)
  have inner : Mute (R' := IdealKeygen.Drawn R' D ρ') ⟨L.σ, L.Z, L.V, L.ν, fun i => (L.first i).via IdealKeygen.widen,
      fun x s => (L.host x s).via IdealKeygen.widen, fun a s => (L.last a s).via IdealKeygen.widen⟩ c (onBelow c') B P P' :=
    ⟨fun j => w (u.first j), fun x s e hs => w (u.host x s e hs), fun a s e hs => w (u.last a s e hs)⟩
  refine inner.drawn (fun j => ?_) fun d _ s hs => ?_
  exacts [(w (u.first j)).map fun _ e => e, ends_ask rfl fun _ => k _ s hs]
end

/-! ## The solvers of the signing bound, around a program that makes no change -/
section
open IdealKeygen
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {A : IdealKeygen.Adversary F T N}
theorem no_advantage {Q : Type} {R : Q → Type} (Γ : Bool → Game Unit R Bool) (l : ∀ b s, (Γ b).last false s = pure false) {D : Prog Q R Bool} {c}
    (u : Ends c (· = false) D) : advantage Γ D = 0 := by
  have one (b) : (Γ b).chance (fun _ => D) = 0 := ((plain (Γ b) fun s => (l b s).symm ▸ rfl).run (fun _ => u) ()).odds
  rw [advantage, one, one, sub_self, abs_zero]
theorem refused (k : PK) (m : Bytes) : Ends (fun _ => false) Not (accepts (M := World.rom.Prog) World.rom.hash 55 k m ⟨[], 0, fun _ => false⟩) := by
  refine Ends.bind (P := Not) ((ends_all (fun _ => rfl) _).bind fun _ _ => ends_ask rfl fun (o : Out) => ?_) fun _ n e => n e.1
  intro (e : _ ∧ [] = take 48 o)
  have := congrArg List.length e.2
  rw [take, List.length_take, List.length_ofFn] at this
  norm_num at this
theorem up {I Q α : Type} {R : Q → Type} {c : Q → Bool} {P : α → Prop} {B : I → Prog Q R α} (u : ∀ i, Ends c P (B i)) (i) :
    Ends c (fun _ => True) (B i) := (u i).imp fun _ _ _ => trivial
theorem free {Q Z β : Type} {R : Q → Type} {V : Z → Type} (p : Prog (Q ⊕ Z) (Two R V) β) :
    Ends (onBelow fun _ => false) (fun _ => True) p := ends_all (by rintro (_ | _) <;> rfl) p
variable {F T N} (a : ∀ y, Ends (onBelow Sum.isRight) (fun _ => True) (A y))
include a
theorem ends_reseeded (seeds y) : Ends (onBelow Sum.isRight) (fun _ => True) (reseeded seeds F T N A y) := by
  refine fun s _ => (Ends.serve (B := fun _ => True) ?_ (a _) trivial).map fun _ _ => trivial
  rintro ((x | _) | _) _ e _
  · rcases x with z | _ | _ | _
    · cases z <;> exact ends_ask rfl fun _ => trivial
    all_goals exact ends_ask rfl fun _ => trivial
  · cases e
  · exact ends_ask rfl fun _ => trivial
theorem ends_central (y) : Ends (onBelow Sum.isRight) (fun _ => True) (IdealKeygen.central F T N C A y) := by
  unfold IdealKeygen.central
  iterate 5 refine up (Mute.run (Mute.relayed mute_wider fun _ _ e => by exact e) fun y => ?_) y
  exact a y
theorem ends_tableless (y) : Ends Sum.isRight (fun _ => True) (IdealKeygen.tableless F T N C A y) := by
  unfold IdealKeygen.tableless IdealKeygen.toCore
  dsimp only
  refine up (Mute.run (Mute.drawn (c := Sum.isRight) mute_wider (fun j => ?_) fun _ _ _ e => ?_) (ends_central C a)) y
  exacts [(mute_wider.first j).map fun _ e => e, e]
theorem ends_blocks (y) : Ends Sum.isRight (fun _ => True) (IdealKeygen.freshBlocks F T N C A y) := by
  unfold IdealKeygen.freshBlocks IdealKeygen.toInner Tamper.passing
  exact up (Mute.run mute_wider (ends_tableless C a)) y
theorem ends_table {Q τ : Type} {R : Q → Type} (s f) :
    Ends (fun _ => false) (· = false) ((IdealKeygen.tabled (R := R) (τ := τ) s f).run (IdealKeygen.central F T N C A) ()) := by
  unfold IdealKeygen.tabled
  dsimp only
  refine Mute.run (Mute.drawn mute_solver (fun _ => ?_) fun _ _ _ e => ?_) (ends_central C a) ()
  exacts [(free _).bind fun _ _ => (free _).bind fun _ _ => (free _).bind fun _ _ => rfl, (free _).bind fun _ _ => (free _).bind fun _ _ => e]
theorem no_outer : IdealKeygen.outer F T N C A = 0 := by
  have keyed : Ends (fun _ => false) (· = false) ((IdealKeygen.toPrf F T N C).run A ()) := by
    unfold IdealKeygen.toPrf Tamper.Release.toPrf
    dsimp only
    refine Mute.run (Mute.drawn mute_solver (fun j => ?_) fun _ _ _ e => ?_) a ()
    exacts [(mute_solver.first j).map fun _ e => e, (free _).map fun _ _ => e]
  have clash : Ends (fun _ => false) (· = none) ((IdealKeygen.toCollision F T N C).run A ()) := by
    unfold IdealKeygen.toCollision Tamper.toCollision Tamper.playing
    dsimp only
    refine Mute.run (Mute.drawn mute_solver (fun j => ?_) fun _ _ _ e => ?_) a ()
    exacts [(mute_solver.first j).map fun _ e => e, (free _).map fun _ _ => e]
  rw [IdealKeygen.outer, no_advantage _ (by rintro (_ | _) _ <;> rfl) keyed, zero_add]
  exact (clash.map fun _ e => by subst e; simp).odds
set_option exponentiation.threshold 600 in
attribute [local irreducible] Ends Layer.run in
theorem no_machinery : IdealKeygen.machinery F T N C A = 0 := by
  have blocks : Ends (fun _ => false) (· = false) (IdealKeygen.toBlocks.run (IdealKeygen.tableless F T N C A) ()) := by
    unfold IdealKeygen.toBlocks; exact Mute.run mute_solver (ends_tableless C a) ()
  have lock (y) : Ends (fun _ => false) (· = false) (IdealKeygen.toLock.run (IdealKeygen.freshBlocks F T N C A) y) := by
    have u := @ends_blocks E F T N C A a
    generalize IdealKeygen.freshBlocks F T N C A = B at u
    unfold IdealKeygen.toLock
    refine Mute.run mute_solver ?_ y
    exact u
  have a₁ : advantage IdealKeygen.openingLwe (IdealKeygen.toOpening.run (IdealKeygen.central F T N C A) ()) = 0 := by
    unfold IdealKeygen.toOpening; exact no_advantage _ (fun _ _ => rfl) (ends_table C a _ _)
  have a₂ : advantage IdealKeygen.circular (IdealKeygen.toCircular.run (IdealKeygen.central F T N C A) ()) = 0 := by
    unfold IdealKeygen.toCircular; exact no_advantage _ (fun _ _ => rfl) (ends_table C a _ _)
  have a₃ (m) := no_advantage lockLwe (fun _ _ => rfl) ((plain (Lock.reduction (Proof.Sign.setup caps engine) m) fun _ => stop rfl).run lock ())
  rw [IdealKeygen.machinery, a₁, a₂, no_advantage generator (fun _ _ => rfl) blocks, Finset.sum_eq_zero fun m _ => a₃ m]
  simp
attribute [local irreducible] Ends Layer.run in
theorem no_core : IdealKeygen.core F T N C A = 0 := by
  have forger (k) : Ends (fun _ => false) (· = ([], ⟨[], 0, fun _ => false⟩)) (IdealKeygen.toForger.run (IdealKeygen.freshBlocks F T N C A) k) := by
    have u := @ends_blocks E F T N C A a
    generalize IdealKeygen.freshBlocks F T N C A = B at u
    unfold IdealKeygen.toForger
    refine Mute.run mute_solver ?_ k
    exact u
  refine mul_eq_zero_of_right _ (Ladder.Witness.pr_eq_zero _ (Ends.support (c := fun _ => false) ((ends_all (fun _ => rfl) _).bind fun k _ =>
    (forger k.1).bind fun _ e => ?_) _))
  subst e; exact refused ..
end

/-! ## The idle program -/
section
open Moulin.Engine (Setup Face After Rules Crs Mode Top Mid)
open MoulinUnaided.Engine.Shared (Naming under trapdoors)
variable {G : Setup} {F : Face G} {α ι β : Type} {K : After F α} {ν : Naming G} {ρ : Rules G} {B : K.σ → Prop} {f : α}
/-- A solver of the engine outputs false around a program that makes no move, if the later game refuses on its first state. -/
theorem ends_under (init : Ends (fun _ => false) (B ·.2) K.init) (last : ∀ s, B s → Ends (fun _ => false) (· = false) (K.last f s))
    (pre : ι → Moulin.Engine.M β) (g : β → _ → Crs ν.N × Mode F) (accept) (j) : Ends (fun _ => false) (· = false)
      ((under ν ρ K pre (fun b => trapdoors ν >>= fun π => pure (g b π)) accept).run (fun _ => .ret f) j) := by
  have low {γ : Type} {P : γ → Prop} {p : Prog K.Z K.V γ} (u : Ends (fun _ => false) P p) : Ends (onBelow fun _ => false) P (Hop.lower p) :=
    u.via fun z _ => ends_ask (x := Sum.inr z) (k := .ret) rfl fun _ => trivial
  have mute : Mute (under ν ρ K pre (fun b => trapdoors ν >>= fun π => pure (g b π)) accept) (fun _ => true) (fun _ => false)
      (fun t => B t.2.2) (· = f) (· = false) := by
    refine ⟨fun j => low ((ends_all (fun _ => rfl) _).bind fun b _ => init.bind fun y hy => Ends.bind (P := fun r => True ∧ B r.2)
      (Ends.serve (c := fun x => !(x matches .draw ..)) ?_ (.of_calls ?_) hy) fun _ e => by exact e.2), fun _ _ => nofun, fun a t e h => low ?_⟩
    · rintro (x | _ | _) s e h <;> first | exact fun _ _ => h | cases e
    · exact (MoulinUnaided.JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0) fun _ => .pure _
    · subst e; exact (last _ h).map fun _ e => by rw [e]; rfl
  exact mute.run (A := fun _ => .ret f) (fun _ => by exact rfl) j
theorem no_learning {d N k m} {D} (u : ∀ x, Ends (fun _ => false) (· = false) (D x)) : Moulin.Engine.learning d N k m D = 0 := by
  unfold Moulin.Engine.learning
  dsimp only
  rw [((ends_all (fun _ => rfl) _).bind fun x _ => u x).odds, ((ends_all (fun _ => rfl) _).bind fun x _ => u x).odds, sub_self, abs_zero]
end
/-- **The premise of Sizes can be met**, by the program that makes no move, for each cap on tries below 2 ^ 80. -/
def Idle : Prop := ∀ T N C R (J : Links.Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) (L : Limits) n f,
  L.tries < 2 ^ 80 → Zero L n (fun _ => pure f : Cutting J loads F 1)
section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Links.Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (L : Limits) (n : ℕ) (f : Forgery types)
attribute [local irreducible] Program.layout Moulin.Engine.crs Engine.Shared.trapdoors
theorem compiled_idle : compiled L (fun _ => pure f : Cutting J loads F 1) = fun _ => .ret f := rfl
theorem refuses {ι β : Type} (pre : ι → Moulin.Engine.M β) (g : β → _ → _) (accept j) : Ends (fun _ => false) (· = false)
    ((Engine.Shared.under (naming L (Program.setup T N C R)) (Program.rules T N C R n) ((Program.draw (many J.late T N C loads F 1) T N C R).after
      Program.layout) pre (fun b => Engine.Shared.trapdoors (naming L (Program.setup T N C R)) >>= fun π => pure (g b π)) accept).run (fun _ => .ret f) j) :=
  ends_under (K := (Program.draw (many J.late T N C loads F 1) T N C R).after Program.layout) (B := fun s => s.1.2 = []) rfl
    (fun ⟨⟨_, _⟩, _⟩ h => by cases h; exact @decide_eq_false _ (_) fun ⟨_, m, _⟩ => nomatch m) pre g accept j
theorem quiet (y) : Ends (onBelow Sum.isRight) (fun _ => True) (untied T N C loads F (Late.simulate T N C F (atRun 0
    (lowered L n (fun _ => pure f : Cutting J loads F 1)))) y) := by
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → Bool} (L : Layer I R α I' R' α') (g : α → α')
      (first : ∀ j, Law.Calls (onBelow c) (L.first j) 0) (last : ∀ a s, L.last a s = pure (g a)) {A : I → Prog Q R α}
      (a : ∀ i, Ends (fun _ => true) (fun _ => True) (A i)) (j) : Ends c (fun _ => True) (L.run A j) :=
    Mute.run (c := fun _ => true) (B := fun _ => True) (P := fun _ => True) ⟨fun j => .of_calls (first j), fun _ _ e => (nomatch e), fun a s _ _ => (last a s).symm ▸ trivial⟩ a j
  have still {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → Bool} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {s}
      (u : Ends (fun _ => true) (fun _ => True) p) : Ends c (fun _ => True) (Prod.fst <$> p.serve g s) :=
    (Ends.serve (c := fun _ => true) (B := fun _ => True) (fun _ _ e => nomatch e) u trivial).map fun _ _ => trivial
  have a (i) : Ends (fun _ => true) (fun _ => True) (lowered L n (fun _ => pure f : Cutting J loads F 1) i) := by
    rw [lowered, compiled_idle]
    exact still (pass (Engine.Shared.simulator (F := J.face loads F 1) (naming L (Program.setup T N C R)) (Program.rules T N C R n)) id (fun _ => Layers.calls_inIdeal (c := fun _ => true) (fun _ => rfl)
      (MoulinUnaided.Joined.cnt_crs.bind (m := 0) fun _ => (MoulinUnaided.JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0) fun _ => .pure _))
      (fun _ _ => rfl) (fun _ => stop trivial) i)
  have b (i) : Ends (fun _ => true) (fun _ => True) (Late.simulate T N C F (atRun 0 (lowered L n (fun _ => pure f : Cutting J loads F 1))) i) :=
    pass (Late.simulator J.late T N C F) id (fun _ _ _ => trivial) (fun _ _ => rfl) (fun _ => Ends.aside (c := fun _ => true) _ (still (a ()))) i
  have c (i) := pass (c := onBelow Sum.isRight) (toIdeal T N C loads F) id (Counting.first_calls T N C loads F (j := 0) fun _ => le_rfl) (fun _ _ => rfl) b i
  generalize Late.simulate T N C F _ = X at c
  rw [untied, tied]
  exact @ends_reseeded E F T N _ c _ y
end
set_option exponentiation.threshold 600 in
attribute [local irreducible] Program.layout Moulin.Engine.crs Engine.Shared.trapdoors Ends Layer.run in
theorem idle : Idle := fun T N C R J loads E F L n f few => by
  have cover : ((naming L (Program.setup T N C R)).cover.card : ℝ) ≤ 2 ^ 87 := by
    have : (naming L (Program.setup T N C R)).cover.card ≤ 2 ^ 87 :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    exact_mod_cast this
  have u := quiet J loads F L n f
  refine ⟨?_, ?_, no_outer C u, no_machinery C u, no_core C u⟩ <;> rw [compiled_idle]
  · rw [Engine.Shared.trapdoorTerms, Finset.sum_eq_zero fun _ _ => no_learning fun x => by exact refuses J loads F L n f _ _ _ x, zero_add]
    exact ⟨by positivity, le_trans (by gcongr) (by norm_num : (128 * 2 ^ 87 / 2 ^ 294 : ℝ) ≤ _)⟩
  · have z {ι : Type} (i back) (pre : ι → _) (x) : Ends (fun _ => false) (· = false) ((Engine.Shared.solving (naming L (Program.setup T N C R))
        (Program.rules T N C R n) ((Program.draw (many J.late T N C loads F 1) T N C R).after Program.layout) i back pre).run (fun _ => .ret f) x) :=
      refuses J loads F L n f _ _ _ x
    rw [Engine.Shared.hidingTerms, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => by
      rw [no_learning (z i b _), Finset.sum_eq_zero fun _ _ => no_learning (z i b _), no_learning (z i b _), no_learning (z i b _)]; simp, zero_add]
    exact ⟨by positivity, le_rfl⟩
end Graupel.Keygen.Quantum.Claim.Witness
