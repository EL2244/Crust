import Frm.StdMain
import Frm.KeyAff
namespace Frm.Key
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt Pb In Sl X O Out HX HY J : Type}

/-- One key for each j in the list u, and the algorithm under the key that the input names. -/
noncomputable def many (F : Alg X Pb In Out HX HY) (x0 : X) (u : List J) : Alg (J → X) (J → Pb) (J × In) Out HX HY where
  gen := prodF (fun _ => F.gen) (fun _ => x0) u
  pub k j := F.pub (k j)
  eval k m := F.eval (k m.1) m.2
/-- The program Γ on the coordinate of the key that the input names. The set of a slot is read at the key j0. -/
def pool (Γ : Prg Pt Pb In Sl X O HX HY) (j0 : J) : Prg Pt (J → Pb) (J × In) Sl (J → X) O HX HY where
  once := Γ.once
  G := Γ.G
  W a p := Γ.W a (p.map (· j0))
  o0 := Γ.o0
  next a p m vs := HP.map (Option.map fun φ v => φ fun g => v g m.1) (Γ.next a (p.map (· m.1)) m.2 vs)

theorem hbind_map {α β γ : Type} (f : α → β) (c : HP HX HY α) (k : β → HP HX HY γ) : hbind (HP.map f c) k = hbind c fun a => k (f a) := by
  induction c with
  | ret a => rfl
  | ask x c ih => exact congrArg (HP.ask x) (funext ih)
theorem trace_pool (Γ : Prg Pt Pb In Sl X O HX HY) (j0 : J) (a p) (m : J × In) (v : Nat → J → X) (d : Nat) : ∀ vs,
    trace (pool Γ j0) a p m v d vs = trace Γ a (p.map (· m.1)) m.2 (fun g => v g m.1) d vs := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro vs
    show hbind (HP.map _ _) _ = hbind _ _
    rw [hbind_map]
    exact congrArg (hbind _) (funext fun o => by cases o with | none => rfl | some φ => exact ih _)
theorem all_map {α β : Type} {p : α → Prop} {q : β → Prop} (f : α → β) (h : ∀ a, p a → q (f a)) {c : HP HX HY α} (hc : All p c) :
    All q (HP.map f c) := by
  induction c with
  | ret a => exact h a hc
  | ask x c ih => exact fun y => ih y (hc y)
theorem pool_shape {Γ : Prg Pt Pb In Sl X O HX HY} {idx d} (h : Shape Γ idx d) (j0 : J) : Shape (pool Γ j0) idx d where
  groups := h.groups
  fresh := h.fresh
  depth a p m vs l := by show HP.map _ _ = _; rw [h.depth a _ _ vs l]; rfl
  reads a p m vs := all_map _ (fun o ho φ e v v' r => by
    cases o with
    | none => cases e
    | some ψ => cases e; exact ho ψ rfl _ _ fun g hg => congrFun (r g hg) _) (h.reads a _ m.2 vs)
theorem two_at (k x : J → X) (j : J) : (fun g => two k x g j) = two (k j) (x j) := funext fun g => by cases g <;> rfl

theorem pool_outSim {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim ε}
    (h : OutSim Γ F (fun _ => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J) :
    OutSim (pool Γ j0) (many F x0 u) (fun _ => D.map fun x _ => x) (fun W _ => mk W) idx d uY
      (fun a p m => sim a (p.map (· m.1)) m.2) ε where
  key k a m τ hk e := by
    rw [trace_pool, two_at]; exact h.key _ a m.2 τ (prodF_supp hk m.1 (hu _)) e
  slot k a g W m τ hk e := fun G hG => by
    have := h.slot _ a g W m.2 τ (prodF_supp hk m.1 (hu _)) e G hG
    rw [E_bind] at this
    rw [E_bind, E_map]
    simp only [trace_pool, two_at]
    exact this

/-- **Shared preprocessing.** A program that is simulatable from the output on slots that do not read the key realizes the algorithm
with many keys on one pool of n slots, with error n * ε. -/
theorem pool_realizes {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim} {ε : Rat}
    (hs : Shape Γ idx d) (h : OutSim Γ F (fun _ => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J)
    (P : Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) :
    Realizes (n * ε) (ideal (pool Γ j0) P (fun _ => x0) uY
        (stdSrc (many F x0 u).gen (many F x0 u).pub (fun _ => D.map fun x _ => x) (fun W _ => mk W) n))
      (simStd (pool Γ j0) P (fun W _ => mk W) idx n fun a p m => sim a (p.map (· m.1)) m.2) ((many F x0 u).res P Γ.once uY) :=
  sim_realizes P _ n hY hε (pool_shape hs j0) (pool_outSim h x0 hu j0)

attribute [instance] funMod
/-- Linear maps stay linear. -/
theorem pool_lin {K : Type} [CommRing K] [Mod K X] [Mod K O] {Γ : Prg Pt Pb In Sl X O HX HY} (h : Maps Γ (Lin K)) (j0 : J) :
    Maps (pool Γ j0) (Lin K) := fun a p m vs => by
  have := h a (p.map (· m.1)) m.2 vs
  show HP.All _ (HP.map _ (Γ.next a (p.map (· m.1)) m.2 vs))
  generalize Γ.next a (p.map (· m.1)) m.2 vs = c at this
  induction c with
  | ret o => cases o with
    | none => intro _ e; cases e
    | some φ =>
      intro ψ e; cases e
      exact ⟨fun x y r => (this φ rfl).lin (fun g => x g m.1) (fun g => y g m.1) r,
        fun _ _ r => (this φ rfl).reads _ _ fun g hg => congrFun (r g hg) _⟩
  | ask x k ih => exact fun y => ih y (this y)

end Frm.Key
