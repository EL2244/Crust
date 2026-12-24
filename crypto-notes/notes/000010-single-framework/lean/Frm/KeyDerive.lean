import Frm.KeyJoin
import Frm.PreDef
namespace Frm.Key
open Skel Lean.Grind Frm.Std
variable {Pt Pb In Sl X O Out HX HY Tw : Type} (K : Type) [CommRing K] [Mod K X]

/-- The algorithm under the key k + τ w, for the tweak w in the input. -/
def related (F : Alg X Pb In Out HX HY) (τ : Tw → X) : Alg X Pb (Tw × In) Out HX HY :=
  ⟨F.gen, F.pub, fun k m => F.eval (k + τ m.1) m.2⟩
def onHead (f : Pb → Pb) : List Pb → List Pb | [] => [] | p :: l => f p :: l
/-- The program Γ on the key plus τ w, with the derived public key dp w. -/
def derive (Γ : Prg Pt Pb In Sl X O HX HY) (τ : Tw → X) (dp : Tw → Pb → Pb) : Prg Pt Pb (Tw × In) Sl X O HX HY where
  once := Γ.once
  G := Γ.G
  W := Γ.W
  o0 := Γ.o0
  next a p m vs := HP.map (Option.map fun φ v => φ fun g => v g + at0 (K := K) (τ m.1) g) (Γ.next a (onHead (dp m.1) p) m.2 vs)

theorem trace_derive (Γ : Prg Pt Pb In Sl X O HX HY) (τ dp a p) (m : Tw × In) (v : Nat → X) (d : Nat) : ∀ vs,
    trace (derive K Γ τ dp) a p m v d vs = trace Γ a (onHead (dp m.1) p) m.2 (fun g => v g + at0 (K := K) (τ m.1) g) d vs := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro vs
    show hbind (HP.map _ _) _ = hbind _ _
    rw [hbind_map]
    exact congrArg (hbind _) (funext fun o => by cases o with | none => rfl | some φ => exact ih _)
theorem two_shift (k x t : X) : (fun g => two k x g + at0 (K := K) t g) = two (k + t) x := funext fun g => by
  cases g with
  | zero => rfl
  | succ g => exact add_zero K x
theorem derive_shape {Γ : Prg Pt Pb In Sl X O HX HY} {idx d} (h : Shape Γ idx d) (τ : Tw → X) (dp) : Shape (derive K Γ τ dp) idx d where
  groups := h.groups
  fresh := h.fresh
  depth a p m vs l := by show HP.map _ _ = _; rw [h.depth a _ _ vs l]; rfl
  reads a p m vs := all_map _ (fun o ho φ e v v' r => by
    cases o with
    | none => cases e
    | some ψ => cases e; exact ho ψ rfl _ _ fun g hg => by rw [r g hg]) (h.reads a _ m.2 vs)

omit [CommRing K] [Mod K X] in
theorem trace_reads {Γ : Prg Pt Pb In Sl X O HX HY} {idx d} (hs : Shape Γ idx d) {a p m} {v v' : Nat → X}
    (h : ∀ g ∈ Γ.G a, v g = v' g) (j : Nat) : ∀ vs, trace Γ a p m v j vs = trace Γ a p m v' j vs := by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro vs
    have r := hs.reads a p m vs
    show hbind (Γ.next a p m vs) _ = hbind (Γ.next a p m vs) _
    generalize Γ.next a p m vs = c at r
    induction c with
    | ret o => cases o with
      | none => rfl
      | some φ => show trace _ _ _ _ _ _ _ = trace _ _ _ _ _ _ _; rw [r φ rfl v v' h, ih]
    | ask x k ik => exact congrArg (HP.ask x) (funext fun y => ik y (r y))

omit [CommRing K] [Mod K X] in
theorem pure_supp (x : X) : (Dist.pure x).Supp x := ⟨1, List.mem_singleton.2 rfl, by decide⟩
/-- Γ is simulatable from the output under each derived key. -/
theorem derive_outSim {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim} {ε : Rat}
    (hs : Shape Γ idx d) {τ : Tw → X} (h : ∀ k w, F.gen.Supp k → OutSim Γ (F.at (k + τ w)) (fun _ => D) mk idx d uY sim ε)
    {dp : Tw → Pb → Pb} (hp : ∀ k w, F.pub (k + τ w) = dp w (F.pub k)) :
    OutSim (derive K Γ τ dp) (related K F τ) (fun _ => D) mk idx d uY (fun a p m => sim a (onHead (dp m.1) p) m.2) ε where
  key k a m t s e := by
    rw [trace_derive]
    have := (h k m.1 s).key _ a m.2 t (pure_supp _) e
    simp only [Alg.at, hp] at this
    have z : trace Γ a [dp m.1 (F.pub k)] m.2 (two (k + τ m.1) (k + τ m.1)) d [] =
        trace Γ a [dp m.1 (F.pub k)] m.2 (two (k + τ m.1) k) d [] :=
      trace_reads hs (fun g hg => by rw [hs.groups, e] at hg; cases List.mem_singleton.1 hg; rfl) d []
    rw [z, ← two_shift K] at this; exact this
  slot k a g W m t s e := by
    have := (h k m.1 s).slot _ a g W m.2 t (pure_supp _) e
    simp only [Alg.at, hp] at this
    simp only [trace_derive, two_shift]; exact this
/-- The premise holds if the tweaks keep the support of the generator. -/
theorem derived_of_closed {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim} {ε : Rat}
    (h : OutSim Γ F (fun _ => D) mk idx d uY sim ε) {τ : Tw → X} (hk : ∀ k w, F.gen.Supp k → F.gen.Supp (k + τ w)) (k w)
    (s : F.gen.Supp k) : OutSim Γ (F.at (k + τ w)) (fun _ => D) mk idx d uY sim ε :=
  ⟨fun _ a m t e => h.key _ a m t (by rw [Dist.supp_pure e]; exact hk k w s),
    fun _ a g W m t e => h.slot _ a g W m t (by rw [Dist.supp_pure e]; exact hk k w s)⟩

end Frm.Key
