import Frm.KeyWide
namespace Frm.Key
open Skel Skel.Dist Comp Classical
variable {Pt Pb Pp In X O Out HX HY J : Type} {ε : Rat}

/-- One key for each j in the list u, presignatures from D, and fin under the key that the input names. -/
noncomputable def manyPre (F : Pre.Two X Pb Pp In Out HX HY) (D : Dist (Pp × X)) (x0 : X) (u : List J) :
    Pre.Two (J → X) (J → Pb) Pp (J × In) Out HX HY where
  gen := prodF (fun _ => F.gen) (fun _ => x0) u
  pub k j := F.pub (k j)
  pre _ := D.map fun z => (z.1, fun _ => z.2)
  fin k p st m := F.fin (k m.1) p (st m.1) m.2
theorem pool_preShape {Γ : Prg Pt Pb In Nat X O HX HY} {d} (hs : Pre.Shape Γ d) (j0 : J) : Pre.Shape (pool Γ j0) d where
  once := hs.once
  groups := hs.groups
  depth a p m vs l := by show HP.map _ _ = _; rw [hs.depth a _ _ vs l]; rfl
  reads a p m vs := all_map _ (fun o ho φ e v v' r => by
    cases o with
    | none => cases e
    | some ψ => cases e; exact ho ψ rfl _ _ fun g hg => congrFun (r g hg) _) (hs.reads a _ m.2 vs)
theorem pool_finSim {Γ : Prg Pt Pb In Nat X O HX HY} {F : Pre.Two X Pb Pp In Out HX HY} {D : Dist (Pp × X)} {mk d uY sim}
    (hD : ∀ k, F.pre k = D) (h : Pre.FinSim Γ F mk d uY sim ε) (x0 : X) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J) :
    Pre.FinSim (pool Γ j0) (manyPre F D x0 u) (fun W p _ => mk W p) d uY (fun a p m => sim a (p.map (· m.1)) m.2) ε :=
  fun k z g W m τ hk hz => by
    obtain ⟨y, hy, rfl⟩ := supp_map hz
    rw [trace_pool, two_at]
    exact h _ y g W m.2 τ (prodF_supp hk m.1 (hu _)) (hD _ ▸ hy)
/-- **Shared preprocessing with a public part.** If presignatures do not read the key, the program on one pool of n slots realizes
the scheme with many keys and common presignatures, with error n * ε. -/
theorem pool_pre {Γ : Prg Pt Pb In Nat X O HX HY} {F : Pre.Two X Pb Pp In Out HX HY} {D : Dist (Pp × X)} {mk d uY sim}
    (hD : ∀ k, F.pre k = D) (hs : Pre.Shape Γ d) (h : Pre.FinSim Γ F mk d uY sim ε) (x0 : X) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J)
    (P : Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) :
    Realizes (n * ε) (ideal (pool Γ j0) P (fun _ => x0) uY (Pre.preSrc (manyPre F D x0 u) (fun W p _ => mk W p) n))
      (Pre.simPre (pool Γ j0) P (fun W p _ => mk W p) n fun a p m => sim a (p.map (· m.1)) m.2) (Pre.preRes (manyPre F D x0 u) P uY) :=
  Pre.pre_realizes P _ n hY hε (pool_preShape hs j0) (pool_finSim hD h x0 hu j0)

end Frm.Key
