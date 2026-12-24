import Frm.StdKeyAt
import Frm.KeyDerive
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
variable {Pt Pb In Sl X O Out HX HY Tw A C : Type} (K : Type) [CommRing K] [Mod K X]

/-- A tweak w adds τ w to the key, gives the public key dp w pk, maps a slot by sh w, and passes the public test ok w pk. -/
structure Tweak (Tw X Pb : Type) where
  τ : Tw → X
  dp : Tw → Pb → Pb
  sh : Tw → X → X
  ok : Tw → Pb → Bool
variable (Z : Tweak Tw X Pb)
def Tweak.vals (w : Tw) (v : Nat → X) : Nat → X | 0 => v 0 + Z.τ w | g + 1 => Z.sh w (v (g + 1))
/-- The program Γ on the derived key and the mapped slot. It stops at once on a tweak that fails the test. -/
def Tweak.prg (Γ : Prg Pt Pb In Sl X O HX HY) : Prg Pt Pb (Tw × In) Sl X O HX HY where
  once := Γ.once
  G := Γ.G
  W := Γ.W
  o0 := Γ.o0
  next a p m vs := if p.head?.any (Z.ok m.1) then
    HP.map (Option.map fun φ v => φ (Z.vals K m.1 v)) (Γ.next a (onHead (Z.dp m.1) p) m.2 vs) else .ret none
/-- The algorithm under the key k + τ w, with no answer on a tweak that fails the test. -/
def Tweak.alg (F : Alg X Pb In Out HX HY) : Alg X Pb (Tw × In) (Option Out) HX HY :=
  ⟨F.gen, F.pub, fun k m => if Z.ok m.1 (F.pub k) then (F.eval (k + Z.τ m.1) m.2).map some else .ret none⟩
def Tweak.sim (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) (a : Sl) (p : List Pb) (m : Tw × In) :
    Option Out → Prog HX HY (List O)
  | some o => sim a (onHead (Z.dp m.1) p) m.2 o
  | none => .ret []
/-- A tweak that passes the test keeps the key in the support, dp gives the public key, and sh turns a slot for k into a slot for
k + τ w. -/
structure Tweak.Fits (F : Alg X Pb In Out HX HY) (D : X → Dist X) : Prop where
  supp : ∀ k w, F.gen.Supp k → Z.ok w (F.pub k) = true → F.gen.Supp (k + Z.τ w)
  pub : ∀ k w, F.pub (k + Z.τ w) = Z.dp w (F.pub k)
  slot : ∀ k w, F.gen.Supp k → Eqv (D (k + Z.τ w)) ((D k).map (Z.sh w))

variable {Z} {Γ : Prg Pt Pb In Sl X O HX HY}
theorem trace_ok {q : Pb} {l a} {m : Tw × In} (h : Z.ok m.1 q = true) (v : Nat → X) (d : Nat) : ∀ vs,
    trace (Z.prg K Γ) a (q :: l) m v d vs = trace Γ a (Z.dp m.1 q :: l) m.2 (Z.vals K m.1 v) d vs := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro vs
    have e : (Z.prg K Γ).next a (q :: l) m vs = _ := if_pos h
    unfold trace
    rw [e, hbind_map]
    exact congrArg (hbind _) (funext fun o => by cases o with | none => rfl | some φ => exact ih _)
theorem trace_no {q : Pb} {l a} {m : Tw × In} (h : ¬ Z.ok m.1 q = true) (v : Nat → X) (d : Nat) :
    trace (Z.prg K Γ) a (q :: l) m v d [] = .ret [] := by
  cases d with
  | zero => rfl
  | succ d =>
    have e : (Z.prg K Γ).next a (q :: l) m [] = _ := if_neg h
    unfold trace; rw [e]; rfl
theorem vals_two (w : Tw) (k x : X) : Z.vals K w (two k x) = two (k + Z.τ w) (Z.sh w x) := funext fun g => by cases g <;> rfl
theorem tweak_shape {idx d} (h : Shape Γ idx d) : Shape (Z.prg K Γ) idx d where
  groups := h.groups
  fresh := h.fresh
  depth a p m vs l := by
    simp only [Tweak.prg]; split
    · rw [h.depth a _ _ vs l]; rfl
    · rfl
  reads a p m vs := by
    simp only [Tweak.prg]; split
    · exact all_map _ (fun o ho φ e v v' r => by
        cases o with
        | none => cases e
        | some ψ => cases e; exact ho ψ rfl _ _ fun g hg => by cases g <;> simp only [Tweak.vals, r _ hg]) (h.reads a _ m.2 vs)
    · exact fun _ e => nomatch e
theorem E_some (uY : List HY) (P : Prog HX HY Out) (k : Option Out → Prog HX HY (List O)) (t G) :
    (((P.map some).bind k).run (lazy uY) t).E G = ((P.bind fun o => k (some o)).run (lazy uY) t).E G := by
  rw [E_run_bind, E_run_map, E_run_bind]

theorem tweak_outSim {F : Alg X Pb In Out HX HY} {D mk idx d uY sim} {ε : Rat} (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) (hZ : Z.Fits K F D) (hε : 0 ≤ ε) :
    OutSim (Z.prg K Γ) (Z.alg K F) D mk idx d uY (Z.sim sim) ε where
  key k a m t s e := fun G hG => by
    show Dist.E (Prog.run _ (trace _ a [F.pub k] _ _ _ _).prog _) _ ≤ _
    simp only [Tweak.alg]
    by_cases c : Z.ok m.1 (F.pub k) = true
    · have := h.key _ a m.2 t (hZ.supp k m.1 s c) e G hG
      rw [hZ.pub, trace_reads hs (v' := two (k + Z.τ m.1) (Z.sh m.1 k))
        (fun g hg => by rw [hs.groups, e] at hg; cases List.mem_singleton.1 hg; rfl)] at this
      rw [trace_ok K c, vals_two, if_pos c, E_some]; exact this
    · rw [trace_no K c, if_neg c, Rat.add_zero]; exact Rat.le_refl
  slot k a g W m t s e := fun G hG => by
    show Dist.E (Dist.bind _ fun x => Prog.run _ (trace _ a [F.pub k, mk W] _ _ _ _).prog _) _ ≤ _
    simp only [Tweak.alg]
    by_cases c : Z.ok m.1 (F.pub k) = true
    · have := h.slot _ a g W m.2 t (hZ.supp k m.1 s c) e G hG
      rw [hZ.pub, E_bind, hZ.slot k m.1 s, E_map] at this
      simp only [trace_ok K c, vals_two]
      rw [if_pos c, E_some, E_bind]; exact this
    · simp only [trace_no K c]
      rw [if_neg c, E_bind]
      have : 0 ≤ G ([], t) := (hG _).1
      refine Rat.le_trans (E_le_const _ this fun _ _ => le_of_eq' (E_ret _ _ _ _)) ?_
      have e : (((Prog.ret none : Prog HX HY (Option Out)).bind (Z.sim sim a [F.pub k, mk W] m)).run (lazy uY) t).E G = G ([], t) :=
        E_ret _ _ _ _
      rw [e]; grind

/-- **Derived keys on slots that depend on the key.** The program with the tweak in its input realizes the algorithm under related
keys, with the same error. -/
theorem derive_slots {F : Alg X Pb In Out HX HY} {D mk idx d uY sim} {ε : Rat} (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) (hZ : Z.Fits K F D) (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) :
    Realizes (n * ε) (ideal (Z.prg K Γ) P x0 uY (stdSrc F.gen F.pub D mk n))
      (simStd (Z.prg K Γ) P mk idx n (Z.sim sim)) ((Z.alg K F).res P Γ.once uY) :=
  sim_realizes (F := Z.alg K F) P x0 n hY hε (tweak_shape K hs) (tweak_outSim K hs h hZ hε)
/-- The same holds key by key, with one simulator. -/
theorem derive_slots_key {F : Alg X Pb In Out HX HY} {D mk idx d uY sim} {ε : Rat} (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) (hZ : Z.Fits K F D) (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) {k}
    (hk : F.gen.Supp k) : Realizes (n * ε) (ideal (Z.prg K Γ) P x0 uY (stdSrc (.pure k) F.pub D mk n))
      (simStd (Z.prg K Γ) P mk idx n (Z.sim sim)) (((Z.alg K F).at k).res P Γ.once uY) :=
  sim_realizes_key (F := Z.alg K F) P x0 n hY hε (tweak_shape K hs) (tweak_outSim K hs h hZ hε) hk

variable [Mod K O]

/-- The same over any MPC layer for linear maps. -/
theorem derive_slots_engine {F : Alg X Pb In Out HX HY} {D mk idx d uY sim} {δ ε : Rat} (hs : Shape Γ idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) (hZ : Z.Fits K F D) (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
    {R : Res (BH Pt (Req Pt (Lab Sl (Tw × In)) X O) X O) (BB Pb O) A C} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (stdSrc F.gen F.pub D mk n))) :
    Realizes (δ + n * ε) (scheme (Z.prg K Γ) P uY ((affine K).on R))
      ((((((σ.right Empty Empty).comp (simAff K _ _)).left HX HY).right _ _).comp (simRun (Z.prg K Γ) P (affBox K P.cor Q) _ _)).comp
        (simStd (Z.prg K Γ) P mk idx n (Z.sim sim))) ((Z.alg K F).res P Γ.once uY) :=
  (derived_ideal (Z.prg K Γ) P Q uY hR).trans (derive_slots K hs h hZ P 0 n hY hε)

end Frm.Key
