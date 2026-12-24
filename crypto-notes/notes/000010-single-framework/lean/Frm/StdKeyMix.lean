import Frm.StdKeyShape
import Frm.StdKeyPre
import Frm.RunFor
namespace Frm
open Skel Skel.Dist Comp Unif Arith Lean.Grind
variable {K Pt Pb Pp In Sl X O Out HX HY H B A C H' B' N M H₂ B₂ A₂ C₂ : Type} {δ ε : Rat} {uY : List HY}

section mix
variable {d : Dist K} {R : Res H B A C} {Rk : K → Res H B A C}
theorem Mix.proto (h : Mix d R Rk) (π : Proto H' B' N M H B) : Mix d (π.on R) fun k => π.on (Rk k) := fun α T g =>
  (out_proto π R T g).trans ((h α _ g).trans (E_congr _ fun k => (out_proto π (Rk k) T g).symm))
theorem Mix.par (h : Mix d R Rk) (Q : Res H₂ B₂ A₂ C₂) : Mix d (R.par Q) fun k => (Rk k).par Q := fun α T g =>
  (out_par R Q T g).trans ((h α _ g).trans (E_congr _ fun k => (out_par (Rk k) Q T g).symm))
theorem Mix.of_init {σ : Type} (f : K → σ) (hon : Step σ H B) (adv : Step σ A C) :
    Mix d ⟨σ, d.map f, hon, adv⟩ fun k => ⟨σ, (Dist.pure k).map f, hon, adv⟩ := fun α T g => by
  simp only [Comp.E_out, E_map, E_pure]
end mix
/-- **The systems with a random key are mixtures of those with a fixed key**: the ideal execution on the standard source and the
oracle. -/
theorem Std.mixes (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (P : Pol Pt) (x0 : X) (D mk n) :
    Mix F.gen (ideal Γ P x0 uY (Std.stdSrc F.gen F.pub D mk n)) (fun k => ideal Γ P x0 uY (Std.stdSrc (.pure k) F.pub D mk n)) ∧
    Mix F.gen (F.res P Γ.once uY) fun k => (F.at k).res P Γ.once uY :=
  ⟨((Mix.of_init _ _ _ : Mix F.gen (Std.stdSrc F.gen F.pub D mk n) fun k => Std.stdSrc (.pure k) F.pub D mk n).par _).proto _,
    Mix.of_init _ _ _⟩
/-- The same with presignatures. -/
theorem Pre.mixes (Γ : Prg Pt Pb In Nat X O HX HY) (F : Pre.Two X Pb Pp In Out HX HY) (P : Pol Pt) (x0 : X) (mk n) :
    Mix F.gen (ideal Γ P x0 uY (Pre.preSrc F mk n)) (fun k => ideal Γ P x0 uY (Pre.preSrc (F.at k) mk n)) ∧
    Mix F.gen (Pre.preRes F P uY) fun k => Pre.preRes (F.at k) P uY :=
  ⟨((Mix.of_init _ _ _ : Mix F.gen (Pre.preSrc F mk n) fun k => Pre.preSrc (F.at k) mk n).par _).proto _, Mix.of_init _ _ _⟩

namespace Std
/-- **If the public key determines the key, every standard program realizes the oracle key by key too**, by the one simulator
that computes the key from the public key with a map g that inverts pub on the keys of key generation. -/
theorem any_realizes_key {Γ : Prg Pt Pb In Sl X O HX HY} {idx d} (F : Alg X Pb In Out HX HY) {g : Pb → X}
    (hg : ∀ k, F.gen.Supp k → g (F.pub k) = k) (D : X → Dist X) (mk : List Pt → Pb) (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ [])
    (hs : Shape Γ idx d) {k : X} (hk : F.gen.Supp k) :
    Realizes 0 (ideal Γ P x0 uY (stdSrc (.pure k) F.pub D mk n))
      ((simStd Γ P mk idx n (fromKey Γ D idx d)).comp (own (keyAlg F) fun p => .pure (g p))) ((F.at k).res P Γ.once uY) :=
  any_of (F.at k) (R := fun p => .pure (g p))
    ⟨fun k' x e h => congrArg F.pub ((supp_pure h).trans (hg k' (supp_pure e ▸ hk))),
      fun G => by simp only [keyAlg, Alg.at, E_pure, hg k hk]⟩ D mk P x0 n hY hs

variable [CommRing K] [FinT K]
/-- The opened value is simulatable from the output, for every choice of records. -/
theorem mask_outSim (once : Bool) (idx rd : Bool → Nat) (W : List Pt) (p : Pb) (mk : List Pt → Pb) :
    OutSim (mask HX HY once idx rd W) (noise K p) (fun _ => unifT K) mk (fun a => some (idx a)) 1 uY (fun _ _ _ z => .ret [z]) 0 where
  key _ _ _ _ _ h := nomatch h
  slot k a g W' m τ _ _ := Close.of_eqv fun G => by
    have := unifT_bij (fun x : K => x + m * k) (fun z => z - m * k) (fun _ => by grind) (fun _ => by grind) fun z => G ([z], τ)
    simpa [trace, mask, noise, blind, hbind, HP.prog, two, Prog.run, Prog.bind] using this
omit [FinT K] in
theorem mask_shape (W : List Pt) : Shape (mask (Pb := Pb) (K := K) HX HY true Bool.toNat Bool.toNat W) (fun a => some a.toNat) 1 where
  groups _ := rfl
  fresh a _ h := ⟨rfl, fun a' h' => by cases h; cases a <;> cases a' <;> simp_all⟩
  depth _ _ _ vs h := by cases vs with | nil => cases h | cons v l => rfl
  reads a p m vs := by
    cases vs with
    | nil =>
      intro φ h v v' e; cases h; show v (a.toNat + 1) + m * v 0 = v' (a.toNat + 1) + m * v' 0
      rw [e 0 (by simp [mask]), e (a.toNat + 1) (by simp [mask])]
    | cons v l => intro φ h; cases h
/-- On one-time slots, each with a record of its own, the program that opens x + m · k realizes the oracle key by key. -/
theorem mask_realizes (W : List Pt) (P : Pol Pt) (p : Pb) (mk : List Pt → Pb) (hY : uY ≠ []) (k : K) :
    Realizes 0 (ideal (mask HX HY true Bool.toNat Bool.toNat W) P 0 uY (stdSrc (.pure k) (fun _ => p) (fun _ => unifT K) mk 2))
      (simStd (mask HX HY true Bool.toNat Bool.toNat W) P mk (fun a => some a.toNat) 2 fun _ _ _ z => .ret [z])
      (((noise K p).at k).res P true uY) :=
  (sim_realizes_key (F := noise K p) P 0 2 hY Rat.le_refl (mask_shape W) (mask_outSim true _ _ W p mk) (supp_unifT k)).mono (by simp)
end Std

/-- The same with presignatures. -/
theorem Pre.any_realizes_key {Γ : Prg Pt Pb In Nat X O HX HY} {d} (F : Pre.Two X Pb Pp In Out HX HY) {g : Pb → X}
    (hg : ∀ k, F.gen.Supp k → g (F.pub k) = k) (mk : List Pt → Pp → Pb) (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ [])
    (hs : Pre.Shape Γ d) {k : X} (hk : F.gen.Supp k) :
    Realizes 0 (ideal Γ P x0 uY (Pre.preSrc (F.at k) mk n))
      ((Pre.simPre Γ P mk n fun a p m z => (Std.trace Γ a p m (Std.two z.1 z.2) d []).prog).comp
        (Pre.own (Pre.keyTwo F) fun p => .pure (g p))) (Pre.preRes (F.at k) P uY) := by
  have f : Pre.FinSim Γ (Pre.keyTwo (F.at k)) mk d uY (fun a p m z => (Std.trace Γ a p m (Std.two z.1 z.2) d []).prog) 0 :=
    fun _ _ _ _ _ _ _ _ => Close.refl _
  have a := Pre.pre_realizes P x0 n hY Rat.le_refl hs f
  have b := Pre.own_realizes (F.at k) (Pre.keyTwo (F.at k)) (fun p => .pure (g p)) P uY
    (fun k' x e h => congrArg F.pub ((supp_pure h).trans (hg k' (supp_pure e ▸ hk))))
    fun G => by simp only [Pre.keyTwo, Pre.Two.at, E_pure, hg k hk]
  have c := (a.trans b).mono (δ' := 0) (by simp)
  exact c

/-- **Key by key, for one distinguisher**: the layer for the source with the key k has to resist only T with the parties and H inside. -/
theorem Ev.engine_alg_key_at {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d sim} {k : X} (P : Pol Pt)
    (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Std.Shape Γ idx d)
    (h : Std.OutSim Γ F D mk idx d uY sim ε) (hk : F.gen.Supp k) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ} (T)
    (hR : RealizesAt (toLayer Γ P uY T) δ R σ ((box B).on (Std.stdSrc (.pure k) F.pub D mk n))) :
    RealizesAt T (δ + n * ε) (scheme Γ P uY R)
      ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).comp (Std.simStd Γ P mk idx n sim)) ((F.at k).res P Γ.once uY) :=
  master_at Γ P B hc hB uY T hR ((Std.sim_realizes_key P B.x0 n hY hε hs h hk).at _)

end Frm
