import Frm.KeyRelKo
import Frm.KeyRelRun
import Frm.KeyPoolInst
import Frm.KeyAffBad
import Frm.KeyEcdsaTop
import Frm.CmaCost
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std
open Frm.Mod (smul)
variable {Pt Pb In Sl L X O Out HX HY Tw J A C A' C' : Type} {δ ε : Rat}

section maps
variable (K : Type) [CommRing K] [Mod K X] [Mod K O]
theorem aff_shift {G : List Nat} {φ : (Nat → X) → O} (h : Lin K G φ) (t : Nat → X) : Aff K G fun v => φ fun g => v g + t g := by
  unfold Aff; rw [lin_shift h]; exact h
/-- **Under derived keys linear maps become affine**, so the layer for affine maps admits them. -/
theorem derive_aff {Γ : Prg Pt Pb In Sl X O HX HY} (h : Maps Γ (Lin K)) (τ : Tw → X) (dp) :
    Maps (derive K Γ τ dp) (Aff K) := fun a p m vs => by
  have := h a (onHead (dp m.1) p) m.2 vs
  show HP.All _ (HP.map _ (Γ.next a (onHead (dp m.1) p) m.2 vs))
  generalize Γ.next a (onHead (dp m.1) p) m.2 vs = c at this
  induction c with
  | ret o => cases o with
    | none => intro _ e; cases e
    | some φ => intro ψ e; cases e; exact aff_shift K (this φ rfl) _
  | ask x k ih => exact fun y => ih y (this y)
/-- If the slot maps are linear, linear maps become affine. -/
theorem tweak_maps {Z : Tweak Tw X Pb} {Γ : Prg Pt Pb In Sl X O HX HY} (h : Maps Γ (Lin K)) (hl : ∀ w a b (r : K), Z.sh w (a + Mod.smul r b) = Z.sh w a + Mod.smul r (Z.sh w b)) :
    Maps (Z.prg K Γ) (Aff K) := fun a p m vs => by
  have := h a (onHead (Z.dp m.1) p) m.2 vs
  simp only [Tweak.prg]; split
  case isFalse => exact fun _ e => nomatch e
  generalize Γ.next a (onHead (Z.dp m.1) p) m.2 vs = c at this
  induction c with
  | ask x k ih => exact fun y => ih y (this y)
  | ret o => cases o with
    | none => intro _ e; cases e
    | some φ =>
      intro ψ e; cases e
      have hφ := this φ rfl
      let s : (Nat → X) → Nat → X := fun v g => match g with | 0 => v 0 | g + 1 => Z.sh m.1 (v (g + 1))
      have s0 : Z.sh m.1 0 = 0 := add_cancel K (c := Z.sh m.1 0) (by
        have := hl m.1 0 0 1
        simp only [Mod.one_smul, Mod.zero_add (K := K)] at this ⊢; exact this.symm)
      have e : ∀ v, φ (Z.vals K m.1 v) = φ (s v) + φ (at0 (K := K) (Z.τ m.1)) := fun v => by
        rw [← Lin.add hφ]; exact congrArg φ (funext fun g => by cases g with | zero => rfl | succ g => exact (add_zero K _).symm)
      have z : s (fun _ => 0) = fun _ => 0 := funext fun g => by cases g with | zero => rfl | succ g => exact s0
      have l : (linPart K fun v => φ (Z.vals K m.1 v)) = fun v => φ (s v) := funext fun v => by
        show sub K (φ (Z.vals K m.1 v)) (φ (Z.vals K m.1 fun _ => 0)) = _
        rw [e, e, z, Lin.zero hφ, Mod.zero_add (K := K), add_sub]
      unfold Aff; rw [l]
      refine ⟨fun x y r => ?_, fun x y r => hφ.reads _ _ fun g hg => ?_⟩
      · rw [← hφ.lin]; exact congrArg φ (funext fun g => by cases g with | zero => rfl | succ g => exact hl _ _ _ _)
      · cases g <;> simp only [s, r _ hg]
/-- Two constant maps meet the premises on the requests. -/
theorem label_example (l : L) (W : List Pt) {c c' : O} (h : c' ≠ c) : let r : O → Req Pt L X O := fun c => ⟨l, W, [], fun _ => c⟩
    r c' ≠ r c ∧ lowBare K (r c') = lowBare K (r c) ∧ Aff K [] (r c).fn := by
  have z : ∀ c : O, sub K c c = 0 := fun c => add_cancel K (c := c) (by rw [sub_add, Mod.zero_add (K := K)])
  refine ⟨fun e => h (congrFun (congrArg Req.fn e) fun _ => 0), congrArg (Req.mk l W []) (funext fun _ => (z c').trans (z c).symm),
    fun _ _ r => ?_, fun _ _ _ => rfl⟩
  show sub K c c = sub K c c + Mod.smul r (sub K c c)
  rw [z, Lss.smul_zero, add_zero K]
variable {K}
/-- Affine maps stay affine in a pool. -/
theorem pool_aff {Γ : Prg Pt Pb In Sl X O HX HY} (h : Maps Γ (Aff K)) (j0 : J) : Maps (pool Γ j0) (Aff K) := fun a p m vs => by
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
end maps

variable {K : Type} [CommRing K]
section engine
variable [Mod K X] [Mod K O] {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk : List Pt → Pb} {idx d}
  {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} (hs : Shape Γ idx d)
  {τ : Tw → X} (h : ∀ k w, F.gen.Supp k → OutSim Γ (F.at (k + τ w)) (fun _ => D) mk idx d uY sim ε) {dp : Tw → Pb → Pb}
  (hp : ∀ k w, F.pub (k + τ w) = dp w (F.pub k))
  (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Res (BH Pt (Req Pt (Lab Sl (Tw × In)) X O) X O) (BB Pb O) A C} {σ}
  (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (stdSrc F.gen F.pub (fun _ => D) mk n)))
include hs h hp hY hε hR
/-- **Derived keys on any MPC layer for linear maps**: the parties realize the algorithm under related keys. -/
theorem derive_engine : Realizes (δ + n * ε) (scheme (derive K Γ τ dp) P uY ((affine K).on R))
    ((((((σ.right Empty Empty).comp (simAff K _ _)).left HX HY).right _ _).comp (simRun (derive K Γ τ dp) P (affBox K P.cor Q) _ _)).comp
      (simStd (derive K Γ τ dp) P mk idx n fun a p m => sim a (onHead (dp m.1) p) m.2)) ((related K F τ).res P Γ.once uY) :=
  (derived_ideal _ P Q uY hR).trans (sim_realizes (F := related K F τ) P 0 n hY hε (derive_shape K hs τ dp) (derive_outSim K hs h hp))
/-- A forgery under a derived key is a forgery in the related-key game. -/
theorem derive_cma (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P Γ.once (relVf vf dp) (scheme (derive K Γ τ dp) P uY ((affine K).on R)) T ≤ cma (related K F τ) (relVf vf dp) uY (Ev.toCma
      (((((((σ.right Empty Empty).comp (simAff K _ _)).left HX HY).right _ _).comp (simRun (derive K Γ τ dp) P (affBox K P.cor Q) _ _)).comp
        (simStd (derive K Γ τ dp) P mk idx n fun a p m => sim a (onHead (dp m.1) p) m.2)).absorb T)) + (δ + n * ε) :=
  Ev.realizes_cma P Γ.once _ _ uY (derive_engine hs h hp P Q n hY hε hR) T
end engine

theorem unif_supp {u : List X} {x : X} (h : x ∈ u) : (unif u).Supp x :=
  ⟨_, List.mem_map.2 ⟨x, h, rfl⟩, Rat.inv_pos.2 (by exact_mod_cast List.length_pos_of_mem h)⟩
/-- **Non-zero keys**: no tweak other than 0 keeps the support of the generator, and the signers with late R are simulatable under
each derived key all the same. -/
theorem nonzero_derived {K Y : Type} [Field K] [Mod K Y] {u : List K} (hu : ∀ x, x ∈ u) (chal : HY → K) (g : Y) (enc : Y → Y → In → HX)
    (uY : List HY) :
    let S := Sig.schnorr (unif (Inv.nz u)) u chal g enc
    (∀ t, t ≠ 0 → ∃ k, S.gen.Supp k ∧ ¬ S.gen.Supp (k + t)) ∧ ∀ k w, S.gen.Supp k →
      OutSim (Sig.late (Pt := Pt) S) (S.alg.at (k + id w)) (fun _ => unif S.uX) Sig.mkSlot some 2 uY (Sig.simLate (K := K)) 0 :=
  ⟨fun t h => ⟨-t, unif_supp (List.mem_filter.2 ⟨hu _, _root_.decide_eq_true fun e => h (by grind)⟩),
    fun s => Inv.supp_nz s (show -t + t = 0 by grind)⟩,
    fun k w _ => Sig.late_sim (Sig.schnorr (.pure (k + w)) u chal g enc) uY⟩
/-- **BLS with derived keys**, for any generator of keys. -/
theorem bls_derived {G Nm : Type} [Mod K G] (gen : Dist K) (g : G) (enc : G → In → HX) (once : Bool) (τ : Tw → K)
    (P : Pol Pt) (Q : List Pt → Prop) (mk : List Pt → G) {uY : List G} (hY : uY ≠ [])
    {R : Res (BH Pt (Req Pt (Lab (Nm × List Pt) (Tw × In)) K G) K G) (BB G G) A C} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (stdSrc gen (fun x => smul x g) (fun _ => .pure 0) mk 0))) :
    let L := Ev.bls gen g enc
    let Γ := derive K (L.prg once 0) τ fun w y => y + smul (τ w) g
    Realizes δ (scheme Γ P uY ((affine K).on R))
      ((((((σ.right Empty Empty).comp (simAff K _ _)).left HX G).right _ _).comp (simRun Γ P (affBox K P.cor Q) _ _)).comp
        (simStd Γ P mk (fun _ => none) 0 fun a p m => L.sim a (onHead (· + smul (τ m.1) g) p) m.2)) ((related K L.alg τ).res P once uY) :=
  (derive_engine (K := K) (F := (Ev.bls gen g enc).alg) (τ := τ) (dp := fun w y => y + smul (τ w) g)
    ((Ev.bls gen g enc).shape once 0) (fun k w _ => by exact (Ev.bls (.pure (k + τ w)) g enc).outSim once 0 _ mk uY)
    (fun k w => Mod.add_smul k (τ w) g) P Q 0 hY Rat.le_refl hR).mono (by simp)
/-- **Fiat–Shamir signatures with derived keys**, for any generator of keys. -/
theorem sigma_derived {Y : Type} [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY) (τ : Tw → X)
    (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List HY} (hY : uY ≠ [])
    {R : Res (BH Pt (Req Pt (Lab Nat (Tw × In)) X (Y × X)) X (Y × X)) (BB (Sig.Pub Pt Y) (Y × X)) A C} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (stdSrc S.gen (S.alg (Pt := Pt)).pub (fun _ => unif S.uX) Sig.mkSlot n))) :
    let Γ := derive K (Sig.late S) τ fun w => shiftKey S (τ w)
    Realizes δ (scheme Γ P uY ((affine K).on R))
      ((((((σ.right Empty Empty).comp (simAff K _ _)).left HX HY).right _ _).comp (simRun Γ P (affBox K P.cor Q) _ _)).comp
        (simStd Γ P Sig.mkSlot some n fun a p m => Sig.simLate (K := K) a (onHead (shiftKey S (τ m.1)) p) m.2))
      ((related K S.alg τ).res P true uY) :=
  (derive_engine (F := S.alg) (τ := τ) (dp := fun w => shiftKey S (τ w)) (Sig.late_shape S)
    (fun k w _ => by exact Sig.late_sim { S with gen := .pure (k + τ w) } uY)
    (fun k w => congrArg Sig.Pub.key (Sig.phi_add S k (τ w))) P Q n hY Rat.le_refl hR).mono (by simp)

section games
/-- One call of the signer on m. The answer, changed by cv, is output for m'. -/
def mover (m m' : In) (cv : Pb → Out → Prog HX HY Out) : Adv Pb In Out HX HY := fun p =>
  (inR (call m)).bind fun o => (inL (cv p o)).map fun o' => (m', o')
/-- The probability that the changed answer is valid for m'. -/
noncomputable def moves (F : Alg X Pb In Out HX HY) (vf : Pb → In → Out → Prog HX HY Bool) (uY : List HY) (m m' : In)
    (cv : Pb → Out → Prog HX HY Out) (k : X) : Rat :=
  ((((F.eval k m).bind (cv (F.pub k))).bind (vf (F.pub k) m')).run (lazy uY) []).E fun r => ind r.1
theorem cma_mover (F : Alg X Pb In Out HX HY) (vf) (uY : List HY) {m m' : In} (h : m' ≠ m) (cv) :
    cma F vf uY (mover m m' cv) = F.gen.E (moves F vf uY m m' cv) := by
  rw [cma_eq]
  refine E_congr _ fun k => ?_
  unfold mover moves
  simp only [E_run_bind, E_run_map, inR, call, E_ask, E_wrap, signer, E_ret, run_inL_sig, List.mem_singleton, if_neg h]
/-- **The game is lost on an input that the signer answered**, whatever the verifier. -/
theorem mover_asked (F : Alg X Pb In Out HX HY) (vf) (uY : List HY) (m : In) (cv) : cma F vf uY (mover m m cv) = 0 := by
  rw [cma_eq]
  refine (E_congr _ fun k => ?_).trans (by rw [E_const, Rat.mul_zero])
  unfold mover
  simp only [E_run_bind, E_run_map, inR, call, E_ask, E_wrap, signer, E_ret, run_inL_sig, List.mem_singleton, if_true, E_const, Rat.mul_zero]
section tested
variable (Z : Tweak Tw X Pb)
def screenCall (p : Pb) (_ : Unit) : HX ⊕ (Tw × In) → Prog (HX ⊕ (Tw × In)) (HY ⊕ Out) ((HY ⊕ Option Out) × Unit)
  | .inl x => (inL (call x)).map fun y => (.inl y, ())
  | .inr m => if Z.ok m.1 p then (inR (call m)).map fun o => (.inr (some o), ()) else .ret (.inr none, ())
/-- Run the public test, and pass to the signer the calls whose tweak passes it. -/
def screen (B : Adv Pb (Tw × In) (Option Out) HX HY) : Adv Pb (Tw × In) Out HX HY := fun p =>
  ((B p).via (screenCall Z p) ()).bind fun r => match r.1.2 with | some o => .ret (r.1.1, o) | none => Prog.fail
/-- The verifier vf, which rejects the empty answer. -/
def someVf (vf : Pb → In → Out → Prog HX HY Bool) (p : Pb) (m : In) : Option Out → Prog HX HY Bool
  | some o => vf p m o
  | none => .ret false
/-- **The related-key game with a public test reduces without loss to the game with no test.** -/
theorem tested_le [Mod K X] (F : Alg X Pb In Out HX HY) (vf) (uY : List HY) (B) :
    cma (Z.alg K F) (someVf vf) uY B ≤ cma (related K F Z.τ) vf uY (screen Z B) := by
  rw [cma_eq, cma_eq]
  refine E_mono _ fun k => ?_
  let g : ((Tw × In) × Option Out) × (Unit × List (Tw × In) × Table HX HY) → Rat := fun r => match r.1.2 with
    | some o => if r.1.1 ∈ r.2.2.1 then 0 else ((vf (F.pub k) r.1.1 o).run (lazy uY) r.2.2.2).E fun x => ind x.1
    | none => 0
  have g0 : ∀ r, 0 ≤ g r := fun ⟨⟨m, o⟩, s⟩ => by
    cases o with
    | none => exact Rat.le_refl
    | some o => dsimp only [g]; split; exact Rat.le_refl; exact E_nonneg _ fun _ => ind_nonneg _
  unfold screen
  rw [E_run_bind]
  refine le2 rfl (Eq.trans (E_congr _ fun r => ?_) <|
    E_run_via (screenCall Z (F.pub k)) (wrap (signer (related K F Z.τ) k) (lazy uY)) (B (F.pub k)) () ([], []) g) ?_
  · obtain ⟨⟨⟨m, o⟩, _⟩, s⟩ := r
    cases o with
    | none => exact E_run_fail _ _ _
    | some o => dsimp only [g, related]; rw [E_ret]; by_cases c : m ∈ s.1 <;> simp only [c, if_true, if_false]
  refine run_sim (fun s s' => s.2 = s'.2.2 ∧ ∀ m ∈ s'.2.1, m ∈ s.1) ?_ _ _ _ ⟨rfl, fun _ h => h⟩ _ _ ?_ g0
  · rintro ⟨l, t⟩ ⟨⟨⟩, l', _⟩ q ⟨rfl, sub⟩ f f' hf _
    rw [E_wrap, E_wrap]
    rcases q with y | m
    · simp only [screenCall, signer, E_run_map, run_inL_sig, E_call]; exact E_mono _ fun r => hf _ _ _ ⟨rfl, sub⟩
    · by_cases c : Z.ok m.1 (F.pub k) = true
      · simp only [screenCall, signer, Tweak.alg, related, if_pos c, E_run_map, inR, call, E_ask, E_wrap, E_ret]
        exact E_mono _ fun r => hf _ _ _ ⟨rfl, fun a h => List.mem_cons.2 ((List.mem_cons.1 h).imp_right (sub a))⟩
      · simp only [screenCall, signer, Tweak.alg, if_neg c, E_run_map, E_ret]
        exact hf _ _ _ ⟨rfl, fun a h => List.mem_cons_of_mem _ (sub a h)⟩
  · rintro ⟨m, o⟩ ⟨l, t⟩ ⟨⟨⟩, l', _⟩ ⟨rfl, sub⟩
    dsimp only; split
    · exact g0 _
    · next h => cases o with
      | none => exact le_of_eq' (E_ret _ _ _ _)
      | some o => exact le_of_eq' (if_neg fun a => h (sub m a)).symm
/-- **A forgery against the program with the test** is a forgery in the related-key game. -/
theorem derive_slots_cma [Mod K X] [Mod K O] {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d uY sim}
    (hs : Shape Γ idx d) (h : OutSim Γ F D mk idx d uY sim ε) (hZ : Z.Fits K F D) (P : Pol Pt) (Q : List Pt → Prop) (n : Nat)
    (hY : uY ≠ []) (hε : 0 ≤ ε) {R : Res (BH Pt (Req Pt (Lab Sl (Tw × In)) X O) X O) (BB Pb O) A C} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (stdSrc F.gen F.pub D mk n))) (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P Γ.once (someVf (relVf vf Z.dp)) (scheme (Z.prg K Γ) P uY ((affine K).on R)) T ≤
      cma (related K F Z.τ) (relVf vf Z.dp) uY (screen Z (Ev.toCma
        (((((((σ.right Empty Empty).comp (simAff K _ _)).left HX HY).right _ _).comp (simRun (Z.prg K Γ) P (affBox K P.cor Q) _ _)).comp
          (simStd (Z.prg K Γ) P mk idx n (Z.sim sim))).absorb T))) + (δ + n * ε) :=
  Rat.le_trans (Ev.realizes_cma P Γ.once _ _ uY (derive_slots_engine K hs h hZ P Q n hY hε hR) T)
    (Rat.add_le_add_right.2 (tested_le Z F _ uY _))
end tested
section bls
variable {G Gt : Type} [Mod K G]
/-- Add (τ w' − τ w) H(m). -/
def blsMove (e : In → HX) (t : K) (m : In) (_ : G) : Option G → Prog HX G (Option G)
  | some σ => .ask (e m) fun h => .ret (some (σ + smul t h))
  | none => .ret none
theorem bls_moves (gen : Dist K) (g : G) (e : In → HX) (pair : G → G → Gt) (hp : ∀ (a : K) h, pair (smul a h) g = pair h (smul a g))
    {uY : List G} (hY : uY ≠ []) (τ : Tw → K) (w w' : Tw) (m : In) (x : K) :
    moves (related K (Ev.bls gen g fun _ => e).alg τ) (relVf (Ev.blsVf g (fun _ => e) pair) fun w y => y + smul (τ w) g) uY
      (w, m) (w', m) (blsMove e (τ w' - τ w) m) x = 1 := by
  have a : ∀ h : G, smul (x + τ w) h + smul (τ w' - τ w) h = smul (x + τ w') h := fun h => by
    rw [← Mod.add_smul]; congr 1; grind
  have l : ∀ h : G, look [(e m, h)] (e m) = some h := fun h => if_pos rfl
  simp only [moves, related, relVf, Ev.Lev.alg, Ev.bls, HP.prog, E_run_bind, E_run_map, E_ask, E_ret, Option.map_some, blsMove,
    Ev.blsVf]
  rw [E_lazy_none rfl]
  simp only [E_lazy_some (l _), E_ret]
  refine (E_congr _ fun h => ?_).trans (mass_unif hY)
  show ind (decide (pair (smul (x + τ w) h + smul (τ w' - τ w) h) g = pair h (smul x g + smul (τ w') g))) = 1
  rw [a, hp, Mod.add_smul]; simp [ind]
/-- **BLS with H(m)**: one signature under the tweak w gives one under any other tweak w'. -/
theorem bls_related (gen : Dist K) (hg : gen.mass = 1) (g : G) (e : In → HX) (pair : G → G → Gt)
    (hp : ∀ (a : K) h, pair (smul a h) g = pair h (smul a g)) {uY : List G} (hY : uY ≠ []) (τ : Tw → K) {w w' : Tw} (hw : w' ≠ w) (m : In) :
    cma (related K (Ev.bls gen g fun _ => e).alg τ) (relVf (Ev.blsVf g (fun _ => e) pair) fun w y => y + smul (τ w) g) uY
      (mover (w, m) (w', m) (blsMove e (τ w' - τ w) m)) = 1 :=
  (cma_mover _ _ _ (fun h => hw (congrArg Prod.fst h)) _).trans
    ((E_congr _ (bls_moves gen g e pair hp hY τ w w' m)).trans hg)
/-- If H reads the key and different tweaks give different keys, these inputs of H are different for different pairs. -/
theorem encD_inj (g : G) (enc : G → In → HX) (τ : Tw → K) (he : ∀ y y' m m', enc y m = enc y' m' → y = y' ∧ m = m') (hτ : ∀ w w', smul (τ w) g = smul (τ w') g → w = w')
    (y : G) (m m' : Tw × In) (h : encD g enc τ y m = encD g enc τ y m') : m = m' :=
  Prod.ext (hτ _ _ (Sig.cancel (K := K) (he _ _ _ _ h).1)) (he _ _ _ _ h).2
/-- **Threshold BLS with derived keys on any MPC layer for linear maps**: a forgery under a derived key is a forgery against BLS on
pairs of tweak and message. -/
theorem bls_derived_cma {Nm : Type} [Mod K Gt] (gen : Dist K) (g : G) (enc : G → In → HX) (pair : G → G → Gt)
    (hl : ∀ a b (r : K), pair (a + smul r b) g = pair a g + smul r (pair b g)) (hp : ∀ (a : K) h, pair (smul a h) g = pair h (smul a g))
    (once : Bool) (τ : Tw → K) (P : Pol Pt) (Q : List Pt → Prop) (mk : List Pt → G) {uY : List G} (hY : uY ≠ [])
    {R : Res (BH Pt (Req Pt (Lab (Nm × List Pt) (Tw × In)) K G) K G) (BB G G) A C} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (stdSrc gen (fun x => smul x g) (fun _ => .pure 0) mk 0))) (T) :
    let L := Ev.bls gen g enc
    let Γ := derive K (L.prg once 0) τ fun w y => y + smul (τ w) g
    forge P once (relVf (Ev.blsVf g enc pair) fun w y => y + smul (τ w) g) (scheme Γ P uY ((affine K).on R)) T ≤
      cma (Ev.bls gen g (encD g enc τ)).alg (Ev.blsVf g (encD g enc τ) pair) uY
        (convert (blsShift g enc τ 1) (blsShift g enc τ (-1)) (Ev.toCma
          (((((((σ.right Empty Empty).comp (simAff K _ _)).left HX G).right _ _).comp (simRun Γ P (affBox K P.cor Q) _ _)).comp
            (simStd Γ P mk (fun _ => none) 0 fun a p m => L.sim a (onHead (· + smul (τ m.1) g) p) m.2)).absorb T))) + δ :=
  Rat.le_trans (Ev.realizes_cma P once _ _ uY (bls_derived gen g enc once τ P Q mk hY hR) T)
    (Rat.add_le_add_right.2 (bls_related_le g enc τ _ pair hl hp uY _))
end bls
section sigma
variable {Y : Type} [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY)
/-- Add c t to the response, for the challenge c under the key y. -/
def sigMove (t : X) (m : In) : Sig.Pub Pt Y → Y × X → Prog HX HY (Y × X)
  | .key y, s => .ask (S.enc y s.1 m) fun h => .ret (s.1, s.2 + smul (S.chal h) t)
  | _, s => .ret s
theorem sigma_moves (hu : S.uX ≠ []) (he : ∀ y y' r m, S.enc y r m = S.enc y' r m) {uY : List HY} (hY : uY ≠ [])
    (τ : Tw → X) (w w' : Tw) (m : In) (x : X) :
    moves (related K (S.alg (Pt := Pt)) τ) (relVf S.vf fun w => shiftKey S (τ w)) uY (w, m) (w', m)
      (sigMove S (sub K (τ w') (τ w)) m) x = 1 := by
  have a : x + τ w + sub K (τ w') (τ w) = x + τ w' := by rw [Mod.add_assoc (K := K), add_sub']
  have l : ∀ y y' r h, look [(S.enc y r m, (h : HY))] (S.enc y' r m) = some h := fun y y' r h => if_pos (he _ _ _ _)
  simp only [moves, related, relVf, Sig.Sigma.alg, Sig.Sigma.vf, shiftKey, sigMove, E_run_bind, E_ask, E_ret, E_coin]
  refine (E_congr _ fun k => ?_).trans (mass_unif hu)
  rw [E_lazy_none rfl]
  simp only [E_lazy_some (l _ _ _ _), E_ret]
  refine (E_congr _ fun h => ?_).trans (mass_unif hY)
  rw [Mod.add_assoc (K := K), ← Mod.smul_add, a, S.lin, Sig.phi_add]; simp [ind]
/-- **Fiat–Shamir signatures whose challenge omits the key**: one signature under w gives one under any other tweak w'. -/
theorem sigma_related (hg : S.gen.mass = 1) (hu : S.uX ≠ []) (he : ∀ y y' r m, S.enc y r m = S.enc y' r m) {uY : List HY}
    (hY : uY ≠ []) (τ : Tw → X) {w w' : Tw} (hw : w' ≠ w) (m : In) :
    cma (related K (S.alg (Pt := Pt)) τ) (relVf S.vf fun w => shiftKey S (τ w)) uY
      (mover (w, m) (w', m) (sigMove S (sub K (τ w') (τ w)) m)) = 1 :=
  (cma_mover _ _ _ (fun h => hw (congrArg Prod.fst h)) _).trans
    ((E_congr _ (sigma_moves S hu he hY τ w w' m)).trans hg)
variable {S} {τ : Tw → X}
/-- **The threshold protocol with R opened late and derived keys**, on any MPC layer for linear maps. qH counts calls of H and
activations, qS counts activations. -/
theorem sigma_derived_ko {p δ : Rat} (F : S.Fit p) (hτ : ∀ w w', S.φ (τ w) = S.φ (τ w') → w = w')
    (hy : ∀ y y' r r' m m', S.enc y r m = S.enc y' r' m' → y = y') (P : Pol Pt) (Q : List Pt → Prop) (n : Nat)
    {uY : List HY} (hY : uY ≠ []) {R : Res (BH Pt (Req Pt (Lab Nat (Tw × In)) X (Y × X)) X (Y × X)) (BB (Sig.Pub Pt Y) (Y × X)) A C} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (Std.stdSrc S.gen (S.alg (Pt := Pt)).pub (fun _ => unif S.uX) Sig.mkSlot n))) (T) :
    let Γ := derive K (Sig.late S) τ fun w => shiftKey S (τ w)
    let U := Simu.absorb ((((((σ.right Empty Empty).comp (simAff K _ _)).left HX HY).right _ _).comp
      (simRun Γ P (affBox K P.cor Q) _ _)).comp
      (Std.simStd Γ P Sig.mkSlot some n fun a p m => Sig.simLate (K := K) a (onHead (shiftKey S (τ m.1)) p) m.2)) T
    ∀ {qH qS : Nat}, Budget (sCost 1 1) T qH → Budget (sCost 0 1) T qS →
      forge P true (S.vfD τ) (scheme Γ P uY ((affine K).on R)) T ≤
        Sig.ko (S.tweaked τ) uY (Con.toKoO (S.tweaked τ) uY (takeOff S τ ((simOff S τ).absorb U))) +
          (qS * (qH + qS + 1 + qS) : Nat) * p + δ := by
  intro Γ U qH qS bH bS
  have hL : Γ.Calls 1 := fun a p m vs => by
    simp only [Γ, derive, Sig.late]; split
    · trivial
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
    · trivial
  have s := Std.simStd_cost (c := 0) Γ P Sig.mkSlot some n
    (sim := fun a p m => Sig.simLate (K := K) a (onHead (shiftKey S (τ m.1)) p) m.2) (fun _ _ _ _ => trivial) (0, 0)
  have a : (iCost 1 0 0 fun _ => 0) = Std.oHash (Pt := Pt) (In := Tw × In) (Sl := Nat) (HX := HX) 0 := by
    funext q; rcases q with (_ | _ | _ | _) | _ | _ <;> rfl
  have b : (iCost 0 0 1 fun _ => 0) = Std.oOpn (Pt := Pt) (In := Tw × In) (Sl := Nat) (HX := HX) := by
    funext q; rcases q with (_ | _ | _ | _) | _ | _ <;> rfl
  have u := layer_cost hL P (affBox K P.cor Q) 1 0 ((σ.right Empty Empty).comp (simAff K _ _))
  have v := layer_cost hL P (affBox K P.cor Q) 0 1 ((σ.right Empty Empty).comp (simAff K _ _))
  rw [a] at u; rw [b] at v
  have e1 : (fun q => Ev.tHash (.inr q)) = Std.fHash (Pt := Pt) (In := Tw × In) (HX := HX) := by funext q; cases q <;> rfl
  have e2 : (fun q => Ev.tEval (.inr q)) = Std.fEval (Pt := Pt) (In := Tw × In) (HX := HX) := by funext q; cases q <;> rfl
  exact related_ko F hτ hy P uY (sigma_derived S τ P Q n hY hR) T
    (Simu.Cost.absorb (e1 ▸ u.comp s.1) (fun x => by cases x <;> simp [Ev.tHash, sCost]) bH)
    (Simu.Cost.absorb (e2 ▸ v.comp s.2) (fun x => by cases x <;> simp [Ev.tEval, sCost]) bS)
end sigma
section nonzero
variable {K Y : Type} [Field K] [Mod K Y] (g : Y)
/-- The tweak w: key x + w, the same nonce, refused if the derived public key is 0. -/
noncomputable def schnorrTweak (S : Sig.Sigma K K Y In HX HY) : Tweak K K (Sig.Pub Pt Y) where
  τ := id
  dp w := shiftKey S w
  sh _ := id
  ok w p := match p with | .key y => decide (y + S.φ w ≠ 0) | _ => false
/-- **Schnorr signatures with non-zero keys and the test**: the tweaks fit, and the game with the test reduces to EUF-CMA on pairs. -/
theorem schnorr_tested {u : List K} (hu : ∀ x, x ∈ u) (chal : HY → K) (enc : Y → Y → In → HX) (uY : List HY) (B) :
    let S := Sig.schnorr (unif (Inv.nz u)) u chal g enc
    let Z := schnorrTweak (Pt := Pt) S
    Z.Fits K S.alg (fun _ => unif S.uX) ∧ cma (Z.alg K S.alg) (someVf (relVf S.vf Z.dp)) uY B ≤
      cma (S.tweaked id).alg (S.tweaked id).vf uY (convert (sigShift S id 1) (sigShift S id (-1)) (screen Z B)) := by
  intro S Z
  refine ⟨⟨fun k w _ ok => unif_supp (List.mem_filter.2 ⟨hu _, _root_.decide_eq_true fun z => ?_⟩),
    fun k w => congrArg Sig.Pub.key (Sig.phi_add S k w), fun _ _ _ G => by rw [E_map]; rfl⟩,
    Rat.le_trans (tested_le Z S.alg _ uY B) (sigma_related_le S id uY _)⟩
  refine (of_decide_eq_true ok : smul k g + smul w g ≠ 0) ?_
  rw [← Mod.add_smul, show k + w = 0 from z, Mod.zero_smul]
end nonzero
end games

/-- A pool of keys realizes the algorithm at each fixed choice k of the keys, with one simulator. -/
theorem pool_engine_key {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X} {mk idx d uY sim}
    (hs : Shape Γ idx d) (h : OutSim Γ F (fun _ => D) mk idx d uY sim ε) (x0 : X) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J)
    (P : Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (B : BoxPar Pt (J → X) O) (hc : B.cor = P.cor) (hB : B.Reads)
    {k : J → X} (h0 : (many F x0 u).gen.Supp k) {R : Res (BH Pt (Lab Sl (J × In)) (J → X) O) (BB (J → Pb) O) A' C'} {σ}
    (hR : Realizes δ R σ ((box B).on (stdSrc (.pure k) (many F x0 u).pub (fun _ => D.map fun x _ => x) (fun W _ => mk W) n))) :
    Realizes (δ + n * ε) (scheme (pool Γ j0) P uY R) ((((σ.left HX HY).right _ _).comp (simRun (pool Γ j0) P B _ _)).comp
      (simStd (pool Γ j0) P (fun W _ => mk W) idx n (poolSim sim))) (((many F x0 u).at k).res P Γ.once uY) :=
  master _ P B hc hB uY hR (sim_realizes_key P _ n hY hε (pool_shape hs j0) (pool_outSim h x0 hu j0) h0)
/-- A pool of keys with public presignatures, at each fixed choice k of the keys, with one simulator. -/
theorem pool_pre_key {Pp : Type} {Γ : Prg Pt Pb In Nat X O HX HY} {F : Pre.Two X Pb Pp In Out HX HY} {D : Dist (Pp × X)} {mk d uY sim}
    (hD : ∀ k, F.pre k = D) (hs : Pre.Shape Γ d) (h : Pre.FinSim Γ F mk d uY sim ε) (x0 : X) {u : List J} (hu : ∀ j, j ∈ u) (j0 : J)
    (P : Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) {k : J → X} (h0 : (manyPre F D x0 u).gen.Supp k) :
    Realizes (n * ε) (ideal (pool Γ j0) P (fun _ => x0) uY (Pre.preSrc ((manyPre F D x0 u).at k) (fun W p _ => mk W p) n))
      (Pre.simPre (pool Γ j0) P (fun W p _ => mk W p) n fun a p m => sim a (p.map (· m.1)) m.2)
      (Pre.preRes ((manyPre F D x0 u).at k) P uY) :=
  Pre.pre_realizes_key P _ n hY hε (pool_preShape hs j0) (pool_finSim hD h x0 hu j0) h0

namespace Ecdsa
open Frm.Inv
variable {K G : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)
theorem tweak_lin (w : K) (a b : V K) (r : K) : (tweak (Pt := Pt) g).sh w (a + r •• b) =
    (tweak (Pt := Pt) g).sh w a + r •• (tweak (Pt := Pt) g).sh w b :=
  show (tweak (Pt := Pt) g).sh w (vadd a (vsmul r b)) = vadd _ (vsmul r _) from v_ext (by simp only [tweak, vadd, vsmul]; grind)
/-- **ECDSA under tweaks opens linear maps**, since they read the slot only. -/
theorem tweak_linear : Maps ((tweak (Pt := Pt) g).prg K (prg g conv pt hs)) (Lin K) := fun a p m vs => by
  have k : ∀ c₁ c₂ c₃ (B : G), Lin K [0, a + 1] fun v : Nat → V K =>
      form c₁ c₂ c₃ B ((tweak (Pt := Pt) g).vals K m.1 v 0) ((tweak (Pt := Pt) g).vals K m.1 v (a + 1)) := fun c₁ c₂ c₃ B =>
    ⟨fun x y r => by
      have := (form_lin c₁ c₂ c₃ B a).lin ((tweak (Pt := Pt) g).vals K m.1 x) ((tweak (Pt := Pt) g).vals K m.1 y) r
      simp only [Tweak.vals, tweak_lin] at this ⊢; exact this,
     fun x y h => by simp only [Tweak.vals, h 0 (by simp), h (a + 1) (by simp)]⟩
  simp only [Tweak.prg, prg]; split
  · split
    · intro φ h; cases h; exact k _ _ _ _
    · intro _ φ h; cases h; exact k _ _ _ _
    · intro φ h; cases h
  · exact fun _ e => nomatch e
/-- **ECDSA under tweaks, key by key**, with one simulator. -/
theorem tweak_key {t : Nat} (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t) (P : Pol Pt) (n : Nat)
    {uY : List HY} (hY : uY ≠ []) (hu : Inv.All u) {k : V K} (hk : (alg (Pt := Pt) u g conv pt hs).gen.Supp k) :
    Realizes (n * Inv.slotErr u t) (ideal ((tweak g).prg K (prg g conv pt hs)) P z4 uY (stdSrc (.pure k) (alg u g conv pt hs).pub (slot u) Inv.mkSlot n))
      (simStd ((tweak g).prg K (prg g conv pt hs)) P Inv.mkSlot some n ((tweak g).sim (sim g pt hs)))
      ((((tweak g).alg K (alg u g conv pt hs)).at k).res P true uY) :=
  sim_realizes_key (F := (tweak g).alg K (alg u g conv pt hs)) P z4 n hY (Inv.slotErr_nonneg u _) (tweak_shape K (shape g conv pt hs))
    (tweak_outSim K (shape g conv pt hs) (outSim u g conv pt hs ht uY) (tweak_fits u g conv pt hs hu) (Inv.slotErr_nonneg u _)) hk
end Ecdsa
end Frm.Key
