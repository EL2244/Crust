import Frm.SumPre
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Pre
variable {Pt Pb Pp In X M O Out Out' Sg HX HY A C α : Type}

/-- Pass each call on, keep the public parts, and extend the output of fin by ext. -/
noncomputable def extSim (ext : Pb → Pp → In → Out → Prog HX HY Out') :
    Simu (QA Pt In HX) (QC Pt Pb Pp In Out' HY) (QA Pt In HX) (QC Pt Pb Pp In Out HY) where
  τ := Nat → Option Pp
  t0 := fun _ => none
  step t q := match q with
    | .hash x => (liftH (call x)).map fun y => (.y y, t)
    | .appr => getAppr fun l => .ret (.appr l, t)
    | .pub => getPub fun p => .ret (.pub p, t)
    | .give i => .ask (.give i) fun _ => .ret (.unit, t)
    | .pre j => .ask (.pre j) fun a => match a with
      | .part p => .ret (.part p, put t j (some p))
      | _ => Prog.fail
    | .fin j m => match t j with
      | some p => getPub fun y => .ask (.fin j m) fun a => match a with
        | .out o => (liftH (ext y p m o)).map fun o' => (.out o', t)
        | _ => Prog.fail
      | none => Prog.fail
/-- Over the mask of the presignature, the output of fin is that of F.fin followed by ext, which reads public data only. -/
def Extends (F : Two X Pb Pp In Out HX HY) (μ : Dist M) (fin : X × M → Pp → X × M → In → Prog HX HY Out')
    (ext : Pb → Pp → In → Out → Prog HX HY Out') (uY : List HY) : Prop :=
  ∀ k w j z m τ, F.gen.Supp k → μ.Supp w → (F.pre (F.leaf j k)).Supp z →
    Close 0 (μ.bind fun v => (fin (k, w) z.1 (z.2, v) m).run (lazy uY) τ) (((F.fin k z.1 z.2 m).bind (ext (F.pub k) z.1 m)).run (lazy uY) τ)

/-- Place j of D is drawn from μ, independently of the others. -/
def Drawn (μ : Dist M) (D : Dist (Nat → M)) (j : Nat) : Prop := ∀ G, D.E G = μ.E fun v => D.E fun u => G (setAt u j v)
theorem Drawn.set {μ : Dist M} {D j i} (h : Drawn μ D j) (n : j ≠ i) (v : M) : Drawn μ (D.map (setAt · i v)) j := fun G => by
  simp only [E_map]; rw [h]; simp only [setAt_comm _ n]
theorem drawn_new {μ : Dist M} (hμ : μ.mass = 1) (D : Dist (Nat → M)) (j) : Drawn μ (μ.bind fun v => D.map (setAt · j v)) j := fun G => by
  simp only [E_bind, E_map, setAt_setAt, E_const, hμ, Rat.one_mul]
theorem Drawn.new {μ : Dist M} {D j i} (h : Drawn μ D j) (n : j ≠ i) : Drawn μ (μ.bind fun v => D.map (setAt · i v)) j := fun G => by
  simp only [E_bind]; rw [E_comm]; exact E_congr _ fun v => h.set n v G

def padSt (w : M) (s : GSt Pt Pp In X HX HY) (u : Nat → M) : GSt Pt Pp In (X × M) HX HY :=
  ⟨(s.k, w), s.τ, s.appr, s.given, fun j => (s.slot j).map fun z => (z.1, z.2, u j), s.used⟩
theorem padSt_k (w : M) (s : GSt Pt Pp In X HX HY) (u) : (padSt w s u).k = (s.k, w) := rfl
theorem padSt_τ (w : M) (s : GSt Pt Pp In X HX HY) (u) : (padSt w s u).τ = s.τ := rfl
def parts (s : GSt Pt Pp In X HX HY) : Nat → Option Pp := fun j => (s.slot j).map (·.1)

variable {F : Two X Pb Pp In Out HX HY} {μ : Dist M} {fin : X × M → Pp → X × M → In → Prog HX HY Out'}
  {ext : Pb → Pp → In → Out → Prog HX HY Out'} {uY : List HY} (P : Pol Pt)
noncomputable def xStep (F : Two X Pb Pp In Out HX HY) (ext : Pb → Pp → In → Out → Prog HX HY Out') (P : Pol Pt) (uY : List HY) :
    Step ((Nat → Option Pp) × GSt Pt Pp In X HX HY) (Pre.TQ Pt In HX) (Pre.TA Pt Pb Pp In Out' HY) := ((extSim ext).on (preRes F P uY)).sys.step
theorem x_hon (t s q f) : (xStep F ext P uY (t, s) (.inl q)).E f = (sS F P uY s (.inl q)).E fun r =>
    match r.1 with | .inl b => f (.inl b, (t, r.2)) | _ => 0 := by
  refine Eq.trans ?_ (sys_inl (preRes F P uY) s q _).symm
  exact (E_map _ _ _).trans (E_map (fun r => (r.1, (t, r.2))) ((preRes F P uY).hon s q) _)
theorem x_adv (t s q f) : (xStep F ext P uY (t, s) (.inr q)).E f =
    (((extSim (Pt := Pt) ext).step t q).run (ga F P uY) s).E fun r => f (.inr r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem ga_adv (s q f) : (ga F P uY s q).E f = (sS F P uY s (.inr q)).E fun r => match r.1 with | .inr b => f (b, r.2) | _ => 0 :=
  (sys_inr (preRes F P uY) s q fun r => match r.1 with | .inr b => f (b, r.2) | _ => 0).symm

theorem ext_run (hμ : μ.mass = 1) (h : Extends F μ fin ext uY) {w : M} (hw : μ.Supp w) (g : α → Rat) (hg : Test g)
    (T : Prog (Pre.TQ Pt In HX) (Pre.TA Pt Pb Pp In Out' HY) α) : ∀ (s : GSt Pt Pp In X HX HY) (D : Dist (Nat → M)), F.gen.Supp s.k →
      (∀ j z, s.slot j = some z → (F.pre (F.leaf j s.k)).Supp z ∧ (j ∉ s.used → Drawn μ D j)) →
      D.E (fun u => (T.run (sS (padTwo F μ fin) P uY) (padSt w s u)).E fun r => g r.1) ≤
        (T.run (xStep F ext P uY) (parts s, s)).E fun r => g r.1 := by
  induction T with
  | ret x => exact fun s D _ _ => by simp only [E_ret]; exact E_le_const _ (hg x).1 fun _ _ => Rat.le_refl
  | coin d k ih => intro s D a b; simp only [E_coin]; rw [E_comm]; exact E_mono _ fun c => ih c s D a b
  | ask q k ih =>
    intro s D hk hs
    have nn : ∀ a t, 0 ≤ ((k a).run (xStep F ext P uY) t).E fun r => g r.1 := fun _ _ => E_nonneg _ fun r => (hg r.1).1
    simp only [E_ask]
    rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩)
    · simp only [x_hon, s_hashL, padSt_τ]; rw [E_comm]; exact E_mono _ fun r => ih _ { s with τ := r.2 } D hk hs
    · simp only [x_hon, s_approve]; exact ih _ { s with appr := a :: s.appr } D hk hs
    · simp only [x_hon, s_key]; exact ih _ s D hk hs
    · simp only [x_adv, s_hashR, extSim, E_run_map, E_liftH, E_call, padSt_τ]; rw [E_comm]
      exact E_mono _ fun r => ih _ { s with τ := r.2 } D hk hs
    · simp only [x_adv, s_appr, extSim, E_getAppr, E_ret]; exact ih _ s D hk hs
    · simp only [x_adv, s_pub, extSim, E_getPub, E_ret]; exact ih _ s D hk hs
    · simp only [x_adv, s_give, extSim, E_ask, ga_adv, E_ret]; exact ih _ { s with given := i :: s.given } D hk hs
    · simp only [x_adv, s_pre, extSim, E_ask, ga_adv, E_ret]
      by_cases c : s.slot j = none
      · have c' : ∀ u, (padSt w s u).slot j = none := fun u => by simp [padSt, c]
        simp only [if_pos c, if_pos (c' _), padTwo, E_bind, E_map, padSt_k]
        rw [E_comm]
        refine E_mono_supp fun z hz => ?_
        have := ih (.inr (.part z.1)) { s with slot := put s.slot j (some z) } (μ.bind fun v => D.map (setAt · j v)) hk fun i y e => by
          by_cases n : i = j
          · subst n; simp only [put_self] at e; cases e; exact ⟨hz, fun _ => drawn_new hμ D i⟩
          · simp only [put_ne _ _ n] at e; exact ⟨(hs i y e).1, fun f => ((hs i y e).2 f).new n⟩
        rw [E_bind] at this; simp only [E_map] at this
        rw [E_comm]
        refine le2 (E_congr _ fun v => E_congr _ fun u => ?_) ?_ this
        · congr 2; simp only [padSt]; congr 1; funext i; by_cases n : i = j <;> simp [put, setAt, n]
        · congr 3; funext i; by_cases n : i = j <;> simp [put, parts, n]
      · have c' : ∀ u, ¬ (padSt w s u).slot j = none := fun u => by simpa [padSt] using c
        simp only [if_neg c, if_neg (c' _), E_zero]; exact Rat.le_refl
    · cases z : s.slot j with
      | none =>
        have c' : ∀ u, (padSt w s u).slot j = none := fun u => by simp [padSt, z]
        simp only [s_fin0 _ _ _ _ _ _ _ (c' _), E_zero]; exact E_nonneg _ fun r => nn _ _
      | some y =>
        have c' : ∀ u, (padSt w s u).slot j = some (y.1, y.2, u j) := fun u => by simp [padSt, z]
        have p : parts s j = some y.1 := by simp [parts, z]
        simp only [s_fin _ _ _ _ _ _ _ (c' _), x_adv, extSim, p, E_getPub, E_ask, ga_adv, s_fin _ _ _ _ _ _ _ z]
        by_cases c : j ∉ s.used ∧ P.Signed true s.appr m
        · have c2 : ∀ u, j ∉ (padSt w s u).used ∧ P.Signed true (padSt w s u).appr m := fun _ => c
          simp only [if_pos c, if_pos (c2 _), E_run_map, E_liftH]
          have e := h s.k w j y m s.τ hk hw (hs j y z).1 (fun r => ((k (.inr (.out r.1))).run (xStep F ext P uY)
            (parts s, { s with τ := r.2, used := j :: s.used })).E fun r => g r.1)
            fun r => ⟨nn _ _, E_le_const _ (by decide) fun y _ => (hg y.1).2⟩
          rw [Rat.add_zero, E_bind, E_run_bind] at e
          refine Rat.le_trans ?_ e
          rw [(hs j y z).2 c.1]
          refine E_mono _ fun v => ?_
          simp only [setAt_self, padTwo, padSt_k, padSt_τ]
          rw [E_comm]
          refine E_mono _ fun r => ?_
          have := ih (.inr (.out r.1)) { s with τ := r.2, used := j :: s.used } (D.map (setAt · j v)) hk fun i x e =>
            ⟨(hs i x e).1, fun f => ((hs i x e).2 fun u => f (List.mem_cons_of_mem _ u)).set (fun n => f (n ▸ List.mem_cons_self)) v⟩
          rw [E_map] at this; exact this
        · have c2 : ∀ u, ¬ (j ∉ (padSt w s u).used ∧ P.Signed true (padSt w s u).appr m) := fun _ => c
          simp only [if_neg c, if_neg (c2 _), E_zero]; exact Rat.le_refl

/-- **The scheme whose states hold masks realizes the scheme without them**, if the masked outputs follow from the output of F.fin. -/
theorem pad_realizes (hμ : μ.mass = 1) (m0 : M) (h : Extends F μ fin ext uY) :
    Realizes 0 (preRes (padTwo F μ fin) P uY) (extSim ext) (preRes F P uY) := fun α T g hg => by
  rw [Comp.E_out, Comp.E_out, Rat.add_zero]
  refine le2 ((E_map (fun k => ({ k := k } : GSt Pt Pp In (X × M) HX HY)) (both F.gen μ) _).trans (E_bind _ _ _))
    ((E_map _ _ _).trans (E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen _)) (E_mono_supp fun k hk => ?_)
  rw [E_map]
  refine E_le_const _ (E_nonneg _ fun r => (hg r.1).1) fun w hw => ?_
  have := ext_run P hμ h hw g hg T { k := k } (.pure fun _ => m0) hk nofun
  rw [E_pure] at this; exact this

/-- **Conditional release with masked steps on presignatures, down to the unchanged scheme**: a forgery is a forgery in the game
with presignatures of F, up to δ + n ε. -/
theorem masked_pre_plain {Γ : Prg Pt Pb In Nat (X × M) O HX HY} {mk d sim} {δ ε : Rat} (hμ : μ.mass = 1) (m0 : M) (n : Nat)
    (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Pre.Shape Γ d) (h : FinSim Γ (padTwo F μ fin) mk d uY sim ε) (hx : Extends F μ fin ext uY)
    {kind : Nat → Kind} (B : BoxPar Pt (X × M) O) (hc : B.cor = P.cor) (hB : Reads B) (Q' : GReq Pt (Lab Nat In) (X × M) O → Prop)
    {w : Dist O} (K : Masked Γ kind (each μ m0 (n + 1)) beside B.x0 w) {R : Res (GH Pt (Lab Nat In) (X × M) O) (BB Pb O) A C} {σ}
    (hR : Realizes δ R σ ((gbox B Q').on (withMask (preSrc F mk n) (each μ m0 (n + 1)) beside)))
    (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (schemeS Γ kind P uY R) T ≤ preEuf F vf uY
      (toPre (((simAll Γ kind P B Q' w σ).comp ((simPre Γ P mk n sim).comp (extSim ext))).absorb T)) + (δ + n * ε) :=
  pre_bound _ P uY ((gated_realizes Γ kind P hs.once (fun a p m vs φ y => all_yields (hs.reads a p m vs) y φ rfl) B hc hB Q' uY w K hR).trans
    (((Le.realizes (ideal_le Γ P B.x0 uY (pre_masks F mk n hμ m0 fin)) (pre_realizes P B.x0 n hY hε hs h)).trans
      (pad_realizes P hμ m0 hx)).mono (le_of_eq' (by rw [Rat.zero_add, Rat.add_zero])))) vf T

end Frm.Sum
