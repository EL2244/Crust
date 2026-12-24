import Frm.InvSigns
import Frm.InvByKey
import Frm.RunLiveLss
import Frm.DlLayers
import Frm.DlInst
import Frm.ArrWorld
import Frm.RunLivePre
import Frm.EvRuns
import Frm.PubOpens
import Frm.ArrComplete
namespace Frm.Inv
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Live
variable {Pt Ky Pk Sp K F G In HX HY : Type} [Field K] [Mod K G] {u : List K} (hu : All u)

theorem shamir_both {Pb X O A C : Type} [Mod K X] [Mod K O] {S : Src Pt Pb X A C} (Z : Dl.Born S.init S.hon S.adv) (x0 : X)
    {l : List X} (hl : Arr.Lists l) {f : Nat} {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool} (h : Dl.Few f pt inv bad cor) :
    let B := Ev.linBox K cor (Dl.Big (2 * f + 1)) x0
    let R := Lss.engine (L := Lab Nat In) (O := O) (Dl.sham f pt inv []) B (Dl.ordinary f pt inv cor l Z)
    (∃ σ, Realizes 0 R σ ((box B).on S)) ∧ ∃ ρ, Complete 0 B S R ρ := by
  intro B R
  have q : (Dl.sham f pt inv []).Quorum B.cor B.Q := h.quorum fun _ q => q
  exact ⟨⟨_, Dl.open_ordinary hl.1 hl.2 Z B h (fun _ q => q) fun _ _ a => a⟩,
    _, lss_complete (Dl.dealerDeals B.cor B.x0 _ _ (fun _ => rfl) (Dl.unif_coins_mass (K := K) hl.2 f)) q fun _ _ a => a⟩
include hu
/-- **One layer is secure and complete.** Over a finite field, Shamir openings among 2f + 1 parties on the ordinary dealer realize
F_open on the source of a class, and they are complete on it, both with error 0. -/
theorem cls_shamir (D : Cls Ky Pk Sp In (V K) (W K G) HX HY) (n : Nat) {f : Nat} {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool}
    (h : Dl.Few f pt inv bad cor) : let B := Ev.linBox K cor (Dl.Big (2 * f + 1)) z4
    ∃ l : List (V K), Arr.Lists l ∧
      let R := Lss.engine (L := Lab Nat In) (O := W K G) (Dl.sham f pt inv []) B (Dl.ordinary f pt inv cor l (Dl.clsBorn D n))
      (∃ σ, Realizes 0 R σ ((box B).on (D.src n))) ∧ ∃ ρ, Complete 0 B (D.src n) R ρ := by
  obtain ⟨a, ha⟩ := Arr.lists_prod hu.mem hu.mem
  obtain ⟨b, hb⟩ := Arr.lists_prod hu.mem ha.2
  obtain ⟨l, hl⟩ := Arr.lists_prod hu.mem hb.2
  exact ⟨l, hl, shamir_both (Dl.clsBorn D n) z4 hl h⟩
/-- **The same on a source of presignatures** with records in K², as for ECDSA with a public R. -/
theorem pre_shamir {Pb Pp Out : Type} (T : Pre.Two (K × K) Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat) {f : Nat}
    {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool} (h : Dl.Few f pt inv bad cor) :
    let B := Ev.linBox K cor (Dl.Big (2 * f + 1)) ((0, 0) : K × K)
    ∃ l : List (K × K), Arr.Lists l ∧
      let R := Lss.engine (L := Lab Nat In) (O := K) (Dl.sham f pt inv []) B
        (Dl.ordinary (Y := Pre.preSrc T mk n) f pt inv cor l (Dl.preBorn T mk n))
      (∃ σ, Realizes 0 R σ ((box B).on (Pre.preSrc T mk n))) ∧ ∃ ρ, Complete 0 B (Pre.preSrc T mk n) R ρ := by
  obtain ⟨l, hl⟩ := Arr.lists_prod hu.mem hu.mem
  exact ⟨l, hl, shamir_both (Dl.preBorn T mk n) (0, 0) hl h⟩

variable {g : G} (hg : g ≠ 0) (conv : G → K) (pt : In → HX) (hs : HY → K)
/-- The signature from the opened values: (conv R, s) from R and s, and (conv (R + δ g), b / a) from δ, a and b. -/
def lateOut : List (W K G) → K × K | [R, s] => (conv R.2.2, s.1) | _ => (0, 0)
def seedOut (g : G) (conv : G → K) (R : G) : List (W K G) → K × K | [d, v] => (conv (R + d.1 •• g), v.2.1 * v.1⁻¹) | _ => (0, 0)
theorem often_good {t : Nat} (ht : Fibres u g conv t) {x : K} (hx : x ≠ 0) (h : K) :
    1 - 2 * slotErr u t ≤ (unif (nz u)).E fun k => ind (decide (conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0)) := by
  have a := rare_bad u g conv ht hx h
  have b : (unif (nz u)).E (fun k => ind (decide (conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0))) =
      (unif (nz u)).E fun k => 1 - ind (!decide (conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0)) :=
    E_congr _ fun k => by cases decide (conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0) <;> simp <;> grind
  rw [b, E_sub, E_one (nz_ne hu)]
  unfold Pr at a; grind
include hg
theorem late_signs {t : Nat} (ht : Fibres u g conv t) {c : Rat} (hc : c ≤ 1 - 2 * slotErr u t) :
    (ecdsaLate u g conv pt hs).Signs (·.1) (fun _ => ecdsaVf g conv pt hs) (lateOut conv) c := by
  refine Passes.signs (t := fun y _ h o => EcdsaOk g conv y (hs h) o) ⟨Nat.succ_pos 1, rfl, (late_forms u g conv pt hs).lin,
    mass_unif (nz_ne hu), fun _ _ => (Unif.map_mass _ _).trans (mass_unif (nz_ne hu)), fun x hx m h => ?_⟩ (fun _ => rfl) fun _ _ _ _ => rfl
  rw [show (ecdsaLate u g conv pt hs).slot x = (unif (nz u)).map fun k => ((), (k, k⁻¹, k⁻¹ * x, 0)) from rfl, E_map]
  refine Rat.le_trans hc (Rat.le_trans (often_good hu conv ht (supp_nz hx) (hs h)) (le_of_eq' ?_))
  refine E_congr_supp fun k hk => congrArg ind (decide_eq_decide.2 ?_)
  show _ ↔ EcdsaOk g conv (x •• g) (hs h) (lateOut conv ((ecdsaLate u g conv pt hs).go x _ m h 2 []))
  rw [late_go]
  exact ((ecdsa_correct g conv hg x _ (supp_nz hk)).trans (and_iff_right (supp_nz hx))).symm
/-- **The parties produce ECDSA signatures.** With R opened after the message they fail only at r = 0 or s = 0, and with a public R
and a seed also if the mask or the nonce is 0. -/
theorem ecdsa_signs {t : Nat} (ht : Fibres u g conv t) :
    (ecdsaLate u g conv pt hs).Signs (·.1) (fun _ => ecdsaVf g conv pt hs) (lateOut conv) (1 - 2 * slotErr u t) ∧
      (ecdsaSeed u g conv pt hs).SignsSrc (fun _ => ecdsaVf g conv pt hs) (seedOut g conv)
        ((1 - (u.length : Rat)⁻¹) * ((1 - (u.length : Rat)⁻¹) * (1 - 2 * slotErr u t))) := by
  have m1 := mass_all hu
  refine ⟨late_signs hu hg conv pt hs ht Rat.le_refl, Passes.src (t := fun y _ h o => EcdsaOk g conv y (hs h) o)
    ⟨Nat.succ_pos 1, rfl, Forms.lin fun _ _ _ _ vs _ e => ?_, mass_unif (nz_ne hu),
      fun _ _ => mass_bind_supp m1 fun _ _ => mass_bind_supp m1 fun _ _ => (Unif.map_mass _ _).trans m1, fun x hx m h => ?_⟩
    fun _ _ _ _ => rfl⟩
  · match vs, e with
    | [], e => exact ⟨_, _, _, _, (Option.some.inj e).symm⟩
    | [_], e => exact ⟨_, _, _, _, (Option.some.inj e).symm⟩
  · have x0 := supp_nz hx
    rw [show (ecdsaSeed u g conv pt hs).slot x =
      (unif u).bind fun k => (unif u).bind fun δ => (unif u).map fun ρ => (k •• g, (δ, ρ, ρ * k, ρ * x)) from rfl]
    simp only [E_bind, E_map]
    refine Rat.le_trans (le_of_eq' (E_one (List.ne_nil_of_mem (hu.mem 0)) _).symm) (E_mono _ fun k => ?_)
    rw [E_comm]
    refine ge_two hu (a := 0) (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun ρ r => ?_
    let A : K → Rat := fun w => if w = 0 then 0 else ind (decide (conv (w •• g) ≠ 0 ∧ sig g conv x w (hs h) ≠ 0))
    refine Rat.le_trans (b := (unif u).E fun δ => A (k + δ)) ?_ (E_mono _ fun δ => ?_)
    · rw [unif_bij hu.nodup (k + ·) (· - k) (fun _ _ => ⟨hu.mem _, by grind⟩) (fun _ _ => ⟨hu.mem _, by grind⟩) A, redraw]
      refine ge_two hu (a := 0) (fun w => ?_) fun w c => by rw [if_neg c]; exact often_good hu conv ht x0 (hs h)
      split
      · exact Rat.le_refl
      · exact E_nonneg _ fun _ => ind_nonneg _
    · obtain ⟨a, b, e, o⟩ := (opened_correct (u := u) conv pt hs hg x0 k δ ρ m h).2
      show A (k + δ) ≤ ind (decide (EcdsaOk g conv (x •• g) (hs h) (seedOut g conv (k •• g) ((ecdsaSeed u g conv pt hs).go x _ m h 2 []))))
      rw [e]
      by_cases c : k + δ ≠ 0 ∧ conv ((k + δ) •• g) ≠ 0 ∧ sig g conv x (k + δ) (hs h) ≠ 0
      · rw [ind_of (p := EcdsaOk g conv (x •• g) (hs h) (seedOut g conv (k •• g) [(δ, 0, 0), (a, b, 0)]))
          (o.2 ⟨r, c.1, c.2.1, fun z => c.2.2 (by unfold sig; rw [z]; grind)⟩)]
        show (if _ then _ else _) ≤ _
        rw [if_neg c.1]; exact ind_le_one _
      · refine Rat.le_trans (le_of_eq' (?_ : A (k + δ) = 0)) (ind_nonneg _)
        show (if _ then _ else _) = _
        split
        · rfl
        · next z => rw [decide_eq_false fun y => c ⟨z, y⟩]; rfl
/-- Verify (conv R, s) for the public R and the value s that is delivered to the first party after the echo. -/
noncomputable def checkPre (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) (m : In) :
    Pre.SC (Pub Pt G G) G × Pre.SC (Pub Pt G G) G → List (List (Option K)) → Prog HX HY Bool
  | (.pub y, .part (some R)), [_, some s :: _] => ecdsaVf g conv pt hs y m (conv R, s)
  | _, _ => .ret false
/-- **With a public R and one opening**, the system of ecdsa_pre_engine, they fail only at r = 0 or s = 0. -/
theorem ecdsa_pre_signs {t : Nat} (ht : Fibres u g conv t) {A C : Type} (P : Pol Pt) {Q : List Pt → Prop} {S : List Pt} (ok : P.ok S)
    (q : Q S) (nd : S.Nodup) (hon : ∃ i ∈ S, P.cor i = false) {uY : List HY} (hY : uY ≠ []) {n j : Nat} (lt : j < n) (m : In) {δ : Rat}
    {R : Res _ _ A C} {ρ} (cp : Complete δ (Ev.linBox K P.cor Q (0, 0)) (Pre.preSrc (ecdsaTwo u g conv pt hs) .slot n) R ρ) :
    let U := S.filter fun i => !P.cor i
    1 - 2 * slotErr u t ≤ Ev.pr (scheme (ecdsaP conv pt hs) P uY R)
      (((ρ.left HX HY).right _ _).absorb (honestRun (setupPre U S j) true U none j m 1 (checkPre g conv pt hs m))) + δ := by
  intro U
  refine Rat.le_trans ?_ (pre_complete (o := none) cp (ecdsaP_shape conv pt hs) lt (fun k z => Ev.lin_opens P ok q nd hon rfl rfl
    fun p vs => Arr.std_all ((Pub.ecdsa_admitted g conv pt hs).2.1 j p m vs)) (.inl rfl) (checkPre g conv pt hs m) _ Ev.test_id)
  obtain ⟨i, l, e⟩ := honest_cons hon
  simp only [ecdsaTwo, E_bind, E_map]
  refine Rat.le_trans (le_of_eq' (E_one (nz_ne hu) _).symm) (E_mono_supp fun x hx => ?_)
  simp only [Std.trace, ecdsaP, Std.hbind, HP.prog, Prog.bind, E_ask, delivered, if_true, rows, e, List.map, List.nil_append, List.tail,
    List.head?, checkPre, ecdsaVf, Std.two]
  rw [E_comm]
  refine Rat.le_trans (le_of_eq' (by rw [E_const, Std.lazy_mass hY, Rat.one_mul] : (lazy uY [] (pt m)).E (fun _ => _) = _).symm)
    (E_mono_supp fun r hr => Rat.le_trans (often_good hu conv ht (supp_nz hx) (hs r.1)) (le_of_eq' (E_congr_supp fun k hk => ?_)))
  rw [E_lazy_some (Run.lazy_ext hr).1, E_ret, show hs r.1 * k⁻¹ + conv (k •• g) * (k⁻¹ * x) = sig g conv x k (hs r.1) by unfold sig; grind]
  exact congrArg ind (decide_eq_decide.2 ((ecdsa_correct g conv hg x _ (supp_nz hk)).trans (and_iff_right (supp_nz hx))).symm)
omit hg
/-- **At the sizes of P-256 and secp256k1** a session of the system of ecdsa_256 gives a valid signature with probability at least
1 − 2^-252, up to the error of the layer. -/
theorem ecdsa_signs_256 [Field F] {p q : Nat} [IsCharP K p] (hc : (p, q) ∈ [p256, secp256k1]) (E : Curve F G q) (hl : u.length = p)
    (hg : g ≠ 0) : (ecdsaLate u g (E.conv K) pt hs).Signs (·.1) (fun _ => ecdsaVf g (E.conv K) pt hs) (lateOut (E.conv K))
      (1 - 1 / 2 ^ 252) := by
  refine late_signs hu hg _ pt hs (curve_fibres (hl ▸ List.length_pos_of_mem (hu.mem 0)) E hu.nodup hg) ?_
  have b : slotErr u (2 * ceilDiv q p) < 1 / 2 ^ 253 := by
    unfold slotErr; rw [nz_length hu, hl]; exact (curve_numbers _ hc).2.2
  have f : (1 : Rat) / 2 ^ 252 = 2 * (1 / 2 ^ 253) := by decide +kernel
  rw [f]; generalize (1 : Rat) / 2 ^ 253 = z at *; grind

end Frm.Inv
