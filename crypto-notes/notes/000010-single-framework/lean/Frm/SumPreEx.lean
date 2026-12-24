import Frm.SumPrePlain
import Frm.InvPre
import Frm.SelDef
import Frm.ArrTrace
namespace Frm.Dl
open Skel Comp Lean.Grind Frm.Arr
variable {K Pb Pp In X M O Out Out' Sg HX HY : Type} [CommRing K] [Mod K O] [Mod K (X × M)] {a : Arr} (w : World a) {uY : List HY} {ε : Rat}

/-- **Conditional release with masked steps and presignatures, on a dealer**: forgery is at most the success in the game with
presignatures of the unchanged scheme plus n ε. -/
theorem masked_pre_dealt (hv : a.valid = true) (hg : a.form = .gated) (E : Env a K (X × M) O) {Γ : Prg (Fin a.N) Pb In Nat (X × M) O HX HY}
    (hΓ : Fits a K (Lin K) Γ) {F : Pre.Two X Pb Pp In Out HX HY} {mk d sim} {μ : Dist M} (hμ : μ.mass = 1) (m0 : M) (n : Nat)
    (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Pre.Shape Γ d) {fin : X × M → Pp → X × M → In → Prog HX HY Out'} {ext}
    (ho : Pre.FinSim Γ (Sum.padTwo F μ fin) mk d uY sim ε) (hx : Sum.Extends F μ fin ext uY) (G : Gate a K In Nat (X × M) O E.pad)
    (hG : Sum.Masked Γ G.kind (Sum.each μ m0 (n + 1)) Sum.beside 0 G.mask) {u : List ((X × M) × G.M)} (hn : u.Nodup) (hm : ∀ x, x ∈ u)
    (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    let S := Sum.withMask (Pre.preSrc F mk n) (Sum.each μ m0 (n + 1)) Sum.beside
    let Z := maskBorn _ (preBorn F mk n) (Sum.each μ m0 (n + 1)) Sum.beside
    let p := gatedOn a w E Γ uY G (maskDealer w E S Z G u) (maskSim w E S Z G u)
    forge (target a w) true vf p.R T ≤ Pre.preEuf F vf uY
      (Pre.toPre ((p.σ.comp ((Pre.simPre Γ (target a w) mk n sim).comp (Sum.extSim ext))).absorb T)) + (0 + n * ε) :=
  Pre.pre_bound _ _ uY (Realizes.trans (gated_dealt w E _ _ G hv hg hΓ (.inr ⟨_, _, _, _, _, rfl, ⟨hG⟩⟩) hn hm)
    (((Le.realizes (Sum.ideal_le Γ _ 0 uY (Sum.pre_masks F mk n hμ m0 fin)) (Pre.pre_realizes _ 0 n hU hε hs ho)).trans
      (Sum.pad_realizes _ hμ m0 hx)).mono (le_of_eq' (by rw [Rat.zero_add, Rat.add_zero])))) vf T
end Frm.Dl

namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Frm.Sum Frm.Arr
variable {Pt K G In HX HY Sg : Type} [Field K] [Mod K G] {u : List K} (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) (n : Nat)

/-- ECDSA with public R on slots (a, b) = (1/k, x/k) with a mask μ: open 0, then h a + μ, then r b − μ. The last two add up to s. -/
def ecdsaM : Prg Pt (Pub Pt G G) In Nat ((K × K) × K) K HX HY where
  once := true
  G a := [0, a + 1]
  W a p := match p with | [.key _, .slot W _] => if a < n then some W else none | _ => none
  next a p m vs := match p, vs with
    | [.key _, .slot _ _], [] => .ret (some fun _ => 0)
    | [.key _, .slot _ _], [_] => .ask (pt m) fun h => .ret (some fun v => hs h * (v (a + 1)).1.1 + (v (a + 1)).2)
    | [.key _, .slot _ R], [_, _] => .ret (some fun v => conv R * (v (a + 1)).1.2 - (v (a + 1)).2)
    | _, _ => .ret none
  o0 := 0
def finM (_ : (K × K) × K) (R : G) (st : (K × K) × K) (m : In) : Prog HX HY (K × K) :=
  .ask (pt m) fun h => .ret (hs h * st.1.1 + st.2, conv R * st.1.2 - st.2)
def simM (_ : Nat) (_ : List (Pub Pt G G)) (_ : In) (o : K × K) : Prog HX HY (List K) := .ret [0, o.1, o.2]
/-- Split the signature s into t and s − t, for a uniform t. -/
noncomputable def extM (u : List K) (_ : Pub Pt G G) (_ : G) (_ : In) (s : K) : Prog HX HY (K × K) := .coin (unif u) fun t => .ret (t, s - t)

omit [Mod K G] in
theorem ecdsaM_maps (a p m vs) : Std.All (fun o => ∀ φ, o = some φ → φ = (fun _ => 0) ∧ vs = [] ∨
    (∃ c, φ = fun v => c * (v (a + 1)).1.1 + (v (a + 1)).2) ∧ vs.length = 1 ∨
    (∃ c, φ = fun v => c * (v (a + 1)).1.2 - (v (a + 1)).2) ∧ vs.length = 2) ((ecdsaM (Pt := Pt) conv pt hs n).next a p m vs) := by
  simp only [ecdsaM]; split
  · intro φ h; cases h; exact .inl ⟨rfl, rfl⟩
  · intro _ φ h; cases h; exact .inr (.inl ⟨⟨_, rfl⟩, rfl⟩)
  · intro φ h; cases h; exact .inr (.inr ⟨⟨_, rfl⟩, rfl⟩)
  · intro φ h; cases h
omit [Mod K G] in
theorem ecdsaM_lin (a p m vs) : Std.All (fun o => ∀ φ, o = some φ → Lin K [0, a + 1] φ) ((ecdsaM (Pt := Pt) conv pt hs n).next a p m vs) :=
  Std.all_imp (fun o h φ e => by
    rcases h φ e with ⟨rfl, -⟩ | ⟨⟨c, rfl⟩, -⟩ | ⟨⟨c, rfl⟩, -⟩
    · exact ⟨fun _ _ r => show (0 : K) = 0 + r * 0 by grind, fun _ _ _ => rfl⟩
    · exact ⟨fun x y r => show c * ((x (a + 1)).1.1 + r * (y (a + 1)).1.1) + ((x (a + 1)).2 + r * (y (a + 1)).2) =
        c * (x (a + 1)).1.1 + (x (a + 1)).2 + r * (c * (y (a + 1)).1.1 + (y (a + 1)).2) by grind, fun _ _ h => by rw [h (a + 1) (by simp)]⟩
    · exact ⟨fun x y r => show c * ((x (a + 1)).1.2 + r * (y (a + 1)).1.2) - ((x (a + 1)).2 + r * (y (a + 1)).2) =
        c * (x (a + 1)).1.2 - (x (a + 1)).2 + r * (c * (y (a + 1)).1.2 - (y (a + 1)).2) by grind, fun _ _ h => by rw [h (a + 1) (by simp)]⟩)
    (ecdsaM_maps conv pt hs n a p m vs)
omit [Mod K G] in
theorem ecdsaM_shape : Pre.Shape (ecdsaM (Pt := Pt) conv pt hs n) 3 where
  once := rfl
  groups _ := rfl
  depth a p m vs h := by
    match vs, h with
    | _ :: _ :: _ :: _, _ => simp only [ecdsaM]
  reads a p m vs := Std.all_imp (fun o h φ e => (h φ e).reads) (ecdsaM_lin conv pt hs n a p m vs)
theorem ecdsaM_sim (μ : Dist K) (uY : List HY) : Pre.FinSim (ecdsaM (Pt := Pt) conv pt hs n)
    (padTwo (ecdsaTwo u g conv pt hs) μ (finM conv pt hs)) .slot 3 uY simM 0 := fun k z a W m τ _ _ G _ => by
  simp only [Std.trace, ecdsaM, Std.hbind, ecdsaTwo, padTwo, finM, HP.prog, Std.two, simM, Prog.bind, List.nil_append, List.cons_append,
    Rat.add_zero]
  exact Rat.le_refl
variable (hu : Lists u)
include hu
theorem shift_u (y : K) (F : K → Rat) : (unif u).E (fun v => F (y + v)) = (unif u).E F := (flat_unif (K := K) u hu.1 hu.2).shift y F
theorem ecdsaM_ext (uY : List HY) : Extends (ecdsaTwo (Pt := Pt) u g conv pt hs) (unif u) (finM conv pt hs) (extM u) uY :=
  fun k w j z m τ _ _ _ F _ => by
  simp only [ecdsaTwo, finM, extM, Prog.bind, E_bind, E_ask, E_coin, E_ret, Rat.add_zero]
  rw [E_comm]
  refine le_of_eq' (E_congr _ fun r => ?_)
  rw [← shift_u hu (hs r.1 * z.2.1) fun t => F ((t, hs r.1 * z.2.1 + conv z.1 * z.2.2 - t), r.2)]
  exact E_congr _ fun v => by congr 3; grind
noncomputable def ecdsaM_masked (x0) : Masked (ecdsaM (Pt := Pt) conv pt hs n) twoSums (each (unif u) 0 (n + 1)) beside x0 (unif u) where
  add := (· + ·)
  sh a k δ v := if a < n ∧ k = 2 then setAt v (a + 1) (δ + v (a + 1)) else v
  mass := mass_unif (List.ne_nil_of_mem (hu.2 0))
  hide := shift_u hu
  pres a k δ F := by
    by_cases c : a < n ∧ k = 2
    · simp only [if_pos c]; exact each_pres (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 (Nat.succ_lt_succ c.1) (f := (δ + ·)) (shift_u hu δ) F
    · simp only [if_neg c]
  own a p m vs φ h1 h2 h3 c v δ h4 h5 := by
    have lt : a < n := by
      simp only [ecdsaM] at h5; split at h5
      · split at h5
        · assumption
        · cases h5
      · cases h5
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (pubs_some ((pubs_lift ..).symm.trans h4) (a + 1) (by simp [ecdsaM]))
    rcases Sum.all_yields (ecdsaM_maps conv pt hs n a p m vs) h3 φ rfl with ⟨-, e⟩ | ⟨⟨t, rfl⟩, e⟩ | ⟨-, e⟩
    · exact absurd e h1
    · simp only [e, lt, and_self, if_true, Cache.val, lift, hx, beside, setAt_self, Option.map_some, Option.getD_some]; grind
    · rw [e] at h2; cases h2
  keep a k δ a' p m vs φ h1 h2 c v := by
    split
    · next q =>
      have same : a' ≠ a → (lift beside (setAt v (a + 1) (δ + v (a + 1))) c).val x0 (a' + 1) = (lift beside v c).val x0 (a' + 1) := fun ne => by
        simp only [Cache.val, lift, beside, setAt_ne _ _ fun e : a' + 1 = a + 1 => ne (Nat.succ.inj e)]
      rcases Sum.all_yields (ecdsaM_maps conv pt hs n a' p m vs) h2 φ rfl with ⟨rfl, -⟩ | ⟨⟨t, rfl⟩, e⟩ | ⟨⟨t, rfl⟩, e⟩
      · rfl
      · simp only [same (h1.resolve_right (by omega))]
      · simp only [same (h1.resolve_right (by omega))]
    · rfl

/-- **ECDSA with public R and a masked step, under conditional release on a dealer.** All openings are in the field. In each valid
configuration with conditional release, with masks for the claims whose steps are two sums and a conditional sum, a forgery is a forgery
in the game with presignatures of ECDSA. -/
theorem ecdsa_masked {a : Arr} (hv : a.valid = true) (hg : a.form = .gated) (hd : a.cls.depthOne = false) (w : World a)
    (E : Env a K ((K × K) × K) K) (Q : Gate a K In Nat ((K × K) × K) K E.pad) (hk : Q.kind = twoSums) (hm : Q.mask = unif u)
    {l : List (((K × K) × K) × Q.M)} (hl : Lists l) {uY : List HY} (hU : uY ≠ []) (vf : Pub (Fin a.N) G G → In → Sg → Prog HX HY Bool) (T) :
    let F := ecdsaTwo u g conv pt hs
    let S := withMask (Pre.preSrc F .slot n) (each (unif u) 0 (n + 1)) beside
    let Z := Dl.maskBorn _ (Dl.preBorn F .slot n) (each (unif u) 0 (n + 1)) beside
    let p := gatedOn a w E (ecdsaM conv pt hs n) uY Q (Dl.maskDealer w E S Z Q l) (Dl.maskSim w E S Z Q l)
    forge (target a w) true vf p.R T ≤ Pre.preEuf F vf uY
      (Pre.toPre ((p.σ.comp ((Pre.simPre (ecdsaM conv pt hs n) (target a w) .slot n simM).comp (extSim (extM u)))).absorb T)) := by
  have s := (Arr.secure hv).2
  rw [hg] at s
  have := Dl.masked_pre_dealt w hv hg E (Γ := ecdsaM conv pt hs n) ⟨s.2.1.symm, fun h => absurd (hd.symm.trans h) nofun,
    fun a p m vs => all_std (ecdsaM_lin conv pt hs n a p m vs), rfl⟩ (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 n hU Rat.le_refl
    (ecdsaM_shape conv pt hs n) (ecdsaM_sim g conv pt hs n _ uY) (ecdsaM_ext g conv pt hs hu uY) Q
    (by rw [hk, hm]; exact ecdsaM_masked conv pt hs n hu _) hl.1 hl.2 vf T
  rw [Rat.mul_zero, Rat.add_zero] at this
  exact Rat.le_trans this (le_of_eq' (Rat.add_zero _))
omit [Mod K G] in
/-- The premises of ecdsa_masked are met over each finite field with more than N elements, by keys and pads of mass 1 and by masks
for the claims, field elements that are multiplied with the gaps (finGate), that serve the three steps of each slot on its set. -/
theorem ecdsa_masked_setting (a : Arr) (hN : a.N < u.length) (set : Nat → List (Fin a.N)) :
    ∃ (E : Env a K ((K × K) × K) K) (c : List (Covers K (n + 1) 2)) (hc : Lists c) (l : List (((K × K) × K) × (Fin 2 → K))),
      let Q : Gate a K In Nat ((K × K) × K) K E.pad := finGate a twoSums E.pad hc set
      E.Total ∧ Q.mask = unif u ∧ Lists l ∧ OneGate (ecdsaM (G := G) conv pt hs n) Q.kind Q.at' ∧
      ∀ q : Call (Fin a.N) (Pub (Fin a.N) G G) In Nat K, q.a < n → q.d ≤ 3 → q.W = set (q.a + 1) → Masks Q (ecdsaM conv pt hs n) q := by
  obtain ⟨u2, h2⟩ := lists_prod hu.2 hu.2
  obtain ⟨u3, h3⟩ := lists_prod h2.2 hu.2
  obtain ⟨E, tot, -, -, pad, -⟩ := env_exists a hu hN h3 hu 0 0
  obtain ⟨⟨c, hc⟩, l, hl⟩ := gate_lists hu.2 h3.2 (n + 1) 2
  have k := finGate_serves (X := (K × K) × K) (kind := twoSums) (pad := E.pad) hc set (Γ := ecdsaM (G := G) conv pt hs n) (j := 3)
    fun s p m vs φ y e => by
      rcases Sum.all_yields (ecdsaM_maps conv pt hs n s p m vs) y φ rfl with ⟨-, rfl⟩ | ⟨-, z⟩ | ⟨-, z⟩
      · cases e
      · rw [z] at e; cases e
      · rw [z]
  exact ⟨E, c, hc, l, tot, pad, hl, k.1, fun q h1 h2 h3 =>
    k.2 q (by simp [ecdsaM]) (Nat.succ_lt_succ h1) h2 h3⟩
end Frm.Inv
