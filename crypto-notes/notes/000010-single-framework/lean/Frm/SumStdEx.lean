import Frm.SumPreEx
import Frm.DlArrMore
import Frm.InvCurve
import Frm.InvStd
import Frm.EvGuard
import Frm.ArrMasked
namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Classical Frm.Sum Frm.Arr
variable {Pt K G In HX HY : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) (n : Nat)

/-- The signer of the standards, with the key x stored as ((x, 0), 0). -/
noncomputable def ecdsaK : Alg ((K × K) × K) (Pub Pt G Unit) In (K × K) HX HY :=
  (ecdsaStd u g conv pt hs).alg.stored (fun x => ((x, 0), 0)) (·.1.1)
/-- Slots ((a, b), r) = ((1/k, x/k), conv (k g)), with r hidden. -/
noncomputable def slotK (x : (K × K) × K) : Dist ((K × K) × K) := (unif (nz u)).map fun k => ((k⁻¹, k⁻¹ * x.1.1), conv (k •• g))
theorem ecdsaK_cma (vf uY B) : cma (ecdsaK (Pt := Pt) u g conv pt hs) vf uY B = cma (ecdsaStd u g conv pt hs).alg vf uY B :=
  stored_cma _ (fun _ => rfl) vf uY B
/-- A test of (r, s) on a fresh slot against the same test on the output of the signer. -/
theorem ecdsaK_close {t : Nat} (ht : Fibres u g conv t) {x} (hx : (ecdsaK (Pt := Pt) u g conv pt hs).gen.Supp x) (m uY τ)
    (F : K × K → Table HX HY → Rat) (hF : ∀ τ, Test (F · τ)) :
    ((slotK u g conv x).E fun z => (lazy uY τ (pt m)).E fun r => F (z.2, z.2 * z.1.2 + hs r.1 * z.1.1) r.2) ≤
      (((ecdsaK (Pt := Pt) u g conv pt hs).eval x m).run (lazy uY) τ).E (fun o => F o.1 o.2) + 2 * slotErr u t := by
  have x0 : x.1.1 ≠ 0 := by
    obtain ⟨k, hk, rfl⟩ := supp_map hx
    exact supp_nz hk
  simp only [slotK, ecdsaK, Alg.stored, Plain.alg, ecdsaStd, ecdsaLate, E_map, E_ask, E_coin, E_ret]
  rw [E_comm]
  refine Ev.E_le_add _ (Rat.mul_nonneg (by decide) (slotErr_nonneg u t)) fun r _ => ?_
  have := (close_cond (nz u) (fun k => decide (conv (k •• g) ≠ 0 ∧ sig g conv x.1.1 k (hs r.1) ≠ 0))
    fun k => (conv (k •• g), sig g conv x.1.1 k (hs r.1))).mono (rare_bad u g conv ht x0 (hs r.1)) _ (hF r.2)
  rw [E_map, E_map] at this
  exact Rat.le_trans (le_of_eq' (E_congr _ fun k => by congr 2; unfold sig; grind)) this

/-- Open r, then r' b + μ on the reported r', then h a − μ. On true reports the last two add up to s. -/
def ecdsaR : Prg Pt (Pub Pt G Unit) In Nat (((K × K) × K) × K) K HX HY where
  once := true
  G a := [0, a + 1]
  W a p := match p with | [.key _, .slot W _] => if a < n then some W else none | _ => none
  next a p m vs := match p, vs with
    | [.key _, .slot _ _], [] => .ret (some fun v => (v (a + 1)).1.2)
    | [.key _, .slot _ _], [r] => .ret (some fun v => r * (v (a + 1)).1.1.2 + (v (a + 1)).2)
    | [.key _, .slot _ _], [_, _] => .ask (pt m) fun h => .ret (some fun v => hs h * (v (a + 1)).1.1.1 - (v (a + 1)).2)
    | _, _ => .ret none
  o0 := 0
noncomputable def simR (_ : Nat) (_ : List (Pub Pt G Unit)) (_ : In) (o : K × K) : Prog HX HY (List K) :=
  .coin (unif u) fun t => .ret [o.1, t, o.2 - t]
/-- Open r, then r' b + h a on the reported r'. -/
def ecdsaC : Prg Pt (Pub Pt G Unit) In Nat ((K × K) × K) K HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [.key _, .slot W _] => some W | _ => none
  next a p m vs := match p, vs with
    | [.key _, .slot _ _], [] => .ret (some fun v => (v (a + 1)).2)
    | [.key _, .slot _ _], [r] => .ask (pt m) fun h => .ret (some fun v => r * (v (a + 1)).1.2 + hs h * (v (a + 1)).1.1)
    | _, _ => .ret none
  o0 := 0
def simC (_ : Nat) (_ : List (Pub Pt G Unit)) (_ : In) (o : K × K) : Prog HX HY (List K) := .ret [o.1, o.2]

omit [Mod K G] in
theorem ecdsaR_maps (a p m vs) : Std.All (fun o => ∀ φ, o = some φ → φ = (fun v => (v (a + 1)).1.2) ∧ vs = [] ∨
    (∃ c, φ = fun v => c * (v (a + 1)).1.1.2 + (v (a + 1)).2) ∧ vs.length = 1 ∨
    (∃ c, φ = fun v => c * (v (a + 1)).1.1.1 - (v (a + 1)).2) ∧ vs.length = 2) ((ecdsaR (Pt := Pt) (G := G) pt hs n).next a p m vs) := by
  simp only [ecdsaR]; split
  · intro φ h; cases h; exact .inl ⟨rfl, rfl⟩
  · intro φ h; cases h; exact .inr (.inl ⟨⟨_, rfl⟩, rfl⟩)
  · intro _ φ h; cases h; exact .inr (.inr ⟨⟨_, rfl⟩, rfl⟩)
  · intro φ h; cases h
omit [Mod K G] in
theorem ecdsaR_lin (a p m vs) : Std.All (fun o => ∀ φ, o = some φ → Lin K [0, a + 1] φ)
    ((ecdsaR (Pt := Pt) (G := G) pt hs n).next a p m vs) :=
  Std.all_imp (fun o h φ e => by
    rcases h φ e with ⟨rfl, -⟩ | ⟨⟨c, rfl⟩, -⟩ | ⟨⟨c, rfl⟩, -⟩
    · exact ⟨fun _ _ r => rfl, fun _ _ h => by rw [h (a + 1) (by simp)]⟩
    · exact ⟨fun x y r => show c * ((x (a + 1)).1.1.2 + r * (y (a + 1)).1.1.2) + ((x (a + 1)).2 + r * (y (a + 1)).2) =
        c * (x (a + 1)).1.1.2 + (x (a + 1)).2 + r * (c * (y (a + 1)).1.1.2 + (y (a + 1)).2) by grind, fun _ _ h => by rw [h (a + 1) (by simp)]⟩
    · exact ⟨fun x y r => show c * ((x (a + 1)).1.1.1 + r * (y (a + 1)).1.1.1) - ((x (a + 1)).2 + r * (y (a + 1)).2) =
        c * (x (a + 1)).1.1.1 - (x (a + 1)).2 + r * (c * (y (a + 1)).1.1.1 - (y (a + 1)).2) by grind, fun _ _ h => by rw [h (a + 1) (by simp)]⟩)
    (ecdsaR_maps pt hs n a p m vs)
omit [Mod K G] in
theorem ecdsaR_shape : Std.Shape (ecdsaR (Pt := Pt) (G := G) pt hs n) some 3 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => by cases h; cases h'; rfl⟩
  depth a p m vs h := by
    match vs, h with
    | _ :: _ :: _ :: _, _ => simp only [ecdsaR]
  reads a p m vs := Std.all_imp (fun o h φ e => (h φ e).reads) (ecdsaR_lin pt hs n a p m vs)
omit [Mod K G] in
theorem ecdsaC_lin (a p m vs) : Std.All (fun o => ∀ φ, o = some φ → Lin K [0, a + 1] φ ∧ vs.length < 2)
    ((ecdsaC (Pt := Pt) (G := G) pt hs).next a p m vs) := by
  simp only [ecdsaC]; split
  · intro φ h; cases h; exact ⟨⟨fun _ _ r => rfl, fun _ _ h => by rw [h (a + 1) (by simp)]⟩, by simp⟩
  · next c =>
    intro z φ h; cases h
    exact ⟨⟨fun x y r => show c * ((x (a + 1)).1.2 + r * (y (a + 1)).1.2) + hs z * ((x (a + 1)).1.1 + r * (y (a + 1)).1.1) =
      c * (x (a + 1)).1.2 + hs z * (x (a + 1)).1.1 + r * (c * (y (a + 1)).1.2 + hs z * (y (a + 1)).1.1) by grind,
      fun _ _ h => by rw [h (a + 1) (by simp)]⟩, by simp⟩
  · intro φ h; cases h
omit [Mod K G] in
theorem ecdsaC_shape : Std.Shape (ecdsaC (Pt := Pt) (G := G) pt hs) some 2 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => by cases h; cases h'; rfl⟩
  depth a p m vs h := by
    match vs, h with
    | _ :: _ :: _, _ => simp only [ecdsaC]
  reads a p m vs := Std.all_imp (fun o h φ e => (h φ e).1.reads) (ecdsaC_lin pt hs a p m vs)
theorem ecdsaC_sim {t : Nat} (ht : Fibres u g conv t) (uY : List HY) : Std.OutSim (ecdsaC (Pt := Pt) pt hs) (ecdsaK u g conv pt hs)
    (slotK u g conv) mkSlot some 2 uY simC (2 * slotErr u t) where
  key _ _ _ _ _ h := by cases h
  slot x a _ W m τ hx _ := fun F hF => by
    have := ecdsaK_close u g conv pt hs ht hx m uY τ (fun o τ => F ([o.1, o.2], τ)) fun _ _ => hF _
    rw [Prog.E_run_bind]
    simp only [Std.trace, ecdsaC, Std.hbind, show ∀ x, (ecdsaK (Pt := Pt) u g conv pt hs).pub x = .key (x.1.1 •• g) from fun _ => rfl,
      mkSlot, HP.prog, Std.two, simC, E_bind, List.nil_append, List.cons_append, E_ask, E_ret]
    exact this
omit [Mod K G] in
theorem ecdsaR_serves {a : Arr} {pad : Dist K} {c : List (Covers K (n + 1) 2)} (hc : Lists c) (set : Nat → List (Fin a.N)) :
    let Q : Gate a K In Nat (((K × K) × K) × K) K pad := finGate a twoSums pad hc set
    OneGate (ecdsaR (G := G) pt hs n) Q.kind Q.at' ∧
      ∀ q : Call (Fin a.N) (Pub (Fin a.N) G Unit) In Nat K, q.a < n → q.d ≤ 3 → q.W = set (q.a + 1) → Masks Q (ecdsaR pt hs n) q :=
  have k := finGate_serves (kind := twoSums) (pad := pad) hc set (Γ := ecdsaR (G := G) pt hs n) (j := 3) fun s p m vs φ y e => by
    rcases Sum.all_yields (ecdsaR_maps pt hs n s p m vs) y φ rfl with ⟨-, rfl⟩ | ⟨-, z⟩ | ⟨-, z⟩
    · cases e
    · rw [z] at e; cases e
    · rw [z]
  ⟨k.1, fun q h1 h2 h3 => k.2 q (by simp [ecdsaR]) (Nat.succ_lt_succ h1) h2 h3⟩
omit [Mod K G] in
theorem ecdsaC_serves {a : Arr} {pad : Dist K} {c : List (Covers K (n + 1) 1)} (hc : Lists c) (set : Nat → List (Fin a.N)) :
    let Q : Gate a K In Nat ((K × K) × K) K pad := finGate a Sum.first pad hc set
    OneGate (ecdsaC (G := G) pt hs) Q.kind Q.at' ∧
      ∀ q : Call (Fin a.N) (Pub (Fin a.N) G Unit) In Nat K, q.a < n → q.d ≤ 2 → q.W = set (q.a + 1) → Masks Q (ecdsaC pt hs) q :=
  have k := finGate_serves (kind := Sum.first) (pad := pad) hc set (Γ := ecdsaC (G := G) pt hs) (j := 2) fun s p m vs φ y e => by
    match vs, (Sum.all_yields (ecdsaC_lin pt hs s p m vs) y φ rfl).2 with
    | [], _ => cases e
    | [_], _ => rfl
  ⟨k.1, fun q h1 h2 h3 => k.2 q (by simp [ecdsaC]) (Nat.succ_lt_succ h1) h2 h3⟩
omit [Mod K G] in
theorem ecdsaR_fits {a : Arr} (hv : a.valid = true) (hg : a.form = .gated) (hd : a.cls.depthOne = false) :
    Fits a K (Lin K) (ecdsaR (G := G) pt hs n) := by
  have s := (Arr.secure hv).2
  rw [hg] at s
  exact ⟨s.2.1.symm, fun h => absurd (hd.symm.trans h) nofun, fun a p m vs => all_std (ecdsaR_lin pt hs n a p m vs), rfl⟩
omit [Mod K G] in
theorem ecdsaC_fits {a : Arr} (hv : a.valid = true) (hg : a.form = .gated) (hd : a.cls.depthOne = false) :
    Fits a K (Lin K) (ecdsaC (G := G) pt hs) := by
  have s := (Arr.secure hv).2
  rw [hg] at s
  exact ⟨s.2.1.symm, fun h => absurd (hd.symm.trans h) nofun,
    fun a p m vs => all_std (Std.all_imp (fun _ h φ e => (h φ e).1) (ecdsaC_lin pt hs a p m vs)), rfl⟩

variable {u} (hu : Lists u)
include hu
theorem ecdsaR_sim {t : Nat} (ht : Fibres u g conv t) (uY : List HY) : Std.OutSim (ecdsaR (Pt := Pt) pt hs n)
    (padAlg (ecdsaK u g conv pt hs) (unif u)) (fun k => both (slotK u g conv k.1) (unif u)) mkSlot some 3 uY (simR u) (2 * slotErr u t) where
  key _ _ _ _ _ h := by cases h
  slot x a _ W m τ hx _ := fun F hF => by
    have hx : (ecdsaK (Pt := Pt) u g conv pt hs).gen.Supp x.1 := by
      obtain ⟨k, hk, h⟩ := supp_bind hx
      obtain ⟨_, -, rfl⟩ := supp_map h
      exact hk
    have := ecdsaK_close u g conv pt hs ht hx m uY τ (fun o τ => (unif u).E fun t => F ([o.1, t, o.2 - t], τ))
      fun _ _ => ⟨E_nonneg _ fun _ => (hF _).1, E_test_le_one _ fun _ => hF _⟩
    rw [Prog.E_run_bind]
    simp only [Std.trace, ecdsaR, Std.hbind, padAlg, both,
      show ∀ x, (ecdsaK (Pt := Pt) u g conv pt hs).pub x = .key (x.1.1 •• g) from fun _ => rfl,
      mkSlot, HP.prog, Std.two, simR, E_bind, E_map, List.nil_append, List.cons_append, E_ask, E_coin, E_ret]
    refine Rat.le_trans (le_of_eq' (E_congr _ fun z => ?_)) this
    rw [E_comm]
    refine E_congr _ fun r => ?_
    rw [← shift_u hu (z.2 * z.1.2) fun t => F ([z.2, t, z.2 * z.1.2 + hs r.1 * z.1.1 - t], r.2)]
    exact E_congr _ fun v => by congr 5; grind
noncomputable def ecdsaR_masked (x0) :
    Masked (ecdsaR (Pt := Pt) (G := G) pt hs n) twoSums (each (unif u) 0 (n + 1)) beside x0 (unif u) where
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
      simp only [ecdsaR] at h5; split at h5
      · split at h5
        · assumption
        · cases h5
      · cases h5
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (pubs_some ((pubs_lift ..).symm.trans h4) (a + 1) (by simp [ecdsaR]))
    rcases Sum.all_yields (ecdsaR_maps pt hs n a p m vs) h3 φ rfl with ⟨-, e⟩ | ⟨⟨t, rfl⟩, e⟩ | ⟨-, e⟩
    · exact absurd e h1
    · simp only [e, lt, and_self, if_true, Cache.val, lift, hx, beside, setAt_self, Option.map_some, Option.getD_some]; grind
    · rw [e] at h2; cases h2
  keep a k δ a' p m vs φ h1 h2 c v := by
    split
    · next q =>
      have same : a' ≠ a → (lift beside (setAt v (a + 1) (δ + v (a + 1))) c).val x0 (a' + 1) = (lift beside v c).val x0 (a' + 1) := fun ne => by
        simp only [Cache.val, lift, beside, setAt_ne _ _ fun e : a' + 1 = a + 1 => ne (Nat.succ.inj e)]
      rcases Sum.all_yields (ecdsaR_maps pt hs n a' p m vs) h2 φ rfl with ⟨rfl, -⟩ | ⟨⟨t, rfl⟩, e⟩ | ⟨⟨t, rfl⟩, e⟩
      · cases e : c (a' + 1) <;> simp [Cache.val, lift, beside, e]
      · simp only [same (h1.resolve_right (by omega))]
      · simp only [same (h1.resolve_right (by omega))]
    · rfl

variable {a : Arr} (hv : a.valid = true) (hg : a.form = .gated) (hd : a.cls.depthOne = false) (w : World a) {uY : List HY} (hU : uY ≠ [])
  {t : Nat} (ht : Fibres u g conv t)
include hv hg hd hU ht
/-- **ECDSA with a stored r and a masked step, under conditional release on a dealer.** All openings and claims are in the field.
A forgery is an EUF-CMA forgery against the signer of the standards, up to 2 n t / (number of nonces). -/
theorem ecdsa_masked_std (E : Env a K (((K × K) × K) × K) K) (Q : Gate a K In Nat (((K × K) × K) × K) K E.pad) (hk : Q.kind = twoSums)
    (hm : Q.mask = unif u) {l : List ((((K × K) × K) × K) × Q.M)} (hl : Lists l) (T) :
    let F := ecdsaK (Pt := Fin a.N) u g conv pt hs
    let S := withMask (Std.stdSrc F.gen F.pub (slotK u g conv) mkSlot n) (each (unif u) 0 (n + 1)) beside
    let Z := Dl.maskBorn _ (Dl.stdBorn F.gen F.pub (slotK u g conv) mkSlot n) (each (unif u) 0 (n + 1)) beside
    let p := gatedOn a w E (ecdsaR pt hs n) uY Q (Dl.maskDealer w E S Z Q l) (Dl.maskSim w E S Z Q l)
    forge (target a w) true (ecdsaVf g conv pt hs) p.R T ≤ cma (ecdsaStd u g conv pt hs).alg (ecdsaVf g conv pt hs) uY
      (Ev.toCma ((p.σ.comp (Std.simStd (ecdsaR pt hs n) (target a w) mkSlot some n (simR u))).absorb T)) + n * (2 * slotErr u t) := by
  have := Dl.masked_dealt w hv hg E (ecdsaR_fits pt hs n hv hg hd) (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 n hU
    (Rat.mul_nonneg (by decide) (slotErr_nonneg u t)) (ecdsaR_shape pt hs n) (ecdsaR_sim g conv pt hs n hu ht uY) Q
    (by rw [hk, hm]; exact ecdsaR_masked pt hs n hu _) hl.1 hl.2 (ecdsaVf g conv pt hs) T
  simp only [Rat.zero_add, ecdsaK_cma] at this
  exact this
omit hu in
/-- **The same in two steps with no mask**, a sum and a conditional sum, on the dealer. -/
theorem ecdsa_gated_std (E : Env a K ((K × K) × K) K) (Q : Gate a K In Nat ((K × K) × K) K E.pad) (hk : Q.kind = Sum.first)
    {l : List (((K × K) × K) × Q.M)} (hl : Lists l) (T) :
    let F := ecdsaK (Pt := Fin a.N) u g conv pt hs
    let S := Std.stdSrc F.gen F.pub (slotK u g conv) mkSlot n
    let Z := Dl.stdBorn F.gen F.pub (slotK u g conv) mkSlot n
    let p := gatedOn a w E (ecdsaC pt hs) uY Q (Dl.maskDealer w E S Z Q l) (Dl.maskSim w E S Z Q l)
    forge (target a w) true (ecdsaVf g conv pt hs) p.R T ≤ cma (ecdsaStd u g conv pt hs).alg (ecdsaVf g conv pt hs) uY
      (Ev.toCma ((p.σ.comp (Std.simStd (ecdsaC pt hs) (target a w) mkSlot some n simC)).absorb T)) + n * (2 * slotErr u t) := by
  have := gated_cma (w := w) (E := E) hv (ecdsaC_fits pt hs hv hg hd) hg Q
    (fun j h => by rw [hk]; unfold Sum.first; rw [if_neg (by omega)]; exact fun z => nomatch z) n hU
    (Rat.mul_nonneg (by decide) (slotErr_nonneg u t)) (ecdsaC_shape pt hs) (ecdsaC_sim u g conv pt hs ht uY)
    (Dl.maskDealer_realizes w E _ (Dl.stdBorn ..) Q (Arr.secure hv).1 hl.1 hl.2) (ecdsaVf g conv pt hs) T
  simp only [Rat.zero_add, ecdsaK_cma] at this
  exact this
omit [Mod K G] hv hg hd hU ht in
/-- The premises on keys, pads and masks are met over each finite field with more than N elements, for both programs. The masks
for the claims are field elements, multiplied with the gaps (finGate), and serve all steps of each slot on its set. -/
theorem ecdsa_std_setting (a : Arr) (hN : a.N < u.length) (set : Nat → List (Fin a.N)) :
    (∃ (E : Env a K (((K × K) × K) × K) K) (c : List (Covers K (n + 1) 2)) (hc : Lists c) (l : List ((((K × K) × K) × K) × (Fin 2 → K))),
      let Q : Gate a K In Nat (((K × K) × K) × K) K E.pad := finGate a twoSums E.pad hc set
      E.Total ∧ Q.mask = unif u ∧ Lists l ∧ OneGate (ecdsaR (G := G) pt hs n) Q.kind Q.at' ∧
      ∀ q : Call (Fin a.N) (Pub (Fin a.N) G Unit) In Nat K, q.a < n → q.d ≤ 3 → q.W = set (q.a + 1) → Masks Q (ecdsaR pt hs n) q) ∧
    ∃ (E : Env a K ((K × K) × K) K) (c : List (Covers K (n + 1) 1)) (hc : Lists c) (l : List (((K × K) × K) × (Fin 1 → K))),
      let Q : Gate a K In Nat ((K × K) × K) K E.pad := finGate a Sum.first E.pad hc set
      E.Total ∧ Lists l ∧ OneGate (ecdsaC (G := G) pt hs) Q.kind Q.at' ∧
      ∀ q : Call (Fin a.N) (Pub (Fin a.N) G Unit) In Nat K, q.a < n → q.d ≤ 2 → q.W = set (q.a + 1) → Masks Q (ecdsaC pt hs) q := by
  obtain ⟨u2, h2⟩ := lists_prod hu.2 hu.2
  obtain ⟨u3, h3⟩ := lists_prod h2.2 hu.2
  obtain ⟨u4, h4⟩ := lists_prod h3.2 hu.2
  obtain ⟨E, tot, -, -, pad, -⟩ := env_exists a hu hN h4 hu 0 0
  obtain ⟨E', tot', -⟩ := env_exists a hu hN h3 hu 0 0
  obtain ⟨⟨c, hc⟩, l, hl⟩ := gate_lists hu.2 h4.2 (n + 1) 2
  obtain ⟨⟨c', hc'⟩, l', hl'⟩ := gate_lists hu.2 h3.2 (n + 1) 1
  have k := ecdsaR_serves (G := G) pt hs n (pad := E.pad) hc set
  have k' := ecdsaC_serves (G := G) pt hs n (pad := E'.pad) hc' set
  exact ⟨⟨E, c, hc, l, tot, pad, hl, k⟩, E', c', hc', l', tot', hl', k'⟩

variable (h1 : nz u ≠ []) {W : List (Fin a.N)} (hW : Big a W) {s : Nat} (hn : s < n) (m : In)
include h1 hW hn
omit hu ht in
/-- **Sessions of the masked program complete** on the dealer, with masks as in ecdsa_std_setting. -/
theorem ecdsa_masked_runs (E : Env a K (((K × K) × K) × K) K) (tot : E.Total) {c : List (Covers K (n + 1) 2)} (hc : Lists c) (hu : Lists u)
    {v : List (((K × K) × K) × K)} (hv' : Lists v) {l : List ((((K × K) × K) × K) × (Fin 2 → K))} (hl : Lists l) :
    let F := ecdsaK (Pt := Fin a.N) u g conv pt hs
    let M := each (unif u) 0 (n + 1)
    Obtains (fullDealt a w E (ecdsaR pt hs n) uY (withMask (Std.stdSrc F.gen F.pub (slotK u g conv) mkSlot n) M beside)
        (Dl.maskBorn _ (Dl.stdBorn F.gen F.pub (slotK u g conv) mkSlot n) _ _) v (fun _ => finGate a twoSums E.pad hc fun _ => W) fun _ => l)
      (session w (prepare mkSlot s W (honest (cor a w) W)) s W W m 3 fun _ => 0)
      (values (ecdsaR pt hs n) uY (M.bind fun μ => F.gen.bind fun k => (slotK u g conv k).map fun x =>
        ([F.pub k, mkSlot W], fun j => (Std.two k x j, μ j))) s m 3) := by
  have k := ecdsaR_serves (G := G) pt hs n (pad := E.pad) hc fun _ => W
  have e := (Arr.secure hv).2
  rw [hg] at e
  refine ObtainsIf.all (trace_masked hv (ecdsaR_fits pt hs n hv hg hd) hU ⟨hW, by simp only [hg]; exact ⟨trivial, trivial⟩⟩ m (by decide) _
    (fun q z => by simp [cap, e.1] at z) tot (fun _ => k.1) hv'.2 (fun _ => hl.2) ((Unif.map_mass _ _).trans (mass_unif h1))
    (fun _ _ => (Unif.map_mass _ _).trans (mass_unif h1)) (each_mass (mass_unif (List.ne_nil_of_mem (hu.2 0))) 0 _) hn rfl
    (fun _ _ => if_pos hn) fun _ _ _ => k.2 _ hn (Nat.le_refl _) rfl) fun vs _ => kept_of (fun _ j z => ?_) vs
  change twoSums _ = _ at z; unfold twoSums at z; split at z <;> cases z
omit hu ht in
/-- **Sessions of the program in two steps complete.** -/
theorem ecdsa_gated_runs (E : Env a K ((K × K) × K) K) (tot : E.Total) {c : List (Covers K (n + 1) 1)} (hc : Lists c)
    {v : List ((K × K) × K)} (hv' : Lists v) {l : List (((K × K) × K) × (Fin 1 → K))} (hl : Lists l) :
    let F := ecdsaK (Pt := Fin a.N) u g conv pt hs
    Obtains (fullDealt a w E (ecdsaC pt hs) uY _ (Dl.stdBorn F.gen F.pub (slotK u g conv) mkSlot n) v
        (fun _ => finGate a Sum.first E.pad hc fun _ => W) fun _ => l)
      (session w (prepare mkSlot s W (honest (cor a w) W)) s W W m 2 fun _ => 0)
      (values (ecdsaC pt hs) uY (F.gen.bind fun k => (slotK u g conv k).map fun x => ([F.pub k, mkSlot W], Std.two k x)) s m 2) := by
  have k := ecdsaC_serves (G := G) pt hs n (pad := E.pad) hc fun _ => W
  have e := (Arr.secure hv).2
  rw [hg] at e
  refine ObtainsIf.all (trace_dealt hv (ecdsaC_fits pt hs hv hg hd) hU ⟨hW, by simp only [hg]; exact ⟨trivial, trivial⟩⟩ m (by decide) _
    (fun q z => by simp [cap, e.1] at z) tot (fun _ => k.1) ((Unif.map_mass _ _).trans (mass_unif h1)) hv'.2 (fun _ => hl.2)
    (fun _ _ => (Unif.map_mass _ _).trans (mass_unif h1)) hn rfl (fun _ _ => rfl)
    fun _ _ _ => k.2 _ hn (Nat.le_refl _) rfl) fun vs _ => kept_of (fun _ j z => ?_) vs
  change Sum.first _ = _ at z; unfold Sum.first at z; split at z <;> cases z
end Frm.Inv
