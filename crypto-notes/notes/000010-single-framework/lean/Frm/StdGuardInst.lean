import Frm.StdGuardKey
import Frm.ArrIdle
import Frm.InvCurve
import Frm.InvStd
import Frm.InvVer
import Frm.UovMain
import Frm.UovMore
namespace Frm.Std
open Skel Comp
variable {Pt Pb In Sl X O Out HX HY : Type}

/-- The premises on program, algorithm and source under which guards and approvals can be added for each family V, and a source that
does not stop. -/
def Guardable (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (D : X → Dist X) (mk : List Pt → Pb) (idx : Sl → Option Nat)
    (d : Nat) (uY : List HY) (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) (ε : Rat) : Prop :=
  0 ≤ ε ∧ 0 < d ∧ Total F uY ∧ Shape Γ idx d ∧ (∀ V, OutSimOn Γ F V D mk idx d uY sim ε) ∧ ∀ n, Answers (stdSrc F.gen F.pub D mk n)
theorem OutSim.on {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d uY sim ε}
    (h : OutSim Γ F D mk idx d uY sim ε) (V) : OutSimOn Γ F V D mk idx d uY sim ε :=
  ⟨fun k a m τ s _ => h.key k a m τ s, fun k a g W m τ s _ => h.slot k a g W m τ s⟩
end Frm.Std

namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Classical
variable {Pt Ky Pk In X O Out HX HY : Type}

theorem Plain.guardable {D : Cls Ky Pk Unit In X O HX HY} (L : Plain D Out) {key : X → Ky} (hk : ∀ k, key (D.kval k) = k) (hd : 0 < D.d)
    {ε : Rat} (hε : 0 ≤ ε) (h : L.Hides ε) {uY : List HY} (hY : uY ≠ []) (hg : D.gen.mass = 1)
    (hs : ∀ k, D.gen.Supp k → (D.slot k).mass = 1) (he : ∀ k, D.gen.Supp k → ∀ m y, (L.ev k m y).mass = 1) :
    Std.Guardable (D.std (Pt := Pt)) (L.alg.stored D.kval key) (fun x => (D.slot (key x)).map (·.2)) mkSlot some D.d uY L.sim ε := by
  refine ⟨hε, hd, fun x hx m τ => ?_, std_shape D, (L.outSim hk hd hε h uY).on, fun n => Dl.std_total ((Unif.map_mass _ _).trans hg)
    (fun x hx => ?_) _ _ n⟩ <;> obtain ⟨k, c, rfl⟩ := supp_map hx
  · unfold Dist.mass
    simp only [Alg.stored, Plain.alg, hk, E_ask, E_coin, E_ret]
    exact (E_congr _ fun r => he k c m r.1).trans (Std.lazy_mass hY τ _)
  · rw [hk]; exact (Unif.map_mass _ _).trans (hs k c)

variable {K F G G₂ : Type} [Field K] [Field F] [Mod K G] [Mod K G₂] {u : List K} (pt : In → HX) {uY : List HY}
theorem good_ne (g : G) (conv : G → K) {t : Nat} (ht : Fibres u g conv t) (h2 : 2 * slotErr u t < 1) (hu : nz u ≠ []) {x : K}
    (hx : x ≠ 0) (h : K) : good u g conv x h ≠ [] := fun z => by
  have a := rare_bad u g conv ht hx h
  have b := count_split (nz u) fun k => decide (conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0)
  have n0 : ((nz u).length : Rat) ≠ 0 := by exact_mod_cast fun z => hu (List.length_eq_zero_iff.1 z)
  unfold good at z; rw [z] at b
  unfold Pr at a; rw [E_unif, show lsum _ _ = ((nz u).length : Rat) by simpa using b, Rat.inv_mul_cancel _ n0] at a
  grind
/-- **ECDSA at the sizes of P-256 and secp256k1 admits guards and restricted approvals**: the signer of the standards does not stop
on a generated key, and the error for each slot is 2^-252. -/
theorem ecdsa_guardable {p q : Nat} [IsCharP K p] (hc : (p, q) ∈ [p256, secp256k1]) (E : Curve F G q) (hu : All u) (hl : u.length = p)
    {g : G} (hg : g ≠ 0) (hs : HY → K) (hY : uY ≠ []) :
    let D := ecdsaLate u g (E.conv K) pt hs
    let L := ecdsaStd u g (E.conv K) pt hs
    Std.Guardable (D.std (Pt := Pt)) (L.alg.stored D.kval (·.1)) (fun x => (D.slot x.1).map (·.2)) mkSlot some D.d uY L.sim
      (1 / 2 ^ 252) := by
  have ht := curve_fibres (hl ▸ List.length_pos_of_mem (hu.mem 0)) E hu.nodup hg
  have b : slotErr u (2 * ceilDiv q p) < 1 / 2 ^ 253 := by
    unfold slotErr; rw [nz_length hu, hl]; exact (curve_numbers _ hc).2.2
  have f : (1 / 2 ^ 252 : Rat) = 2 * (1 / 2 ^ 253) ∧ (1 / 2 ^ 252 : Rat) < 1 ∧ (0 : Rat) ≤ 1 / 2 ^ 252 := by decide +kernel
  have c : 2 * slotErr u (2 * ceilDiv q p) ≤ 1 / 2 ^ 252 := by rw [f.1]; generalize (1 / 2 ^ 253 : Rat) = z at *; grind
  refine Plain.guardable _ (fun _ => rfl) (Nat.succ_pos _) f.2.2 (fun k hk m h => (ecdsaStd_hides u g _ pt hs ht k hk m h).mono c) hY
    (mass_unif (nz_ne hu)) (fun _ _ => (Unif.map_mass _ _).trans (mass_unif (nz_ne hu))) fun k hk m y => (Unif.map_mass _ _).trans
      (mass_unif (good_ne g _ ht ?_ (nz_ne hu) (supp_nz hk) _))
  have := f.2.1; generalize (1 / 2 ^ 252 : Rat) = z at *; grind
/-- **The support is needed**: with the key 0 and the hash value 0 the signer finds no nonce. -/
theorem ecdsa_zero_stops (g : G) (conv : G → K) (hs : HY → K) (m : In) {y : HY} (h0 : hs y = 0) :
    ¬ Std.Total ((((ecdsaStd u g conv pt hs).alg (Pt := Pt)).stored (ecdsaLate u g conv pt hs).kval (·.1)).at (0, 0, 0, 0)) uY := fun h => by
  have := h (0, 0, 0, 0) ⟨1, List.mem_singleton.2 rfl, by decide⟩ m [(pt m, y)]
  have e : good u g conv 0 (hs y) = [] :=
    List.filter_eq_nil_iff.2 fun k _ z => (_root_.of_decide_eq_true z).2 (by unfold sig; rw [h0]; grind)
  unfold Dist.mass at this
  simp only [Alg.at, Alg.stored, Plain.alg, ecdsaStd, ecdsaLate, E_ask] at this
  rw [E_lazy_some (y := y) (by simp [look])] at this
  simp only [E_coin, E_map, e, E_unif] at this
  simp at this
/-- **Boneh–Boyen with a second draw of θ admits them**, with the error 1 / p for each slot. -/
theorem bbStd_guardable (hu : All u) {g₂ : G₂} (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) (hY : uY ≠ []) :
    let D := bbStdCls u g₂ pt g sc
    let L := bbStd u g₂ pt g sc
    Std.Guardable (D.std (Pt := Pt)) (L.alg.stored D.kval fun v => (v.1, v.2.1)) (fun x => (D.slot (x.1, x.2.1)).map (·.2)) mkSlot some
      D.d uY L.sim (u.length : Rat)⁻¹ := by
  have n := mass_unif (List.ne_nil_of_mem (hu.mem 0))
  refine Plain.guardable _ (fun _ => rfl) Nat.one_pos (inv_nonneg' Rat.natCast_nonneg) (bbStd_hides u g₂ pt g sc hu hg) hY
    (mass_bind_supp (mass_unif (nz_ne hu)) fun _ _ => (Unif.map_mass _ _).trans (mass_unif (nz_ne hu)))
    (fun _ _ => mass_bind_supp n fun _ _ => (Unif.map_mass _ _).trans n) fun ⟨x, z⟩ hk m y => ?_
  have := std_key u g₂ pt g sc hk
  unfold Dist.mass
  simp only [bbStd, E_bind, E_pure]
  generalize sc m y = c
  exact mass_unif (again_ne u hu (p := fun t => x + t * z + c ≠ 0) (a := -(x + c) * z⁻¹) fun e => by grind)
/-- **ECDSA with a public R** meets the premises of the theorems with presignatures, with error 0. -/
theorem ecdsaTwo_guardable (g : G) (conv : G → K) (hs : HY → K) (hY : uY ≠ []) :
    Pre.Total (ecdsaTwo (Pt := Pt) u g conv pt hs) uY ∧ Pre.Shape (ecdsaP (Pt := Pt) conv pt hs) 1 ∧
      ∀ V, Pre.FinSimOn (ecdsaP (Pt := Pt) conv pt hs) (ecdsaTwo u g conv pt hs) V .slot 1 uY simS 0 :=
  ⟨fun _ _ _ _ _ m τ => by
      unfold Dist.mass; simp only [ecdsaTwo, E_ask, E_ret]; exact Std.lazy_mass hY τ _,
    ecdsaP_shape conv pt hs, fun _ k z a W m τ s s' _ => ecdsaP_sim u g conv pt hs uY k z a W m τ s s'⟩
end Frm.Inv

namespace Frm.Oil
open Skel Skel.Dist Comp Lean.Grind Frm.Std Frm.Key Arith Classical
section
variable {K Key Pk Sa Vn U V J Pt In : Type} [CommRing K] [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]
  {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok) (hs : S.salt.mass = 1) {uY : List (J → K)} (hY : uY ≠ [])
include h hs hY
/-- **The signer stops exactly if a generated key has no vinegar values of full rank.** -/
theorem total_iff (m : In) : Total (S.alg Pt In) uY ↔ ∀ k, S.gen.Supp k → ∃ v, S.Full k (S.vin v) := by
  refine ⟨fun t k hk => Classical.byContradiction fun n => ?_, fun f x hx m τ => ?_⟩
  · have := t (0, 0, 0, k) (let ⟨w, a, b⟩ := hk; ⟨w * 1, List.mem_flatMap.2 ⟨_, a, List.mem_singleton.2 rfl⟩, by rwa [Rat.mul_one]⟩) m []
    have e : Ov.cond (fun v => S.Full k (S.vin v)) = unif [] :=
      congrArg unif (List.filter_eq_nil_iff.2 fun v _ z => n ⟨v, _root_.of_decide_eq_true z⟩)
    unfold Dist.mass at this
    simp only [alg, E_coin, E_ask, e, E_unif] at this
    simp [E_const] at this
  · obtain ⟨k, hk, rfl⟩ := supp_map hx
    unfold Dist.mass
    simp only [alg, E_coin, E_ask, E_ret]
    refine (E_congr _ fun s => ?_).trans hs
    refine (E_congr _ fun y => ?_).trans (lazy_mass hY τ (m, s))
    refine (E_congr_supp fun v hv => ?_).trans (Ov.cond_mass (f k hk))
    exact Ov.cond_mass (solvable h (Ov.supp_cond hv :) y.1)
/-- **UOV and MAYO admit guards and restricted approvals** if each generated key has vinegar values of full rank. -/
theorem guardable [Nonempty In] {col} (hc : S.Inv col) (hg : S.gen.mass = 1) (f : ∀ k, S.gen.Supp k → ∃ v, S.Full k (S.vin v)) :
    Guardable ((S.mayo col).prog K (Pt := Pt) (In := In)) (S.alg Pt In) ((S.mayo col).slot K) Sum.inr some 2 uY (Mayo.sim K) 0 := by
  refine ⟨Rat.le_refl, by decide, (total_iff h hs hY Classical.ofNonempty).2 f, (S.mayo col).shape K, (outSim h hc uY).on, fun n =>
    Dl.std_total ((Unif.map_mass _ _).trans hg) (fun x hx => ?_) _ _ n⟩
  obtain ⟨k, hk, e⟩ := supp_map hx
  exact slot_mass h hs col x (e ▸ f k hk)
end

/-- **Witness for UOV at each size**: keys that are uniform among those with vinegar values of full rank meet the premises. -/
theorem uov_guardable {K Sa Pt In : Type} [CommRing K] [FinT K] [Mod K Sa] [Nonempty In] {v m : Nat} {salt : Dist Sa}
    (hs : salt.mass = 1) {uY : List (Fin m → K)} (hY : uY ≠ []) (any : Dist (UKey K (v + 1) m m)) :
    let S := uov (Ov.cond fun k => ∃ x, (uov any salt).Full k ((uov any salt).vin x)) salt
    S.gen.mass = 1 ∧ ∃ col, S.Inv col ∧
      Guardable ((S.mayo col).prog K (Pt := Pt) (In := In)) (S.alg Pt In) ((S.mayo col).slot K) Sum.inr some 2 uY (Mayo.sim K) 0 := by
  intro S
  obtain ⟨col, hc⟩ := inv_exists S
  have g : S.gen.mass = 1 := Ov.cond_mass ⟨_, _, uov_full any salt fun _ _ => 0⟩
  exact ⟨g, col, hc, guardable (uov_ok _ _) hs hY hc g fun k hk => (Ov.supp_cond hk :)⟩
end Frm.Oil
