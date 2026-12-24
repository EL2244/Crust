import Frm.KeyEcdsa
namespace Frm.Key.Ecdsa
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Inv
variable {Pt K G In HX HY : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)

/-- **Transfer.** A signature for the hash value h under the tweak w is one for h' under w + (h − h') / r. -/
theorem transfer {y : G} {w h : K} {σ : K × K} (v : EcdsaOk g conv (y + w •• g) h σ) (h' : K)
    (n : y + (w + (h - h') / σ.1) •• g ≠ 0) : EcdsaOk g conv (y + (w + (h - h') / σ.1) •• g) h' σ := by
  have e : point g (y + (w + (h - h') / σ.1) •• g) h' σ = point g (y + w •• g) h σ := by
    have r := v.2.1
    have k : ∀ a b : K, a •• g + σ.1 •• (y + b •• g) = σ.1 •• y + (a + σ.1 * b) •• g := fun a b => by
      rw [Mod.smul_add, ← Mod.mul_smul, Mod.add_smul, ← Mod.add_assoc (K := K), Mod.add_comm (K := K) (a •• g), Mod.add_assoc (K := K)]
    unfold point; rw [k, k, show h' + σ.1 * (w + (h - h') / σ.1) = h + σ.1 * w by grind]
  unfold EcdsaOk at v ⊢; rw [point_eq] at v ⊢
  exact ⟨n, v.2.1, v.2.2.1, e ▸ v.2.2.2.1, e ▸ v.2.2.2.2⟩

/-- The verifier under the derived key. -/
noncomputable def vfT (p : PK Pt G) (m : K × In) : Option (K × K) → Prog HX HY Bool
  | some σ => ecdsaVf g conv pt hs ((tweak g).dp m.1 p) m.2 σ
  | none => .ret false
/-- One signature on m under the tweak 0, given out for m' under the tweak (H(m) − H(m')) / r. -/
def mover (m m' : In) (_ : PK Pt G) : Prog (HX ⊕ (K × In)) (HY ⊕ Option (K × K)) ((K × In) × Option (K × K)) :=
  (inL (call (pt m))).bind fun h => (inL (call (pt m'))).bind fun h' => (inR (call (0, m))).map fun o =>
    ((0 + (hs h - hs h') / (o.getD (0, 0)).1, m'), o)

theorem le_E {α : Type} {d : Dist α} (hm : d.mass = 1) {c : Rat} {f : α → Rat} (h : ∀ x, d.Supp x → c ≤ f x) : c ≤ d.E f := by
  have := E_mono_supp (d := d) (f := fun _ => c) h
  rwa [E_const, hm, Rat.one_mul] at this
theorem nz_mass (hu : Inv.All u) : (unif (nz u)).mass = 1 := mass_unif (List.ne_nil_of_mem (a := 1)
  (List.mem_filter.2 ⟨hu.mem _, by simpa using (Field.zero_ne_one (α := K)).symm⟩))
variable {t : Nat} (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t)
include ht
theorem rare_r (c : K) : (unif (nz u)).Pr (fun k => decide (conv (k •• g) = c)) ≤ Inv.slotErr u t := by
  refine Rat.le_trans (E_mono_supp fun k hk => ?_) (rare_zero u g conv ht (Field.zero_ne_one (α := K)).symm (-c))
  by_cases e : conv (k •• g) = c
  · have : sig g conv 1 k (-c) = 0 := by unfold sig; rw [e]; grind
    simp [e, this]
  · simp [e, ind_nonneg]
/-- r and s are not 0, except with probability 2 t / (p − 1). -/
theorem mostly (hu : Inv.All u) {x : K} (hx : x ≠ 0) (h : K) {f : K → Rat} (f0 : ∀ k, 0 ≤ f k)
    (hf : ∀ k, k ≠ 0 → conv (k •• g) ≠ 0 → sig g conv x k h ≠ 0 → 1 ≤ f k) : 1 - 2 * Inv.slotErr u t ≤ (unif (nz u)).E f := by
  have a := rare_r u g conv ht 0
  have d := rare_zero u g conv ht hx h
  have e := le_E (nz_mass u hu) (c := 1) (f := fun k => f k + ind (decide (conv (k •• g) = 0)) + ind (decide (sig g conv x k h = 0)))
    fun k hk => by
    have := f0 k
    have := ind_nonneg (decide (conv (k •• g) = 0)); have := ind_nonneg (decide (sig g conv x k h = 0))
    by_cases p : conv (k •• g) = 0
    · rw [decide_eq_true p, ind_true] at *; grind
    by_cases r : sig g conv x k h = 0
    · rw [decide_eq_true r, ind_true] at *; grind
    have := hf k (supp_nz hk) p r; grind
  rw [E_add, E_add] at e
  unfold Pr Inv.slotErr at *; grind
theorem mostly' (hu : Inv.All u) {x : K} (hx : x ≠ 0) (h c : K) {f : K → Rat} (f0 : ∀ k, 0 ≤ f k)
    (hf : ∀ k, k ≠ 0 → conv (k •• g) ≠ 0 → sig g conv x k h ≠ 0 → conv (k •• g) ≠ c → f k = 1) :
    1 - 3 * Inv.slotErr u t ≤ (unif (nz u)).E f := by
  have b := rare_r u g conv ht c
  have e := mostly u g conv ht hu hx h (f := fun k => f k + ind (decide (conv (k •• g) = c)))
    (fun k => Rat.add_nonneg (f0 k) (ind_nonneg _)) fun k k0 p r => by
      have := f0 k
      by_cases q : conv (k •• g) = c
      · rw [decide_eq_true q, ind_true]; grind
      · rw [hf k k0 p r q, decide_eq_false q, ind_false]; grind
  rw [E_add] at e
  unfold Pr at b; grind

/-- **With free tweaks the related-key game of ECDSA is won** with one call of the signer, for any two distinct messages. -/
theorem related_won (hu : Inv.All u) (hg : g ≠ 0) {uY : List HY} (hY : uY ≠ []) {m m' : In} (hm : m ≠ m') :
    1 - 3 * Inv.slotErr u t ≤ cma ((tweak g).alg K (alg (Pt := Pt) u g conv pt hs)) (vfT g conv pt hs) uY (mover pt hs m m') := by
  rw [cma_eq]
  refine Rat.le_trans (le_E (nz_mass u hu) fun x hx => ?_) (le_of_eq' (E_map _ _ _).symm)
  have hx := supp_nz hx
  have z : x •• g + (0 : K) •• g = x •• g := by rw [Mod.zero_smul, add_zero K]
  have ok : (tweak (Pt := Pt) g).ok (0 : K) (.key (x •• g)) = true := _root_.decide_eq_true (by rw [z]; exact fun e => hx (free hg e))
  simp only [mover, E_run_bind, run_inL_sig, E_call, E_run_map]
  refine le_E (Std.lazy_mass hY _ _) fun r hr => le_E (Std.lazy_mass hY _ _) fun r' hr' => ?_
  have l := (Run.lazy_ext hr').2 _ _ (Run.lazy_ext hr).1
  have l' := (Run.lazy_ext hr').1
  have k0 : (key x + key (0 : K)).1 = x := show x + 0 = x by grind
  simp only [inR, call, E_ask, E_wrap, signer, Tweak.alg, alg, E_run_map, E_ret, show (key x).1 = x from rfl, if_pos ok, E_lazy_some l,
    E_coin, show (tweak (Pt := Pt) g).τ (0 : K) = key 0 from rfl, k0, Option.getD_some]
  refine mostly' u g conv ht hu hx (hs r.1) ((hs r'.1 - hs r.1) / x) (fun k => ?_) fun k k0 a b c => ?_
  · split
    · exact Rat.le_refl
    · exact E_nonneg _ fun _ => ind_nonneg _
  · rw [if_neg fun e => hm (congrArg Prod.snd (List.mem_singleton.1 e)).symm]
    simp only [vfT, ecdsaVf, tweak, E_ask, E_lazy_some l', E_ret]
    refine congrArg ind (_root_.decide_eq_true (transfer g conv (z.symm ▸ (ecdsa_correct g conv hg _ _ k0).2 ⟨hx, a, b⟩) _ fun e => c ?_))
    rw [← Mod.add_smul] at e
    have := free hg e
    dsimp only at this
    generalize conv (k •• g) = ρ at *; grind

end Frm.Key.Ecdsa

namespace Frm.Key.Ecdsa
open Lean.Grind Frm.Std Frm.Inv
variable {Pt K G In HX HY J : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)

/-- The source of a pool, but with slots (k, k⁻¹, k⁻¹ x) for the key j0. -/
noncomputable def tied (js : List J) (j0 : J) (n : Nat) :=
  stdSrc (many (alg (Pt := Pt) u g conv pt hs) z4 js).gen (many (alg (Pt := Pt) u g conv pt hs) z4 js).pub
    (fun k => (slot u (k j0)).map fun x _ => x) (fun (W : List Pt) _ => Inv.mkSlot W) n

end Frm.Key.Ecdsa
