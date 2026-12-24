import Frm.InvAlg
namespace Frm.Inv
open Skel Skel.Dist Lean.Grind Classical
variable {K G G₂ In HX HY : Type} [Field K] [Mod K G] [Mod K G₂]
noncomputable def nz (u : List K) : List K := u.filter (· ≠ 0)
abbrev z4 : V K := (0, 0, 0, 0)
theorem supp_nz {u : List K} {k : K} (h : (unif (nz u)).Supp k) : k ≠ 0 := by
  obtain ⟨w, hw, -⟩ := h
  obtain ⟨x, hx, e⟩ := List.mem_map.1 hw
  cases e; simpa [nz] using (List.mem_filter.1 hx).2

section ecdsa
variable (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)
def sMap (h r : K) : V K → V K → W K G := form (0, h, r, 0) z4 z4 0
def sig (x k h : K) : K := k⁻¹ * (h + conv (k •• g) * x)
/-- R = k g opens after the message, then s. -/
noncomputable def ecdsaLate : Cls K G Unit In (V K) (W K G) HX HY where
  gen := unif (nz u)
  pk x := x •• g
  kval x := (x, 0, 0, 0)
  slot x := (unif (nz u)).map fun k => ((), (k, k⁻¹, k⁻¹ * x, 0))
  s0 := ()
  x0 := z4
  o0 := (0, 0, 0)
  pt := pt
  nx _ _ _ h vs := match vs with
    | [] => some (form z4 z4 (1, 0, 0, 0) g)
    | [v] => some (sMap (hs h) (conv v.2.2))
    | _ => none
  d := 2
  stop _ _ _ _ vs h := by match vs, h with | _ :: _ :: _, _ => rfl
theorem late_forms : Forms (ecdsaLate u g conv pt hs) := fun _ _ _ _ vs _ h => by
  match vs, h with
  | [], h => exact ⟨_, _, _, _, (Option.some.inj h).symm⟩
  | [_], h => exact ⟨_, _, _, _, (Option.some.inj h).symm⟩
theorem w_ext {a a' b b' : K} {c c' : G} (h1 : a = a') (h2 : b = b') (h3 : c = c') : ((a, b, c) : W K G) = (a', b', c') := by
  rw [h1, h2, h3]
theorem s_val (x k h r : K) (kv : V K) (k0 : K) : sMap (G := G) h r kv (k0, k⁻¹, k⁻¹ * x, 0) = (k⁻¹ * (h + r * x), 0, 0) :=
  w_ext (by unfold dot; grind) (by unfold dot; grind) (smul_zero' _)
theorem late_go (x k : K) (m h) : (ecdsaLate u g conv pt hs).go x ((), (k, k⁻¹, k⁻¹ * x, 0)) m h 2 [] =
    [(0, 0, k •• g), (sig g conv x k (hs h), 0, 0)] := by
  have : form (G := G) z4 z4 (1, 0, 0, 0) g (x, 0, 0, 0) (k, k⁻¹, k⁻¹ * x, 0) = (0, 0, k •• g) :=
    w_ext (by unfold dot; grind) (by unfold dot; grind) (congrArg (· •• g) (by unfold dot; grind))
  simp only [Cls.go, ecdsaLate, List.nil_append, this, s_val, sig]
theorem late_law (x : K) (m h) (F) : (((ecdsaLate u g conv pt hs).slot x).map fun e =>
    (ecdsaLate u g conv pt hs).go x e m h (ecdsaLate u g conv pt hs).d []).E F =
      (unif (nz u)).E fun k => F [(0, 0, k •• g), (sig g conv x k (hs h), 0, 0)] :=
  (E_map _ _ _).trans ((E_map (fun k : K => ((), (k, k⁻¹, k⁻¹ * x, (0 : K)))) (unif (nz u)) _).trans
    (E_congr _ fun k => congrArg F (late_go u g conv pt hs x k m h)))

/-- The signer of ECDSA with output (r, s) and no retry at r = 0 or s = 0. R is recovered as the verifier does. -/
noncomputable def ecdsa : Plain (ecdsaLate u g conv pt hs) (K × K) where
  ev x _ h := (unif (nz u)).map fun k => (conv (k •• g), sig g conv x k (hs h))
  fake y _ h o := .pure [(0, 0, o.2⁻¹ •• (hs h •• g + o.1 •• y)), (o.2, 0, 0)]
theorem ecdsa_hides {β : Rat} (hβ : ∀ x, x ≠ 0 → ∀ h, (unif (nz u)).Pr (fun k => decide (sig g conv x k (hs h) = 0)) ≤ β) :
    (ecdsa u g conv pt hs).Hides β := fun x hx m h => by
  refine ((close_bad (unif (nz u)) (fun k => [((0 : K), (0 : K), k •• g), (sig g conv x k (hs h), 0, 0)])
    (fun k => [(0, 0, (sig g conv x k (hs h))⁻¹ •• (hs h •• g + conv (k •• g) •• x •• g)), (sig g conv x k (hs h), 0, 0)])
    (fun k => decide (sig g conv x k (hs h) = 0)) fun k hk c => ?_).mono (hβ x (supp_nz hx) h)).congr (fun F => ?_) fun F => ?_
  · have k0 := supp_nz hk
    have c : sig g conv x k (hs h) ≠ 0 := by simpa using c
    rw [← Mod.mul_smul, ← Mod.add_smul, ← Mod.mul_smul]
    have : (sig g conv x k (hs h))⁻¹ * (hs h + conv (k •• g) * x) = k := by
      unfold sig at c ⊢; generalize hs h + conv (k •• g) * x = w at c ⊢
      have : w ≠ 0 := fun z => c (by rw [z]; grind)
      grind
    rw [this]
  · rw [late_law, E_map]
  · simp only [ecdsa, ecdsaLate, E_map, E_bind, E_pure]
end ecdsa

section bbs
variable (u : List K) (g₂ : G₂) (pt : In → HX)
noncomputable def bbsCls (B : In → HY → K → G) : Cls K G₂ Unit In (V K) (W K G) HX HY where
  gen := unif u
  pk x := x •• g₂
  kval x := (x, 0, 0, 0)
  slot x := (unif u).bind fun e => (unif u).bind fun s => (unif u).map fun ρ => ((), (ρ, ρ * x, e, s))
  s0 := ()
  x0 := z4
  o0 := (0, 0, 0)
  pt := pt
  nx _ _ m h vs := match vs with
    | [] => some (form (0, 0, 1, 0) (0, 0, 0, 1) z4 0)
    | [v] => some (form (v.1, 1, 0, 0) z4 (1, 0, 0, 0) (B m h v.2.1))
    | _ => none
  d := 2
  stop _ _ _ _ vs h := by match vs, h with | _ :: _ :: _, _ => rfl
/-- The signer of BBS+: A = (x + e)⁻¹ B, with e and s uniform. BBS is the case in which B does not read s. -/
noncomputable def bbs (B : In → HY → K → G) : Plain (bbsCls u g₂ pt B) (G × K × K) where
  ev x m h := (unif u).bind fun e => (unif u).map fun s => ((x + e)⁻¹ •• B m h s, e, s)
  fake y m h o := (fakeInv u (y + o.2.1 •• g₂ = 0) (B m h o.2.2) o.1).map fun v => [(o.2.1, o.2.2, 0), v]
theorem zero_test {g₂ : G₂} (hg : g₂ ≠ 0) (x e : K) : x •• g₂ + e •• g₂ = 0 ↔ x + e = 0 := by
  rw [← Mod.add_smul]; exact ⟨free hg, fun h => by rw [h, Mod.zero_smul]⟩
theorem inv_val (B : G) (x e s ρ : K) (kv : V K) :
    form (e, 1, 0, 0) z4 (1, 0, 0, 0) B kv (ρ, ρ * x, e, s) = (ρ * (x + e), 0, ρ •• B) :=
  w_ext (by unfold dot; grind) (by unfold dot; grind) (congrArg (· •• B) (by unfold dot; grind))
theorem bbs_hides (hu : All u) (hg : g₂ ≠ 0) (B : In → HY → K → G) : (bbs u g₂ pt B).Hides 0 := fun x _ m h => Close.of_eqv fun F => by
  simp only [bbs, bbsCls, E_map, E_bind]
  refine E_congr _ fun e => E_congr _ fun s => ?_
  rw [← inv_law hu (x + e) (B m h s) _ (zero_test hg x e) fun v => F [(e, s, 0), v]]
  refine E_congr _ fun ρ => congrArg F ?_
  have : form (G := G) (0, 0, 1, 0) (0, 0, 0, 1) z4 0 (x, 0, 0, 0) (ρ, ρ * x, e, s) = (e, s, 0) :=
    w_ext (by unfold dot; grind) (by unfold dot; grind) (smul_zero' _)
  simp only [Cls.go, List.nil_append, this, inv_val]
theorem bbs_forms (B : In → HY → K → G) : Forms (bbsCls u g₂ pt B) := fun _ _ _ _ vs _ h => by
  match vs, h with
  | [], h => exact ⟨_, _, _, _, (Option.some.inj h).symm⟩
  | [_], h => exact ⟨_, _, _, _, (Option.some.inj h).symm⟩

noncomputable def bbCls (g : G) (sc : In → HY → K) : Cls K G₂ Unit In (V K) (W K G) HX HY where
  gen := unif u
  pk x := x •• g₂
  kval x := (x, 0, 0, 0)
  slot x := (unif u).map fun ρ => ((), (ρ, ρ * x, 0, 0))
  s0 := ()
  x0 := z4
  o0 := (0, 0, 0)
  pt := pt
  nx _ _ m h vs := match vs with | [] => some (form (sc m h, 1, 0, 0) z4 (1, 0, 0, 0) g) | _ => none
  d := 1
  stop _ _ _ _ vs h := by match vs, h with | _ :: _, _ => rfl
noncomputable def bb (g : G) (sc : In → HY → K) : Plain (bbCls u g₂ pt g sc) G where
  ev x m h := .pure ((x + sc m h)⁻¹ •• g)
  fake y m h o := (fakeInv u (y + sc m h •• g₂ = 0) g o).map fun v => [v]
theorem bb_hides (hu : All u) (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) : (bb u g₂ pt g sc).Hides 0 :=
  fun x _ m h => Close.of_eqv fun F => by
  simp only [bb, bbCls, E_map, E_bind, E_pure]
  rw [← inv_law hu (x + sc m h) g _ (zero_test hg x _) fun v => F [v]]
  refine E_congr _ fun ρ => congrArg F ?_
  have : form (sc m h, 1, 0, 0) z4 (1, 0, 0, 0) g (x, 0, 0, 0) (ρ, ρ * x, 0, 0) = (ρ * (x + sc m h), 0, ρ •• g) :=
    w_ext (by unfold dot; grind) (by unfold dot; grind) (congrArg (· •• g) (by unfold dot; grind))
  simp only [Cls.go, this]
theorem bb_forms (g : G) (sc : In → HY → K) : Forms (bbCls u g₂ pt g sc) := fun _ _ _ _ vs _ h => by
  match vs, h with | [], h => exact ⟨_, _, _, _, (Option.some.inj h).symm⟩
end bbs
end Frm.Inv
