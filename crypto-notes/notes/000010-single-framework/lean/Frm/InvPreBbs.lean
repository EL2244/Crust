import Frm.InvVer
import Frm.PreFloor
namespace Frm.Inv
open Skel Skel.Dist Comp Classical Lean.Grind
variable {Pt K G G₂ Gt In HX HY A C : Type} [Field K] [Mod K G] [Mod K G₂] [Mod K Gt]
  (u : List K) (g₂ : G₂) (pt : In → HX) (B : In → HY → G)

/-- BBS with presignatures: the exponent θ is public, and the state holds the mask ω and ω x. -/
noncomputable def bbsPre : Pre.Two (V K) (Pub Pt G₂ K) K In (G × K) HX HY where
  gen := (unif u).map fun x => (x, 0, 0, 0)
  pub k := .key (k.1 •• g₂)
  pre k := (unif u).bind fun e => (unif u).map fun ρ => (e, (ρ, ρ * k.1, e, 0))
  fin k e _ m := .ask (pt m) fun h => .ret ((k.1 + e)⁻¹ •• B m h, e)
/-- One request opens ω (x + θ) and ω P_m. -/
def bbsP : Prg Pt (Pub Pt G₂ K) In Nat (V K) (W K G) HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [.key _, .slot W _] => some W | _ => none
  next a p m vs := match p, vs with
    | [.key _, .slot _ e], [] => .ask (pt m) fun h => .ret (some fun v => form (e, 1, 0, 0) z4 (1, 0, 0, 0) (B m h) (v 0) (v (a + 1)))
    | _, _ => .ret none
  o0 := (0, 0, 0)
noncomputable def bbsSim (_ : Nat) (p : List (Pub Pt G₂ K)) (m : In) (o : G × K) : Prog HX HY (List (W K G)) := match p with
  | .key y :: _ => .ask (pt m) fun h => .coin (fakeInv u (y + o.2 •• g₂ = 0) (B m h) o.1) fun v => .ret [v]
  | _ => .ret []
/-- The verifier: e(A, pk + θ g₂) = e(P_m, g₂). -/
noncomputable def bbsPVf (E : Pairing K G G₂ Gt) : Pub Pt G₂ K → In → G × K → Prog HX HY Bool
  | .key y, m, o => .ask (pt m) fun h => .ret (decide (E.e o.1 (y + o.2 •• g₂) = E.e (B m h) g₂))
  | _, _, _ => .ret false
omit [Mod K G₂] in
theorem bbsP_shape : Pre.Shape (bbsP (Pt := Pt) (K := K) (G₂ := G₂) pt B) 1 where
  once := rfl
  groups _ := rfl
  depth a p m vs h := by
    match vs, h with
    | _ :: _, _ => simp only [bbsP]
  reads a p m vs := by
    simp only [bbsP]
    split
    · intro _ φ h v v' e; cases h; show form _ _ _ _ _ _ = form _ _ _ _ _ _; rw [e 0 (by simp), e (a + 1) (by simp)]
    · intro φ h; cases h
theorem bbsP_split (hu : All u) : Pre.Split (bbsPre (Pt := Pt) u g₂ pt B) (fun _ => unif u)
    fun k e => (unif u).map fun ρ => (ρ, ρ * k.1, e, 0) :=
  ⟨fun k G => by simp only [bbsPre, E_bind, E_map], fun _ _ _ => (E_map _ _ _).trans (mass_unif (List.ne_nil_of_mem (hu.mem 0)))⟩
theorem bbsP_avg (hu : All u) (hg : g₂ ≠ 0) (uY : List HY) : Pre.FinAvg (bbsP (Pt := Pt) pt B) (bbsPre u g₂ pt B) (fun _ => unif u)
    (fun k e => (unif u).map fun ρ => (ρ, ρ * k.1, e, 0)) .slot 1 uY (bbsSim u g₂ pt B) 0 := fun k e a W m τ _ _ => Close.of_eqv fun F => by
  simp only [Std.trace, bbsP, Std.hbind, bbsPre, HP.prog, Std.two, bbsSim, Prog.bind, List.nil_append, E_bind, E_map, E_ask, E_ret, E_coin,
    inv_val]
  rw [E_comm, E_const, mass_unif (List.ne_nil_of_mem (hu.mem 0)), Rat.one_mul]
  refine E_congr_supp fun r hr => ?_
  rw [E_lazy_some (Run.lazy_ext hr).1]
  exact inv_law hu (k.1 + e) (B m r.1) _ (zero_test hg k.1 e) fun v => F ([v], r.2)
/-- **BBS with a public exponent on any MPC layer**: a forgery is a forgery in the game with presignatures, up to δ. -/
theorem bbs_pre_engine (E : Pairing K G G₂ Gt) (hu : All u) (hg : g₂ ≠ 0) (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
    (Bx : BoxPar Pt (V K) (W K G)) (hc : Bx.cor = P.cor) (hB : Bx.Reads) {δ : Rat}
    {R : Res (BH Pt (Lab Nat In) (V K) (W K G)) (BB (Pub Pt G₂ K) (W K G)) A C} {σ}
    (h : Realizes δ R σ ((box Bx).on (Pre.preSrc (bbsPre u g₂ pt B) .slot n))) (T) :
    forge P true (bbsPVf g₂ pt B E) (scheme (bbsP pt B) P uY R) T ≤
      Pre.preEuf (bbsPre u g₂ pt B) (bbsPVf g₂ pt B E) uY (Pre.toPre (((((σ.left HX HY).right _ _).comp
        (simRun (bbsP pt B) P Bx _ _)).comp (Pre.simPre (bbsP pt B) P .slot n (bbsSim u g₂ pt B))).absorb T)) + δ := by
  have := Pre.engine_avg P Bx hc hB n hY Rat.le_refl (bbsP_shape pt B) (bbsP_split u g₂ pt B hu) (bbsP_avg u g₂ pt B hu hg uY) h
    (bbsPVf g₂ pt B E) T
  rwa [Rat.mul_zero, Rat.add_zero] at this
/-- The verifier is that of BBS, and its equation holds for (x + θ)⁻¹ P_m unless x + θ = 0. -/
theorem bbsP_vf (E : Pairing K G G₂ Gt) (hg : g₂ ≠ 0) (m : In) :
    (∀ y o, bbsPVf (Pt := Pt) g₂ pt B E (.key y) m o = bbsVf E g₂ pt B Pt (.key y) m o) ∧
      (∀ (S : List Pt) e o, bbsPVf g₂ pt B E (.slot S e) m o = .ret false) ∧
      ∀ (x e : K) h, x + e ≠ 0 → E.e ((x + e)⁻¹ •• B m h) (x •• g₂ + e •• g₂) = E.e (B m h) g₂ :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun x e h c => by rw [← Mod.add_smul]; exact (pair_own E g₂ hg _ _).2 (.inl c)⟩
/-- State by state, no simulator for this program has error below 1/2. -/
theorem bbsP_floor (hu : All u) (m : In) (y : HY) {uY : List HY} {sim} {ε : Rat}
    (h : Pre.FinSim (bbsP (Pt := Pt) pt B) (bbsPre u g₂ pt B) .slot 1 uY sim ε) : 1 / 2 ≤ ε := by
  have p : (0 : Rat) < (u.length : Rat)⁻¹ := Rat.inv_pos.2 (by exact_mod_cast List.length_pos_of_mem (hu.mem 0))
  have s : ∀ x, (unif u).Supp x := fun x => ⟨_, List.mem_map.2 ⟨x, hu.mem x, rfl⟩, p⟩
  have s' : ∀ {β : Type} (f : K → β) x, ((unif u).map f).Supp (f x) := fun f x =>
    ⟨_, List.mem_flatMap.2 ⟨(x, _), List.mem_map.2 ⟨x, hu.mem x, rfl⟩, List.mem_map.2 ⟨(f x, 1), List.mem_singleton.2 rfl, rfl⟩⟩,
      Rat.mul_pos p (show (0 : Rat) < 1 by decide)⟩
  have sp := fun ρ => (bbsP_split (Pt := Pt) u g₂ pt B hu).supp (k := (0, 0, 0, 0)) (s 1) (s' _ ρ)
  have t : ∀ ρ : K, Pre.ev [(pt m, y)] (Std.trace (bbsP (Pt := Pt) pt B) 0 [.key ((0 : K) •• g₂), .slot [] 1] m
      (Std.two (0, 0, 0, 0) (ρ, ρ * 0, 1, 0)) 1 []) = some [(ρ * (0 + 1), 0, ρ •• B m y)] := fun ρ => by
    simp only [Std.trace, bbsP, Std.hbind, Pre.ev, look, if_true, Option.bind, Std.two, List.nil_append, inv_val]
  exact Pre.FinSimOn.floor (V := fun _ _ => True) (fun k z g W m τ a b _ => h k z g W m τ a b) (g := 0) (s' _ 0) (s' _ 0) (sp 0) (sp 1)
    trivial trivial rfl (fun _ => rfl) (t 0) (t 1) fun e => by
      have : (0 : K) * (0 + 1) = 1 * (0 + 1) := congrArg (·.1) (List.head_eq_of_cons_eq e)
      grind
end Frm.Inv
