import Sponge.FullLowDef
import Sponge.LowSwap
/-! The code of the lowering stays when kem_sha asks oracles. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open KCode.Ora (asks asking)

/-- Every call of a procedure named kem_sha is a call of KCode.kem_sha. -/
def _root_.Threshold.Lang.Stmt.Shas : Stmt → Prop
  | .seq a b | .ite _ a b => a.Shas ∧ b.Shas
  | .for _ _ _ b => b.Shas
  | .call g b res .. => (g.name = "kem_sha" → (⟨g, b, res⟩ : Proc) = KCode.kem_sha) ∧ b.Shas
  | _ => True
theorem shas_of {S : Source} (hS : S.Ok) (look : S.L.lookup ks = some KCode.kem_sha) :
    ∀ {c : Stmt}, (∀ q ∈ c.direct, S.L.lookup (key q.head.name) = some q) → c.Shas := by
  intro c h
  induction c with
  | seq a b iha ihb => exact ⟨iha fun q m => h q (List.mem_append_left _ m), ihb fun q m => h q (List.mem_append_right _ m)⟩
  | ite c a b iha ihb => exact ⟨iha fun q m => h q (List.mem_append_left _ m), ihb fun q m => h q (List.mem_append_right _ m)⟩
  | «for» i lo hi b ih => exact ih h
  | call g b res x args arrs ih =>
    have e := h ⟨g, b, res⟩ List.mem_cons_self
    refine ⟨fun k => ?_, ih fun q m => (hS.calls _ (List.mem_append_right _ (mem_of_lookup e)) q m).2⟩
    have z : key g.name = ks := by rw [k]; rfl
    exact Option.some.inj ((show S.L.lookup ks = some _ from z ▸ e).symm.trans look)
  | _ => trivial
theorem sha_name : KCode.Ora.kem_sha.head.name = "kem_sha" := rfl
theorem sha_nargs : KCode.Ora.kem_sha.head.nargs = KCode.kem_sha.head.nargs := rfl
theorem sha_vars : KCode.Ora.kem_sha.head.vars = KCode.kem_sha.head.vars := rfl
theorem sha_params : KCode.Ora.kem_sha.head.params = KCode.kem_sha.head.params := rfl
theorem sha_loops : loops KCode.Ora.kem_sha.body = true := by decide +kernel
theorem old_loops : loops KCode.kem_sha.body = true := by decide +kernel
theorem sha_wf : KCode.Ora.kem_sha.head.wf.isOk = true ∧
    (KCode.Ora.kem_sha.body.wf KCode.Ora.kem_sha.head false [] (List.range KCode.Ora.kem_sha.head.nargs)).isOk = true := by decide +kernel
theorem ok_of {α : Type} {x : Chk α} (h : x.isOk = true) : ∃ a, x = .ok a := by
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | error e => cases h
theorem asking_other {p : Proc} (h : p.head.name ≠ "kem_sha") : asking p = ⟨p.head, asks p.body, p.res⟩ := by rw [asking, if_neg h]
theorem asking_sha {p : Proc} (h : p.head.name = "kem_sha") : asking p = KCode.Ora.kem_sha := by rw [asking, if_pos h]

theorem loops_asks {c : Stmt} (h : c.Shas) : loops (asks c) = loops c := by
  induction c with
  | seq a b iha ihb => simp only [asks, loops, iha h.1, ihb h.2]
  | ite c a b iha ihb => simp only [asks, loops, iha h.1, ihb h.2]
  | call g b res x args arrs ih =>
    rw [asks]
    split
    · rename_i e
      have : b = KCode.kem_sha.body := congrArg (·.body) (h.1 e)
      simp only [loops, this, old_loops, sha_loops, Bool.or_true]
    · simp only [loops, ih h.2]
  | _ => rfl
theorem scalars_asks (c : Stmt) : scalars (asks c) = scalars c := by
  induction c with
  | seq a b iha ihb => simp only [asks, scalars, iha, ihb]
  | ite c a b iha ihb => simp only [asks, scalars, iha, ihb]
  | «for» i lo hi b ih => simp only [asks, scalars, ih]
  | call g b res x args arrs ih => rw [asks]; split <;> rfl
  | _ => rfl
theorem exprs_asks (c : Stmt) : (asks c).exprs = c.exprs := by
  induction c with
  | seq a b iha ihb => simp only [asks, Stmt.exprs, iha, ihb]
  | ite c a b iha ihb => simp only [asks, Stmt.exprs, iha, ihb]
  | «for» i lo hi b ih => simp only [asks, Stmt.exprs, ih]
  | call g b res x args arrs ih => rw [asks]; split <;> rfl
  | _ => rfl
theorem hashes_asks (c : Stmt) : (asks c).hashes = c.hashes := by
  induction c with
  | seq a b iha ihb => simp only [asks, Stmt.hashes, iha, ihb]
  | ite c a b iha ihb => simp only [asks, Stmt.hashes, iha, ihb]
  | «for» i lo hi b ih => simp only [asks, Stmt.hashes, ih]
  | call g b res x args arrs ih => rw [asks]; split <;> rfl
  | _ => rfl
theorem direct_asks {c : Stmt} (h : c.Shas) : (asks c).direct = c.direct.map asking := by
  induction c with
  | seq a b iha ihb => simp only [asks, Stmt.direct, iha h.1, ihb h.2, List.map_append]
  | ite c a b iha ihb => simp only [asks, Stmt.direct, iha h.1, ihb h.2, List.map_append]
  | «for» i lo hi b ih => simp only [asks, Stmt.direct, ih h]
  | call g b res x args arrs ih =>
    rw [asks]
    split
    · rename_i e
      have : res = .lit 0 := congrArg (·.res) (h.1 e)
      rw [Stmt.direct, Stmt.direct, List.map_singleton, asking_sha (p := ⟨g, b, res⟩) e, this]; rfl
    · rename_i e
      rw [Stmt.direct, Stmt.direct, List.map_singleton, asking_other (p := ⟨g, b, res⟩) e]
  | _ => rfl
theorem asks_wf (c : Stmt) : ∀ {h top ix sc sc'}, c.Shas → c.wf h top ix sc = .ok sc' → (asks c).wf h top ix sc = .ok sc' := by
  induction c with
  | seq a b iha ihb =>
    intro h top ix sc sc' n e
    obtain ⟨u, e1, e2⟩ := bind_ok.1 e
    exact bind_ok.2 ⟨u, iha n.1 e1, ihb n.2 e2⟩
  | ite c a b iha ihb =>
    intro h top ix sc sc' n e
    simp only [Stmt.wf, asks, bind_ok] at e ⊢
    obtain ⟨u, e0, v, e1, w, e2, e3⟩ := e
    exact ⟨u, e0, v, iha n.1 e1, w, ihb n.2 e2, e3⟩
  | «for» i lo hi b ih =>
    intro h top ix sc sc' n e
    simp only [Stmt.wf, asks, bind_ok] at e ⊢
    obtain ⟨u, e0, v, e1, w, e2, z, e3, e4⟩ := e
    exact ⟨u, e0, v, e1, w, e2, z, ih n e3, e4⟩
  | call g b res x args arrs ih =>
    intro h top ix sc sc' n e
    rw [Stmt.wf.eq_def] at e
    dsimp only at e
    obtain ⟨u, e0, e⟩ := bind_ok.1 e
    obtain ⟨v, e1, e⟩ := bind_ok.1 e
    obtain ⟨w, e2, e⟩ := bind_ok.1 e
    rw [asks]
    split <;> rename_i k <;> rw [Stmt.wf.eq_def] <;> dsimp only
    · have z := n.1 k
      have z1 : g = KCode.kem_sha.head := congrArg (·.head) z
      have z2 : res = .lit 0 := congrArg (·.res) z
      subst z1 z2
      obtain ⟨u', a⟩ := ok_of sha_wf.1
      obtain ⟨v', a'⟩ := ok_of sha_wf.2
      refine bind_ok.2 ⟨u', a, bind_ok.2 ⟨v', a', bind_ok.2 ⟨(), need_ok.2 (by decide), ?_⟩⟩⟩
      rw [sha_nargs, sha_vars, sha_params, sha_name]
      exact e
    · exact bind_ok.2 ⟨u, e0, bind_ok.2 ⟨v, ih n.2 e1, bind_ok.2 ⟨w, e2, e⟩⟩⟩
  | _ => exact fun _ e => e

section
variable {C C' : Cfg} (hC : C.both = C'.both ∧ C.tab = C'.tab)
include hC
theorem lowE_5 : lowE C = lowE C' := by
  funext x ix e
  induction e generalizing ix with
  | get a i ih => funext n; simp only [lowE, ih, hC.1]
  | tab T i ih => funext n; simp only [lowE, ih, hC.1, hC.2]
  | bin op w a b iha ihb => funext n; simp only [lowE, iha, ihb]
  | sel c a b ihc iha ihb => funext n; simp only [lowE, ihc, iha, ihb]
  | low w e ih => funext n; simp only [lowE, ih]
  | fit w e ih => funext n; simp only [lowE, ih]
  | _ => rfl
theorem lowS_5 : lowS C = lowS C' := by funext x y n; simp only [lowS, lowE_5 hC, hC.1]
theorem lowT_5 : lowT C = lowT C' := by funext x c n; unfold lowT; simp only [lowE_5 hC]
theorem lowArgs_5 : lowArgs C = lowArgs C' := by
  funext x es vs
  induction es generalizing vs with
  | nil => rfl
  | cons e es ih => cases vs with
    | nil => rfl
    | cons v vs => funext n; simp only [lowArgs, ih, lowE_5 hC]
theorem lowArrs_5 : lowArrs C = lowArrs C' := by
  funext x es vs
  induction es generalizing vs with
  | nil => cases vs <;> rfl
  | cons e es ih => cases vs with
    | nil => rfl
    | cons v vs => funext n; simp only [lowArrs, ih, lowS_5 hC]
theorem code_asks {c : Stmt} (h : c.Shas) : ∀ x n, (lowC C (asks c) x n).map (·.1) = (lowC C' c x n).map (·.1) := by
  induction c with
  | seq a b iha ihb =>
    intro x n
    simp only [asks, lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
    exact map_bind_eq (iha h.1 x n) fun _ _ _ => map_bind_eq (ihb h.2 x n) fun _ _ _ => rfl
  | ite c a b iha ihb =>
    intro x n
    simp only [asks, lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def, lowT_5 hC]
    exact map_bind_eq (iha h.1 x n) fun _ _ _ => map_bind_eq (ihb h.2 x n) fun _ _ _ => rfl
  | «for» i lo hi b ih =>
    intro x n
    simp only [asks, lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def, lowE_5 hC]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => map_bind_eq (ih h x _) fun _ _ _ => rfl))
  | call g b res dst args arrs ih =>
    intro x n
    rw [asks]
    split
    · rename_i k
      have z := h.1 k
      have z1 : g = KCode.kem_sha.head := congrArg (·.head) z
      have z2 : res = .lit 0 := congrArg (·.res) z
      have z3 : b = KCode.kem_sha.body := congrArg (·.body) z
      have i1 : inline KCode.Ora.kem_sha.head KCode.Ora.kem_sha.body = false := by simp [inline, sha_loops]
      have i2 : inline g b = false := by simp [inline, z3, old_loops]
      have w : (Expr.lit 0).width KCode.Ora.kem_sha.head = (Expr.lit 0).width g := rfl
      have a1 := z1 ▸ sha_nargs
      have a2 := z1 ▸ sha_vars
      have a3 := z1 ▸ sha_params
      have a4 : KCode.Ora.kem_sha.head.name = g.name := k.symm
      subst z2
      simp only [lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def, i1, i2, w, a1, a2, a3, a4, lowArgs_5 hC, lowArrs_5 hC,
        Bool.false_eq_true, if_false]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
      cases dst <;> simp only [Option.map_bind, Function.comp_def] <;> rfl
    · have i : inline g (asks b) = inline g b := by rw [inline, inline, loops_asks h.2]
      simp only [lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def, i, lowE_5 hC, lowArgs_5 hC, lowArrs_5 hC]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
      split
      · simp only [Option.map_bind, Function.comp_def]
        exact map_bind_eq (ih h.2 _ _) fun _ _ _ => congrArg _ (funext fun _ => by
          cases dst <;> simp only [Option.map_bind, Function.comp_def] <;> rfl)
      · cases dst <;> simp only [Option.map_bind, Function.comp_def] <;> rfl
  | _ => intro x n; simp only [asks, lowC, lowE_5 hC, lowS_5 hC, lowArrs_5 hC, hC.1]
end

variable {D : Data} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))}
theorem frame_asks {top h c y} (e : frameOf (D.cfg vec) top h c = some y) : frameOf (D.cfg5 vec) top h (asks c) = some y := by
  unfold frameOf at e ⊢
  obtain ⟨g, a, b⟩ := Option.bind_eq_some_iff.1 e
  refine Option.bind_eq_some_iff.2 ⟨g, ?_, by rw [scalars_asks]; exact b⟩
  show List.lookup _ (D.gap ++ _) = _
  rw [List.lookup_append, show D.gap.lookup (key h.name) = some g from a]; rfl
theorem lowFn_asks {top} {p : Proc} (h : p.body.Shas) {q f} (e : lowFn (D.cfg vec) top p = some (q, f)) :
    ∃ f', lowFn (D.cfg5 vec) top ⟨p.head, asks p.body, p.res⟩ = some (q, f') := by
  have hC : (D.cfg5 vec).both = (D.cfg vec).both ∧ (D.cfg5 vec).tab = (D.cfg vec).tab := ⟨rfl, rfl⟩
  simp only [lowFn, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨⟨x, n, ps⟩, a, ⟨b, g⟩, a', r, a'', z⟩ := e
  have k := code_asks hC h x n
  rw [show lowC (D.cfg vec) p.body x n = some (b, g) from a'] at k
  obtain ⟨⟨b', g'⟩, k1, k2⟩ := Option.map_eq_some_iff.1 k
  cases k2
  cases z
  exact ⟨g', _, frame_asks a, _, k1, r, by rw [lowE_5 hC]; exact a'', rfl⟩
end Small
