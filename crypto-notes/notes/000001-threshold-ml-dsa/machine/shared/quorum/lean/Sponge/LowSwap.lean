import Sponge.PermDef
/-! Code and leakage of the lowering, after the table has taken the place of the body of keccak_f. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {π : Sponge.St → Sponge.St} {β : Stmt}

/-- Every call of a procedure named keccak_f is a call of Kp.keccak_f. -/
def _root_.Threshold.Lang.Stmt.Proper : Stmt → Prop
  | .seq a b | .ite _ a b => a.Proper ∧ b.Proper
  | .for _ _ _ b => b.Proper
  | .call g b res .. => (g.name = "keccak_f" → (⟨g, b, res⟩ : Proc) = Kp.keccak_f) ∧ b.Proper
  | _ => True
theorem kf_name : Kp.keccak_f.head.name = "keccak_f" := rfl
theorem kf_on : Kp.keccak_f.on π = ⟨Kp.keccak_f.head, table π, Kp.keccak_f.res⟩ := by rw [Proc.on, Proc.with, if_pos kf_name]
theorem on_other {p : Proc} (h : p.head.name ≠ "keccak_f") : p.with β = ⟨p.head, withBody β p.body, p.res⟩ := by rw [Proc.with, if_neg h]
theorem kf_loops : loops Kp.keccak_f.body = true := by decide +kernel
theorem table_loops : loops (table π) = true := rfl
theorem loops_with (hβ : loops β = true) {c : Stmt} (h : c.Proper) : loops (withBody β c) = loops c := by
  induction c with
  | seq a b iha ihb => simp only [Stmt.on, withBody, loops, iha h.1, ihb h.2]
  | ite c a b iha ihb => simp only [Stmt.on, withBody, loops, iha h.1, ihb h.2]
  | call g b res x args arrs ih =>
    simp only [Stmt.on, withBody, loops]
    split
    · rename_i e
      have : b = Kp.keccak_f.body := congrArg (·.body) (h.1 e)
      rw [this, kf_loops, hβ]
    · rw [ih h.2]
  | _ => rfl
theorem inline_on (hβ : loops β = true) {g b res} (h : (g.name = "keccak_f" → (⟨g, b, res⟩ : Proc) = Kp.keccak_f) ∧ b.Proper) :
    inline g (if g.name = "keccak_f" then β else withBody β b) = inline g b := by
  have := loops_with hβ (c := .call g b res none [] []) h
  simp only [Stmt.on, withBody, loops] at this
  unfold inline
  cases e : g.locals.isEmpty
  · rfl
  · simp only [e, Bool.not_true, Bool.false_or] at this; rw [this]
theorem scalars_on (c : Stmt) : scalars (withBody β c) = scalars c := by
  induction c with
  | seq a b iha ihb => simp only [Stmt.on, withBody, scalars, iha, ihb]
  | ite c a b iha ihb => simp only [Stmt.on, withBody, scalars, iha, ihb]
  | «for» i lo hi b ih => simp only [Stmt.on, withBody, scalars, ih]
  | _ => rfl
theorem direct_on (c : Stmt) : (c.on π).direct = c.direct.map (·.on π) := by
  induction c with
  | seq a b iha ihb => simp only [Stmt.on, withBody, Stmt.direct, iha, ihb, List.map_append]
  | ite c a b iha ihb => simp only [Stmt.on, withBody, Stmt.direct, iha, ihb, List.map_append]
  | «for» i lo hi b ih => simp only [Stmt.on, withBody, Stmt.direct, ih]
  | _ => rfl
theorem exprs_on (c : Stmt) : (c.on π).exprs = c.exprs := by
  induction c with
  | seq a b iha ihb => simp only [Stmt.on, withBody, Stmt.exprs, iha, ihb]
  | ite c a b iha ihb => simp only [Stmt.on, withBody, Stmt.exprs, iha, ihb]
  | «for» i lo hi b ih => simp only [Stmt.on, withBody, Stmt.exprs, ih]
  | _ => rfl
theorem hashes_on (c : Stmt) : (c.on π).hashes = c.hashes := by
  induction c with
  | seq a b iha ihb => simp only [Stmt.on, withBody, Stmt.hashes, iha, ihb]
  | ite c a b iha ihb => simp only [Stmt.on, withBody, Stmt.hashes, iha, ihb]
  | «for» i lo hi b ih => simp only [Stmt.on, withBody, Stmt.hashes, ih]
  | _ => rfl
theorem speaks_on (c : Stmt) : (c.on π).speaks = c.speaks := by
  induction c with
  | seq a b iha ihb => simp only [Stmt.on, withBody, Stmt.speaks, iha, ihb]
  | ite c a b iha ihb => simp only [Stmt.on, withBody, Stmt.speaks, iha, ihb]
  | «for» i lo hi b ih => simp only [Stmt.on, withBody, Stmt.speaks, ih]
  | _ => rfl

/-- The two agree but for vec. -/
def Alike (C C' : Cfg) : Prop := C.both = C'.both ∧ C.tab = C'.tab ∧ C.gap = C'.gap
section
variable {C C' : Cfg} (hC : Alike C C')
include hC
theorem lowE_vec : lowE C = lowE C' := by
  funext x ix e
  induction e generalizing ix with
  | get a i ih => funext n; simp only [lowE, ih, hC.1]
  | tab T i ih => funext n; simp only [lowE, ih, hC.1, hC.2.1]
  | bin op w a b iha ihb => funext n; simp only [lowE, iha, ihb]
  | sel c a b ihc iha ihb => funext n; simp only [lowE, ihc, iha, ihb]
  | low w e ih => funext n; simp only [lowE, ih]
  | fit w e ih => funext n; simp only [lowE, ih]
  | _ => rfl
theorem lowS_vec : lowS C = lowS C' := by funext x y n; simp only [lowS, lowE_vec hC, hC.1]
theorem lowT_vec : lowT C = lowT C' := by funext x c n; unfold lowT; simp only [lowE_vec hC]
theorem lowArgs_vec : lowArgs C = lowArgs C' := by
  funext x es vs
  induction es generalizing vs with
  | nil => rfl
  | cons e es ih => cases vs with
    | nil => rfl
    | cons v vs => funext n; simp only [lowArgs, ih, lowE_vec hC]
theorem lowArrs_vec : lowArrs C = lowArrs C' := by
  funext x es vs
  induction es generalizing vs with
  | nil => cases vs <;> rfl
  | cons e es ih => cases vs with
    | nil => rfl
    | cons v vs => funext n; simp only [lowArrs, ih, lowS_vec hC]
theorem frameOf_on (top : Bool) (h : Head) (c : Stmt) : frameOf C top h (withBody β c) = frameOf C' top h c := by
  simp only [frameOf, scalars_on, hC.2.2]
omit hC in
theorem map_bind_eq {α β γ δ : Type _} {a : Option (α × β)} {a' : Option (α × γ)} (h : a.map (·.1) = a'.map (·.1))
    {f : α × β → Option δ} {f' : α × γ → Option δ} (hf : ∀ p y z, f (p, y) = f' (p, z)) : a.bind f = a'.bind f' := by
  match a, a', h with
  | none, none, _ => rfl
  | some (p, y), some (q, z), h => cases (Option.some.inj h : p = q); exact hf ..
/-- The code stays. -/
theorem code_on {c : Stmt} (h : c.Proper) : ∀ x n, (lowC C (c.on π) x n).map (·.1) = (lowC C' c x n).map (·.1) := by
  induction c with
  | seq a b iha ihb =>
    intro x n
    simp only [Stmt.on, withBody, lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
    exact map_bind_eq (iha h.1 x n) fun _ _ _ => map_bind_eq (ihb h.2 x n) fun _ _ _ => rfl
  | ite c a b iha ihb =>
    intro x n
    simp only [Stmt.on, withBody, lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def, lowT_vec hC]
    exact map_bind_eq (iha h.1 x n) fun _ _ _ => map_bind_eq (ihb h.2 x n) fun _ _ _ => rfl
  | «for» i lo hi b ih =>
    intro x n
    simp only [Stmt.on, withBody, lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def, lowE_vec hC]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => map_bind_eq (ih h x _) fun _ _ _ => rfl))
  | call g b res dst args arrs ih =>
    intro x n
    simp only [Stmt.on, withBody, lowC, Option.bind_eq_bind, Option.map_bind, Function.comp_def, inline_on table_loops h, lowE_vec hC,
      lowArgs_vec hC, lowArrs_vec hC]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
    split
    · rename_i e
      have ne : g.name ≠ "keccak_f" := fun k => by
        have : b = Kp.keccak_f.body := congrArg (·.body) (h.1 k)
        simp [inline, this, kf_loops] at e
      simp only [if_neg ne, Option.map_bind, Function.comp_def]
      exact map_bind_eq (ih h.2 _ _) fun _ _ _ => congrArg _ (funext fun _ => by
        cases dst <;> simp only [Option.map_bind, Function.comp_def] <;> rfl)
    · cases dst <;> simp only [Option.map_bind, Function.comp_def] <;> rfl
  | _ => intro x n; simp only [Stmt.on, withBody, lowC, lowE_vec hC, lowS_vec hC, lowArrs_vec hC, hC.1]
end

variable {D : Data}
theorem alike_cfg (v v') : Alike (D.cfg v) (D.cfg v') := ⟨rfl, rfl, rfl⟩
theorem alike_none : Alike (D.cfgOn π) (D.cfg fun _ => none) := alike_cfg _ _
theorem alike_on : Alike (D.cfgOn π) D.cfgFlat := alike_cfg _ _
theorem alike_flat : Alike D.cfgFlat (D.cfg fun _ => none) := alike_cfg _ _
theorem vec_kf : (D.cfgOn π).vec (Kp.keccak_f.on π) = some (permFn π, permFlow) := if_pos rfl
theorem vec_other {p : Proc} (h : p.head.name ≠ "keccak_f") : (D.cfgOn π).vec p = none :=
  if_neg fun e => h (by rw [e]; rfl)
/-- The leakage is the same for all tables. -/
theorem flow_on {c : Stmt} (h : c.Proper) : lowC (D.cfgOn π) (c.on π) = lowC D.cfgFlat (withBody flat c) := by
  have hC := alike_on (D := D) (π := π)
  induction c with
  | seq a b iha ihb => funext x n; simp only [Stmt.on, withBody, lowC, iha h.1, ihb h.2]
  | ite c a b iha ihb => funext x n; simp only [Stmt.on, withBody, lowC, iha h.1, ihb h.2, lowT_vec hC]
  | «for» i lo hi b ih => funext x n; simp only [Stmt.on, withBody, lowC, ih h, lowE_vec hC]
  | call g b res dst args arrs ih =>
    funext x n
    have i1 := inline_on (table_loops (π := π)) h
    have i2 := inline_on (β := flat) rfl h
    by_cases k : g.name = "keccak_f"
    · have e := h.1 k
      have v1 := vec_kf (D := D) (π := π)
      have v2 : D.cfgFlat.vec ⟨g, if g.name = "keccak_f" then flat else withBody flat b, res⟩ = some (default, permFlow) := if_pos k
      have i0 : inline g b = false := by
        have : b = Kp.keccak_f.body := congrArg (·.body) e
        simp [inline, this, kf_loops]
      rw [← e, Proc.on, Proc.with] at v1
      simp only [Stmt.on, withBody, lowC, i1, i2, i0, v1, v2, Bool.false_eq_true, if_false, lowArgs_vec hC, lowArrs_vec hC]
    · have v1 := vec_other (D := D) (π := π) (p := ⟨g, withBody (table π) b, res⟩) k
      have v2 : D.cfgFlat.vec ⟨g, withBody flat b, res⟩ = none := if_neg k
      have ih := ih h.2
      rw [Stmt.on] at ih
      simp only [if_neg k] at i1 i2
      simp only [Stmt.on, withBody, lowC, if_neg k, i1, i2, v1, v2, ih, frameOf_on (alike_none (D := D)), frameOf_on (alike_flat (D := D)), lowArgs_vec hC, lowArrs_vec hC,
        lowE_vec hC]
  | _ => funext x n; simp only [Stmt.on, withBody, lowC, lowE_vec hC, lowS_vec hC, lowArrs_vec hC, hC.1]
theorem fnOf_on {p : Proc} (h : p.body.Proper) (hn : p.head.name ≠ "keccak_f") :
    fnOf (D.cfgOn π) (p.on π) = fnOf (D.cfg fun _ => none) p := by
  have z : (D.cfg fun _ => none).vec p = none := rfl
  rw [fnOf, fnOf, vec_other (p := p.on π) hn, Proc.on, on_other hn, z]
  simp only [Option.map_none, Option.none_or, lowFn, Option.bind_eq_bind, Option.map_bind, Function.comp_def,
    frameOf_on (alike_none (D := D)), lowE_vec (alike_none (D := D) (π := π))]
  exact congrArg _ (funext fun _ => map_bind_eq (code_on alike_none h _ _) fun _ _ _ => rfl)
theorem fnFlow_on {p : Proc} (h : p.body.Proper) (hn : p.head.name ≠ "keccak_f") :
    fnFlow (D.cfgOn π) (p.on π) = fnFlow D.cfgFlat (p.with flat) := by
  funext d k
  have v : D.cfgFlat.vec (p.with flat) = none := if_neg hn
  have f := flow_on (D := D) (π := π) h
  rw [Stmt.on] at f
  rw [fnFlow, fnFlow, vec_other (p := p.on π) hn, v, Proc.on, on_other hn, on_other hn]
  simp only [f, frameOf_on (alike_none (D := D)), frameOf_on (alike_flat (D := D)), lowE_vec (alike_on (D := D) (π := π))]
end Small
