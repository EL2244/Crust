import SpongeEnd.Wide
/-! The code of the wide lowering stays when kem_sha asks oracles. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir
open KCode.Ora (asks asking)

theorem spells_asks (c : Stmt) : spells (asks c) = spells c := by
  funext j
  induction c generalizing j with
  | seq a b iha ihb => rw [asks, spells, spells, iha, funext ihb]
  | call g b res x args arrs => rw [asks]; split <;> rfl
  | _ => rfl
theorem looped_asks (nv : Nat) (c : Stmt) : looped nv (asks c) = looped nv c := by
  cases c with
  | «for» i lo hi b =>
    cases b with
    | call g b res x args arrs => rw [asks, asks]; split <;> rfl
    | _ => rfl
  | call g b res x args arrs => rw [asks]; split <;> rfl
  | _ => rfl
theorem gathers_asks (nv : Nat) {c : Stmt} (h : c.Shas) : gathers nv (asks c) = gathers nv c := by
  funext env
  induction c generalizing env with
  | seq a b iha ihb => rw [asks, gathers, gathers, iha h.1, funext (ihb h.2)]
  | call g b res x args arrs =>
    rw [asks]
    split
    · rename_i e
      rw [show b = KCode.kem_sha.body from congrArg (·.body) (h.1 e)]; rfl
    · cases b with
      | call g' b' res' x' args' arrs' => rw [asks]; split <;> rfl
      | _ => rfl
  | _ => rfl
theorem folds_asks (w g) {c : Stmt} (h : c.Shas) : folds w g (asks c) = folds w g c := by
  rw [folds, folds, inline, inline, loops_asks h, looped_asks]
theorem or_map {α β : Type} {f : α → β} {a b b' : Option α} (h : b.map f = b'.map f) : (a.or b).map f = (a.or b').map f := by
  cases a
  · exact h
  · rfl
theorem bind_three {α β γ δ ε : Type} {a b : Option (α × β × γ × δ)} {f g : α × β × γ × δ → Option ε}
    (h : a.map (fun x => (x.1, x.2.1, x.2.2.1)) = b.map fun x => (x.1, x.2.1, x.2.2.1))
    (k : ∀ x y z u v, f (x, y, z, u) = g (x, y, z, v)) : a.bind f = b.bind g := by
  rcases a with _ | ⟨x, y, z, u⟩ <;> rcases b with _ | ⟨x', y', z', v⟩ <;> cases h
  · rfl
  · exact k ..

variable {C C' : Cfg} (hC : C.both = C'.both ∧ C.tab = C'.tab) {V V' : Proc → Option (Fn × (Dyn → Processor.K Unit))}
include hC
theorem both_asks {c : Stmt} (h : c.Shas) {low low' : Ctx → Nat → Option (Code × Flow)} (e : ∀ x n, (low x n).map (·.1) = (low' x n).map (·.1))
    (w y res n) : (both C w low y (asks c) res n).map (fun x => (x.1, x.2.1, x.2.2.1)) =
      (both C' w low' y c res n).map fun x => (x.1, x.2.1, x.2.2.1) := by
  have g : wideGet y (asks c) res n = wideGet y c res n := by unfold wideGet; rw [gathers_asks _ h]
  have p : widePut y (asks c) res n = widePut y c res n := by unfold widePut; rw [spells_asks, looped_asks]
  rw [both, both, g, p]
  refine or_map ?_
  simp only [plain, Option.bind_eq_bind, Option.map_bind, Function.comp_def, lowE_5 hC]
  exact map_bind_eq (e y n) fun _ _ _ => rfl
theorem codeW_asks {c : Stmt} (h : c.Shas) : ∀ w x n, (lowW C V (asks c) w x n).map (·.1) = (lowW C' V' c w x n).map (·.1) := by
  induction c with
  | seq a b iha ihb =>
    intro w x n
    simp only [asks, lowW, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
    exact map_bind_eq (iha h.1 w x n) fun _ _ _ => map_bind_eq (ihb h.2 w x n) fun _ _ _ => rfl
  | ite c a b iha ihb =>
    intro w x n
    simp only [asks, lowW, Option.bind_eq_bind, Option.map_bind, Function.comp_def, lowT_5 hC]
    exact map_bind_eq (iha h.1 w x n) fun _ _ _ => map_bind_eq (ihb h.2 w x n) fun _ _ _ => rfl
  | «for» i lo hi b ih =>
    intro w x n
    simp only [asks, lowW, Option.bind_eq_bind, Option.map_bind, Function.comp_def, lowE_5 hC]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => map_bind_eq (ih h w x _) fun _ _ _ => rfl))
  | call g b res dst args arrs ih =>
    intro w x n
    rw [asks]
    split
    · rename_i k
      have z := h.1 k
      have z1 : g = KCode.kem_sha.head := congrArg (·.head) z
      have z2 : res = .lit 0 := congrArg (·.res) z
      have z3 : b = KCode.kem_sha.body := congrArg (·.body) z
      have i1 : folds w KCode.Ora.kem_sha.head KCode.Ora.kem_sha.body = false := by cases w <;> decide +kernel
      have i2 : folds w g b = false := by rw [z1, z3]; cases w <;> decide +kernel
      have v : (Expr.lit 0).width KCode.Ora.kem_sha.head = (Expr.lit 0).width g := rfl
      have a1 := z1 ▸ sha_nargs
      have a2 := z1 ▸ sha_vars
      have a3 := z1 ▸ sha_params
      have a4 : KCode.Ora.kem_sha.head.name = g.name := k.symm
      subst z2
      simp only [lowW, Option.bind_eq_bind, Option.map_bind, Function.comp_def, i1, i2, v, a1, a2, a3, a4, lowArgs_5 hC, lowArrs_5 hC,
        Bool.false_eq_true, if_false]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
      cases dst <;> simp only [Option.map_bind, Function.comp_def] <;> rfl
    · simp only [lowW, Option.bind_eq_bind, Option.map_bind, Function.comp_def, folds_asks _ _ h.2, lowArgs_5 hC, lowArrs_5 hC]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
      split
      · simp only [Option.map_bind, Function.comp_def]
        exact bind_three (both_asks hC h.2 (ih h.2 w) ..) fun _ _ _ _ _ => by
          cases dst <;> simp only [Option.map_bind, Function.comp_def] <;> rfl
      · cases dst <;> simp only [Option.map_bind, Function.comp_def] <;> rfl
  | _ => intro w x n; exact code_asks hC h x n
/-- The code of a callee. -/
theorem own_asks {p : Proc} (h : p.body.Shas) (g : C.gap.lookup (key p.head.name) = C'.gap.lookup (key p.head.name))
    (v : V ⟨p.head, asks p.body, p.res⟩ = V p) : (own C V ⟨p.head, asks p.body, p.res⟩).1 = (own C' V p).1 := by
  have m : (made C (lowW C V (asks p.body) true) ⟨p.head, asks p.body, p.res⟩).map (·.1) = (made C' (lowW C' V p.body true) p).map (·.1) := by
    have f : frameOf C false p.head (asks p.body) = frameOf C' false p.head p.body := by unfold frameOf; rw [g, scalars_asks]
    simp only [made, f, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
    exact congrArg _ (funext fun _ => bind_three (both_asks hC h (codeW_asks hC h true) ..) fun _ _ _ _ _ => rfl)
  have k := or_map (a := V p) m
  rw [own, own, pack, pack, v]
  generalize (V p).or _ = a at k
  generalize (V p).or _ = b at k
  cases a <;> cases b <;> first | rfl | exact Option.some.inj k | cases k
end Small.Wide
