import Spec.Shrincs.Scheme
/-! Facts that the definition of SHRINCS as a scheme needs. -/
namespace Upgrade.Shrincs
open ManyKeys

instance : Finite Pos := .of_equiv _ (proxy_equiv% Pos)
instance : Finite Tw := .of_equiv _ (proxy_equiv% Tw)
instance : Finite Ad := .of_equiv _ (proxy_equiv% Ad)
instance : Finite Seed := .of_equiv _ (proxy_equiv% Seed)
instance (n) : Finite (Str n) := (List.finite_length_le (Fin 256) (n + 289)).to_subtype
instance (n) : Finite (Msg n) :=
  ((List.finite_length_le (Fin 256) 255).prod (List.finite_length_le (Fin 256) n)).to_subtype

@[simp] theorem length_toBytes (x n) : (toBytes x n).length = n := by induction n <;> simp [toBytes, *]

theorem length_bound {n} (u pk) (m : Msg n) : (bound u pk m).length ≤ n + 289 := by
  have := m.2
  cases u <;> simp [bound, encodeMessage] <;> omega

theorem encode_inj {c c' a a' : Bytes} (h : c.length ≤ 255) (h' : c'.length ≤ 255)
    (e : encodeMessage c a = encodeMessage c' a') : c = c' ∧ a = a' := by
  simp only [encodeMessage, toBytes, List.cons_append, List.nil_append, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at e
  exact List.append_inj e.2.2 (by omega)

theorem bound_inj {n} (u pk) (m m' : Msg n) (e : bound u pk m = bound u pk m') : m = m' := by
  have := fun x e => @encode_inj m.1.1 m'.1.1 (x ++ m.1.2) (x ++ m'.1.2) m.2.1 m'.2.1 e
  cases u <;> simp only [bound, List.append_cancel_left_eq] at e <;>
    exact Subtype.ext (Prod.ext (this _ e).1 (List.append_cancel_left (this _ e).2))

end Upgrade.Shrincs
