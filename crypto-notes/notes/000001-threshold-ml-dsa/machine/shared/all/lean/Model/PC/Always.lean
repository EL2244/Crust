import Model.PC.Root
import Model.PC.SaneReal
namespace E2E
open Classical Skel Skel.Dist PC

theorem PC.safe_all {α : Type} {E : Env} {cap : Caps} {T : Prog VQ VA α} {h : VH} {P : α → VH → Prop} {p : α → Prop}
    (a : PA.Safe E cap T h P) (b : PL.All p T) : PA.Safe E cap T h fun x h' => P x h' ∧ p x := by
  induction T generalizing h with
  | ret x => exact ⟨a, b⟩
  | ask q k ih => exact ⟨a.1, fun y hy => ih y (a.2 y hy) (b y)⟩
  | coin d k ih => exact fun y hy => ih y (a y hy) (b y)

theorem Rooted.one_key {s : World} (h : Rooted s) {p p' : Party} {d d' : Disk} (a : s.disk p = some d) (b : s.disk p' = some d')
    (e : d.name.root = d'.name.root) : d.key = d'.key := by
  obtain ⟨n, r, a1, a2, a3⟩ := h.1 p d a
  obtain ⟨n', r', b1, b2, b3⟩ := h.1 p' d' b
  cases Option.some.inj (a1.symm.trans (e.trans b1))
  cases (List.getElem?_inj (List.getElem?_eq_some_iff.1 a2).1 h.2.1).1 (a2.trans b2.symm)
  exact h.2.2 n _ _ a3 b3

end E2E
