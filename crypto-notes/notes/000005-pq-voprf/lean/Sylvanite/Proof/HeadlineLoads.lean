import Sylvanite.Spec.Final.Loads
import Sylvanite.Proof.Leak.Final.IndSuites
/-! All loads of one reference give one client key. -/
namespace Sylvanite.Final

theorem Scheme.LoadLaws.alike {Q R Leak} {S : Scheme Q R Leak} {H} (h : S.LoadLaws H) : S.LoadsAlike H := by
  have gives {α} {c : Comp Q R α} {a} (d : ∃ o, Gives H c o) (m : May H c a) : Gives H c a := by
    obtain ⟨o, e⟩ := d
    rw [May, show c.eval H = _ from e, PMF.mem_support_pure_iff] at m
    exact m ▸ e
  exact fun pk r l ck x => ⟨fun r' l' ck' y e => h.same _ _ _ _ _ _ _ (gives (h.validate ..) y) (gives (h.validate ..) x) e,
    fun sh l' ck' y z => h.short _ _ _ _ _ _ _ (gives (h.validate ..) x) (gives (h.shorten _) y) (gives (h.stored ..) z)⟩

theorem _root_.Sylvanite.SuiteId.loadsAlike (s : SuiteId) {Leak} (f : ℕ → Leak) (H) : (s.D.spec.mapLeak f).LoadsAlike H :=
  (s.indLaws₀.mapLeak f H).1.alike

end Sylvanite.Final
