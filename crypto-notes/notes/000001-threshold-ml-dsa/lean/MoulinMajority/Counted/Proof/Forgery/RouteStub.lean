import MoulinMajority.Counted.Proof.Forgery.RouteOra
import MoulinMajority.Counted.Proof.Forgery.Ways
noncomputable section
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Counted.Forgery.Route
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs
variable {G : Setup} (k : Kit G)

abbrev oraFee : Lin := ⟨2 ^ 29 + 2 ^ 14, 16, 1, 0⟩
abbrev wholeLong : Lin := ⟨101 * 2 ^ 28 + 2 ^ 18, 0, 1, 0⟩
abbrev wholeShort : Lin := ⟨101 * 2 ^ 28 + 2 ^ 18, 0, 0, 1⟩
abbrev headFun : Lin := ⟨2 ^ 29 + 2 ^ 18, 16, 1, 0⟩
abbrev headEven : Lin := ⟨2 ^ 29 + 2 ^ 18, 16, 1, 0⟩
theorem routes_ora : OraRoutes k oraFee :=
  ⟨oraCode, fun E β π l g₀ _ g ζ hg _ f h => ora_routes hg (by have := l.large; simp only [Lin.at] at h; omega),
    _root_.Cost.Sized.out.trans (by decide +kernel)⟩
theorem routes_fun : FunRoutes k wholeLong headFun :=
  ⟨cutCode funCode, fun E β π l g₀ _ g ζ hg _ f f' h h' => fun_routes ((whole_far β).trans hg) (by simp only [Lin.at] at h; omega)
    hg (by have := l.large; simp only [Lin.at] at h'; omega), by decide +kernel⟩
theorem routes_even_short : EvenRoutes k wholeShort headEven :=
  ⟨cutCode evenCode, fun E β π l g₀ _ g ζ hg hζ f f' h h' => even_routes (whole_near.trans (hζ one_ne_zero)) (by simp only [Lin.at] at h; omega)
    hg (by have := l.large; simp only [Lin.at] at h'; omega), by decide +kernel⟩
end MoulinMajority.Counted.Forgery.Route
