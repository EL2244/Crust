import Sylvanite.Spec.Math.Passwords.ToolsDefs
import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Lemmas.Math.Sample.Small
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
/-! The lengths of `be32` and `Stretch.bytes`, and `Parser` on `pure`, `throw` and `get`. -/
namespace Sylvanite.Pw
open Final

@[simp] theorem length_be32 (n : ℕ) : (be32 n).length = 4 := rfl
@[simp] theorem length_stretch (c : Stretch) : c.bytes.length = 12 := rfl
section
variable {α : Type}
@[simp] theorem Parser.pure_apply (a : α) (b : Bytes) : (pure a : Parser α) b = .ok (a, b) := rfl
@[simp] theorem Parser.throw_apply (e : Err) (b : Bytes) : (throw e : Parser α) b = .error e := rfl
@[simp] theorem Parser.get_apply (b : Bytes) : (get : Parser Bytes) b = .ok (b, b) := rfl
end

end Sylvanite.Pw
