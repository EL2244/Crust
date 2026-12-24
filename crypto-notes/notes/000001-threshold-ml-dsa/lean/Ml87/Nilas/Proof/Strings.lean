import Ml87.Nilas.Statement.Game
import Ml87.Common.Tools.Encoding
-- A copy of `Nilas.Proof.Strings` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The strings that identity keys sign determine their fields -/
noncomputable section
namespace Nilas
open Common Classical Function

theorem ofNat_inj {m n : ℕ} (hm : m < 256) (hn : n < 256) (e : Fin.ofNat 256 m = Fin.ofNat 256 n) : m = n := by
  have := congrArg Fin.val e
  simp only [Fin.ofNat] at this
  omega
@[simp] theorem length_le (k n : ℕ) : (le k n).length = k := List.length_ofFn
theorem le_inj {k m n : ℕ} (hm : m < 256 ^ k) (hn : n < 256 ^ k) (e : le k m = le k n) : m = n :=
  Digits.eq_of_digits hm hn fun j hj => congrArg Fin.val (congrFun (List.ofFn_injective e) ⟨j, hj⟩)
/-- The formatted message fixes a context of at most 255 bytes and the message. -/
theorem formatted_inj {c c' m m' : Bytes} (h : c.length ≤ 255) (h' : c'.length ≤ 255) (e : formatted c m = formatted c' m') :
    c = c' ∧ m = m' := by
  simp only [formatted, List.cons_append, List.cons.injEq, true_and] at e
  exact List.append_inj e.2 (ofNat_inj (by omega) (by omega) e.1)
theorem length_vouchContext : vouchContext.length ≤ 255 := by
  have a : ("nilas-87/vouch".toList).length = 14 := by decide
  have b : vouchContext.length = ("nilas-87/vouch".toList).length := List.length_map _
  omega
/-- Terms whose fields fit their bytes. -/
def Terms.Short (τ : Terms) : Prop := τ.notBefore < 2 ^ 64 ∧ τ.notAfter < 2 ^ 64
theorem Terms.bytes_inj {τ τ' : Terms} (h : τ.Short) (h' : τ'.Short) (e : τ.bytes = τ'.bytes) : τ = τ' := by
  simp only [Terms.bytes, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp)
  obtain ⟨e2, e⟩ := List.append_inj e (by simp)
  obtain ⟨-, e3⟩ := List.append_inj e (by simp)
  have p : (256 : ℕ) ^ 8 = 2 ^ 64 := by norm_num
  have := le_inj (p ▸ h.1) (p ▸ h'.1) e1
  have := le_inj (p ▸ h.2) (p ▸ h'.2) e2
  cases τ; cases τ'; simp_all
/-- A vouch whose fields fit their bytes. -/
def Vouch.Fit (v : Vouch) : Prop := v.S.length < 256 ∧ (∀ j ∈ v.S, j < 256) ∧ v.terms.Short
/-- The bytes of a vouch fix its fields, and of its key the seed and the high part. -/
theorem Vouch.bytes_inj {v v' : Vouch} (h : v.Fit) (h' : v'.Fit) (e : v.bytes = v'.bytes) :
    v.h = v'.h ∧ v.S = v'.S ∧ v.pk.rho = v'.pk.rho ∧ v.pk.t1 = v'.pk.t1 ∧ v.terms = v'.terms := by
  simp only [Vouch.bytes, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp)
  obtain ⟨e2, e⟩ := List.append_inj e (by simp)
  have l : v.S.length = v'.S.length := le_inj (by simpa using h.1) (by simpa using h'.1) e2
  obtain ⟨e3, e⟩ := List.append_inj e (by simp [l])
  obtain ⟨e4, e5⟩ := List.append_inj e (by rw [PK.length_encode, PK.length_encode])
  refine ⟨List.ofFn_injective e1, ?_, (PK.encode_inj e4).1, (PK.encode_inj e4).2, Terms.bytes_inj h.2.2 h'.2.2 e5⟩
  refine List.ext_getElem l fun i hi hi' => ofNat_inj (h.2.1 _ (List.getElem_mem hi)) (h'.2.1 _ (List.getElem_mem hi')) ?_
  have := List.getElem_of_eq e3 (i := i) (by simpa using hi)
  simpa using this
end Nilas
