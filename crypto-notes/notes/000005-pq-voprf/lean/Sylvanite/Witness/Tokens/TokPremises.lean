import Sylvanite.Spec.Claims.Tokens
import Sylvanite.Spec.Suite
import Sylvanite.Witness.TokDesk.Defaults
import Sylvanite.Proof.Impl.Tokens.DirKeys
import Sylvanite.Proof.Impl.Tokens.DeskFeedsWit
/-! The hypotheses of the claims on tokens at the suites' own codes, and what `Keys.OneKey` leaves open. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Claim

/-- The code that the games pass to the Rust is that of the type, so they admit the default settings. -/
theorem usual_at_suites (s : SuiteId) (k) (h : IsType s.row.C.id k) (sealed) :
    (admitted s.row.rust.id k (usual (typ k) sealed)).isSome := by
  have : k ∈ kinds ∧ (typ k).val = k.value ∧ s.row.rust.id = UScalar.cast .U8 (typ k) := by
    cases s
    · exact nomatch (show none = some k from h)
    all_goals (obtain rfl := Option.some.inj (h.symm.trans rfl); decide +kernel)
  exact this.2.2 ▸ usual_admitted this.1 _ this.2.1 sealed

/-- The limits on counts hold together for a year of 2^20 stores, 2^48 steps and 2^64 hash calls. -/
theorem sized_met {Q R G RG} {M : Model Q R} (v : G → ℕ) :
    Impl.Tok.Sized (M := M) (RG := RG) v ⟨2 ^ 20, 8, 0, 381, 3600⟩ 1 (2 ^ 14) (pure true) (2 ^ 64, 2 ^ 48, 2 ^ 89) :=
  ⟨.pure .., .pure .., by decide, by decide⟩

end Sylvanite.Tok.Desk

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Keys

private def rA : directory.Entry :=
  ⟨0x5303#u16, .from (3#u8 :: List.replicate num(digestBytes) 1#u8) (by simp; scalar_tac), 8640000#u64, 12960000#u64⟩
private def d₀ : directory.Directory := ⟨.new _, .new _⟩
private def dA : directory.Directory := ⟨.new _, .from [rA] (by simp; scalar_tac)⟩
private theorem vA : entryV rA = Dir.keyA := by simp only [entryV, rA, alloc.vec.Vec.from_val]; decide +kernel
private theorem w₀ : dirV d₀ = ⟨[], []⟩ := by simp [dirV, d₀]
private theorem wA : dirV dA = ⟨[], [Dir.keyA]⟩ := by simp [dirV, dA, vA]

/-- With true clocks and copies a second old, at one reading, one client selects a key and the other none: mirror.rs asks no notice for
the first key of a type. -/
theorem one_key_or_none : ∃ h, ∃ c c' : directory.Consistent, ∃ n : U64, ∃ e, History 604800#u64 h ∧ Fresh 0 1 h c.listed n.val ∧
    Fresh 0 1 h c'.listed n.val ∧ directory.current c 0x5303#u16 n = ok none ∧ directory.current c' 0x5303#u16 n = ok (some e) := by
  obtain ⟨m, f, vm⟩ := gives_some (first_spec d₀ 9504000#u64 604800#u64) (y := ⟨⟨[], []⟩, 9504000, [], []⟩) (by rw [w₀]; decide +kernel)
  obtain ⟨m', n, vm'⟩ := gives_some (next_spec m dA 9676800#u64 604800#u64)
    (y := ⟨⟨[], [Dir.keyA]⟩, 9676800, [Dir.keyA], []⟩) (by rw [wA, vm]; decide +kernel)
  have e : m.served = d₀ := dirV_inj ((congrArg Dir.Mirror.served vm).trans w₀.symm)
  have e' : m'.served = dA := dirV_inj ((congrArg Dir.Mirror.served vm').trans wA.symm)
  have t' : m'.at.val = 9676800 := congrArg Dir.Mirror.time vm'
  refine ⟨[m', m], ⟨d₀⟩, ⟨dA⟩, 9676801#u64, rA, .next (.first f) n, ⟨9676801, [m'], m, [], le_rfl, rfl, e, by simp [t']⟩,
    ⟨9676801, [], m', [m], le_rfl, rfl, e', by simp⟩, ?_, current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel)⟩
  obtain ⟨x, p, v⟩ := WP.spec_imp_exists (current_spec ⟨d₀⟩ 0x5303#u16 9676801#u64)
  rw [p, Option.map_eq_none_iff.1 (v.trans (by simp only [consistentV, w₀]; decide +kernel))]

end Sylvanite.Impl.Tok
