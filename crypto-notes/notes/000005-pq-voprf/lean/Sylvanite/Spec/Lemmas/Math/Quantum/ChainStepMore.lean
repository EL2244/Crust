import Sylvanite.Spec.Math.Quantum.ChainStep
import Sylvanite.Spec.Lemmas.Eqns.Math.Nizk.RomSoundDet
/-!
`expect` and Merkle paths agree; `resolve` equals `committedIn` when `H` is injective, and ignores a change at one
entry where neither table holds the expected digest.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy Quantum Function
variable {St Msg Leaf D Lk : Type} {a : ℕ} [DecidableEq (QL St Msg Leaf D Lk)]
omit [DecidableEq (QL St Msg Leaf D Lk)]
variable (pn : Pick (D × D)) (pl : Pick Leaf) (H H' : HTab St Msg Leaf D)

variable {H H'}

theorem expect_path {rt i d} (hi : 1 ≤ i) (h : expect pn H rt i = some d) :
    Merkle.Path (fun j a b => H (.node j a b)) i d rt := by
  induction i using Nat.strong_induction_on generalizing d with
  | _ i ih =>
    rw [expect] at h
    split at h
    · cases h; obtain rfl : i = 1 := by omega
      exact .top _
    · obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ab, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      have p := ih (i / 2) (by omega) (by omega) h1
      have h4 : (fun j a b => H (.node j a b)) (i / 2) ab.1 ab.2 = some e := pn.mem _ _ h3
      split
      · have := Merkle.Path.left (by omega) h4 p
        rwa [show 2 * (i / 2) = i by omega] at this
      · have := Merkle.Path.right (by omega) h4 p
        rwa [show 2 * (i / 2) + 1 = i by omega] at this

theorem expect_of_path (hi : H.Inj) {rt i d}
    (h : Merkle.Path (fun j a b => H (.node j a b)) i d rt) : expect pn H rt i = some d := by
  have key : ∀ j a b c, H (.node j a b) = some c →
      pn.pick {ab | H (.node j ab.1 ab.2) = some c} = some (a, b) := fun j a b c e => by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      (pn.some {ab | H (.node j ab.1 ab.2) = some c} (a, b) e)
    have := hi _ _ _ (pn.mem _ _ hx) e
    injection this with _ e1 e2
    rw [hx, ← e1, ← e2]
  induction h with
  | top => rw [expect]; simp
  | @left i a b c _ h1 h2 _ ih =>
    rw [expect, if_neg (by omega), show 2 * i / 2 = i by omega, ih, Option.bind_some,
      key _ _ _ _ h2]
    simp
  | @right i a b c _ h1 h2 _ ih =>
    rw [expect, if_neg (by omega), show (2 * i + 1) / 2 = i by omega, ih, Option.bind_some,
      key _ _ _ _ h2]
    simp

theorem resolve_eq (hi : H.Inj) (logN rt) : resolve pn pl H logN rt = committedIn H logN rt := by
  funext i
  by_cases h : ∃ v, Opened H logN rt i v
  · obtain ⟨v, hv⟩ := h
    rw [committedIn_eq hi hv]
    obtain ⟨d, h1, h2⟩ := hv
    rw [resolve, expect_of_path pn hi h2, Option.bind_some]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      (pl.some {v | H (.leaf (2 ^ logN + i) v) = some d} v h1)
    have := hi _ _ _ (pl.mem _ _ hx) h1
    injection this with _ e
    rw [hx, e]
  · rw [committedIn, dif_neg h]
    by_contra e
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 hv
    exact h ⟨v, d, pl.mem _ _ h2, expect_path pn (Nat.le_add_right_of_le Nat.one_le_two_pow) h1⟩

/-- If two tables differ only at `c`, where neither holds the digest expected there, they
resolve alike. -/
theorem resolve_congr {c : HQ St Msg Leaf D} {rt} (hne : ∀ q, q ≠ c → H' q = H q)
    (h : ∀ d, expect pn H rt c.index = some d → H c ≠ some d ∧ H' c ≠ some d) (logN) :
    resolve pn pl H' logN rt = resolve pn pl H logN rt := by
  have key : ∀ q d, q.index = c.index → expect pn H rt q.index = some d →
      (H' q = some d ↔ H q = some d) := fun q d hq e => by
    by_cases hc : q = c
    · subst hc; exact iff_of_false (h d e).2 (h d e).1
    · rw [hne q hc]
  have key' : ∀ q d, expect pn H rt q.index = some d → (H' q = some d ↔ H q = some d) :=
    fun q d e => by
      by_cases hq : q.index = c.index
      · exact key q d hq e
      · rw [hne q fun e => hq (by rw [e])]
  have he : ∀ i, expect pn H' rt i = expect pn H rt i := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rw [expect.eq_1 pn H', expect.eq_1 pn H]
      split
      · rfl
      · rw [ih _ (by omega)]
        refine Option.bind_congr fun d hd => ?_
        congr 2
        ext ab
        exact key' (.node _ _ _) d hd
  funext i
  rw [resolve, resolve, he]
  refine Option.bind_congr fun d hd => ?_
  congr 1
  ext v
  exact key' (.leaf _ _) d hd

end Sylvanite.Nizk
