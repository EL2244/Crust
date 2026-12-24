import Sylvanite.Proof.Impl.Tokens.ClientMac
import Sylvanite.Proof.Impl.Tokens.ClientLocal
import Sylvanite.Proof.Defs.Tokens.SameKey
/-! Clients with consistent lists blind under the same key. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

theorem reach_after {c} (hc : accept.config_ok c = .ok true) {l o} (h : Runs.after c l = some o) : Runs.Reach c o := by
  induction l generalizing o with
  | nil => cases h; exact .init hc rfl
  | cons x l ih =>
    obtain ⟨o', a, b⟩ := Option.bind_eq_some_iff.1 h
    exact .move x (ih a) b

theorem listed_of {c : accept.Config} {o d e} (h : Runs.Current c o d e) :
    e ∈ d.listed.keys.val ∧ e.not_before.val ≤ Runs.begun c o :=
  let ⟨_, q, x⟩ := h.2.1
  have n := (Dir.current_newest (of_ok (current_spec ..) x).symm).2
  ⟨mem_entries.1 n.1, q ▸ n.2.1.1⟩

theorem same_of {w lag k Read S c o d e c' o' d' e'} (H : Keys.Common w lag k Read S) (x : Runs.Current c o d e)
    (x' : Runs.Current c' o' d' e') (hk : c.kind.value = k) (hk' : c'.kind.value = k) (r : Read d.listed o.now.val)
    (r' : Read d'.listed o'.now.val) (q : Runs.begun c o = Runs.begun c' o') (z : o'.now.val + lag < Runs.till c o) : e = e' := by
  obtain ⟨t, a, p⟩ := x.2.1
  obtain ⟨t', a', p'⟩ := x'.2.1
  obtain rfl : t = t' := UScalar.eq_of_val_eq (a.trans (q.trans a'.symm))
  have := (H.back d.listed o.now.val d'.listed o'.now.val t t e r r' (a ▸ Nat.sub_le ..) (a' ▸ Nat.sub_le ..) (hk ▸ p)).1 rfl (z.trans_le x.2.2.1)
  exact Option.some.inj (Result.ok_injective (this.symm.trans (hk' ▸ p')))

theorem blind_read {w lag k Read S c l i o} (H : Keys.Common w lag k Read S) (U : Runs.User c l k Read i)
    (B : Runs.Blinds c l i o) : ∃ d e, Read d.listed o.now.val ∧ Runs.Current (c i) o d e ∧ Runs.Under S o e := by
  obtain ⟨⟨r, hr, ho⟩, xs, tag, ha⟩ := B
  obtain ⟨d, e, dg, cur, hh, -, -, all⟩ := rust_blindOk _ _ _ _ (reach_after U.ok ho) ha
  have R := U.given o d ⟨r, hr, ho⟩ cur.1
  refine ⟨d, e, R, cur, H.mem _ _ R _ (listed_of cur).1, hh, fun ids hi x hx => ?_⟩
  rw [ha] at hi
  cases hi
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨n, -, q⟩ := (all xs tag (ha ▸ .head _)).2 z hz
  have l : z.length = (Runs.str z).length := by simp
  rw [l, show bytesV z.val = _ from q, show Runs.str z = _ from q]
  simp only [Token.input, List.length_append, length_sha256, Nat.add_sub_cancel]
  exact List.drop_left' (by simp only [List.length_append])

theorem same_key : Runs.SameKey := by
  intro w lag k Read S c l i o c' l' i' o' H U U' B B' q z
  obtain ⟨d, e, a1, a2, a3⟩ := blind_read H U B
  obtain ⟨d', e', b1, b2, b3⟩ := blind_read H U' B'
  exact ⟨e, a3, same_of H a2 b2 U.kind U'.kind a1 b1 q z ▸ b3⟩

end Sylvanite.Impl.Tok.Cl
