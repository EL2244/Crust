import Sylvanite.Spec.Lemmas.Code.Pw.Refs
import Sylvanite.Proof.Impl.Pw.Hashing
import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Impl.BridgeCodec
import Sylvanite.Gen.Pw.Refs
import Sylvanite.Proof.Math.Passwords.Enc
/-! refs.rs of code/pw: the scheme of a reference, and stored keys. -/
open Aeneas Aeneas.Std sylvanite_pw Result
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Scheme

private theorem shape_facts (c : U8) : ∃ o, sylvanite_core.scheme.shape c = ok o ∧
    ∀ s ∈ o, Known c.val ∧ s.key_ref.val = num(digestBytes + 1) ∧ s.response.val < 2 ^ 20 := by
  by_cases h : Known c.val
  · obtain ⟨s, es, hs⟩ := naming.shape c h
    obtain ⟨_, e, t, rfl, hs⟩ := WP.spec_imp_exists hs
    refine ⟨_, e, fun _ ht => ?_⟩
    cases ht
    exact ⟨h, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.2 ▸ (suite_small es).2.2.2⟩
  · exact ⟨_, naming.unknown c h, by simp⟩

set_option maxRecDepth 4000 in
private theorem suite_tagged {id : U8} {s} (e : sylvanite_core.suites.suite id = ok (some s)) :
    s.tau.val = 2 → s.n_main.val = 1 := by
  unfold sylvanite_core.suites.suite at e
  split at e <;> cases Result.ok_injective e <;> decide +kernel

private theorem known_of {c : U8} {s} (e : sylvanite_core.scheme.shape c = ok (some s)) : Known c.val :=
  by_contra fun h => by cases Result.ok_injective (e.symm.trans (naming.unknown c h))

theorem tagged_one {c : U8} {s} (e : sylvanite_core.scheme.shape c = ok (some s)) (h : s.tagged) :
    s.outputs.val = 1 := by
  obtain ⟨t, es, hs⟩ := naming.shape c (known_of e)
  obtain ⟨_, e', u, rfl, hs⟩ := WP.spec_imp_exists hs
  cases Result.ok_injective (e.symm.trans e')
  exact hs.1 ▸ suite_tagged es (hs.2.1.1 h)

/-- A reference names one scheme at most. -/
theorem names_code {kref c c' s s'} (n : Names kref c s) (n' : Names kref c' s') : c = c' :=
  Option.some.inj (n.2.2.2.2.symm.trans n'.2.2.2.2)

theorem names_unique {kref c c' s s'} (n : Names kref c s) (n' : Names kref c' s') : s = s' := by
  cases names_code n n'
  exact Option.some.inj (Result.ok_injective (n.1.symm.trans n'.1))

/-- The digest of the suite's constants as bytes. -/
def digestOf (s : sylvanite_core.scheme.Shape) : Bytes := (s.parameters.val.map fun w => le64 w.val).flatten

private theorem parameters_spec (kref : Str) : ∃ r, refs.parameters kref = ok r ∧
    (r = .Err .UnknownKey ∧ (∀ c s, ¬ Names kref c s) ∨
      ∃ v c s, r = .Ok v ∧ Names kref c s ∧ bV v = digestOf s ∧ v.length = num(digestBytes)) := by
  apply WP.spec_imp_exists
  unfold refs.parameters
  step with code_spec as ⟨o, h1, h2⟩
  rcases o with _ | c
  · simpa [fail.need] using h2 rfl
  obtain ⟨s, n⟩ := h1 c rfl
  simp only [fail.need, n.1, bind_tc_ok, branch_ok]
  refine WP.spec_bind (Pₘ := fun v => bV v = digestOf s ∧ v.length = num(digestBytes)) ?_
    fun v h => (WP.spec_ok _).2 (.inr ⟨v, c, s, rfl, n, h⟩)
  unfold refs.parameters_loop
  apply loop.spec_decr_nat (fun p : Buf × Usize => num(digestWords) - p.2.val) fun p => p.2.val ≤ num(digestWords) ∧
    bV p.1 = ((s.parameters.val.take p.2.val).map fun w => le64 w.val).flatten ∧ p.1.length = 8 * p.2.val
  · rintro ⟨v, i⟩ ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3 ⊢
    unfold refs.parameters_loop.body sylvanite_core.params.HW
    rw [bind_tc_ok]
    split
    · have hi : i.val < s.parameters.val.length := by scalar_tac
      step as ⟨w, hw⟩
      step as ⟨a, ha⟩
      step as ⟨t, ht⟩
      have hl : t.val.length = 8 := by scalar_tac
      have := usize_big
      step as ⟨v', hv⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
      rw [hj, List.take_succ_eq_append_getElem hi, ← hw, bV, hv, bytesV_app, show bytesV v.val = _ from g2]
      simp only [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
      congr 1
      rw [ht, Array.val_to_slice, ha, bytesV_mk, le_u64]; rfl
    · have e : i.val = s.parameters.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [e, List.take_length] at g2
      exact ⟨g2, by scalar_tac⟩
  · simp

/-- The stored form: the reference, the digest of its suite's constants, the short key. -/
theorem stored_spec (kref short : Str) (h : short.length < 2 ^ 30) :
    refs.stored kref short ⦃ r => (∀ v, r = .Ok v → ∃ c s x, Names kref c s ∧
      put8 (sV kref) = .ok x ∧ bV v = x ++ (digestOf s ++ sV short)) ∧ ∀ c s, Names kref c s → ∃ v, r = .Ok v ⦄ := by
  unfold refs.stored
  step as ⟨r, b, hb⟩
  have big := usize_big
  split at hb
  · obtain ⟨rfl, e, hb, hl⟩ := hb
    obtain ⟨r, er, ⟨rfl, no⟩ | ⟨v, c, s, rfl, n, hv, hl'⟩⟩ := parameters_spec kref
    · simpa [er] using no
    · simp only [er, branch_ok, bind_tc_ok]
      have : v.deref.val.length = num(digestBytes) := by rw [deref_val]; exact hl'
      step as ⟨b1, h1⟩
      step as ⟨b2, h2⟩
      refine ⟨fun _ o => ?_, fun _ _ _ => ⟨_, rfl⟩⟩
      cases o
      exact ⟨c, s, _, n, e, by rw [bV, h2, h1, deref_val]; simp [bV] at hb hv; simp [hb, hv]⟩
  · obtain ⟨rfl, -, -⟩ := hb
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    refine ⟨by simp, fun c s n => ?_⟩
    obtain ⟨o, e, ho⟩ := shape_facts c
    obtain rfl : o = some s := Result.ok_injective (e.symm.trans n.1)
    have := (ho s rfl).2.1; have := n.2.2.2.1; omega

/-- Only strings of that form are read, under the constants of this build. -/
theorem unstore_spec (b : Str) : refs.unstore b ⦃ r => ∀ k short, r = .Ok (k, short) →
    ∃ c s x, Names k c s ∧ put8 (sV k) = .ok x ∧ sV b = x ++ (digestOf s ++ sV short) ⦄ := by
  unfold refs.unstore sylvanite_core.params.DIGEST_BYTES
  obtain ⟨r, e, h1, -⟩ := WP.spec_imp_exists (field8_spec b)
  rcases r with ⟨k, b1⟩ | _
  swap; · simp [e]
  obtain ⟨r, e2, h2, -⟩ := WP.spec_imp_exists (take_spec b1 num(digestBytes)#usize)
  rcases r with ⟨d, short⟩ | _
  swap; · simp [e, e2]
  obtain ⟨r, er, ⟨rfl, -⟩ | ⟨v, c, s, rfl, n, hv, -⟩⟩ := parameters_spec k
  · simp [e, e2, er]
  simp only [e, branch_ok, bind_tc_ok]
  simp only [e2, branch_ok, bind_tc_ok, Std.uncurry]
  simp only [er, branch_ok, bind_tc_ok]
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  obtain ⟨x, hx, e1⟩ := field8_eq_ok.1 (Option.some.inj h1).symm
  obtain ⟨-, e3⟩ := take_eq_ok.1 (Option.some.inj h2).symm
  cases q
  · simp [hr]
  · simp only [hr, if_true, branch_ok, bind_tc_ok, WP.spec_ok]
    intro _ _ o; cases o
    have : sV d = digestOf s := by rw [← hv, bV, ← deref_val]; exact of_decide_eq_true hq.symm
    exact ⟨c, s, x, n, hx, by rw [e1, ← this]; exact congrArg _ e3⟩

/-- Reading a stored key gives back the reference and the short key. -/
theorem unstore_stored (kref short : Str) (v : Buf) (h : short.length < 2 ^ 30)
    (e : refs.stored kref short = ok (.Ok v)) : refs.unstore v.deref = ok (.Ok (kref, short)) := by
  obtain ⟨_, e', h1, -⟩ := WP.spec_imp_exists (stored_spec kref short h)
  cases Result.ok_injective (e.symm.trans e')
  obtain ⟨c, s, x, n, hx, hv⟩ := h1 v rfl
  have inj {a b : Str} (h : sV a = sV b) : a = b := Slice.ext _ _ (bytesV_inj.1 h)
  obtain ⟨r, er, ⟨-, no⟩ | ⟨w, c', s', rfl, n', hw, lw⟩⟩ := parameters_spec kref
  · exact (no c s n).elim
  have ed : digestOf s = digestOf s' := by rw [names_unique n n']
  have ld : (digestOf s).length = num(digestBytes) := by rw [ed, ← hw, bV, bytesV_len]; exact lw
  obtain ⟨r, e1, g1, -⟩ := WP.spec_imp_exists (field8_spec v.deref)
  rw [show sV v.deref = _ from (congrArg bytesV (deref_val v)).trans hv, field8_eq_ok.2 ⟨x, hx, rfl⟩] at g1
  rcases r with ⟨k, b1⟩ | y
  swap; · obtain ⟨_, -, q⟩ := resV_err_eq g1; cases q
  obtain ⟨q1, q2⟩ := Prod.mk.inj (Except.ok.inj (Option.some.inj g1))
  obtain rfl := inj q1
  obtain ⟨r, e2, g2, -⟩ := WP.spec_imp_exists (take_spec b1 num(digestBytes)#usize)
  replace g2 := g2.trans (congrArg some (take_eq_ok.2 ⟨ld, q2⟩))
  rcases r with ⟨d, b2⟩ | y
  swap; · obtain ⟨_, -, q⟩ := resV_err_eq g2; cases q
  obtain ⟨q3, q4⟩ := Prod.mk.inj (Except.ok.inj (Option.some.inj g2))
  obtain rfl := inj q4
  obtain ⟨b, e3, g3⟩ := WP.spec_imp_exists (eq_spec d w.deref)
  obtain rfl : b = true := g3.trans (decide_eq_true (q3.trans (ed.trans (hw.symm.trans (congrArg bytesV (deref_val w)).symm))))
  unfold refs.unstore sylvanite_core.params.DIGEST_BYTES
  simp only [e1, branch_ok, bind_tc_ok]
  simp only [e2, branch_ok, bind_tc_ok, Std.uncurry]
  simp [er, e3, fail.check]

end Sylvanite.Impl.Pw
