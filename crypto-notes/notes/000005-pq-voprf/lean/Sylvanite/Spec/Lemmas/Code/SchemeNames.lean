import Sylvanite.Spec.Lemmas.Code.BridgeCodec
import Sylvanite.Spec.Code.SchemeDefs
import Sylvanite.Spec.Lemmas.Eqns.Impl.SchemeDefs
/-! Names and lengths of the schemes. -/
open Aeneas Aeneas.Std sylvanite_core Result
namespace Sylvanite.Impl.Scheme
open Api

instance (a) : Decidable (Known a) := inferInstanceAs (Decidable (_ ∧ _))

theorem known_spec (code : U8) : scheme.known code ⦃ b => b = true ↔ Known code.val ⦄ := by
  unfold scheme.known Known
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem name_spec (s : U8) (h : Known s.val) : scheme.name s ⦃ v => v.val.map (·.val) = nameOf s.val ⦄ := by
  unfold scheme.name
  split
  case h_4 b c d =>
    have : s.val = 5 := by
      have t (n : U8) (c : s = n → False) : s.val ≠ n.val := fun e => c (by scalar_tac)
      have : s.val ≠ 2 := t _ b
      have : s.val ≠ 3 := t _ c
      have : s.val ≠ 4 := t _ d
      unfold Known at h; omega
    simp only [lift, bind_tc_ok, this]
    refine WP.spec_mono (Bridge.to_vec_spec _) fun v e => ?_
    simp only [e]; decide
  all_goals
    simp only [lift, bind_tc_ok]
    refine WP.spec_mono (Bridge.to_vec_spec _) fun v e => ?_
    simp only [e]; decide

theorem equal_upper_spec (a b : Slice U8) :
    scheme.equal_upper a b ⦃ r => r = true ↔ b.val.map upper = a.val.map (·.val) ⦄ := by
  unfold scheme.equal_upper scheme.equal_upper_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ if p.1 then a.length = b.length ∧
      (b.val.take p.2.val).map upper = (a.val.take p.2.val).map (·.val) else b.val.map upper ≠ a.val.map (·.val))
  · rintro ⟨same, i⟩ ⟨h1, h2⟩
    unfold scheme.equal_upper_loop.body
    cases same
    · simpa using h2
    obtain ⟨l, h2⟩ := h2
    dsimp only at *
    rw [if_pos rfl]
    split
    · have hi : i.val < a.val.length := by scalar_tac
      have hi' : i.val < b.val.length := by scalar_tac
      step as ⟨c, hc⟩
      have : (if 97#u8 ≤ c then if c ≤ 122#u8 then c - 32#u8 else ok c else ok c) ⦃ u => u.val = upper c ⦄ := by
        unfold upper
        split
        · split
          · step as ⟨u, hu⟩
            rw [if_pos (by scalar_tac)]; scalar_tac
          · simp only [WP.spec_ok]; rw [if_neg (by scalar_tac)]
        · simp only [WP.spec_ok]; rw [if_neg (by scalar_tac)]
      step with this as ⟨u, hu⟩
      step as ⟨x, hx⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      split
      · rename_i e
        obtain rfl : x = u := by simpa using e
        rw [hj, List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hi', List.map_append,
          List.map_append, h2, ← hc, ← hx]
        exact ⟨l, by simp [hu]⟩
      · rename_i e
        intro q
        have := congrArg (·[i.val]?) q
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
          Option.some.injEq, ← hc, ← hx, ← hu] at this
        exact e (by simp; scalar_tac)
    · have : i.val = a.val.length := by scalar_tac
      have l' : a.val.length = b.val.length := l
      rw [this, List.take_length, l', List.take_length] at h2
      simpa using h2
  · refine ⟨by simp, ?_⟩
    dsimp only
    split
    · rename_i e
      exact ⟨by simp at e; scalar_tac, by simp⟩
    · rename_i e
      intro q
      have := congrArg List.length q
      simp at this e; scalar_tac

theorem nameOf_inj : ∀ a < 6, ∀ b < 6, Known a → Known b → nameOf a = nameOf b → a = b := by
  decide +kernel

theorem code_of_spec (text : Slice U8) : scheme.code_of text ⦃ r => ∀ code : U8,
    r = some code ↔ Known code.val ∧ text.val.map upper = nameOf code.val ⦄ := by
  unfold scheme.code_of scheme.code_of_loop
  simp only [sylvanite_ct.public_slice, bind_tc_ok]
  have k2 {c : ℕ} (h : Known c) : 2 ≤ c ∧ c < 6 := by unfold Known at *; omega
  apply loop.spec_decr_nat (fun (p : Option U8 × U8) => 6 - p.2.val)
    (fun p => 2 ≤ p.2.val ∧ p.2.val ≤ 6 ∧ ∀ code : U8, p.1 = some code ↔
      code.val < p.2.val ∧ Known code.val ∧ text.val.map upper = nameOf code.val)
  · rintro ⟨r, c⟩ ⟨h0, h1, h2⟩
    unfold scheme.code_of_loop.body
    dsimp only at *
    split
    · have k : Known c.val := ⟨h0, by scalar_tac⟩
      step with name_spec c k as ⟨v, hv⟩
      step with equal_upper_spec as ⟨b1, e1⟩
      rw [show v.deref.val = v.val by simp [alloc.vec.Vec.deref], hv] at e1
      have : (if b1 = true then ok (some c) else ok r) ⦃ r' =>
          r' = if text.val.map upper = nameOf c.val then some c else r ⦄ := by
        split <;> simp_all
      step with this as ⟨r', hr⟩
      step as ⟨c', hc⟩
      refine ⟨by scalar_tac, by scalar_tac, fun code => ?_, by scalar_tac⟩
      rw [hr, hc]
      split
      · rename_i g
        refine ⟨fun e => by cases e; exact ⟨by omega, k, g⟩, fun ⟨_, k', e⟩ => ?_⟩
        have := nameOf_inj _ (k2 k).2 _ (k2 k').2 k k' (g.symm.trans e)
        congr 1; scalar_tac
      · rename_i g
        rw [h2]
        refine ⟨fun q => ⟨by omega, q.2⟩, fun q => ⟨?_, q.2⟩⟩
        have : code.val ≠ c.val := fun e => g (e ▸ q.2.2)
        omega
    · simp only [WP.spec_ok]
      intro code
      rw [h2]
      exact ⟨fun q => q.2, fun q => ⟨by have := (k2 q.1).2; scalar_tac, q⟩⟩
  · exact ⟨by simp, by simp, fun code => ⟨nofun, fun ⟨a, k, _⟩ => by have := (k2 k).1; simp at a; omega⟩⟩

/-- What `shape` needs of a suite. -/
def Small (s : params.Suite) : Prop := Tame s ∧ s.n_main.val ≤ 31 ∧ (sizesN s).maxReq < 2 ^ 20 ∧ (sizesN s).resp < 2 ^ 20
instance (s) : Decidable (Small s) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 4000 in
theorem suite_small {id : U8} {s} (e : suites.suite id = ok (some s)) : Small s := by
  unfold suites.suite at e
  split at e <;> cases Result.ok_injective e <;> decide +kernel

theorem suite_known {id : U8} : (Known id.val ∧ ∃ s, suites.suite id = ok (some s)) ∨
    ¬ Known id.val ∧ suites.suite id = ok none := by
  unfold suites.suite
  split
  case h_5 b c d e =>
    have t (n : U8) (q : id = n → False) : id.val ≠ n.val := fun e => q (by scalar_tac)
    have : id.val ≠ 2 := t _ b
    have : id.val ≠ 3 := t _ c
    have : id.val ≠ 4 := t _ d
    have : id.val ≠ 5 := t _ e
    exact .inr ⟨by unfold Known; omega, rfl⟩
  all_goals exact .inl ⟨by decide, _, rfl⟩

theorem suite_some (id : U8) (h : Known id.val) : ∃ s, suites.suite id = ok (some s) :=
  suite_known.elim (·.2) fun n => (n.1 h).elim

theorem naming : Naming where
  known := known_spec
  label := name_spec
  codeOf := code_of_spec
  unknown code h := by simp only [scheme.shape, (suite_known.resolve_left fun k => h k.1).2, bind_tc_ok]
  shape code h := by
    obtain ⟨s, es⟩ := suite_some code h
    obtain ⟨t, -⟩ := suite_small es
    refine ⟨s, es, ?_⟩
    simp only [scheme.shape, bind_tc_ok, es]
    step with max_pk_spec t as ⟨i5, e5⟩
    step with min_req_spec t as ⟨i6, e6, _⟩
    step with max_req_spec t as ⟨i9, e9⟩
    step with resp_spec t as ⟨i11, e11⟩
    refine ⟨_, rfl, rfl, ?_, by simp, rfl, by unfold params.REF_LEN; rfl, e5, e6, e9, e11⟩
    simp only [decide_eq_true_eq]; scalar_tac

end Sylvanite.Impl.Scheme
