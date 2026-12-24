import Refine.StatelessKeygen.Proof.PartyABase
import Refine.StatelessKeygen.Proof.Key
/-! # Changes of a view, MACs for all peers, and the steps that change nothing -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives try_err branch_ok branch_err)

section
variable {E : Setting} {x : keygen.Party} {p : Party}
theorem IsView.carry {r v} {p' : Party} (h : IsView E p r v) (e1 : p'.disk.me = p.disk.me) (e2 : p'.disk.σ = p.disk.σ)
    (e3 : p'.disk.parts = p.disk.parts) (e4 : v.cubes ≠ [] ∨ v.t ≠ [] → p'.disk.commits ≠ none) : IsView E p' r v :=
  { h with
    keys := by rw [Setting.pair, e1, e2, e3]; exact h.keys
    rounds := by rw [e1]; exact h.rounds
    bound := e4 }
theorem Holds.setView (h : Holds E x p) {r v} (hv : IsView E p r v) :
    Holds E { x with run := some r } { p with view := some v } := { h with view := hv.carry rfl rfl rfl hv.bound }
/-- The run after forget_check. -/
def forgot (r : keygen.Run) : keygen.Run :=
  { r with proof := none, provers := .new _, proofs := .new _, ends := .new _, vector := .new _, o3 := .new _, factors := none,
           t_vector := .new _ }
theorem forget_eq (r : keygen.Run) : keygen.forget_check r = ok (forgot r) := rfl
theorem IsView.forget {r : keygen.Run} {v} (h : IsView E p r v) : IsView E p (forgot r) v.forget := by
  refine { h with values := ?_, proofs := ?_, proved := ?_, ended := ?_, cubed := ?_, keyed := ?_, bound := ?_ }
  · obtain ⟨a, b⟩ := h.values
    simp only [vectors, List.map_cons, List.cons.injEq, List.map_nil, List.mem_cons, forall_eq_or_imp] at a b ⊢
    have e : GoodVector (alloc.vec.Vec.new U32) := by simp [GoodVector, Low]
    exact ⟨⟨a.1, rfl, rfl, rfl, rfl, trivial⟩, b.1, e, e, e, e, by simp⟩
  all_goals simp [View.forget, forgot]
theorem IsView.vals {r : keygen.Run} {v} (h : IsView E p r v) : vals r.o2.val = v.o₂ ∧ vals r.ends.val = v.ends ∧
    vals r.vector.val = v.cubes ∧ vals r.t_vector.val = v.t ∧ vals r.o3.val = v.o₃ := by
  simpa [vectors] using h.values.1
theorem IsView.good {r : keygen.Run} {v} (h : IsView E p r v) : GoodVector r.o2 ∧ GoodVector r.ends ∧
    GoodVector r.vector ∧ GoodVector r.t_vector ∧ GoodVector r.o3 := by
  simpa using h.values.2
theorem values_of {a b c d e : alloc.vec.Vec U32} {A B C D F} (h : vals a.val = A ∧ vals b.val = B ∧ vals c.val = C ∧
    vals d.val = D ∧ vals e.val = F) (g : GoodVector a ∧ GoodVector b ∧ GoodVector c ∧ GoodVector d ∧ GoodVector e) :
    vectors [a, b, c, d, e] = [A, B, C, D, F] ∧ ∀ x ∈ [a, b, c, d, e], GoodVector x := by
  simpa [vectors] using And.intro h g
theorem IsView.two {r : keygen.Run} {v} (h : IsView E p r v) (n : v.o₁ ≠ none) :
    List.Forall₂ IsRound r.products.val (first 2 (E.rounds p.disk.me v)) := by simpa [n] using h.rounds
theorem IsView.length {r : keygen.Run} {v} (h : IsView E p r v) : r.products.val.length = if v.o₁ = none then 1 else 2 := by
  simpa using h.rounds.length_eq
theorem IsView.round {r : keygen.Run} {v} (h : IsView E p r v) (i : ℕ) (hi : i < r.products.val.length) :
    IsRound r.products.val[i] (E.rounds p.disk.me v i) := by
  have := (List.forall₂_iff_get.1 h.rounds).2 i hi (h.rounds.length_eq ▸ hi)
  simpa [first] using this
end

theorem vec_deref {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp
theorem _root_.Refine.Stateless.Gives.cases {α β : Type} {r : core.result.Result α Abort} {e : Except Abort β} {R : α → β → Prop}
    (h : Gives r e R) : (∃ a b, r = .Ok a ∧ e = .ok b ∧ R a b) ∨ ∃ a, r = .Err a ∧ e = .error a := by
  cases r <;> cases e <;> simp_all [Gives]
theorem toKeys_nth (a : Std.Array (Option (Std.Array U8 32#usize)) 4#usize) (j : ℕ) (hj : j < a.val.length) :
    toKeys a j = a.val[j].map (bytes ·.val) := by simp [toKeys, List.getElem?_eq_getElem hj]
abbrev RustTags := Std.Array (Std.Array U8 32#usize) 4#usize
/-- One turn of a loop that writes a MAC at the place of each peer whose pair key is held. -/
def tagsTurn (me : Usize) (a : Std.Array (Option (Std.Array U8 32#usize)) 4#usize)
    (g : Std.Array U8 32#usize → Usize → Result (Std.Array U8 32#usize)) (it : core.ops.range.Range Usize) (t : RustTags) :
    Result (ControlFlow (core.ops.range.Range Usize × RustTags) RustTags) := do
  let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
  match o with
  | none => ok (done t)
  | some j =>
    let o1 ← Array.index_usize a j
    match o1 with
    | none => ok (cont (it1, t))
    | some k =>
      if j != me
      then
        let a1 ← g k j
        let a2 ← Array.update t j a1
        ok (cont (it1, a2))
      else ok (cont (it1, t))
theorem tags_loop (me : Usize) (a : Std.Array (Option (Std.Array U8 32#usize)) 4#usize)
    (g : Std.Array U8 32#usize → Usize → Result (Std.Array U8 32#usize)) (f : Bytes → ℕ → Bytes)
    (hg : ∀ k (j : Usize), j.val < 4 → g k j ⦃ r => bytes r.val = f (bytes k.val) j.val ⦄) :
    loop (fun (it, t) => tagsTurn me a g it t) (⟨0#usize, params.PARTIES⟩, Array.repeat 4#usize (Array.repeat 32#usize 0#u8))
      ⦃ t => strings t.val = tagsFor (toKeys a) me.val f ⦄ := by
  have h4 := parties
  refine index_loop _ (fun k t => ∀ j < 4, bytes (t.val[j]!).val =
    if j < k then (if j = me.val then zeros 32 else (toKeys a j).elim (zeros 32) (f · j)) else zeros 32) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro j hj
    interval_cases j <;> simp [zeros, bytes] <;> rfl
  · intro i it it' t hi e ht
    have hi : i.val < 4 := by omega
    have keep (z : (if i.val = me.val then zeros 32 else (toKeys a i.val).elim (zeros 32) (f · i.val)) = zeros 32) :
        ∀ j < 4, bytes (t.val[j]!).val = if j < i.val + 1 then
          (if j = me.val then zeros 32 else (toKeys a j).elim (zeros 32) (f · j)) else zeros 32 := fun j hj => by
      rw [ht j hj]
      rcases Nat.lt_trichotomy j i.val with c | c | c
      · rw [if_pos c, if_pos (show j < i.val + 1 by omega)]
      · rw [if_neg (show ¬ j < i.val by omega), if_pos (show j < i.val + 1 by omega), c, z]
      · rw [if_neg (show ¬ j < i.val by omega), if_neg (show ¬ j < i.val + 1 by omega)]
    simp only [tagsTurn, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨o, eo⟩
    have ek := toKeys_nth a i.val (by simpa using hi)
    rw [← eo] at ek
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, keep (by simp [ek])⟩
    | some k =>
      by_cases c : i.val = me.val
      · have : ¬ (i != me) = true := by simp [UScalar.eq_equiv, c]
        simp only [this, if_false]
        exact (spec_ok _).2 ⟨_, rfl, keep (by simp [c])⟩
      · have : (i != me) = true := by simp [UScalar.eq_equiv, c]
        simp only [this, if_true]
        step with hg k i hi as ⟨y, ey⟩
        step as ⟨t', et⟩
        refine ⟨_, rfl, fun j hj => ?_⟩
        by_cases d : j = i.val
        · subst d; simp [et, ek, c, ey, hi]
        · rw [et, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d),
            ← List.getElem!_eq_getElem?_getD, ht j hj]
          split_ifs <;> first | rfl | omega
  · intro it it' t e ht
    simp only [tagsTurn, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [strings, tagsFor]) fun j h1 h2 => ?_⟩
    have hj : j < 4 := by simpa [strings] using h1
    have := ht j hj
    rw [h4, if_pos hj, getElem!_pos t.val j (by simpa using hj)] at this
    simpa [strings, tagsFor, four] using this

variable [Outside] {E : Setting} (law : Laws E.toCalls) {x : keygen.Party} {p : Party}
include law
theorem party_sign_proof_spec (h : Holds E x p) : keygen.Party.sign_proof x ⦃ r x' => Did E (E.onSignProof p) r x' ⦄ := by
  have big := usize_big
  unfold keygen.Party.sign_proof Setting.onSignProof
  rcases run_cases law h with ⟨r, v, back, -, -, hv, on, e, -, -⟩ | ⟨back, on, e, -, -⟩
  swap
  · simp only [e, on, bind_tc_ok, branch_err, try_err]; exact (spec_ok _).2 (Did.refuse h _)
  simp only [e, on, bind_tc_ok, branch_ok, core.option.Option.as_ref, ← hv.proofs.1]
  cases ep : r.proof with
  | none => exact (spec_ok _).2 (Did.refuse h _)
  | some π =>
    have gp := hv.proofs.2.2 π (by simp [ep])
    simp only [Option.map_some, Option.elim_some]
    step as ⟨c, ec⟩
    step as ⟨s, es⟩
    step as ⟨c1, e1, l1⟩
    step as ⟨b, eb, lb⟩
    have l1 : c1.bytes.val.length = 64 := by simpa [ec, es] using l1
    step with code_string_spec c1 b.deref (by rw [vec_deref]; omega) as ⟨c2, e2, l2⟩
    step as ⟨s3, es3⟩
    have l : c2.bytes.val.length ≤ 2 ^ 30 := by rw [vec_deref] at l2; omega
    refine spec_bind (sign_spec law x.sk.deref x.ids x.purpose x.me s3 c2.bytes.deref h.purpose.1 h.purpose.2.1 h.me_lt (by simp [es3]) (by simpa using l))
      fun y ey => ?_
    have := ey "proof" (by rw [es3]; rfl)
    simp only [vec_deref, e2, e1, ec, es, eb, bytes_nil, List.nil_append, to_slice_val, hv.views.2.2.2.1, h.own.2, h.me] at this
    rcases this.cases with ⟨a, b, rfl, eb, ab⟩ | ⟨a, rfl, eb⟩
    · simp only [branch_ok, bind_tc_ok, eb]
      exact (spec_ok _).2 ⟨⟨by rw [← ab.1]; rfl, ab.2⟩, h⟩
    · simp only [branch_err, try_err, bind_tc_ok, eb]
      exact (spec_ok _).2 (Did.refuse h _)
theorem on_view_spec (h : Holds E x p) (s a) (g : GoodStep s) : keygen.Party.on_view x s a ⦃ r => match r with
    | .Ok _ => E.request p (.on (bytes a.val) (toStep s)) = E.step p (toStep s)
    | .Err e => E.request p (.on (bytes a.val) (toStep s)) = (.error e, p) ⦄ := by
  unfold keygen.Party.on_view Setting.request
  rcases run_cases law h with ⟨r, v, back, -, -, hv, on, e, -, -⟩ | ⟨back, on, e, -, -⟩
  swap
  · simp only [e, on, bind_tc_ok, branch_err, try_err]; exact (spec_ok _).2 rfl
  obtain ⟨e0, e1, e2, e3, e4⟩ := hv.views
  simp only [e, on, bind_tc_ok, branch_ok]
  cases s <;> simp only [toStep, Setting.viewFor, array_ne, bind_tc_ok, ← e0, ← e1, ← e2, ← e3, ← e4, bytes_inj] <;>
    first | exact (spec_ok _).2 rfl | (split <;> simp_all [arr_ext])

end Refine.StatelessKeygen
