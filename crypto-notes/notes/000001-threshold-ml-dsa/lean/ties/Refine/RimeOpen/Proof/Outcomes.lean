import Refine.RimeOpen.Proof.Outcome
/-! # open.rs: all attempts of Sign -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
attribute [local irreducible] valuesAt gaussianSample floorOn short Rime.le outcome sumTest steerAt
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
variable {r : open.OpenRevealed} {k : Token ℓ (φ.world κ)} {c : Content ℓ}
/-- The first m outcomes R stand in o. -/
def Noted (R : Fin ℓ.K → Outcome) (m : ℕ) (o : open.Outcomes) : Prop := o.codes.val.length = m ∧ o.responses.val.length = 3200 * m ∧
  ∀ j : Fin ℓ.K, j.val < m → (o.codes.val[j.val]!).val = codeOf (R j) ∧
    (codeOf (R j) = 1 → ((bytes o.responses.val).drop (3200 * j.val)).take 3200 = outcomeBytes (R j))
omit X in
theorem Noted.next {R : Fin ℓ.K → Outcome} {m : Fin ℓ.K} {o o' : open.Outcomes} (h : Noted R m o) {d : U8} {y : Bytes}
    (h1 : o'.codes.val = o.codes.val ++ [d]) (h2 : d.val = codeOf (R m)) (h3 : bytes o'.responses.val = bytes o.responses.val ++ y)
    (h4 : y.length = 3200) (h5 : codeOf (R m) = 1 → y = outcomeBytes (R m)) : Noted R (m + 1) o' := by
  have l := of_bytes h3
  have l0 : (bytes o.responses.val).length = 3200 * m := by rw [Rust.bytes_length, h.2.1]
  refine ⟨by simp [h1, h.1], by rw [l, List.length_append, l0, h4]; ring, fun j hj => ?_⟩
  rw [h1, Steer.push_get h.1 _ _ hj, h3]
  split_ifs with e
  · obtain rfl : j = m := Fin.ext e
    exact ⟨h2, fun u => by rw [List.drop_left' l0, List.take_of_length_le h4.le, h5 u]⟩
  · have : j.val + 1 ≤ m.val := by omega
    refine ⟨(h.2.2 j this).1, fun u => ?_⟩
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h.2.1]; omega), (h.2.2 j this).2 u]
theorem outcomes_spec (hX : Computes φ O) (h : Ready O x g a) (hr : IsRevealed O g a r k c) (v : open.Values)
    (hv : IsValues g a k x.g.row v (valuesAt O g a k).tau) (picks : Slice (Option rime.steer.Pick)) {mu W p} (hp : ArePicks g picks.val mu W p) :
    open.Signer.outcomes x r v picks ⦃ o => Noted (fun m => (resultAt O g a k.S c (valuesAt O g a k) p m).1) ℓ.K o ∧
      IsSums o.sums (answersAt O g a k.S c (valuesAt O g a k) p ℓ.K) ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem; have h5 := h.keyed.row.level.l'; have := hp.1
  unfold open.Signer.outcomes open.Signer.outcomes_loop
  refine spec_bind (wiped_spec _ _) fun w0 e0 => ?_
  step as ⟨i, hi⟩
  have : i.val * picks.len.val ≤ Usize.max := by rw [hi, h5, Slice.len_val, Slice.length, hp.1]; omega
  step as ⟨i1, hi1⟩
  refine spec_bind (wiped_spec _ _) fun w1 e1 => spec_bind (sums_new h.keyed.row.level) fun s hs' => ?_
  refine index_loop _ (fun m o => Noted (fun m => (resultAt O g a k.S c (valuesAt O g a k) p m).1) m o ∧
    IsSums o.sums (answersAt O g a k.S c (valuesAt O g a k) p m)) _ _ _ _ (by simp) ⟨⟨by simp [e0], by simp [e1], by simp⟩, hs'⟩ ?_ ?_
  · intro m it it' o hm e ⟨n1, n2⟩
    have hk : m.val < ℓ.K := by simp at hm; omega
    have step' : answersAt O g a k.S c (valuesAt O g a k) p (m.val + 1) = answersAt O g a k.S c (valuesAt O g a k) p m.val ++
        (answerOf (p ⟨m, hk⟩) (resultAt O g a k.S c (valuesAt O g a k) p ⟨m, hk⟩)).toList := by
      rw [answersAt, take_next hk, List.filterMap_append, ← answersAt, List.filterMap_cons]; split <;> simp [*]
    have few : (answersAt O g a k.S c (valuesAt O g a k) p m.val).length < 256 :=
      (List.length_filterMap_le ..).trans_lt (by simp; omega)
    have a1 := n1.1; have a2 := n1.2.1
    unfold open.Signer.outcomes_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index _ m (by omega)) fun q hq => ?_
    have rel := hp.2 ⟨m, hk⟩
    rw [show picks.val[(⟨m.val, hk⟩ : Fin ℓ.K).val]! = q from hq.symm] at rel
    generalize ep : p ⟨m, hk⟩ = z at rel step'
    cases rel with
    | none =>
      have er : resultAt O g a k.S c (valuesAt O g a k) p ⟨m, hk⟩ = (.idle, 0) := by rw [resultAt, ep]; rfl
      step as ⟨v11, e2⟩
      step as ⟨i17, e3⟩
      step as ⟨i18, e4⟩
      have : i17.val * i18.val ≤ Usize.max := by rw [e3, h5, e4]; omega
      step as ⟨i19, e5⟩
      refine spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ rfl) fun v13 e6 => (spec_ok _).2 ⟨_, rfl,
        n1.next (m := ⟨m, hk⟩) (y := List.replicate 3200 0) e2 (by rw [er]; rfl) ?_ List.length_replicate (by rw [er]; rintro ⟨⟩), ?_⟩
      · dsimp only
        rw [e6, e5, e3, h5, e4, List.resize, if_pos (by omega), List.take_of_length_le (by omega), bytes_append, a2,
          show 640 * 5 * (m.val + 1) - 3200 * m.val = 3200 by omega]
        simp only [bytes, List.map_replicate]; rfl
      · rw [step']; simpa [answerOf] using n2
    | @some q' y rel =>
      obtain ⟨l1, l2⟩ := live_at hr.live ⟨m, hk⟩
      refine spec_bind (vec_index _ m (by omega)) fun j hj => ?_
      refine spec_bind (outcome_spec hX h hr v hv j (i := live ℓ.K c.pick ⟨m, hk⟩) (hj ▸ l2) q' (chal_of rel) o n2 few (by omega) (by omega))
        fun o' ⟨⟨d, d1, d2⟩, ⟨b, b1, b2, b3⟩, b4⟩ => (spec_ok _).2 ?_
      rw [rel.c.1] at d2 b3 b4
      have er := resultAt.eq_1 O g a k.S c (valuesAt O g a k) p ⟨m, hk⟩
      rw [ep, Option.elim_some] at er
      dsimp only at er
      rw [← er] at d2 b3 b4
      refine ⟨_, rfl, n1.next (m := ⟨m, hk⟩) d1 d2 b1 b2 b3, ?_⟩
      rw [step']
      generalize resultAt O g a k.S c (valuesAt O g a k) p ⟨m, hk⟩ = R at b4 ⊢
      obtain ⟨_ | _ | _ | _, _⟩ := R <;> exact b4
  · intro it it' o e hI
    unfold open.Signer.outcomes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hp.1] using hI⟩
end Rime.Tie.OpenTie
