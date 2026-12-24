import Refine.StatelessKeygen.Proof.PartyAKeep
/-! # Hellos, lists and forwards -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives branch_ok branch_err try_err)
open Lists

variable {E : Setting} {x : keygen.Party} {p : Party}
theorem serve_frame {p' : Party} {a} (h : E.serve p a = some p') : p'.disk = p.disk ∧ p'.sk = p.sk := by
  unfold Setting.serve at h
  split_ifs at h <;> cases h <;> exact ⟨rfl, rfl⟩
/-- One turn of the choice of hellos at party j. -/
def choose (E : Setting) (j : ℕ) (y : List Hello × Party) (h : Hello) : List Hello × Party :=
  if h.src ≠ j ∧ E.ValidHello h then (E.serve y.2 h).elim y (y.1 ++ [h], ·) else y
theorem take_step {α : Type} {l : List α} {i : ℕ} (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by simp

variable [Outside] (law : Laws E.toCalls)
include law
theorem choose_spec (h : Holds E x p) (hs : Slice keygen.seeds.Hello) (hl : hs.val.length ≤ 4)
    (hf : ∀ a ∈ hs.val, (toHello a).Fits) :
    keygen.Party.deal_loop0_loop0 ⟨0#usize, hs.len⟩ x hs (.new _) ⦃ x' c =>
      let y := (hs.val.map toHello).foldl (choose E p.disk.me) ([], p)
      c.val.map toHello = y.1 ∧ Holds E x' y.2 ∧ y.2.disk = p.disk ∧ y.2.sk = p.sk ∧ ∀ a ∈ c.val, (toHello a).Fits ⦄ := by
  unfold keygen.Party.deal_loop0_loop0
  have big := usize_big
  refine index_loop _ (fun k s => let y := ((hs.val.take k).map toHello).foldl (choose E p.disk.me) ([], p)
    s.2.val.map toHello = y.1 ∧ Holds E s.1 y.2 ∧ y.2.disk = p.disk ∧ y.2.sk = p.sk ∧ (∀ a ∈ s.2.val, (toHello a).Fits) ∧
      s.2.val.length ≤ k) _ _ _ _ (by simp) ⟨rfl, h, rfl, rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨z, c⟩ hi e ⟨h1, h2, h3, h4, h5, h6⟩
    have hi : i.val < hs.val.length := by simpa using hi
    simp only [keygen.Party.deal_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, take_step hi, List.map_append,
      List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at *
    generalize ((hs.val.take i.val).map toHello).foldl (choose E p.disk.me) ([], p) = y at *
    step as ⟨a, ea⟩
    rw [← ea]
    have fa : (toHello a).Fits := hf a (ea ▸ List.getElem_mem hi)
    have me : z.me.val = p.disk.me := h3 ▸ h2.me
    split
    · rename_i c1
      have c1 : (toHello a).src ≠ p.disk.me := by rw [← me]; simpa [UScalar.eq_equiv, toHello] using c1
      step with hello_valid_spec law a z.ids z.purpose h2.purpose.1 h2.purpose.2.1 fa as ⟨b, eb⟩
      split
      · rename_i c2
        rw [choose, if_pos ⟨c1, eb.1 c2⟩]
        step with serve_spec law h2 a fa as ⟨b1, z1, e1⟩
        split
        · rename_i c3
          rw [if_pos c3] at e1
          obtain ⟨p', ep, hp⟩ := e1
          rw [hello_copy, bind_tc_ok, ep]
          step as ⟨c', ec⟩
          refine ⟨_, rfl, by simp [ec, h1], hp, (serve_frame ep).1.trans h3, (serve_frame ep).2.trans h4, ?_, by simp [ec]; omega⟩
          intro u hu
          rcases List.mem_append.1 (ec ▸ hu) with hu | hu
          exacts [h5 u hu, List.mem_singleton.1 hu ▸ fa]
        · rename_i c3
          rw [if_neg c3] at e1
          obtain ⟨ep, rfl⟩ := e1
          rw [ep]
          exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, h5, by simp; omega⟩
      · rename_i c2
        rw [choose, if_neg fun z => c2 (eb.2 z.2)]
        exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, h5, by simp; omega⟩
    · rename_i c1
      have c1 : (toHello a).src = p.disk.me := by rw [← me]; simpa [UScalar.eq_equiv, toHello] using c1
      rw [choose, if_neg fun z => z.1 c1]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, h5, by simp; omega⟩
  · rintro it it' ⟨z, c⟩ e ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [keygen.Party.deal_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [Slice.len_val, Slice.length, List.take_length] at h1 h2 h3 h4
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, h5⟩
theorem deal_spec (h : Holds E x p) (hs : Slice keygen.seeds.Hello) (hl : hs.val.length ≤ 4)
    (hf : ∀ a ∈ hs.val, (toHello a).Fits) : keygen.Party.deal x hs ⦃ r x' => let y := E.onHellos p (hs.val.map toHello)
      Gives r y.1 (fun a b => toReply (.Deal a) = b ∧ GoodReply (.Deal a)) ∧ Holds E x' y.2 ⦄ := by
  unfold keygen.Party.deal keygen.Party.deal_loop0
  refine span_loop stepsSize _ (fun k s => ((hs.val.take k).map (·.from.val)).Nodup ∧
    ∀ i < 4, s.val[i]! = true ↔ i ∈ (hs.val.take k).map (·.from.val)) _ _ _ _ ⟨by simp, fun i hi => ?_⟩ ?_ ?_
  · interval_cases i <;> simp [Array.repeat]
  · rintro i it it' s - hi e ⟨h1, h2⟩
    have hi : i.val < hs.val.length := by simpa using hi
    simp only [keygen.Party.deal_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ea⟩
    have lt : a.from.val < 4 := (hf a (ea ▸ List.getElem_mem hi)).1
    step as ⟨b, eb⟩
    have eb' : b = s.val[a.from.val]! := by rw [eb]; simp [lt]
    split
    · rename_i c
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      have : ¬ ((hs.val.map toHello).map (·.src)).Nodup := fun n => by
        have m := (h2 _ lt).1 (eb' ▸ c)
        have := (n.sublist (((List.take_sublist (i.val + 1) hs.val).map toHello).map _))
        rw [take_step hi, ← ea, List.map_append, List.map_append, List.nodup_append] at this
        exact this.2.2 a.from.val (by simpa [toHello, Function.comp_def] using m) _ (by simp [toHello]) rfl
      simp only [Setting.onHellos, if_pos this]
      exact ⟨rfl, h⟩
    · rename_i c
      step as ⟨a', ea'⟩
      obtain rfl : a' = a := ea'.trans ea.symm
      step as ⟨s', es⟩
      have m := mt (h2 _ lt).2 (eb' ▸ c)
      refine .inl ⟨_, rfl, ?_, fun j hj => ?_⟩
      · rw [take_step hi, ← ea, List.map_append]
        exact List.Nodup.append h1 (by simp) (by simpa using m)
      · rw [take_step hi, ← ea, List.map_append, List.mem_append, ← h2 j hj, es]
        by_cases c2 : j = a'.from.val
        · subst c2; simp [lt]
        · simp [c2, Ne.symm c2]
  · rintro it it' s e ⟨h1, -⟩
    simp only [keygen.Party.deal_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have nd : ((hs.val.map toHello).map (·.src)).Nodup := by simpa [Function.comp_def, toHello] using h1
    step with choose_spec law h hs hl hf as ⟨z, c, e1, e2, e3, e4, e5⟩
    step with dealing_make_spec law z.me z.disk.draw z.disk.sigma z.sk.deref z.ids z.purpose c.deref e2.purpose.1 e2.purpose.2.1 e2.me_lt
      (by simpa [deref_val] using e5) as ⟨r, er⟩
    rw [deref_val, deref_val, e1, e2.own.2, e2.sigma, e2.me, e2.draw, e3, e4] at er
    simp only [Setting.onHellos, nd, not_true, if_false]
    change _ ⦃ r => ∃ y : core.result.Result keygen.seeds.Dealing Abort × keygen.Party, r = done y ∧ (Gives y.1 (Except.map _ (E.deal _ _ _ _ (List.foldl (choose E p.disk.me) _ _).1)) _ ∧
      Holds E y.2 (List.foldl (choose E p.disk.me) _ _).2) ⦄
    generalize E.deal _ _ _ _ _ = d at *
    rcases r with a | a <;> rcases d with b | b <;> try exact er.elim
    · simp only [branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ⟨by rw [← er.1]; rfl, er.2⟩, e2⟩
    · simp only [branch_err, try_err, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, er, e2⟩

end Refine.StatelessKeygen
