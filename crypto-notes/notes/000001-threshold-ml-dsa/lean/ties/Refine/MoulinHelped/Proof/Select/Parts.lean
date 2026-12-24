import Refine.MoulinHelped.Proof.Select.Cover
import Refine.MoulinHelped.Proof.Select.Map
import Refine.MoulinHelped.Proof.Select.Match
open MoulinMajority MoulinHelped
/-! # The parts of a pick -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
variable {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G}

theorem leave_spec (R : Committee G ρ n t σ) (hn : n ≤ 128) (p : Selector G) (l : Slice (U8 × U8)) (queue : Slice U8) (spare : Usize)
    (out : U128) (work : Usize) (hp : p.disputes = pairsOf σ l.val) (hl : Plain n l.val) (hq : Indexed n queue.val)
    (ho : bits out ⊆ Icc 1 n) (hs : spare.val ≤ 128) (hw : work.val ≤ 2 ^ 30) :
    select.leave l queue spare out work ⦃ o w => w.val ≤ work.val ∧ work.val ≤ w.val + queue.val.length * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) ∧
      match o with
      | some r => bits r ⊆ Icc 1 n ∧ bits out ⊆ bits r ∧
          ∀ z, leave p z spare.val (partiesOf σ queue.val).reverse ((bits out).image σ) = (bits r).image σ
      | none => work.val < queue.val.length * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) ⦄ := by
  unfold select.leave select.leave_loop
  refine loop.spec_decr_nat (fun x => x.2.2.val) (fun x => x.2.2.val ≤ queue.val.length ∧ x.2.1.val ≤ work.val ∧
    work.val ≤ x.2.1.val + (queue.val.length - x.2.2.val) * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) ∧ bits x.1 ⊆ Icc 1 n ∧ bits out ⊆ bits x.1 ∧
    ∀ z, leave p z spare.val (partiesOf σ queue.val).reverse ((bits out).image σ) =
      leave p z spare.val (partiesOf σ (queue.val.take x.2.2.val)).reverse ((bits x.1).image σ)) _ _ _ ?_ (by simp [ho])
  rintro ⟨o, w, k⟩ ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6
  have hB : (queue.val.length - k.val) * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) ≤ queue.val.length * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  simp only [select.leave_loop.body]
  split_ifs with hk
  · have hk' : 0 < k.val := hk
    step as ⟨k1, hk1⟩
    have hk2 : k1.val < queue.val.length := by omega
    have hB1 : (queue.val.length - k1.val) * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) =
        (queue.val.length - k.val) * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) + 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) := by
      rw [← Nat.succ_mul]; congr 1; omega
    have hB2 : (queue.val.length - k1.val) * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) ≤ queue.val.length * 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hi := hq _ (List.getElem_mem hk2)
    step as ⟨i, hi'⟩
    step as ⟨b, hb⟩
    step as ⟨more, hm⟩
    have em : bits more = insert i.val (bits o) := by rw [bits_or_of hm, hb, union_comm]; rfl
    have hm' : bits more ⊆ Icc 1 n := em ▸ insert_subset (mem_Icc.2 (hi' ▸ hi)) h4
    have key (z : Search G) : leave p z spare.val (partiesOf σ queue.val).reverse ((bits out).image σ) =
        if (∃ U, IsCover (edges (amongL l.val (bits more))).toFinset U ∧ (#U : ℤ) ≤ spare.val - #(bits more)) then
          leave p z spare.val (partiesOf σ (queue.val.take k1.val)).reverse ((bits more).image σ) else (bits o).image σ := by
      rw [h6, show k.val = k1.val + 1 by omega, take_snoc hk2, partiesOf_append, List.reverse_append, ← hi']
      show leave p z _ (σ i.val :: _) _ = _
      rw [leave, ← image_insert, ← em, hp, R.among_pairsOf hl hm', R.card_image hm']
      simp only [R.search_some z (hl.sub (amongL_sublist _ _).subset)]
      rfl
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    rcases d with _ | places
    · refine (spec_ok _).2 ⟨h2, by dsimp only; omega, h4, h5, fun z => ?_⟩
      rw [key, if_neg]; rintro ⟨U, -, hU⟩
      dsimp only at hd; omega
    · dsimp only at hd ⊢
      have hl' := hl.mono hn
      step as ⟨v, hv⟩
      have hv' : Plain 128 (alloc.vec.Vec.deref v).val := by rw [deref_val, hv]; exact hl'.sub (amongL_sublist _ _).subset
      have hpl : 2 ^ (depth (amongL l.val (bits more)) places.val + 1) ≤ 2 ^ (depth (amongL l.val (bits out)) spare.val + 1) :=
        depth_le (amongL_anti _ (h5.trans (em ▸ subset_insert _ _))) (by omega)
      step as ⟨r, w1, hr, hw1, hw2⟩
      rw [deref_val, hv] at hr hw2
      cases r with
      | Found U =>
        refine (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hm',
          h5.trans (em ▸ subset_insert _ _), fun z => ?_, by dsimp only; omega⟩
        rw [key, if_pos ⟨_, hr.1, by have := hr.2.1; omega⟩]
      | Over =>
        refine (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega, h4, h5, fun z => ?_⟩
        rw [key, if_neg]; rintro ⟨U, hU, hU'⟩
        have := hr U hU; omega
      | Unknown =>
        have : w.val < 2 ^ (depth _ _ + 1) := hr
        exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · have hk' : k.val = 0 := by have : ¬ 0 < k.val := hk; omega
    refine (spec_ok _).2 ⟨h2, by omega, h4, h5, fun z => ?_⟩
    rw [h6, hk']; rfl

def Misses (l listed : List (U8 × U8)) (places : ℤ) (j : ℕ) : Prop :=
  ∀ W, IsCover (edges (amongL l (endsOf (listed.take j)))).toFinset W → places - 2 * j < #W
theorem widest_spec (l listed : Slice (U8 × U8)) (places work : Usize) (hl : Plain 128 l.val) (hd : Plain 128 listed.val)
    (hn : listed.val.length ≤ 64) (hp : places.val ≤ 128) (hw : work.val ≤ 2 ^ 30) :
    select.widest l listed places work ⦃ r w => match r.2 with
      | .Found U => r.1.val ≤ listed.val.length ∧ 2 * r.1.val + #(bits U) ≤ places.val ∧
          IsLeastCover (edges (amongL l.val (endsOf (listed.val.take r.1.val)))).toFinset (bits U) ∧ bits U ⊆ endsOf l.val ∧
          ∀ j, r.1.val < j → j ≤ listed.val.length → Misses l.val listed.val places.val j
      | .Over => ∀ j ≤ listed.val.length, Misses l.val listed.val places.val j
      | .Unknown => work.val < 65 * 2 ^ (depth l.val places.val + 1) ⦄ := by
  unfold select.widest
  step as ⟨j0, hj0⟩
  have : select.widest_loop l listed places work j0 ⦃ j c w => match c with
      | .Found U => j.val ≤ listed.val.length ∧ 2 * j.val + #(bits U) ≤ places.val ∧
          IsLeastCover (edges (amongL l.val (endsOf (listed.val.take j.val)))).toFinset (bits U) ∧ bits U ⊆ endsOf l.val ∧
          ∀ j', j.val < j' → j' ≤ listed.val.length → Misses l.val listed.val places.val j'
      | .Over => ∀ j ≤ listed.val.length, Misses l.val listed.val places.val j
      | .Unknown => work.val < 65 * 2 ^ (depth l.val places.val + 1) ⦄ := by
    unfold select.widest_loop
    refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.2.val ≤ listed.val.length + 1 ∧ x.1.val ≤ work.val ∧
      work.val ≤ x.1.val + (65 - x.2.val) * 2 ^ (depth l.val places.val + 1) ∧
      ∀ j, x.2.val ≤ j → j ≤ listed.val.length → Misses l.val listed.val places.val j) _ _ _ ?_
      ⟨by simp at hj0 ⊢; omega, le_rfl, by simp, fun j h1 h2 => by simp at hj0 h1; omega⟩
    rintro ⟨w, j⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [select.widest_loop.body]
    split_ifs with hj
    · have hj' : 0 < j.val := hj
      step as ⟨j1, hj1⟩
      have hB : (65 - j1.val) * 2 ^ (depth l.val places.val + 1) = (65 - j.val) * 2 ^ (depth l.val places.val + 1) + 2 ^ (depth l.val places.val + 1) := by
        rw [← Nat.succ_mul]; congr 1; omega
      have hB2 : (65 - j1.val) * 2 ^ (depth l.val places.val + 1) ≤ 65 * 2 ^ (depth l.val places.val + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have next (h : Misses l.val listed.val places.val j1.val) (x : ℕ) (a : j1.val ≤ x) (b : x ≤ listed.val.length) :
          Misses l.val listed.val places.val x := by
        rcases a.eq_or_lt with rfl | a
        exacts [h, h4 x (by omega) b]
      step as ⟨i, hi⟩
      split_ifs with hi'
      · have hi2 : i.val ≤ places.val := hi'
        step as ⟨s, hs⟩
        have hs' : s.val = listed.val.take j1.val := by simpa [List.slice] using hs
        have : Plain 128 s.val := hs' ▸ hd.sub (List.take_subset _ _)
        step as ⟨e, he⟩
        step as ⟨v, hv⟩
        have hv' : Plain 128 (alloc.vec.Vec.deref v).val := by rw [deref_val, hv]; exact hl.sub (amongL_sublist _ _).subset
        step as ⟨i2, hi2'⟩
        step as ⟨i3, hi3⟩
        have hpl : 2 ^ (depth (amongL l.val (endsOf (listed.val.take j1.val))) i3.val + 1) ≤ 2 ^ (depth l.val places.val + 1) :=
          depth_le (amongL_sublist _ _) (by omega)
        step as ⟨r, w1, hr, hw1, hw2⟩
        rw [deref_val, hv, he, hs'] at hr hw2
        cases r with
        | Found U =>
          rw [spec_ok]; dsimp only [uncurry'_pair]
          refine ⟨by omega, by have := hr.2.1; omega, hr.2.2.2 rfl, hr.2.2.1.trans fun x hx => ?_, fun x a b => h4 x (by omega) b⟩
          obtain ⟨q, hq, hx⟩ := mem_endsOf.1 hx
          exact mem_endsOf.2 ⟨q, (amongL_sublist _ _).subset hq, hx⟩
        | Over =>
          exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            next fun W hW => by have := hr W hW; omega, by dsimp only; omega⟩
        | Unknown =>
          have : w.val < 2 ^ (depth _ _ + 1) := hr
          exact (spec_ok _).2 (by dsimp only; omega)
      · have hi2 : ¬ i.val ≤ places.val := hi'
        exact (spec_ok _).2 ⟨by dsimp only; omega, h2, by dsimp only; omega, next fun W _ => by omega, by dsimp only; omega⟩
    · have hj' : j.val = 0 := by have : ¬ 0 < j.val := hj; omega
      exact (spec_ok _).2 fun x b => h4 x (by omega) b
  step as ⟨j, c, w, h⟩
  exact h
end Refine.Helped.Plan
