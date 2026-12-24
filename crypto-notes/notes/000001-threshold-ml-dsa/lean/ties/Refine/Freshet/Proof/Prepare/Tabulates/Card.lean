import Refine.Freshet.Proof.Prepare.Parts
import Refine.Freshet.Proof.Card
import Refine.RangeKeys.Proof.Openings
/-! # The card of a table -/
noncomputable section
namespace Refine.Freshet.Prepare.Tabulate
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ modB WordsK)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Replies A64 Strings vget sget vempty vpush vfill vmut dext aext vext less more times
  yes no party_loop upto_succ one_yes one_no mem_upto upto_get upto_ext owned_get nats_get new_val flat_loop take_succ! set_get! idx_get
  get_mem mem_nats flatMap_const bytes_eq_nil range_cut)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes padFrom robust)
variable {O : Oracles} {g : Group} {grp : shape.Group}


theorem terms_short {T : table.Table} (h : TableGood T) : T.terms.note.val.length + T.terms.keys.val.length < 2 ^ 16 := by
  obtain ⟨-, h1, h2, h3⟩ := h.ok.1
  simp only [tableOf, termsOf, bytes_length] at h1 h2 h3
  unfold keyCount at h2
  split_ifs at h2 with c
  have e := Except.ok.inj h2
  have : (T.terms.views.val + T.terms.span.val - 1) / T.terms.span.val < 17 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  omega
theorem take_snoc {α : Type} (l : List α) (a : α) (c : ℕ) :
    (l ++ [a]).take c = if (l.take c).length < c then l.take c ++ [a] else l.take c := by
  rw [List.length_take]
  split_ifs with h
  · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)]
  · exact List.take_append_of_le_length (by omega)

theorem card_spec [X : Ext] (U : At X O grp g) (rs : Strings) (T : table.Table) (count : Usize) (hT : TableGood T) :
    coordinator.card grp T rs count ⦃ r => Replies faultOf r (card O g (tableOf T) (owned rs.val) count.val) ⦄ := by
  have w := max_eq U.wide
  have ht := terms_short hT
  have hs := U.group.setting
  have hn := hs.n
  have n128 := hs.ok.2
  generalize hS : card O g _ _ _ = S
  unfold card at hS
  dsimp only at hS
  obtain ⟨p, hp, ep⟩ : ∃ p : ℕ → Bool, (∀ l, p l = true ↔ l ≤ (owned rs.val).length ∧
      g.m.Signed O l (vouchBody g.m (tableOf T).tab (tableOf T).terms) (owned rs.val)[l - 1]!) ∧ p = fun l => decide (l ≤ (owned rs.val).length ∧
      g.m.Signed O l (vouchBody g.m (tableOf T).tab (tableOf T).terms) (owned rs.val)[l - 1]!) := ⟨_, fun _ => decide_eq_true_iff, rfl⟩
  rw [← ep] at hS
  unfold coordinator.card coordinator.card_loop
  apply spec_bind (vouch_body_spec U.wide _ _ _ (by omega)); rintro body ⟨b1, b2⟩
  rw [U.group.members] at b1
  obtain ⟨e, ee, he⟩ := more grp.setting.n (by omega)
  rw [ee, bind_tc_ok]
  let I (k : ℕ) (s : alloc.vec.Vec Usize × alloc.vec.Vec U8) : Prop :=
    nats s.1.val = ((List.range' 1 k).filter p).take count.val ∧
      bytes s.2.val = (nats s.1.val).flatMap (fun l => (owned rs.val)[l - 1]!) ∧ s.1.val.length ≤ k ∧ s.2.val.length ≤ 4627 * k
  apply spec_bind (party_loop _ I (I g.s.n) g.s.n e (_, _) (by omega) ⟨by simp [nats], by simp [nats], by simp, by simp⟩ ?_ ?_)
  rotate_left
  · rintro l k it it' ⟨who, sigs⟩ hl hk e' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have lw : who.val.length = (((List.range' 1 k).filter p).take count.val).length := by rw [← h1, nats_length]
    have same : ¬ (who.val.length < count.val ∧ p (k + 1) = true) → I (k + 1) (who, sigs) := fun c => by
      refine ⟨?_, h2, by dsimp only; omega, by dsimp only; omega⟩
      rw [upto_succ, List.filter_append]
      by_cases c' : p (k + 1) = true
      · rw [one_yes c', take_snoc, ← lw, if_neg fun d => c ⟨d, c'⟩]; exact h1
      · rw [one_no c', List.append_nil]; exact h1
    unfold coordinator.card_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, same fun c => by scalar_tac⟩
    have lt : who.val.length < count.val := by scalar_tac
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, same fun c => by have := ((hp _).1 c.2).1; simp only [owned, List.length_map] at this; scalar_tac⟩
    have lr : k < rs.val.length := by scalar_tac
    obtain ⟨j, ej, hj⟩ := less l hl
    simp only [ej, sget rs hj lr, bind_tc_ok]
    apply spec_bind (member_verify_spec U.runs U.wide _ l _ _ (by rw [deref_val]; omega)); intro b hb
    rw [deref_val, deref_val, b1, U.group.members, ← owned_get, hl] at hb
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, same fun c => ‹¬ b = true› (hb.2 ((hp _).1 c.2).2)⟩
    have sg := hb.1 ‹_›
    have ls := U.runs.range.taken _ _ _ _ sg.2.2
    rw [owned_get, bytes_length] at ls
    apply spec_bind (vpush who l (by omega)); rintro who1 ⟨w1, w2⟩
    apply spec_bind (dext sigs _ (by omega)); rintro sigs1 ⟨s1, s2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega⟩
    · rw [upto_succ, List.filter_append, one_yes ((hp _).2 ⟨by simp [owned]; omega, sg⟩), take_snoc, ← lw, if_pos lt, ← h1, w1, ← hl]
      simp [nats]
    · dsimp only
      rw [s1, w1, nats_append, List.flatMap_append, ← h2, ← owned_get]
      simp [nats, hl]
  · rintro it it' ⟨who, sigs⟩ e' h
    unfold coordinator.card_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨who, sigs⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  rw [show g.s.parties = List.range' 1 g.s.n from rfl, ← h1, nats_length, ← h2] at hS
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  apply spec_bind (front_spec U.wide _ _ (by omega)); rintro out ⟨o1, o2⟩
  apply spec_bind (list_head_spec hs _ (by
    rw [deref_val, h1]; exact fun i hi => (List.mem_filter.1 (List.mem_of_mem_take hi)).1)); rintro v ⟨v1, v2⟩
  rw [deref_val] at v1
  have : g.s.listLen 0 ≤ 20 := by unfold Setting.listLen; omega
  apply spec_bind (dext out v (by omega)); rintro out1 ⟨p1, p2⟩
  apply spec_bind (dext out1 sigs (by omega)); rintro out2 ⟨q1, q2⟩
  refine (spec_ok _).2 ⟨?_, trivial⟩
  rw [← no hS (by scalar_tac)]
  dsimp only
  rw [q1, p1, o1, v1]
  rfl

end Refine.Freshet.Prepare.Tabulate
