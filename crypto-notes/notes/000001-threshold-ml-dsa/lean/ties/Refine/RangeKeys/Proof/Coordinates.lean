import Refine.RangeKeys.Proof.Openings
/-! # The card, and the coordinator in key generation -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem card_spec [X : Ext] (U : Under X O grp g) (rs : Strings) (x : coordinator.Key)
    (on : bytes x.counted.opened.group.val = g.mark) (hx : KeyGood g x) :
    coordinator.Key.card x grp rs ⦃ r => Replies faultOf r ((keyOf x).card O g (owned rs.val)) ⦄ := by
  obtain ⟨-, s2, -, -, s5, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have hf := U.group.f
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨hc, -, -, -, -, k1, k2⟩ := hx
  have lk : x.pk.val.length = 1952 := by have := k2.1; rw [k1] at this; exact (bytes_length _).symm.trans this
  have lt : x.counted.opened.terms.note.val.length ≤ 2 ^ 32 := by simpa [keyOf, countedOf, coOpenedOf, terms] using hc.1.2.1
  have lh : g.h.length = 64 := by rw [← U.group.h, bytes_length]; exact grp.list.hash.property
  generalize hS : Key.card O g _ _ = S
  unfold Key.card at hS
  dsimp only [keyOf, countedOf, coOpenedOf] at hS
  obtain ⟨e, ee, he⟩ := more grp.n (by omega)
  obtain ⟨d, ed, hd⟩ := more grp.f (by omega)
  unfold coordinator.Key.card coordinator.Key.card_loop
  rw [on_yes U.group on, bind_tc_ok, Refine.Nilas.branch_ok, bind_tc_ok]
  dsimp only
  simp only [ee, ed, bind_tc_ok]
  apply spec_bind (statement_spec U.group U.wide _ _ (by rw [deref_val]; omega) (by omega))
  intro m hm
  rw [deref_val] at hm
  have lm : m.val.length = 64 + 1952 + (17 + x.counted.opened.terms.note.val.length) := by
    rw [← bytes_length, hm, statement]
    simp [lh, lk, Nilas.Terms.bytes, Nilas.le, terms]; omega
  generalize hT : List.filter _ g.parties = T at hS
  obtain ⟨p, rfl, hp⟩ : ∃ p : ℕ → Bool, T = g.parties.filter p ∧ ∀ l, p l = true ↔ l ≤ (owned rs.val).length ∧
    g.Signed O l "range-keys/vouch" (bytes m.val) (owned rs.val)[l - 1]! := ⟨_, hT.symm, fun _ => by rw [hm]; exact decide_eq_true_iff⟩
  clear hT
  let I (k : ℕ) (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) : Prop := nats s.1.val = ((List.range' 1 k).filter p).take (g.f + 1) ∧
    bytes s.2.val = (nats s.1.val).flatMap (fun l => (owned rs.val)[l - 1]!) ∧ s.2.val.length ≤ 4627 * k
  apply spec_bind (party_loop _ I (I g.n) g.n e (_, _) (by omega) ⟨rfl, rfl, by simp⟩ ?_ ?_)
  · rintro ⟨ps, sg⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have lp : ps.val.length ≤ g.f + 1 := by rw [← nats_length, h1]; exact List.length_take_le _ _
    rw [← show _ = (g.parties.filter p).take _ from h1, ← h2, nats_length, byteList_nats] at hS
    simp only [uncurry_apply_pair]
    split
    · exact (spec_ok _).2 (yes hS (by scalar_tac))
    apply spec_bind (vfrom m 64#usize (by scalar_tac))
    rintro s ⟨hs, ls⟩
    apply spec_bind (to_vec_spec s)
    intro o ho
    apply spec_bind (dext o ps (by rw [ho]; omega))
    rintro o1 ⟨b1, n1⟩
    apply spec_bind (dext o1 sg (by rw [n1, ho]; omega))
    rintro o2 ⟨b2, -⟩
    refine (spec_ok _).2 ⟨?_, trivial⟩
    dsimp only
    rw [← no hS (by scalar_tac), b2, b1, ho, hs, bytes_drop, hm, statement, List.append_assoc g.h,
      show (64#usize).val = 64 from rfl, List.drop_left' lh]
  · rintro l k it it' ⟨ps, sg⟩ hl hk e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨j, ej, hj⟩ := less l hl
    have cl := small_cast8 l (by omega)
    have skip (c : ¬ p (k + 1) = true) : I (k + 1) (ps, sg) :=
      ⟨by rw [upto_succ, List.filter_append, one_no c, List.append_nil]; exact h1, h2, by dsimp only; omega⟩
    unfold coordinator.Key.card_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ed, ej, lift]
    split
    swap
    · have full : g.f + 1 ≤ ((List.range' 1 k).filter p).length := by
        have := congrArg List.length h1
        rw [nats_length, List.length_take] at this
        scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by rw [upto_succ, List.filter_append, List.take_append_of_le_length full]; exact h1, h2,
        by dsimp only; omega⟩
    have few : ps.val.length < g.f + 1 := by scalar_tac
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, skip fun c => by
        have := ((hp _).1 c).1; rw [owned_length] at this; scalar_tac⟩
    have lr : k < rs.val.length := by scalar_tac
    simp only [sget rs hj lr, bind_tc_ok]
    apply spec_bind (vouched_spec U _ _ _ (by omega) (by omega))
    intro b hb
    rw [cl, hl, deref_val, deref_val, ← owned_get] at hb
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, skip fun c => ‹¬ b = true› (hb.2 ((hp _).1 c).2)⟩
    have sg' := hb.1 ‹_›
    have ls : (rs.val[k]!).val.length ≤ 4627 := by rw [← bytes_length, ← owned_get]; exact U.runs.taken _ _ _ _ sg'
    apply spec_bind (vpush ps _ (by omega))
    rintro p1 ⟨b1, -⟩
    apply spec_bind (dext sg _ (by omega))
    rintro g1 ⟨b2, n2⟩
    have e1 : nats p1.val = nats ps.val ++ [k + 1] := by rw [b1, nats_append, ← hl, ← cl]; rfl
    have short : ((List.range' 1 k).filter p).length < g.f + 1 := by
      have := congrArg List.length h1
      rw [nats_length, List.length_take] at this
      omega
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, by dsimp only; omega⟩
    · rw [e1, h1, upto_succ, List.filter_append, one_yes ((hp _).2 ⟨by rwa [owned_length], sg'⟩),
        List.take_of_length_le short.le, List.take_of_length_le (by simp; omega)]
    · rw [e1, List.flatMap_append, List.flatMap_singleton, b2, h2, ← owned_get]; rfl
  · rintro it it' ⟨ps, sg⟩ e' h
    unfold coordinator.Key.card_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem coordinates (O : Oracles) (g : Group) : Coordinates O g := fun grp U rs seed => by
  refine ⟨lives_spec U.group rs, relay_spec U.group rs, co_new_spec U rs, fun x vs hx => ?_, fun x b s hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · by_cases on : bytes x.group.val = g.mark
    · rw [gated_yes on]; exact co_check_spec U x vs on (hx on)
    · unfold coordinator.Opened.check
      rw [gated_no on, on_no U.group on, bind_tc_ok]
      exact stops rfl
  · by_cases on : bytes x.opened.group.val = g.mark
    · rw [gated_yes on]; exact count_spec U rs x b s on (hx on)
    · unfold coordinator.Checking.count
      rw [gated_no on, on_no U.group on, bind_tc_ok]
      exact stops rfl
  · by_cases on : bytes x.opened.group.val = g.mark
    · rw [gated_yes on]; exact co_plan_spec U rs seed x on (hx on)
    · unfold coordinator.Counted.plan
      rw [gated_no on, on_no U.group on, bind_tc_ok]
      exact stops rfl
  · by_cases on : bytes x.counted.opened.group.val = g.mark
    · rw [gated_yes on]; exact co_open_spec U rs seed x on (hx on)
    · unfold coordinator.Planned.open
      rw [gated_no on, on_no U.group on, bind_tc_ok]
      exact stops rfl
  · by_cases on : bytes x.counted.opened.group.val = g.mark
    · rw [gate_yes on]; exact card_spec U rs x on (hx on)
    · unfold coordinator.Key.card
      rw [gate_no on, on_no U.group on, bind_tc_ok, Refine.Nilas.branch_err, bind_tc_ok]
      simp only [Refine.Nilas.residual_eq]; exact (spec_ok _).2 rfl

end Refine.RangeKeys
