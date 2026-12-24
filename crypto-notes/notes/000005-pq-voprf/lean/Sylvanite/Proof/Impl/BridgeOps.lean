import Meta.Num
import Sylvanite.Proof.Impl.BridgeCodec
import Sylvanite.Proof.Impl.BridgeHandles
import Sylvanite.Proof.Impl.Erase
/-! The operations. -/
open Aeneas Aeneas.Std sylvanite_bridge Result

namespace Sylvanite.Impl.Bridge

@[simp] theorem val_deref {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem cast64 (u : Usize) : (UScalar.cast .U64 u).val = u.val := by
  have := u.hBounds
  have := System.Platform.numBits_eq
  refine UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (lt_of_lt_of_le u.hBounds (Nat.pow_le_pow_right (by decide) ?_))
  show System.Platform.numBits ≤ 64
  omega

theorem idx {a : Args} {i : Usize} {x} (h : a.val[i.val]? = some x) : a.index_usize i = ok x := by
  obtain ⟨c, e⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, e', rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec a i c)
  rw [e', e]

theorem Are.unique {a l l'} (h : Are a l) (h' : Are a l') : l = l' := h.symm.trans h'

theorem deref_eq {x : Buf} {s : Str} (h : x.val = s.val) : x.deref = s := (Slice.eq_iff _ _).2 (by simpa using h)

theorem ex1 (a : Args) : ((a.len != 1#usize) = true ∧ ∀ x, ¬ Are a [x]) ∨
    ∃ x, (a.len != 1#usize) = false ∧ a.val = [x] ∧ Are a [x.val] := by
  by_cases c : a.val.length = 1
  · obtain ⟨x, h⟩ := List.length_eq_one_iff.1 c
    exact .inr ⟨x, by simp; scalar_tac, h, by simp [Are, h]⟩
  · exact .inl ⟨by simp; scalar_tac, fun _ h => c (by simpa using congrArg List.length h)⟩

theorem ex2 (a : Args) : ((a.len != 2#usize) = true ∧ ∀ x y, ¬ Are a [x, y]) ∨
    ∃ x y, (a.len != 2#usize) = false ∧ a.val = [x, y] ∧ Are a [x.val, y.val] := by
  by_cases c : a.val.length = 2
  · obtain ⟨x, y, h⟩ := List.length_eq_two.1 c
    exact .inr ⟨x, y, by simp; scalar_tac, h, by simp [Are, h]⟩
  · exact .inl ⟨by simp; scalar_tac, fun _ _ h => c (by simpa using congrArg List.length h)⟩

theorem ex3 (a : Args) : ((a.len != 3#usize) = true ∧ ∀ x y z, ¬ Are a [x, y, z]) ∨
    ∃ x y z, (a.len != 3#usize) = false ∧ a.val = [x, y, z] ∧ Are a [x.val, y.val, z.val] := by
  by_cases c : a.val.length = 3
  · obtain ⟨x, y, z, h⟩ := List.length_eq_three.1 c
    exact .inr ⟨x, y, z, by simp; scalar_tac, h, by simp [Are, h]⟩
  · exact .inl ⟨by simp; scalar_tac, fun _ _ _ h => c (by simpa using congrArg List.length h)⟩

theorem num_cases (x : Buf) : (codec.number x.deref = ok none ∧ ∀ h : U64, x.val ≠ le 8 h.val) ∨
    ∃ h : U64, codec.number x.deref = ok (some h) ∧ x.val = le 8 h.val := by
  obtain ⟨o, e, h⟩ := WP.spec_imp_exists (number_spec x.deref)
  cases o with
  | none => exact .inl ⟨e, fun g c => by simpa using (h g).2 (by simpa using c)⟩
  | some g => exact .inr ⟨g, e, by simpa using (h g).1 rfl⟩

theorem num_le {x : Buf} {h : U64} (c : x.val = le 8 h.val) : codec.number x.deref = ok (some h) := by
  obtain ⟨o, e, p⟩ := WP.spec_imp_exists (number_spec x.deref)
  rw [e, (p h).2 (by simpa using c)]

theorem get_eq {T} {t : handles.Table T} (w : WF t) (h) : t.get h = ok (look t h) := by
  obtain ⟨o, e, rfl⟩ := WP.spec_imp_exists (get_spec t h w); exact e

theorem one_spec (a : Buf) : ops.one a ⦃ o => o.val = [a] ⦄ := by
  unfold ops.one
  step as ⟨o, h⟩
  simpa using h

theorem two_spec (a b : Buf) : ops.two a b ⦃ o => o.val = [a, b] ⦄ := by
  unfold ops.two
  step with one_spec as ⟨o, h⟩
  step as ⟨o', h'⟩
  simp [h', h]

theorem three_spec (a b c : Buf) : ops.three a b c ⦃ o => o.val = [a, b, c] ⦄ := by
  unfold ops.three
  step with two_spec as ⟨o, h⟩
  have : o.val.length < Usize.max := by rw [h]; scalar_tac
  step as ⟨o', h'⟩
  simp [h', h]

theorem list_spec (all : Slice (Array U8 num(digestBytes)#usize)) :
    ops.list all ⦃ o => o.val.map (·.val) = all.val.map (·.val) ⦄ := by
  unfold ops.list ops.list_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec Buf × Usize) => all.length - p.2.val)
    (fun p => p.2.val ≤ all.length ∧ p.1.length = p.2.val ∧
      p.1.val.map (·.val) = (all.val.take p.2.val).map (·.val))
  · rintro ⟨out, i⟩ ⟨h1, h2, h3⟩
    unfold ops.list_loop.body
    dsimp only at *
    split
    · have hi : i.val < all.val.length := by scalar_tac
      step as ⟨a, ha⟩
      simp only [lift, bind_tc_ok]
      step with to_vec_spec as ⟨v, hv⟩
      step as ⟨o, ho⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, by simp [ho]; scalar_tac, ?_, by scalar_tac⟩
      rw [ho, hj, List.take_succ_eq_append_getElem hi, List.map_append, List.map_append, h3, ← ha]
      simp [hv]
    · simp only [WP.spec_ok]
      rw [h3, List.take_of_length_le (by scalar_tac)]
  · simp

theorem tail_spec (a : Slice Buf) (n : Usize) : ops.tail a n ⦃ r => r.val = a.val.drop n.val ⦄ := by
  unfold ops.tail ops.tail_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec Buf × Usize) => a.length - p.2.val)
    (fun p => n.val ≤ p.2.val ∧ p.1.length + n.val ≤ p.2.val ∧ p.1.val ++ a.val.drop p.2.val = a.val.drop n.val)
  · rintro ⟨out, i⟩ ⟨h1, h2, h3⟩
    unfold ops.tail_loop.body
    dsimp only at *
    split
    · have hi : i.val < a.val.length := by scalar_tac
      step as ⟨v, hv⟩
      have : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
        unfold alloc.vec.CloneVec.clone
        obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
          (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
        rw [e]; simp
      simp only [this, bind_tc_ok]
      step as ⟨o, ho⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, by simp [ho]; scalar_tac, ?_, by scalar_tac⟩
      rw [← h3, ho, hj, List.drop_eq_getElem_cons hi, hv]; simp
    · simp only [WP.spec_ok]
      rw [← h3, List.drop_of_length_le (by scalar_tac)]; simp
  · simp

theorem store_spec {T} (t : handles.Table T) (x : T) (w : WF t) : ops.store t x ⦃ r t' => match r with
    | .Ok a => ∃ h, Added t h x t' ∧ a.val = le 8 h.val
    | .Err e => t' = t ∧ e = .Full ∧ Full t ⦄ := by
  unfold ops.store
  step with add_spec as ⟨o, t', h⟩
  cases o with
  | none => exact (WP.spec_ok _).2 ⟨h.1, rfl, h.2⟩
  | some g =>
    dsimp only
    step with bytes_spec as ⟨v, hv⟩
    exact ⟨g, h, hv⟩

variable {S K St Sk E X R : Type} (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R)

theorem fresh : Fresh I J := by
  have b (v : Buf) : ∃ y, sylvanite_core.erase.bytes v.slice = ok y :=
    (WP.spec_imp_exists (Api.erase_bytes_spec _)).imp fun _ h => h.1
  have s (v : alloc.vec.Vec Buf) : ∃ y, sylvanite_core.erase.strings v.slice = ok y :=
    (WP.spec_imp_exists (Api.erase_strings_spec _)).imp fun _ h => h.1
  refine ⟨fun k xs info rng => ?_, fun c rng => ?_⟩
  all_goals
    refine congrArg (Std.bind _) (funext fun n => congrArg (Std.bind _) (funext ?_))
    rintro ⟨_ | c, r⟩
  · obtain ⟨y, e⟩ := s xs
    simp only [uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, e]
  rotate_left
  · rfl
  all_goals
    obtain ⟨y, e⟩ := b c
    simp only [uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, e]
    rfl

theorem clientOps (X : Type) : ClientOps I J X where
  free t input h w p := by
    unfold ops.free
    rcases ex1 input with ⟨-, c⟩ | ⟨x, e, ha, q⟩
    · exact (c _ p).elim
    obtain ⟨e0, -⟩ := List.cons.inj (q.unique p)
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), num_le e0]
    step with take_spec as ⟨o, t', ho, tk⟩
    rw [← ho]
    cases o
    · exact (WP.spec_ok _).2 ⟨tk, rfl⟩
    · exact (WP.spec_ok _).2 ⟨tk, _, rfl, by simp⟩
  freeBad t input c := by
    unfold ops.free
    rcases ex1 input with ⟨e, -⟩ | ⟨x, e, ha, q⟩
    · simp only [e, if_true, and_self]
    rcases num_cases x with ⟨n, -⟩ | ⟨h, -, n⟩
    · simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), n]
    · exact (c h (n ▸ q)).elim
  shape input label c s p n hs := by
    have n2 : sylvanite_core.scheme.code_of label = _ := n
    unfold ops.shape
    rcases ex1 input with ⟨-, c⟩ | ⟨x, e, ha, q⟩
    · exact (c _ p).elim
    obtain ⟨e0, -⟩ := List.cons.inj (q.unique p)
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), deref_eq e0, n2, hs, lift]
    have cv (u : Usize) : (UScalar.cast .U64 u).val = u.val := by
      exact cast64 u
    step with bytes_spec as ⟨v1, h1⟩
    step with bytes_spec as ⟨v2, h2⟩
    step with two_spec as ⟨o, ho⟩
    step with bytes_spec as ⟨v3, h3⟩
    have : o.val.length < Usize.max := by rw [ho]; scalar_tac
    step as ⟨o1, ho1⟩
    step with bytes_spec as ⟨v4, h4⟩
    have : o1.val.length < Usize.max := by rw [ho1, ho]; scalar_tac
    step as ⟨o2, ho2⟩
    refine ⟨_, rfl, ?_⟩
    cases tg : s.tagged <;> simp [ho2, ho1, ho, h1, h2, h3, h4, cv, tg]
  validate t input label pk ref c r w p n hr := by
    have n2 : sylvanite_core.scheme.code_of label = _ := n
    unfold ops.validate
    rcases ex3 input with ⟨-, c⟩ | ⟨x, y, z, e, ha, q⟩
    · exact (c _ _ _ p).elim
    obtain ⟨e0, e1, e2, -⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq] using q.unique p
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), idx (a := input) (i := 1#usize) (by rw [ha]; rfl),
      idx (a := input) (i := 2#usize) (by rw [ha]; rfl), deref_eq e0, deref_eq e1, deref_eq e2, n2, hr]
    cases r with
    | Err _ => exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
    | Ok k =>
      dsimp only
      step with store_spec as ⟨o, t', h⟩
      cases o with
      | Err _ => obtain ⟨rfl, rfl, f⟩ := h; exact (WP.spec_ok _).2 (.inr ⟨rfl, rfl, f⟩)
      | Ok b =>
        obtain ⟨g, ad, eb⟩ := h
        dsimp only
        step with one_spec as ⟨o, ho⟩
        exact .inl ⟨g, ad, _, rfl, by simp [ho, eb]⟩
  blind t rng input info k xs key rng' r w p lk hr := by
    unfold ops.blind
    obtain ⟨x, l, ha, e0, u⟩ := List.map_eq_cons_iff.1 p
    obtain ⟨y, l, rfl, e1, u⟩ := List.map_eq_cons_iff.1 u
    have el : l = xs.val := List.map_injective_iff.2 (fun _ _ => alloc.vec.Vec.ext _ _) u
    have h2 : ¬ input.len < 2#usize := by
      have : input.val.length = l.length + 2 := by rw [ha]; rfl
      scalar_tac
    obtain ⟨v, tl, ev⟩ := WP.spec_imp_exists (tail_spec input 2#usize)
    obtain rfl : v = xs := alloc.vec.Vec.ext _ _ (by rw [ev, ha, ← el]; rfl)
    simp only [bind_tc_ok, if_neg h2, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), num_le e0, get_eq w, lk,
      uncurry_apply_pair, tl, idx (a := input) (i := 1#usize) (by rw [ha]; rfl), deref_eq e1,
      sylvanite_ct.public_slice, hr]
    cases r with
    | Err _ => exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl⟩
    | Ok z =>
      obtain ⟨req, st⟩ := z
      step with store_spec as ⟨o, t', h⟩
      cases o with
      | Err _ => obtain ⟨rfl, rfl, f⟩ := h; exact (WP.spec_ok _).2 ⟨rfl, .inr ⟨rfl, rfl, f⟩⟩
      | Ok b =>
        obtain ⟨g, ad, eb⟩ := h
        dsimp only
        step with two_spec as ⟨o, ho⟩
        exact .inl ⟨g, ad, _, rfl, by simp [ho, eb]⟩
  blindBad t rng input w c := by
    unfold ops.blind
    by_cases h2 : input.len < 2#usize
    · simp only [if_pos h2]
    obtain ⟨x, y, l, ha⟩ : ∃ x y l, input.val = x :: y :: l := by
      have : 2 ≤ input.val.length := by scalar_tac
      match hv : input.val, this with
      | x :: y :: l, _ => exact ⟨x, y, l, rfl⟩
    simp only [bind_tc_ok, if_neg h2, idx (a := input) (i := 0#usize) (by rw [ha]; rfl)]
    rcases num_cases x with ⟨n, -⟩ | ⟨h, n, m⟩
    · simp only [n, bind_tc_ok]
    simp only [n, bind_tc_ok, get_eq w]
    have := fun key => c h y.val (l.map (·.val)) key (by simp [Are, ha, m])
    rcases hl : look t h with _ | _ | _ | _ | _ | _ <;> simp_all
  finalize t input resp h k st key r st' w p l1 l2 hr := by
    unfold ops.finalize
    rcases ex2 input with ⟨-, c⟩ | ⟨x, y, e, ha, q⟩
    · exact (c _ _ p).elim
    obtain ⟨e0, e1, -⟩ : _ ∧ _ ∧ _ := by simpa only [List.cons.injEq] using q.unique p
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), num_le e0]
    step with take_spec as ⟨o, t', ho, tk⟩
    have l3 : look t' k = some (.Key key) := by
      rw [tk.look, if_neg, l2]; rintro rfl; rw [l1] at l2; cases l2
    simp only [ho, l1, bind_tc_ok, idx (a := input) (i := 1#usize) (by rw [ha]; rfl), deref_eq e1, ops.finish,
      get_eq tk.wf, l3, hr, uncurry_apply_pair]
    cases r with
    | Err _ => erw [bind_tc_ok]; exact (WP.spec_ok _).2 ⟨tk, rfl, trivial⟩
    | Ok ys =>
      step with list_spec as ⟨o, ho⟩
      rw [val_deref] at ho
      exact ⟨tk, _, rfl, ho⟩
  finalizeGone t input h resp w p c := by
    unfold ops.finalize
    rcases ex2 input with ⟨-, c⟩ | ⟨x, y, e, ha, q⟩
    · exact (c _ _ p).elim
    obtain ⟨e0, e1, -⟩ : _ ∧ _ ∧ _ := by simpa only [List.cons.injEq] using q.unique p
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), num_le e0]
    step with take_spec as ⟨o, t', ho, tk⟩
    rcases o with _ | _ | ⟨k, st⟩ | _ | _ | _
    case some.State =>
      have := fun key => c k st key ho.symm
      simp only [bind_tc_ok, idx (a := input) (i := 1#usize) (by rw [ha]; rfl), ops.finish, get_eq tk.wf, tk.look]
      by_cases g : k = h
      · simp only [if_pos g, bind_tc_ok]; exact (WP.spec_ok _).2 ⟨tk, rfl⟩
      · rw [if_neg g]
        rcases hl : look t k with _ | _ | _ | _ | _ | _
        case some.Key => exact (this _ hl).elim
        all_goals simp only [bind_tc_ok]; exact (WP.spec_ok _).2 ⟨tk, rfl⟩
    all_goals exact (WP.spec_ok _).2 ⟨tk, rfl⟩
  finalizeBad t input c := by
    unfold ops.finalize
    rcases ex2 input with ⟨e, -⟩ | ⟨x, y, e, ha, q⟩
    · simp only [e, if_true, and_self]
    rcases num_cases x with ⟨n, -⟩ | ⟨h, -, n⟩
    · simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), n]
    · exact (c h _ (n ▸ q)).elim
  malformed t input := by
    refine ⟨fun c => ?_, fun c => ?_⟩
    · unfold ops.shape
      rcases ex1 input with ⟨e, -⟩ | ⟨x, e, ha, q⟩
      · simp only [e, if_true, and_self]
      · exact (c _ q).elim
    · unfold ops.validate
      rcases ex3 input with ⟨e, -⟩ | ⟨x, y, z, e, ha, q⟩
      · simp only [e, if_true, and_self]
      · exact (c _ _ _ q).elim
  unknown t input label n := by
    have n2 : sylvanite_core.scheme.code_of label = _ := n
    refine ⟨fun p => ?_, fun _ _ p => ?_⟩
    · unfold ops.shape
      rcases ex1 input with ⟨-, c⟩ | ⟨x, e, ha, q⟩
      · exact (c _ p).elim
      obtain ⟨e0, -⟩ := List.cons.inj (q.unique p)
      simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), deref_eq e0, n2]
    · unfold ops.validate
      rcases ex3 input with ⟨-, c⟩ | ⟨x, y, z, e, ha, q⟩
      · exact (c _ _ _ p).elim
      obtain ⟨e0, -⟩ := List.cons.inj (q.unique p)
      simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), deref_eq e0, n2]

theorem serverOps (X : Type) : ServerOps I J X where
  generate rng input label c rng' r p nm hr tot := by
    have n2 : sylvanite_core.scheme.code_of label = _ := nm
    unfold ops.generate
    rcases ex1 input with ⟨-, c⟩ | ⟨x, e, ha, q⟩
    · exact (c _ p).elim
    obtain ⟨e0, -⟩ := List.cons.inj (q.unique p)
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), deref_eq e0, n2, uncurry_apply_pair, hr]
    cases r with
    | Err _ => exact (WP.spec_ok _).2 ⟨rfl, rfl, trivial⟩
    | Ok z =>
      obtain ⟨sk, hs⟩ := tot z rfl
      obtain ⟨key, pk⟩ := z
      simp only [uncurry_apply_pair, show I.secret_bytes key = ok sk from hs, bind_tc_ok]
      step with two_spec as ⟨o, ho⟩
      exact ⟨sk, hs, _, rfl, by simp [ho]⟩
  server t input label sk c r w p nm hr tot := by
    have n2 : sylvanite_core.scheme.code_of label = _ := nm
    unfold ops.server
    rcases ex2 input with ⟨-, c⟩ | ⟨x, y, e, ha, q⟩
    · exact (c _ _ p).elim
    obtain ⟨e0, e1, -⟩ : _ ∧ _ ∧ _ := by simpa only [List.cons.injEq] using q.unique p
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), idx (a := input) (i := 1#usize) (by rw [ha]; rfl), deref_eq e0, deref_eq e1, n2, hr]
    cases r with
    | Err _ => exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
    | Ok k =>
      obtain ⟨u, v, hu, hv⟩ := tot k rfl
      simp only [hu, hv, bind_tc_ok]
      step with store_spec as ⟨o, t', h⟩
      cases o with
      | Err _ => obtain ⟨rfl, rfl, f⟩ := h; exact (WP.spec_ok _).2 ⟨u, v, hu, hv, .inr ⟨rfl, rfl, f⟩⟩
      | Ok b =>
        obtain ⟨g, ad, eb⟩ := h
        dsimp only
        step with three_spec as ⟨o, ho⟩
        exact ⟨u, v, hu, hv, .inl ⟨g, ad, _, rfl, by simp [ho, eb]⟩⟩
  blindEvaluate t input info req k key r w p lk hr := by
    unfold ops.blind_evaluate
    rcases ex3 input with ⟨-, c⟩ | ⟨x, y, z, e, ha, q⟩
    · exact (c _ _ _ p).elim
    obtain ⟨e0, e1, e2, -⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq] using q.unique p
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), idx (a := input) (i := 1#usize) (by rw [ha]; rfl), idx (a := input) (i := 2#usize) (by rw [ha]; rfl), num_le e0, get_eq w, lk, deref_eq e1, deref_eq e2, ops.answer,
      uncurry_apply_pair, hr]
    cases r with
    | Err _ => exact (WP.spec_ok _).2 ⟨rfl, trivial⟩
    | Ok y =>
      step with one_spec as ⟨o, ho⟩
      exact ⟨_, rfl, by simp [ho]⟩
  evaluator t input label ek c r w p nm hr := by
    have n2 : sylvanite_core.scheme.code_of label = _ := nm
    unfold ops.evaluator
    rcases ex2 input with ⟨-, c⟩ | ⟨x, y, e, ha, q⟩
    · exact (c _ _ p).elim
    obtain ⟨e0, e1, -⟩ : _ ∧ _ ∧ _ := by simpa only [List.cons.injEq] using q.unique p
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), idx (a := input) (i := 1#usize) (by rw [ha]; rfl), deref_eq e0, deref_eq e1, n2, hr]
    cases r with
    | Err _ => exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
    | Ok k =>
      dsimp only
      step with store_spec as ⟨o, t', h⟩
      cases o with
      | Err _ => obtain ⟨rfl, rfl, f⟩ := h; exact (WP.spec_ok _).2 (.inr ⟨rfl, rfl, f⟩)
      | Ok b =>
        obtain ⟨g, ad, eb⟩ := h
        dsimp only
        step with one_spec as ⟨o, ho⟩
        exact .inl ⟨g, ad, _, rfl, by simp [ho, eb]⟩
  evaluate t input info u k key r w p lk hr := by
    unfold ops.evaluate
    rcases ex3 input with ⟨-, c⟩ | ⟨x, y, z, e, ha, q⟩
    · exact (c _ _ _ p).elim
    obtain ⟨e0, e1, e2, -⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [List.cons.injEq] using q.unique p
    simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), idx (a := input) (i := 1#usize) (by rw [ha]; rfl), idx (a := input) (i := 2#usize) (by rw [ha]; rfl), num_le e0, get_eq w, lk, deref_eq e1, deref_eq e2, hr]
    cases r with
    | Err _ => exact (WP.spec_ok _).2 ⟨rfl, trivial⟩
    | Ok y =>
      obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists (to_vec_spec y.to_slice)
      obtain ⟨o, eo, ho⟩ := WP.spec_imp_exists (one_spec v)
      show WP.spec (do let s3 ← lift y.to_slice; let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
                       let o ← ops.one v; ok (core.result.Result.Ok o)) _
      simp only [lift, bind_tc_ok, ev, eo]
      exact (WP.spec_ok _).2 ⟨_, rfl, by simp [ho, hv]⟩
  malformed t rng input w := by
    refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
    · unfold ops.generate
      rcases ex1 input with ⟨e, -⟩ | ⟨x, e, ha, q⟩
      · simp only [e, if_true, and_self]
      · exact (c _ q).elim
    · unfold ops.server ops.evaluator
      rcases ex2 input with ⟨e, -⟩ | ⟨x, y, e, ha, q⟩
      · simp only [e, if_true, and_self]
      · exact (c _ _ q).elim
    all_goals
      first | unfold ops.blind_evaluate | unfold ops.evaluate
      rcases ex3 input with ⟨e, -⟩ | ⟨x, y, z, e, ha, q⟩
      · simp only [e, if_true, and_self]
      simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl)]
      rcases num_cases x with ⟨n, -⟩ | ⟨h, n, m⟩
      · simp only [n, bind_tc_ok]
      simp only [n, bind_tc_ok, get_eq w]
      have := fun key => c h y.val z.val key (m ▸ q)
      rcases hl : look t h with _ | _ | _ | _ | _ | _ <;> first | rfl | exact (this _ hl).elim
  unknown t rng input label n := by
    have n2 : sylvanite_core.scheme.code_of label = _ := n
    refine ⟨fun p => ?_, fun _ p => ?_⟩
    · unfold ops.generate
      rcases ex1 input with ⟨-, c⟩ | ⟨x, e, ha, q⟩
      · exact (c _ p).elim
      obtain ⟨e0, -⟩ := List.cons.inj (q.unique p)
      simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), deref_eq e0, n2]
    · unfold ops.server ops.evaluator
      rcases ex2 input with ⟨-, c⟩ | ⟨x, y, e, ha, q⟩
      · exact (c _ _ p).elim
      obtain ⟨e0, -⟩ := List.cons.inj (q.unique p)
      simp only [e, Bool.false_eq_true, if_false, bind_tc_ok, idx (a := input) (i := 0#usize) (by rw [ha]; rfl), deref_eq e0, n2, and_self]

end Sylvanite.Impl.Bridge
