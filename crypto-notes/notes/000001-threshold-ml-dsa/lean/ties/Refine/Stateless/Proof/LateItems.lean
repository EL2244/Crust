import Refine.Stateless.Proof.LateSeven
/-! # Step 8: one entry of step 7, and the decision on one nonce -/
noncomputable section
namespace Refine.Stateless.Late
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open _root_.Nunatak (dither)
open Refine.Nunatak (IsTag RustTag below_iff nats_iff ints_iff)
open nunatak_stateless Refine.Stateless.Setting

/-! ## The first bytes of an entry -/

theorem byte_eq {a b : U8} : Rust.byte a = Rust.byte b ↔ a = b := by
  rw [Fin.ext_iff, byte_val, byte_val]; scalar_tac
theorem byte_cases (x : Slice U8) (a : Usize) : (rest x a = [] ∧ link.read_byte x a = ok (.Err .Malformed, a)) ∨
    ∃ b a1, link.read_byte x a = ok (.Ok b, a1) ∧ rest x a = Rust.byte b :: rest x a1 ∧ a1.val ≤ x.val.length := by
  obtain ⟨⟨y, a1⟩, e, h⟩ := spec_imp_exists (read_byte_spec x a)
  split_ifs at h with c
  · obtain ⟨rfl, ha⟩ := h
    refine .inr ⟨_, a1, e, ?_, by omega⟩
    rw [rest, rest, ha, List.drop_eq_getElem_cons (by simpa using c)]; simp [bytes]
  · obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨by rw [rest, List.drop_eq_nil_iff, bytes_length]; omega, e⟩
section Read
variable {i : Item} {l : List Item} {o : List Index} (h : i.1 ∉ o)
include h
theorem read7_empty : read7 (i :: l) o [] = stop .Malformed := by rw [read7.eq_def]; exact if_neg h
theorem read7_short : read7 (i :: l) o [0] = stop .Malformed := by rw [read7.eq_def]; exact if_neg h
theorem read7_zero (p : Fin 256) (x : Bytes) : read7 (i :: l) o (0 :: p :: x) =
    if c : p.val < 6 then entry i [.inr ⟨p, c⟩] .window x (read7 l o) else stop .Malformed := by
  rw [read7.eq_def]; exact if_neg h
theorem read7_one (x : Bytes) : read7 (i :: l) o (1 :: x) = entry i lows .low x (read7 l o) := by
  rw [read7.eq_def]; exact if_neg h
theorem read7_two (x : Bytes) : read7 (i :: l) o (2 :: x) =
    entry i lows .pass x fun x => entry i highs .none x (read7 l (i.1 :: o)) := by
  rw [read7.eq_def]; exact if_neg h
theorem read7_other {b : Fin 256} (h0 : b ≠ 0) (h1 : b ≠ 1) (h2 : b ≠ 2) (x : Bytes) :
    read7 (i :: l) o (b :: x) = stop .Malformed := by
  rw [read7.eq_def]
  refine (if_neg h).trans ?_
  split <;> simp_all
end Read
theorem bad_test {L : Setting} {e : Entry} (h : L.Holds e) (t : ¬ e.test matches .final ..) :
    bad L e = e.claims L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim) := by
  rw [bad, if_pos h, Setting.tests]
  obtain ⟨i, cl, test⟩ := e
  cases test
  case final => exact absurd rfl t
  all_goals simp only [Option.or_none]
/-- The entry claims a failure of (T1) or (T2). -/
def isLow (e : Entry) : Bool := e.test matches .window | .low
theorem put_u32 {β : Type} (out : alloc.vec.Vec U8) (a : U32) (ho : out.val.length < 2 ^ 31)
    {f : alloc.vec.Vec U8 → Result β} {post : β → Prop} (hf : ∀ o, bytes o.val = bytes out.val ++ le 4 a.val →
      o.val.length = out.val.length + 4 → f o ⦃ post ⦄) : (Std.lift (core.num.U32.to_le_bytes a) >>= fun w =>
      Std.lift (Std.Array.to_slice w) >>= fun u => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out u >>= f) ⦃ post ⦄ := by
  have := usize_big
  refine spec_bind (lift_eq _) ?_
  rintro _ rfl
  refine spec_bind (lift_eq _) ?_
  rintro _ rfl
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o e => hf o ?_ (by simp [e])
  rw [e, bytes_append, to_slice_val, u32_to_le]

variable [nunatak_stateless.Ext] {s : Listing} {L : Setting} {k : keys.Keys} {r r' : party.Run} {i : Usize} {it : Item}
  {R : Reading} {pre : List Entry} {op : List Item} {t : List Told}

theorem check_window_spec (K : Keyed s L k) (h : Ready s L op t r) (hi : L.items[i.val]? = some it) (x : Slice U8) (a : Usize)
    {l : List Item} {o : List Index} (hn : it.1 ∉ o) (S : Splits L R pre (read7 (it :: l) o (0 :: rest x a)))
    (ht : t.length < 2 ^ 20) : party.Run.check_window r k i x a ⦃ z => Rest r z.2.1 ∧ z.2.1.signature = r.signature ∧
      match z.1 with
      | .Ok _ => z.2.2.val ≤ x.val.length ∧ ∃ e : Entry, e.i = it ∧ e.claim.ps ≠ respPolys ∧ isLow e = true ∧
        Splits L R (pre ++ [e]) (read7 l o (rest x z.2.2)) ∧ Ready s L op (t ++ failed it) z.2.1
      | .Err e => L.refusal R = some e ⦄ := by
  have F := h.fixed
  obtain ⟨y, ey, hy⟩ := forall₂_at h.attempts hi
  unfold party.Run.check_window
  simp only [vec_wipe, array_wipe, bind_ok_id]
  rcases byte_cases x a with ⟨e0, e⟩ | ⟨b, a0, e, e0, l0⟩
  · simp only [e, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (read7_short hn ▸ e0 ▸ S).stop⟩
  rw [e0, read7_zero hn] at S
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair, go]
  refine spec_bind (lift_eq _) ?_
  rintro p ep
  have ep : p.val = (Rust.byte b).val := by rw [ep, byte_val]; scalar_tac
  split
  · rw [dif_neg (by scalar_tac)] at S
    exact (spec_ok _).2 ⟨rfl, rfl, S.stop⟩
  have c : (Rust.byte b).val < 6 := by scalar_tac
  rw [dif_pos c] at S
  rcases claim_cases K F hi x a0 256#usize (ps := [.inr ⟨_, c⟩]) rfl (by simp) (by simp) l0 with
    ⟨hc, ⟨a1, e1⟩ | ⟨v, a1, a2, e1, e2⟩⟩ | ⟨cl, v, τ, a1, a2, hc, -, la, e1, e2, hv, hτ⟩
  · simp only [e1, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (entry_none hc ▸ S).stop⟩
  · simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (entry_none hc ▸ S).stop⟩
  rw [entry_some hc] at S
  have ps := (readClaim_some hc).1
  simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go]
  refine spec_bind (show 5#usize + p ⦃ j => j.val = place (.inr ⟨_, c⟩) ⦄ by
    step as ⟨j, e⟩; simp only [place]; scalar_tac) fun j hj => spec_bind (one_slice j hj) fun u hu => ?_
  rw [hτ u .window hu]
  split
  swap
  · simp only [bind_tc_ok, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, S.fail (bad_tag ‹_›)⟩
  have test := bad_test ‹_› (by simp)
  simp only [bind_tc_ok, go, get_eq ey]
  refine spec_bind (low_poly _ _ (by simpa using hy.2.2.2.2.2.2.2.2) ⟨_, c⟩ ep) fun w hw => ?_
  refine spec_bind (party_plus_spec _ _ (by simpa using one_words.1 (by simpa using hv)) (by simpa using hw)) fun f hf => ?_
  refine spec_bind (Sign.window_fails_spec _ _ (by simpa using hf)) fun d hd => ?_
  have claim : (∃ p ∈ cl.ps, ∃ k, ¬ InLowWindow (L.seen it cl p k)) ↔ d = true := by
    rw [hd, ps]
    simp only [List.mem_toFinset, List.mem_singleton, exists_eq_left, Setting.seen, Pi.add_apply]
    exact exists_congr fun k => by rw [add_comm (cl.val _ k)]; rfl
  split
  · refine spec_bind (fail_low_spec F hi h.report ht) fun r' ⟨er, hr⟩ => ?_
    obtain ⟨h1, h2, h3⟩ := Ready.report' h er hr
    exact (spec_ok _).2 ⟨h1, h2, la, ⟨it, cl, .window⟩, rfl, ps ▸ not_resp (by simp), rfl,
      S.next (test.trans (if_pos (claim.2 ‹_›))), h3⟩
  · exact (spec_ok _).2 ⟨rfl, rfl, S.fail (test.trans (if_neg (mt claim.1 ‹_›)))⟩

theorem eight_item_spec (K : Keyed s L k) (h : Ready s L op t r) (hi : L.items[i.val]? = some it) (x : Slice U8) (a : Usize)
    {l : List Item} {o : List Index} (hn : it.1 ∉ o) (S : Splits L R pre (read7 (it :: l) o (rest x a)))
    (ht : t.length < 2 ^ 20) : party.Run.eight_item r k i x a none ⦃ z => Rest r z.2.1 ∧ z.2.1.signature = r.signature ∧
      match z.1 with
      | .Ok _ => z.2.2.1.val ≤ x.val.length ∧ ∃ e : Entry, e.i = it ∧ e.claim.ps ≠ respPolys ∧
        (z.2.2.2 = none ∧ isLow e = true ∧ Splits L R (pre ++ [e]) (read7 l o (rest x z.2.2.1)) ∧
          Ready s L op (t ++ failed it) z.2.1 ∨
        z.2.2.2 = some i ∧ isLow e = false ∧ Splits L R (pre ++ [e])
          (entry it highs .none (rest x z.2.2.1) (read7 l (it.1 :: o))) ∧ Ready s L op t z.2.1)
      | .Err e => L.refusal R = some e ⦄ := by
  have F := h.fixed
  obtain ⟨y, ey, hy⟩ := forall₂_at h.attempts hi
  unfold party.Run.eight_item
  rcases byte_cases x a with ⟨e0, e⟩ | ⟨b, a0, e, e0, l0⟩
  · simp only [e, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (read7_empty hn ▸ e0 ▸ S).stop⟩
  rw [e0] at S
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair, go]
  split
  · rw [‹b = _›, byte0] at S
    refine spec_bind (check_window_spec K h hi x a0 hn S ht) ?_
    rintro ⟨_ | e', r', a'⟩ ⟨h1, h2, h3⟩
    · obtain ⟨la, e, g1, g2, g3, g4, g5⟩ := h3
      exact (spec_ok _).2 ⟨h1, h2, la, e, g1, g2, .inl ⟨rfl, g3, g4, g5⟩⟩
    · exact (spec_ok _).2 ⟨h1, h2, h3⟩
  by_cases c : b ≠ 1#u8 ∧ b ≠ 2#u8
  · rw [read7_other hn (byte0 ▸ mt byte_eq.1 ‹_›) (byte1 ▸ mt byte_eq.1 c.1) (byte2 ▸ mt byte_eq.1 c.2)] at S
    rw [if_pos (bne_iff_ne.2 c.1), if_pos (bne_iff_ne.2 c.2)]
    exact (spec_ok _).2 ⟨rfl, rfl, S.stop⟩
  obtain ⟨test, f, T, cases⟩ : ∃ test f, Splits L R pre (entry it lows test (rest x a0) f) ∧
      (b = 1#u8 ∧ test = .low ∧ f = read7 l o ∨
        b = 2#u8 ∧ test = .pass ∧ f = fun x => entry it highs .none x (read7 l (it.1 :: o))) := by
    by_cases d : b = 1#u8
    · exact ⟨_, _, by rwa [d, byte1, read7_one hn] at S, .inl ⟨d, rfl, rfl⟩⟩
    · have d' : b = 2#u8 := by tauto
      exact ⟨_, _, by rwa [d', byte2, read7_two hn] at S, .inr ⟨d', rfl, rfl⟩⟩
  have n12 : (1#u8 != 1#u8) = false ∧ (2#u8 != 1#u8) = true ∧ (2#u8 != 2#u8) = false ∧ ¬ 1#u8 = 2#u8 ∧ ¬ 2#u8 = 1#u8 := by
    decide
  rcases claim_cases K F hi x a0 params.COMMIT_LEN (ps := lows) (by rw [commit_len, lows_length]) lows_nodup
    (by rw [lows_length]; omega) l0 with ⟨hc, ⟨a1, e1⟩ | ⟨v, a1, a2, e1, e2⟩⟩ | ⟨cl, v, τ, a1, a2, hc, -, la, e1, e2, hv, hτ⟩
  · rcases cases with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp only [n12, e1, bind_tc_ok, Std.uncurry_apply_pair, halt, back, Bool.false_eq_true, if_false, if_true] <;>
      exact (spec_ok _).2 ⟨rfl, rfl, (entry_none hc ▸ T).stop⟩
  · rcases cases with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp only [n12, e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back, Bool.false_eq_true, if_false, if_true] <;>
      exact (spec_ok _).2 ⟨rfl, rfl, (entry_none hc ▸ T).stop⟩
  rw [entry_some hc] at T
  have ps : cl.ps ≠ respPolys := (readClaim_some hc).1 ▸ not_resp fun p => mem_lows.1
  obtain ⟨u, eu, hu⟩ := spec_imp_exists lows_slice
  obtain ⟨w, ew, hw⟩ := spec_imp_exists (party_plus_spec v.deref y.own2.deref (by simpa using low_words.1 (by simpa using hv))
    (by simpa using hy.2.2.2.2.2.2.2.2))
  rw [seen_low] at hw
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (Sign.low_test_spec w.deref y.w1.deref y.ct0.deref _ _ L.t _ (by simpa using hw)
    (by simpa using hy.2.2.2.1) hy.2.2.2.2.2.1.2 (by simpa using hy.2.2.2.2.2.2.1))
  have pass : PassesLow L.t (L.c it) (L.w1 it) (L.seen it cl).low ↔ d = .Pass := by
    rcases d with _ | p | _
    · exact iff_of_true hd rfl
    · refine iff_of_false (fun c => ?_) nofun
      obtain ⟨_, e, -⟩ := first_some hd
      rw [Sign.firstLow_none.2 c.1] at e; cases e
    · exact iff_of_false (fun c => hd.2 c.2) nofun
  obtain ⟨r', er, er', hr⟩ := spec_imp_exists (fail_low_spec F hi h.report ht)
  obtain ⟨h1, h2, h3⟩ := Ready.report' h er' hr
  by_cases H : L.Holds ⟨it, cl, test⟩
  · have e3 := (hτ u test hu).trans (congrArg ok (if_pos H))
    rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> have test := bad_test H (by simp) <;> rcases d with _ | p | _ <;>
      simp only [n12, e1, e2, eu, e3, ew, ed, er, get_eq ey, bind_tc_ok, Std.uncurry_apply_pair, go, Bool.false_eq_true,
        if_false, if_true]
    · exact (spec_ok _).2 ⟨rfl, rfl, T.fail (test.trans (if_neg (not_not.2 (pass.2 rfl))))⟩
    · exact (spec_ok _).2 ⟨h1, h2, la, ⟨it, cl, .low⟩, rfl, ps,
        .inl ⟨rfl, rfl, T.next (test.trans (if_pos (mt pass.1 nofun))), h3⟩⟩
    · exact (spec_ok _).2 ⟨h1, h2, la, ⟨it, cl, .low⟩, rfl, ps,
        .inl ⟨rfl, rfl, T.next (test.trans (if_pos (mt pass.1 nofun))), h3⟩⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, la, ⟨it, cl, .pass⟩, rfl, ps,
        .inr ⟨rfl, rfl, T.next (test.trans (if_pos (pass.2 rfl))), h⟩⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, T.fail (test.trans (if_neg (mt pass.1 nofun)))⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, T.fail (test.trans (if_neg (mt pass.1 nofun)))⟩
  · have e3 := (hτ u test hu).trans (congrArg ok (if_neg H))
    rcases cases with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp only [n12, e1, e2, eu, e3, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back, Bool.false_eq_true, if_false, if_true] <;>
      exact (spec_ok _).2 ⟨rfl, rfl, T.fail (bad_tag H)⟩

omit [nunatak_stateless.Ext] in
theorem mask_low : params.MASK_LOW.val = -126 := by unfold params.MASK_LOW; rfl
theorem release_spec (K : Keyed s L k) (F : Fixed s L r) (hi : L.items[i.val]? = some it) (v : Slice U32)
    (out : alloc.vec.Vec U8) (hv : nats v.val = valuesOf highs (L.part L.other it)) (ho : out.val.length < 2 ^ 29) :
    party.Run.release r k i v out ⦃ o => bytes o.val = bytes out.val ++ 2 :: (le 4 it.2 ++ L.shows it highs ++
      bitPack 3 (fun c => (dither (L.X it.1 L.other) c).val) ++ bitPack 8 fun c => ((L.P it L.other).1 c).val) ∧
      o.val.length = out.val.length + 5472 ⦄ := by
  obtain ⟨j, p, eo, hj, -⟩ := other_eq K F
  obtain ⟨y, ey, hy⟩ := forall₂_at F.attempts hi
  obtain ⟨n, en, -, -, hn⟩ := F.held (nonce_at hi)
  rw [← hy.2.2.1] at en
  obtain ⟨ld, hd⟩ := below_iff.1 (hn _ (K.ne F)).1
  have big := usize_big
  have lj : j.val < 4 := hj ▸ L.other.isLt
  have nl := nonce_len
  unfold party.Run.release
  simp only [vec_wipe, array_wipe, bind_ok_id]
  simp only [eo, get_eq ey, bind_tc_ok, Std.uncurry_apply_pair, array_eq' k.seeds j lj, hj]
  refine spec_bind (push_byte _ _ (by omega)) fun o1 ⟨e1, l1⟩ => put_u32 _ _ (by omega) fun o2 e2 l2 => ?_
  refine shows_spec K F hi _ _ hv (by rw [highs_length]; omega) (by omega) highs_slice fun o3 e3 l3 => ?_
  rw [highs_length] at l3
  refine spec_bind (Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) _ _) fun z ez => ?_
  have lz : z.val.length = 1280 := by rw [ez, List.length_replicate, nl]
  have fill {P : ℕ → U32 → Prop} {f : Fin (5 * 256) → ℕ} (w : alloc.vec.Vec U32)
      (h : ∃ y : alloc.vec.Vec U32, w = id y ∧ y.val.length = z.val.length ∧ (∀ j, (0#usize).val ≤ j → j < params.NONCE_LEN.val →
        P j y.val[j]!) ∧ ∀ j, j < (0#usize).val ∨ params.NONCE_LEN.val ≤ j → y.val[j]! = z.val[j]!)
      (e : ∀ c : Fin (5 * 256), ∀ w, P c w → w.val = f c) : nats w.deref.val = .ofFn f := by
    obtain ⟨_, rfl, h1, h2, -⟩ := h
    rw [Rust.deref_val]
    exact nats_iff.2 ⟨h1.trans lz, fun c => e c _ (h2 c (Nat.zero_le _) (nl ▸ c.isLt))⟩
  refine spec_bind (Pₘ := fun w => nats w.deref.val = .ofFn fun c => (dither (L.X it.1 L.other) c).val) ?_ fun u hu => ?_
  · unfold party.Run.release_loop0
    refine spec_mono (Nunatak.vec_fill _ id id (fun c w => w.val = ((n.dither.val[L.other.val]!).val[c]!).val) _ _ z (by simp)
      (by omega) ?_ ?_) fun w hw => fill (P := fun c w => w.val = ((n.dither.val[L.other.val]!).val[c]!).val) w hw
      fun c w e => Eq.trans e (hd c)
    · intro c it1 it2 w _ hc e lw _
      simp only [party.Run.release_loop0.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair, get_eq en, array_eq' n.dither j lj, hj, id,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (Nunatak.vec_read _ _ (by omega)) fun d ed => spec_bind (Nunatak.vec_write _ _ (by omega)) ?_
      rintro ⟨-, f⟩ ⟨-, hf⟩
      refine spec_bind (lift_eq _) ?_
      rintro _ rfl
      exact (spec_ok _).2 ⟨_, _, by rw [← ed]; scalar_tac, hf _, rfl⟩
    · intro it1 it2 w e
      simp only [party.Run.release_loop0.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 rfl
  refine spec_bind (pack_spec _ 3#u32 _ _ hu (by simp) (fun c => ZMod.val_lt _) (by simp) (by simp; omega)) fun o4 e4 => ?_
  have l4 : o4.val.length = o3.val.length + 480 := by
    rw [← bytes_length, e4, List.length_append, Nunatak.bitPack_length, bytes_length]; rfl
  refine spec_bind (K.masks L.other r.mu _ _ it (K.ne F) F.begun.2.1.session.2.2.2.2 hy.1 hy.2.1) fun m hm => ?_
  obtain ⟨lm, hm⟩ := ints_iff.1 hm.1
  refine spec_bind (Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) _ _) fun z' ez' => ?_
  obtain rfl : z = z' := alloc.vec.Vec.ext _ _ (ez.trans ez'.symm)
  refine spec_bind (Pₘ := fun w => nats w.deref.val = .ofFn fun c => ((L.P it L.other).1 c).val) ?_ fun u hu => ?_
  · unfold party.Run.release_loop1
    refine spec_mono (Nunatak.vec_fill _ id id (fun c w => (w.val : ℤ) = (m.mask.val[c]!).val + 126) _ _ z (by simp)
      (by omega) ?_ ?_) fun w hw => fill (P := fun c w => (w.val : ℤ) = (m.mask.val[c]!).val + 126) w hw
      fun c w e => by have := hm c; simp only [maskOf] at this; omega
    · intro c it1 it2 w _ hc e lw _
      have := hm ⟨c.val, by omega⟩
      have := ((L.P it L.other).1 ⟨c.val, by omega⟩).isLt
      have := mask_low
      simp only [party.Run.release_loop1.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair, id,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, maskOf] at *
      refine spec_bind (Nunatak.vec_read _ _ (by omega)) fun d ed => ?_
      subst ed
      refine spec_bind (Sign.sub_i32 _ _ (by omega) (by omega)) fun d ed => spec_bind (Nunatak.vec_write _ _ (by omega)) ?_
      rintro ⟨-, f⟩ ⟨-, hf⟩
      refine spec_bind (lift_eq _) ?_
      rintro _ rfl
      refine (spec_ok _).2 ⟨_, _, ?_, hf _, rfl⟩
      rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
    · intro it1 it2 w e
      simp only [party.Run.release_loop1.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 rfl
  refine spec_mono (pack_spec _ 8#u32 _ _ hu (by simp) (fun c => (Fin.isLt _).trans (by simp)) (by simp) (by simp; omega))
    fun o5 e5 => ⟨?_, ?_⟩
  · simp only [e5, e4, e3, e2, e1, byte2, hy.2.1, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [← bytes_length, e5, List.length_append, Nunatak.bitPack_length, bytes_length]; simp; omega

theorem eight_decision_spec (K : Keyed s L k) (h : Ready s L op t r) (hi : L.items[i.val]? = some it) (x : Slice U8) (a : Usize)
    (free : Bool) (out : alloc.vec.Vec U8) {f : Bytes → Reading} (S : Splits L R pre (entry it highs .none (rest x a) f))
    (ha : a.val ≤ x.val.length) (ho : out.val.length < 2 ^ 29) (ht : t.length < 2 ^ 20) :
    party.Run.eight_decision r k i x a free out ⦃ z => Rest r z.2.1 ∧ z.2.1.signature = r.signature ∧ match z.1 with
      | .Ok b => z.2.2.1.val ≤ x.val.length ∧ z.2.2.2.val.length ≤ out.val.length + 5472 ∧ ∃ cl : Claim, cl.ps = respPolys ∧
        Splits L R (pre ++ [⟨it, cl, .none⟩]) (f (rest x z.2.2.1)) ∧
        ((∃ p, (firstOut InResponseWindow fun p => L.seen it cl (.inl p)) = some p ∧ b = true ∧ bytes z.2.2.2.val = bytes out.val ++
          1 :: (le 4 it.2 ++ p.castLE (by norm_num) :: L.shows it [.inl p]) ∧ Ready s L op (t ++ [.high it.1]) z.2.1) ∨
        (firstOut InResponseWindow fun p => L.seen it cl (.inl p)) = none ∧ b = false ∧ bytes z.2.2.2.val = bytes out.val ++
          (if free then 2 :: (le 4 it.2 ++ L.shows it highs ++ bitPack 3 (fun c => (dither (L.X it.1 L.other) c).val) ++
            bitPack 8 fun c => ((L.P it L.other).1 c).val) else [0]) ∧ Ready s L op t z.2.1)
      | .Err e => L.refusal R = some e ⦄ := by
  have F := h.fixed
  obtain ⟨y, ey, hy⟩ := forall₂_at h.attempts hi
  have big := usize_big
  have lr := h.report.length_eq
  unfold party.Run.eight_decision
  simp only [vec_wipe, array_wipe, bind_ok_id]
  rcases claim_cases K F hi x a params.NONCE_LEN (ps := highs) (by rw [nonce_len, highs_length]) highs_nodup
    (by rw [highs_length]; omega) ha with ⟨hc, ⟨a1, e1⟩ | ⟨v, a1, a2, e1, e2⟩⟩ | ⟨cl, v, τ, a1, a2, hc, -, la, e1, e2, hv, hτ⟩
  · simp only [e1, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (entry_none hc ▸ S).stop⟩
  · simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (entry_none hc ▸ S).stop⟩
  rw [entry_some hc] at S
  have ps : cl.ps = respPolys := (readClaim_some hc).1.trans highs_set
  simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go]
  refine spec_bind highs_slice fun u hu => ?_
  rw [hτ u .none hu]
  split
  swap
  · simp only [bind_tc_ok, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, S.fail (bad_tag ‹_›)⟩
  have S := S.next (bad_none ‹_›)
  simp only [bind_tc_ok, go]
  refine spec_bind (nonce_side_spec K F hi) ?_
  rintro ⟨own, sh⟩ ⟨h1, h2⟩
  refine spec_bind (party_plus_spec _ _ (by simpa using high_words.1 (by simpa using hv)) (by simpa using h1)) fun ψ hψ => ?_
  rw [seen_resp] at hψ
  refine spec_bind (Sign.high_test_spec _ _ (by simpa using hψ)) fun d hd => ?_
  rw [← firstOut_resp] at hd
  rcases d with _ | p
  · have hd := Option.map_eq_none_iff.1 hd.symm
    cases free
    · refine spec_bind (push_byte _ _ (by omega)) fun o1 ⟨e1, l1⟩ => ?_
      exact (spec_ok _).2 ⟨rfl, rfl, la, by dsimp only; omega, cl, ps, S, .inr ⟨hd, rfl, byte0 ▸ e1, h⟩⟩
    · refine spec_bind (release_spec K F hi _ _ (high_words.2 h2) ho) fun o1 ⟨e1, l1⟩ => ?_
      exact (spec_ok _).2 ⟨rfl, rfl, la, l1.le, cl, ps, S, .inr ⟨hd, rfl, e1, h⟩⟩
  obtain ⟨w, ew, hw⟩ := first_some hd.symm
  simp only [get_eq ey, bind_tc_ok]
  refine spec_bind (push_byte _ _ (by omega)) fun o1 ⟨e1, l1⟩ => put_u32 _ _ (by omega) fun o2 e2 l2 => ?_
  refine spec_bind (lift_eq _) ?_
  rintro _ rfl
  refine spec_bind (push_byte _ _ (by omega)) fun o3 ⟨e3, l3⟩ => ?_
  refine spec_bind (high_poly _ _ (by simpa using h2) w hw) fun g hg => ?_
  refine shows_spec K F hi _ _ (one_words.2 hg) (by simp) (by omega) (one_slice p hw) fun o4 e4 l4 => ?_
  step as ⟨rp, er⟩
  obtain ⟨g1, g2, g3⟩ := Ready.report' (r' := { r with report := rp }) (t' := t ++ [.high it.1]) h rfl
    (er ▸ List.rel_append h.report (by simp [IsTold, hy.1]))
  refine ⟨g1, la, by simp at l4; omega, cl, ps, S, .inl ⟨w, ew, ?_, g3⟩⟩
  simp only [e4, e3, e2, e1, byte1, hy.2.1, byte_cast p w (by norm_num) hw, List.append_assoc, List.cons_append, List.nil_append]

end Refine.Stateless.Late
