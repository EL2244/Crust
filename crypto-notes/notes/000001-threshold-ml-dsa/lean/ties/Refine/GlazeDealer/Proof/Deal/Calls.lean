import Refine.GlazeDealer.Proof.Deal.Pieces
import Refine.GlazeDealer.Proof.Groups.Tests
import Refine.Glaze.Proof.Joined
/-! # deal, deal_for and deal_listed -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


abbrev Finds : Prop := ∀ r : params.Row, params.find r.format r.t r.n r.signers r.widths r.cell_bits ⦃ o => ∀ s, o = some s ↔
  IsRow s ∧ s.format = r.format ∧ s.t = r.t ∧ s.n = r.n ∧ s.signers = r.signers ∧ s.widths = r.widths ∧ s.cell_bits = r.cell_bits ⦄
abbrev Tests : Prop := ∀ π, dealer.proved π ⦃ b => b = true ↔ Proved π ⦄

theorem pieces_refuse [Ext] (hπ : Tests) {r π} (seed) (h : ¬ Dealable r π) : dealer.deal_pieces r π seed = ok (.Err .Unsupported) := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (hπ π)
  unfold dealer.deal_pieces
  by_cases c1 : r.t = r.n
  · by_cases c2 : r.signers = r.n
    · rw [if_neg (by simp [c1]), if_neg (by simp [c2]), eb, bind_tc_ok, if_neg fun z => h ⟨c1, c2, hb.1 z⟩]
    · rw [if_neg (by simp [c1]), if_pos (by simpa using c2)]
  · rw [if_pos (by simpa using c1)]
theorem table_rows {a} (e : params.ROWS = ok a) (s : params.Row) :
    s ∈ a.val ↔ IsRow s ∧ s.format = .MlDsa65 ∧ s.signers = s.t ∧ s.widths = params.WIDTHS_65 ∧ s.cell_bits = 10#u32 := by
  have one {N} {x : Result (Std.Array params.Row N)} {a L} {P : _ → Prop} (t : x ⦃ a => a.val.map printed = L ⦄) (e : x = .ok a)
      (m : s ∈ a.val) (hL : ∀ c ∈ L, P c) : P (printed s) := by
    rw [e, spec_ok] at t
    exact hL _ (t ▸ List.mem_map_of_mem m)
  refine ⟨fun m => ?_, fun ⟨h, f, _, _, c⟩ => ?_⟩
  · have := one (P := fun c => (match c.1 with | .MlDsa65 => true | _ => false) = true ∧ c.2.1 = [7200, 1475] ∧ c.2.2.1 = 10 ∧
      c.2.2.2[2]! = c.2.2.2[0]!) tabled.1 e m (by decide +kernel)
    simp only [printed, List.getElem!_cons_succ, List.getElem!_cons_zero] at this
    obtain ⟨f, w, c, g⟩ := this
    refine ⟨.inl ⟨a, e, m⟩, by revert f; cases s.format <;> simp, by scalar_tac, ?_, by scalar_tac⟩
    obtain ⟨x, y, ex⟩ := List.length_eq_two.1 (show s.widths.val.length = 2 by simp)
    refine Std.Array.ext _ _ ?_
    simp only [ex, ints, List.map_cons, List.map_nil, List.cons.injEq, and_true] at w
    rw [ex, show params.WIDTHS_65.val = [7200#i64, 1475#i64] by simp [params.WIDTHS_65], show x = 7200#i64 by scalar_tac,
      show y = 1475#i64 by scalar_tac]
  · rcases h with ⟨b, e', m⟩ | ⟨b, e', m⟩ | ⟨b, e', m⟩
    · rw [e, ok.injEq] at e'; exact e' ▸ m
    · have := one (P := fun c => (match c.1 with | .MlDsa65 => true | _ => false) = false) tabled.2.1 e' m (by decide +kernel)
      simp [printed, f] at this
    · have := one (P := fun c => c.2.2.1 = 11) tabled.2.2 e' m (by decide +kernel)
      simp [printed, c] at this
theorem deals_of (hP : Publics) (hπ : Tests) (hF : Finds) : Deals := by
  intro _ π seed hw
  refine ⟨fun r => ⟨fun h => ?_, fun hr h => ?_⟩, fun a ea t n => ?_⟩
  · by_cases hr : IsRow r
    · simp only [dealer.deal_for, dealer.deal_on, tabled_yes hr, pieces_refuse hπ seed (h.resolve_left (not_not.2 hr)), bind_tc_ok,
        Rd.branch_err, Rd.residual_err, ↓reduceIte]
    · simp [dealer.deal_for, tabled_no hr]
  · have := pieces_runs hw hP hπ (.inl hr) π seed h
    simp only [dealer.deal_for, dealer.assemble, tabled_yes hr, bind_tc_ok, ↓reduceIte]
    unfold dealer.deal_on
    split
    · rename_i e
      rw [e] at this
      rw [show dealer.deal_pieces r π seed = div from this]; exact bind_tc_div _
    · rename_i y e
      rw [e] at this
      obtain ⟨_, e', p, M, rfl, held⟩ := spec_imp_exists this
      exact ⟨p, M, held, by simp only [e', bind_tc_ok, Rd.branch_ok]; rfl⟩
  · obtain ⟨o, eo, ho⟩ := spec_imp_exists
      (hF ⟨.MlDsa65, t, n, t, params.WIDTHS_65, 0#i64, 0#i64, 0#i64, 0#i64, 0#usize, 10#u32, 0#usize, 0#u8, 0#i64, 0#i64⟩)
    dsimp only at eo ho
    have is (s) : o = some s ↔ s ∈ a.val ∧ s.t = t ∧ s.n = n := by
      rw [ho, table_rows ea]
      exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨a, b, e.trans c.symm, f, g⟩, c, d⟩, fun ⟨⟨a, b, e, f, g⟩, c, d⟩ => ⟨a, b, c, d, e.trans c, f, g⟩⟩
    unfold dealer.deal params.row
    refine ⟨fun r m h1 h2 h3 => ?_, fun h => ?_⟩
    · rw [if_neg (by simp [h3]), eo, (is r).2 ⟨m, h1, h2⟩]
      simp only [bind_tc_ok, core.option.Option.ok_or, Rd.branch_ok]
    · by_cases c : t = n
      · have : o = none := Option.eq_none_iff_forall_ne_some.2 fun s e => (h.resolve_left fun z => z c) s ((is s).1 e).1 ((is s).1 e).2
        rw [if_neg (by simp [c]), eo, this]
        simp only [bind_tc_ok, core.option.Option.ok_or, Rd.branch_err, Rd.residual_err]
      · rw [if_pos (by simpa using c)]

theorem Deal.Held.given {y : Deal} {r p M} (h : y.Held r p M) (s : params.Row) : Given s p (y.matrix s.format) := by
  refine ⟨fun e => ?_, ?_⟩
  · rw [← e, h.key.1]; exact h.key.2.1
  · rw [h.key.2.1.pk]; cases r.format <;> decide
theorem rising_le {l : List ℕ} {n} (h : l.Pairwise (· < ·)) (b : ∀ x ∈ l, x < n) : l.length ≤ n := by
  have := List.Nodup.length_le_of_subset (h.imp Nat.ne_of_lt) (l₂ := range n) fun x hx => List.mem_range.2 (b x hx)
  simpa using this
theorem listed_loop [Ext] (hw : Words64) (l : list.List) (hl : l.rows.val.length < 256) (p) (M : Vec dealer.Member)
    (f : U8 → Except dealer.Dealing (List R)) (S : U8 → Vec list.Entry → List R → Prop)
    (h : ∀ n ∈ l.rows.val, dealer.entries l n p none M.deref ⦃ y => Told (S n) y (f n) ⦄) (N : Usize) (hN : N.val = l.rows.val.length)
    (v : Vec (Vec list.Entry)) (hv : v.val = []) : dealer.deal_listed_loop ⟨0#usize, N⟩ l p M v none ⦃ all failed => match failed with
      | none => ∃ κ, l.rows.val.mapM f = .ok κ ∧ Forall₂ (fun E (z : U8 × List R) => S z.1 E z.2) all.val (l.rows.val.zip κ)
      | some e => l.rows.val.mapM f = .error e ⦄ := by
  have big := hw.max
  unfold dealer.deal_listed_loop
  refine index_loop _ (fun k (s : Vec (Vec list.Entry) × Option dealer.Dealing) => s.1.val.length ≤ k ∧ match s.2 with
      | none => ∃ κ, κ.length = k ∧ (l.rows.val.take k).mapM f = .ok κ ∧
          Forall₂ (fun E (z : U8 × List R) => S z.1 E z.2) s.1.val ((l.rows.val.take k).zip κ)
      | some e => (l.rows.val.take k).mapM f = .error e) _ _ _ _ (by simp) ⟨by simp [hv], [], rfl, rfl, by simp [hv]⟩ ?_ ?_
  · rintro i it it' ⟨all, failed⟩ hi e ⟨h1, h2⟩
    have hi : i.val < l.rows.val.length := hN ▸ hi
    dsimp only at h1 h2
    simp only [dealer.deal_listed_loop.body, e, bind_tc_ok, list.List.impl.rows, uncurry_apply_pair]
    rw [List.take_succ_eq_append_getElem hi, List.mapM_append]
    cases failed with
    | some x => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only at h2 ⊢; rw [h2]; rfl⟩
    | none =>
      obtain ⟨κ, lκ, eκ, hκ⟩ := h2
      rw [if_pos (by rfl), eκ]
      refine spec_bind (Listed.slice_read l.rows.deref i (by simpa using hi)) fun n en => ?_
      rw [deref_val, getElem!_pos l.rows.val i.val hi] at en
      subst en
      step with h _ (List.getElem_mem hi) as ⟨y, hy⟩
      rw [List.mapM_cons, List.mapM_nil]
      generalize f l.rows.val[i.val] = z at hy
      match y, z, hy with
      | .Ok E, .ok k, hy =>
        step as ⟨all', ea⟩
        refine ⟨_, rfl, by simp [ea]; omega, κ ++ [k], by simp [lκ], rfl, ?_⟩
        rw [ea, List.zip_append (by simp [lκ]; omega)]
        exact List.rel_append hκ (.cons hy .nil)
      | .Err x, .error x', hy => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by rw [show x = x' from hy]; rfl⟩
  · rintro it it' ⟨all, failed⟩ e ⟨-, h2⟩
    simp only [dealer.deal_listed_loop.body, e, bind_tc_ok]
    rw [hN, List.take_length] at h2
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    cases failed with
    | some x => exact h2
    | none => exact h2.imp fun κ h => h.2
theorem dealsListed_of (hP : Publics) (hπ : Tests) (hE : Entries) : DealsListed := by
  intro _ l π seed c row d hw C hrow r seed'
  have big := hw.max
  obtain ⟨c1, -, -, ⟨s, -, ms, -⟩, c2, c3⟩ := C
  have l1 : l.rows.val.length < 256 := by simpa using c1
  have l0 : 0 < l.rows.val.length := by simpa using List.length_pos_of_mem ms
  have l2 : l.sets.val.length < 2 ^ 32 := by
    have := rising_le c2 (n := 2 ^ 31) fun x hx => (c3 x hx).2.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by have := (c3 x hx).1; omega))
    simp only [nats_length] at this; omega
  have m0 : l.rows.val[0]! ∈ l.rows.val := by rw [getElem!_pos _ 0 l0]; exact List.getElem_mem l0
  obtain ⟨hr, nr, -⟩ := hrow _ m0
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Wide.row_spec l.rows.val[0]!)
  obtain rfl := (ho r).2 ⟨hr, nr⟩
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (Listed.slice_read l.rows.deref 0#usize (by simpa using l0))
  replace ei : l.rows.deref.index_usize 0#usize = ok l.rows.val[0]! := by rw [ei, hi, deref_val]; rfl
  have head : ∃ a : Seed, bytes a.val = seed' ∧ (dealer.deal_pieces r π a = div → dealer.deal_listed l π seed = div) ∧
      (∀ e, dealer.deal_pieces r π a = ok (.Err e) → dealer.deal_listed l π seed = ok (.Err e)) ∧
      ∀ p M, dealer.deal_pieces r π a = ok (.Ok (p, M)) → dealer.deal_listed l π seed =
        dealer.deal_listed_loop ⟨0#usize, l.rows.deref.len⟩ l p M (alloc.vec.Vec.with_capacity _ l.rows.deref.len) none >>= fun x =>
          x.2.elim (ok (.Ok (p, x.1))) fun e => ok (.Err e) := by
    obtain ⟨w, ew, hw'⟩ := spec_imp_exists (Listed.seeds hw l seed (Array.repeat 64#usize 0#u8) l1 l2)
    have c1 : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) w ⟨32#usize⟩
        ⦃ s => s.val = w.val.take 32 ⦄ := by
      step as ⟨s, es, ls⟩
      simp [es]
    obtain ⟨s2, e2, v2⟩ := spec_imp_exists c1
    have c2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat 32#usize 0#u8).to_slice s2 ⦃ s => s.val = w.val.take 32 ⦄ := by
      have : (Array.repeat 32#usize 0#u8).to_slice.length = s2.length := by simp [Slice.length, v2]
      step as ⟨u, eu⟩
      rw [eu, v2]
    obtain ⟨s3, e3, v3⟩ := spec_imp_exists c2
    refine ⟨(Array.repeat 32#usize 0#u8).from_slice s3, by rw [back_val _ _ (by simp [v3]), v3, bytes_take, hw'], ?_⟩
    unfold dealer.deal_listed
    simp only [list.List.impl.rows, bind_tc_ok, ei, deref_val, eo, core.option.Option.ok_or, Rd.branch_ok, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair, ew, lift,
      Array.to_slice_mut, e2, e3]
    refine ⟨fun e => by rw [e]; exact bind_tc_div _, fun x e => ?_, fun p M e => ?_⟩
    · simp only [e, Rd.branch_err, bind_tc_ok, Rd.residual_err]
    · simp only [e, Rd.branch_ok, bind_tc_ok, uncurry_apply_pair]
      generalize dealer.deal_listed_loop _ _ _ _ _ _ = z
      refine congrArg (z >>= ·) (funext ?_)
      rintro ⟨all, _ | x⟩ <;> rfl
  obtain ⟨a, ea, k0, k1, k2⟩ := head
  rw [← ea]
  split_ifs with D
  swap
  · exact k1 _ (pieces_refuse hπ a D)
  have := pieces_runs hw hP hπ (.inr hr) π a D
  split
  · rename_i e
    rw [e] at this
    exact k0 this
  · rename_i y e
    rw [e] at this
    obtain ⟨_, e', p, M, rfl, held⟩ := spec_imp_exists this
    refine ⟨p, M.val, held, ?_⟩
    rw [k2 p M e']
    refine spec_bind (listed_loop hw l l1 p M (fun n => entries l (row n) (d n) p (y.matrix _) none M.val)
      (fun n => AreEntries (row n) p M.val) (fun n hn => ?_) _ (by simp) _ rfl) ?_
    · obtain ⟨h1, h2, h3⟩ := hrow n hn
      simpa using (hE l n p none M.deref hw).2 (row n) (d n) _ h1 h2 h3 (held.given _)
    · rintro ⟨all, _ | x⟩ h
      · obtain ⟨κ, e, h⟩ := h
        rw [e]; exact (spec_ok _).2 ⟨rfl, h⟩
      · rw [show _ = _ from h]; exact (spec_ok _).2 rfl

end Refine.Glaze.Dealer
