import Refine.GyreHelpedBatch.Proof.Circuit.Lin
import Refine.GyreHelpedBatch.Proof.Circuit.Acc
import Refine.GyreHelpedBatch.Proof.Circuit.Tools
/-! # Results in -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}

/-- An opening writes one row of the opened lanes. -/
theorem open_spec (h : Fix κ t A kid x) (d : circuit.Dest) {i n : ℕ} (hd : code d = .inr i) (hi : i < n) (hn : n < 2 ^ 20)
    (hl : x.opened.val.length = n * κ) (w : Slice U32) (l : Fin κ → Fq) (hw : Holds w.val (ofFn l)) :
    x.open d w ⦃ x' => ∃ o : alloc.vec.Vec U32, x' = { x with opened := o } ∧ o.val.length = n * κ ∧
      (∀ s : Fin κ, Is o.val[i * κ + s]! (l s)) ∧ ∀ j (s : Fin κ), j ≠ i → o.val[j * κ + s]! = x.opened.val[j * κ + s]! ⦄ := by
  obtain ⟨i', e, rfl⟩ : ∃ i' : Usize, circuit.Attempts.opened_index d = ok (some i') ∧ i'.val = i := by
    cases d <;> simp only [code, reduceCtorEq, Sum.inr.injEq] at hd <;> exact ⟨_, rfl, hd⟩
  have hk := h.lanes
  have := h.range
  have lw : w.val.length = κ := by simpa using hw.length
  have b : i'.val * κ ≤ 2 ^ 20 * 128 := Nat.mul_le_mul (by omega) (by omega)
  unfold circuit.Attempts.open
  simp only [e, bind_tc_ok]
  refine spec_bind (Pₘ := fun (z : alloc.vec.Vec U32 × alloc.vec.Vec Bool) => z.2 = x.void ∧ z.1.val.length = n * κ ∧
    (∀ s : Fin κ, Is z.1.val[i'.val * κ + s]! (l s)) ∧ ∀ j (s : Fin κ), j ≠ i'.val → z.1.val[j * κ + s]! = x.opened.val[j * κ + s]!) ?_
    fun ⟨o, v⟩ ⟨e, h⟩ => (spec_ok _).2 ⟨o, by cases e; rfl, h⟩
  unfold circuit.Attempts.open_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec U32 × alloc.vec.Vec Bool) => z.2 = x.void ∧ z.1.val.length = n * κ ∧
    (∀ s : Fin κ, s.val < k → Is z.1.val[i'.val * κ + s]! (l s)) ∧
    ∀ j (s : Fin κ), j ≠ i'.val → z.1.val[j * κ + s]! = x.opened.val[j * κ + s]!) _ _ _ _ (by simp)
    ⟨rfl, hl, by simp, fun _ _ _ => rfl⟩ ?_ ?_
  · rintro s it it' ⟨o, v⟩ hs e ⟨rfl, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hs' : s.val < κ := hk ▸ hs
    have lt : s < w.len := by scalar_tac
    simp only [circuit.Attempts.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lt, if_true, ct.open]
    refine spec_bind (spec_bind (slice_get w s (by omega)) fun a ha => (spec_ok _).2 ha) fun a ha => ?_
    have ha : Is a (l ⟨s, hs'⟩) := ha ▸ hw.ofFn_get ⟨s, hs'⟩
    have ge : ¬ a ≥ mldsa.ring.Q := by have := ha.lt; simp only [mldsa.ring.Q, q] at *; scalar_tac
    simp only [ge, if_false]
    refine spec_bind (umul _ _ (by rw [hk]; omega)) fun p hp => spec_bind (uadd _ _ (by rw [hp, hk]; omega)) fun p' hp' => ?_
    rw [hp, hk] at hp'
    have lt' : p'.val < o.val.length := by rw [hp', h1]; exact idx_lt hi hs'
    refine spec_bind (put_spec o p' lt') ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [hb, h1], fun u hu => ?_, fun j u hj => ?_⟩
    · rw [hb, get_set lt', hp']
      split_ifs with c
      · obtain rfl : u = ⟨s, hs'⟩ := Fin.ext (by simpa using c)
        exact ha
      · exact h2 u (by omega)
    · rw [hb, get_set lt', hp', if_neg fun c => hj (by rw [← idx_div (i := j) u.2, c, idx_div hs']), h3 j u hj]
  · rintro it it' ⟨o, v⟩ e ⟨h0, h1, h2, h3⟩
    simp only [circuit.Attempts.open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h0, h1, fun s => h2 s (hk ▸ s.2), h3⟩

/-- The state after the results of the names `p`. -/
structure Got (t : Fq) (τ : ℕ → Fq) (an : Ans κ) (x y : circuit.Attempts) (p : List Nm) : Prop where
  same : core y = core { x with opened := y.opened }
  dests : y.dests = x.dests
  sizes : ∀ F, (fld y F).length = (fld x F).length
  room : y.opened.val.length = x.opened.val.length
  kept : ∀ k, .inl k ∈ p → Is (cell y (slot k)) (kept (At κ t) (mask κ τ k) (ans an (.inl k)))
  frame : ∀ c, .inl c ∉ p.map place' → cell y c = cell x c
  opened : ∀ o, .inr o ∈ p → ∀ s : Fin κ, Is y.opened.val[oi o * κ + s]! (ans an (.inr o) s)
omit [Wide] in
theorem Inv.with_opened (h : Inv t A kid τ an r 1 x) (o) : Fix κ t A kid { x with opened := o } :=
  ⟨h.fix.range, h.fix.view, h.fix.lanes, h.fix.mat, h.fix.kid, h.fix.handed, h.fix.sizes, h.fix.lens⟩
omit [Wide] in
theorem Got.inv (h : Inv t A kid τ an r 1 x) {y} (g : Got t τ an x y (shown κ r)) : Inv t A kid τ an r 2 y := by
  have h' : Inv t A kid τ an r 1 { x with opened := y.opened } :=
    ⟨h.with_opened _, h.round, fun c => ⟨(h.drawn c).bit, (h.drawn c).trit, (h.drawn c).coin⟩,
      fun c => ⟨(h.rooted c).delta, (h.rooted c).point, (h.rooted c).root⟩, fun c => ⟨(h.cubed c).one, (h.cubed c).two⟩,
      fun c => ⟨(h.picked c).xi, (h.picked c).r, (h.picked c).sameX, (h.picked c).sameR⟩, h.d, h.void, h.kept,
      fun a b => g.room.trans (h.room a b), by omega⟩
  refine h'.core g.same g.sizes (fun _ => h'.drawn (by omega)) (fun k hk => ?_) (fun _ => h'.room (by omega)) fun _ o ho =>
    g.opened o (List.mem_filter.2 ⟨ho ▸ mem_names (.inr o), by simp [isSum]⟩)
  by_cases m : .inl k ∈ shown κ r
  · rw [held_shown m]; exact g.kept k m
  · have apart : .inl (slot k) ∉ (shown κ r).map place' := fun c => by
      obtain ⟨n, hn, e⟩ := List.mem_map.1 c
      rcases n with k' | o
      · rcases hk.1 with c | ⟨c, -⟩
        · exact slot_apart c hk.2 (rnd_shown hn) (Sum.inl.inj e)
        · exact m (place_inj (n := .inl k') (n' := .inl k) ((rnd_shown hn).trans c.symm) e ▸ hn)
      · cases e
    rw [g.frame _ apart]
    refine h.kept k ⟨hk.1.imp_right fun ⟨c, _⟩ => ⟨c, .inr ⟨rfl, ?_⟩⟩, hk.2⟩
    by_contra q
    exact m (List.mem_filter.2 ⟨c ▸ mem_names (.inl k), by simpa [imp_iff_not_or] using q⟩)
omit [Wide] in
theorem Inv.skip (h : Inv t A kid τ an r 1 x) (he : shown κ r = []) : Inv t A kid τ an r 2 x :=
  Got.inv h (he ▸ ⟨rfl, rfl, fun _ => rfl, rfl, by simp, fun _ _ => rfl, by simp⟩)
instance : Inhabited circuit.Dest := ⟨.Square 0#usize⟩
instance : Inhabited shows.Out := ⟨.Kept 0#u32⟩
theorem take_spec (hS : Settles κ r) (hr : r < 13) (h : Inv t A kid τ an r 1 x) (hd : x.dests.val.map code = (shown κ r).map place')
    (outs : Slice shows.Out) (ho : Back t τ an (shown κ r) outs.val) :
    circuit.Attempts.Insts.Gyre_helpedShowsProgram.take x outs ⦃ x' => Inv t A kid τ an (r + 1) 0 x' ⦄ := by
  have l1 : x.dests.val.length = (shown κ r).length := by simpa using congrArg List.length hd
  have l2 := ho.length_eq
  have c1 : ¬ x.round ≥ circuit.DONE := by have := h.round; simp only [circuit.DONE]; scalar_tac
  have c2 : outs.len = x.dests.len := by scalar_tac
  have nd : ((shown κ r).map place').Nodup := (nodup_place r).sublist (List.filter_sublist.map _)
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.take
  simp only [c1, c2, if_false, bne_self_eq_false, Bool.false_eq_true, lt_self_iff_false, bind_tc_ok]
  refine spec_bind (Pₘ := fun y => Got t τ an x y (shown κ r)) ?_ fun y g => hS t A kid τ an y (g.inv h)
  unfold circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2
  refine index_loop _ (fun k y => Got t τ an x y ((shown κ r).take k)) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun _ => rfl, rfl, by simp, fun _ _ => rfl, by simp⟩ ?_ ?_
  · intro i it it' y hi e g
    have hi : i.val < (shown κ r).length := by simpa [l1] using hi
    have hy : Fix κ t A kid y := (h.with_opened _).core g.same g.sizes
    have hc : code x.dests.val[i.val]! = place' (shown κ r)[i.val] := by
      have := List.getElem_map code (l := x.dests.val) (i := i.val) (h := by simpa [l1] using hi)
      simp only [hd, List.getElem_map] at this
      rw [getElem!_pos _ _ (by omega), ← this]
    have hb := List.Forall₂.get ho hi (by omega)
    have ht : (shown κ r).take (i.val + 1) = (shown κ r).take i.val ++ [(shown κ r)[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    have new : place' (shown κ r)[i.val] ∉ ((shown κ r).take i.val).map place' := by
      have := nd.sublist ((List.take_sublist (i.val + 1) _).map place')
      rw [ht, List.map_append, List.nodup_append] at this
      exact fun m => this.2.2 _ m _ (by simp) rfl
    have mem := List.getElem_mem hi
    simp only [List.get_eq_getElem] at hb
    rw [ht]
    generalize (shown κ r)[i.val] = n at hc hb new mem
    simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, g.dests]
    refine spec_bind (at_spec _ i (by omega)) fun d hd' => ?_
    rw [← hd'] at hc
    have rd : outs.index_usize i = ok outs.val[i.val] := by
      obtain ⟨z, e, hz⟩ := spec_imp_exists (Slice.index_usize_spec outs i (show i.val < outs.val.length by omega)); rw [e, hz]
    rcases n with k | o
    · obtain ⟨p, ep, hp⟩ := hb
      have oi : circuit.Attempts.opened_index d = ok none := by
        cases d <;> first | rfl | simp [code, place'] at hc
      simp only [oi, rd, ep, bind_tc_ok]
      refine spec_bind (store_spec d hc (by rw [hy.sizes]; exact slot_lt k) p) fun y' ⟨a1, a2, a3, a4⟩ => ?_
      have eo : y'.opened = y.opened := congrArg (·.opened) a1
      refine (spec_ok _).2 ⟨y', rfl, a1.trans (eo ▸ g.same), a2.trans g.dests, fun F => (a3 F).trans (g.sizes F), eo ▸ g.room,
        fun k' m => ?_, fun c m => ?_, fun o m => eo ▸ g.opened o (by simpa using m)⟩
      · rcases List.mem_append.1 m with m | m
        · rw [a4, if_neg fun e => new (by rw [show place' (.inl k) = place' (.inl k') from congrArg Sum.inl e.symm]
                                          exact List.mem_map_of_mem m)]
          exact g.kept k' m
        · obtain rfl : k' = k := Sum.inl.inj (List.mem_singleton.1 m)
          rw [a4, if_pos rfl]; exact hp
      · rw [List.map_append, List.mem_append, not_or] at m
        rw [a4, if_neg fun e => m.2 (by simp [place', e]), g.frame c m.1]
    · obtain ⟨w, p, ep, hw⟩ := hb
      obtain ⟨j, oi⟩ : ∃ j, circuit.Attempts.opened_index d = ok (some j) := by
        cases d <;> first | exact ⟨_, rfl⟩ | simp [code, place'] at hc
      have ro : rndO o = r := rnd_shown mem
      have lt := ro ▸ oi_lt o
      have nb : nOpen r < 2 ^ 20 := by unfold nOpen; split <;> norm_num
      simp only [oi, rd, ep, bind_tc_ok]
      refine spec_bind (open_spec hy d hc lt nb (g.room.trans (h.room (by omega) (by omega))) _ _ (by rw [deref_val]; exact hw)) ?_
      rintro _ ⟨v, rfl, b1, b2, b3⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, g.dests, g.sizes, b1.trans (h.room (by omega) (by omega)).symm,
        fun k m => g.kept k (by simpa using m), fun c m => g.frame c fun q => m (by rw [List.map_append]; exact List.mem_append_left _ q), fun o' m s => ?_⟩
      · rw [core_eq g.same]; rfl
      · rcases List.mem_append.1 m with m | m
        · rw [b3 _ s fun e => new (by rw [show place' (.inr o) = place' (.inr o') from congrArg Sum.inr e.symm]
                                      exact List.mem_map_of_mem m)]
          exact g.opened o' m s
        · obtain rfl : o' = o := Sum.inr.inj (List.mem_singleton.1 m)
          exact b2 s
  · intro it it' y e g
    simp only [circuit.Attempts.Insts.Gyre_helpedShowsProgram.take_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨y, rfl, by rwa [List.take_of_length_le (by simp [l1])] at g⟩
end Refine.GyreHelpedBatch.Attempt
