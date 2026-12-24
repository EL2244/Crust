import Refine.SeedEngine.Proof.Link.Bases
import Refine.SeedEngine.Proof.Link.Expand
import Refine.SeedEngine.Proof.Link.Leaves
import Refine.SeedEngine.Proof.Tree
/-! # The list of a dealer -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo} {g : Bytes} {st : link.State}

/-- A range of a vector, written. -/
theorem write_part {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ s back =>
      s.val.length = b.val - a.val ∧ ∀ s' : Slice T, s'.val.length = b.val - a.val → (back s').val.length = v.val.length ∧
        ∀ j, (back s').val[j]! = if a.val ≤ j ∧ j < b.val then s'.val[j - a.val]! else v.val[j]! ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice hab hb) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨l, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec T).val = v.val.setSlice! a.val s'.val := by rw [vec_mk_val, eb]; simp; rfl
  dsimp only
  rw [this]
  refine ⟨by simp, fun j => ?_⟩
  split <;> simp_lists

theorem runs_fill (W : Words64) (h : LinkOk P) (hk : Known P st y) {w} (hw : Expanded P y g χ w) {n : ℕ} (hn : n < P.numbers.val.length)
    (rows : alloc.vec.Vec (Array k.K 64#usize)) (count : Usize) (hr : rows.val.length = wordsN P n)
    (hc : count.val = (wordsN P n + 63) / 64) :
    link.State.prove_loop0_loop0_loop0 ⟨0#usize, count⟩ st w (numbersAt P n).owner (numbersAt P n).count (numbersAt P n).bits
      (numbersAt P n).factors (numbersAt P n).modulus rows ⦃ w' r => w' = w ∧
        Rows r.val (numbersAt P n).count.val fun i => gen ^ (etaBase P y χ n i).val ⦄ := by
  unfold link.State.prove_loop0_loop0_loop0
  obtain ⟨-, small, -⟩ := numbersOk h hn
  have um := umax W
  have run : link.RUN.val = 64 := by simp [link.RUN]
  have ws : wordsN P n ≤ 2 ^ 20 := by unfold wordsN; omega
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array seed_engine.k.K 64#usize)) => r.val.length = wordsN P n ∧ ∀ i < 64 * k, ∀ a < 64,
    64 * i + a < (numbersAt P n).count.val → SeedEngine.cell r.val i a = gen ^ (etaBase P y χ n (64 * i + a)).val)
    _ _ _ _ (by simp) ⟨hr, by simp⟩ ?_ ?_
  · rintro k it it' rows hk' e ⟨l1, l2⟩
    simp only [link.State.prove_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (show spec _ (fun r : Usize => r.val = min (wordsN P n) (64 * (k.val + 1))) from ?_) fun stop hs => ?_
    · split
      · exact (spec_ok _).2 (by scalar_tac)
      · step as ⟨c, hc⟩
        step as ⟨u, hu⟩
        scalar_tac
    step with table_at h hw hn as ⟨t, ht⟩
    step as ⟨f, hf⟩
    step as ⟨f', hf'⟩
    rw [run] at hf hf'
    step with write_part rows f' stop (by omega) (by omega) as ⟨part, back, p1, p2⟩
    step with bases_spec W h hk.at hn ht f part (by omega) (by omega) as ⟨r, r1, r2⟩
    obtain ⟨b1, b2⟩ := p2 r (by omega)
    refine ⟨_, rfl, b1.trans l1, fun i hi a ha c => ?_⟩
    rw [SeedEngine.cell, b2]
    split
    · have := r2 (i - f'.val) (by omega) a ha (by rw [show f.val + (i - f'.val) = i by omega]; exact c)
      rwa [show f.val + (i - f'.val) = i by omega] at this
    · exact l2 i (by unfold wordsN at hs; omega) a ha c
  · rintro it it' rows e ⟨l1, l2⟩
    simp only [link.State.prove_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, l1, fun i hi => ?_⟩
    have := l2 (i / 64) (by unfold wordsN at hc; omega) (i % 64) (by omega) (by omega)
    rwa [show 64 * (i / 64) + i % 64 = i by omega] at this

theorem own_bases (W : Words64) (h : LinkOk P) (hd : DealerOk P d) (hk : Known P st y) {w} (hw : Expanded P y g χ w) :
    link.State.prove_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len d.numbers⟩ st P w d.numbers ⦃ P' w' => P' = P ∧ Expanded P y g χ w' ∧
      ∀ l < d.numbers.val.length, Rows (w'.bases.val[numAt d l]!).val (numbersAt P (numAt d l)).count.val
        fun i => gen ^ (etaBase P y χ (numAt d l) i).val ⦄ := by
  unfold link.State.prove_loop0_loop0
  refine index_loop _ (fun k (w : link.Powers) => Expanded P y g χ w ∧ ∀ l < k, l < d.numbers.val.length →
    Rows (w.bases.val[numAt d l]!).val (numbersAt P (numAt d l)).count.val fun i => gen ^ (etaBase P y χ (numAt d l) i).val)
    _ _ _ _ (by simp) ⟨hw, by simp⟩ ?_ ?_
  · rintro l it it' w hl e ⟨hw, hb⟩
    have hl : l.val < d.numbers.val.length := by simpa using hl
    have hn := numAt_lt hd hl
    have lb := hw.bases.1
    simp only [link.State.prove_loop0_loop0.body, e, bind_tc_ok]
    step with numAt_at l hl as ⟨n, en⟩
    step with numbers_at (P := P) n (by omega) as ⟨N, hN⟩
    rw [en] at hN
    subst hN
    step with core.num.Usize.div_ceil_spec _ _ (by rw [lanes_val]; omega) as ⟨words, hws⟩
    rw [lanes_val] at hws
    have cl : (core.clone.CloneArray 64#usize k.K.Insts.CoreCloneClone).clone (Array.repeat 64#usize k.K.ZERO) =
        ok (Array.repeat 64#usize k.K.ZERO) := by
      obtain ⟨a', e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec k.K.Insts.CoreCloneClone (Array.repeat 64#usize k.K.ZERO)
        fun _ _ => cloneK _)
      rw [← h] at e; exact e
    step with fromElem_spec _ _ cl as ⟨rows, hr⟩
    have lr : rows.val.length = wordsN P (numAt d l.val) := by rw [hr, List.length_replicate, hws]; rfl
    step with core.num.Usize.div_ceil_spec _ link.RUN (by simp [link.RUN]) as ⟨c, hc⟩
    step with runs_fill W h hk hw hn rows c lr (by rw [hc, ← lr]; simp [link.RUN]) as ⟨w', r, e1, e2⟩
    subst e1
    step with numAt_at l hl as ⟨n', en'⟩
    step as ⟨_, back, _, hback⟩
    subst hback
    have got : ∀ j, (w'.bases.set n' r).val[j]! = if j = numAt d l.val then r else w'.bases.val[j]! := fun j => by
      rw [alloc.vec.Vec.set_val_eq, Groups.get_set (by omega), en']
    refine ⟨_, rfl, ⟨hw.digest, hw.inverses, hw.tables, hw.fixed, by simpa using lb, fun j hj => ?_⟩, fun j hj hj' => ?_⟩
    · have hj' : j < w'.bases.val.length := by simpa using hj
      rw [← getElem!_pos _ j hj, got]
      split
      · rename_i c; exact .inr (c ▸ e2)
      · rw [getElem!_pos _ j hj']; exact hw.bases.2 j hj'
    · dsimp only
      rw [got]
      split
      · rename_i c; exact c ▸ e2
      · rename_i c; exact hb j (by by_contra k; exact c (by rw [show j = l.val by omega])) hj'
  · rintro it it' w e ⟨hw, hb⟩
    simp only [link.State.prove_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hw, fun l hl => hb l (by simpa using hl) hl⟩

theorem own_enter {me F} (h : Own P me x F) : Own P me (enterList P y g χ x d) F := fun a ha e w hw => by
  show (Function.update x.values _ _ w).There
  rw [Function.update_apply]
  split
  · exact fun c => by cases c
  · exact h a ha e w hw

theorem dealers_prove (h : Linking P s x) (hk : Known P st y) (me : Usize) (g : Array U8 64#usize) {w} (hw : Expanded P y (bytes g.val) χ w)
    (v : alloc.vec.Vec Dealer) (hv : v.val = dealers P) (t : Own P me.val x fun d => listMask P d :: leafWires P d) :
    link.State.prove_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ st P me g s w v ⦃ s' w' => Expanded P y (bytes g.val) χ w' ∧
      Stands P s' (asDealer P me.val (enterList P y (bytes g.val) χ) x) ⦄ := by
  unfold link.State.prove_loop0
  have W := h.words
  refine index_loop _ (fun k (r : Plan × store.Store × link.Powers) => r.1 = P ∧ Expanded P y (bytes g.val) χ r.2.2 ∧
    Stands P r.2.1 (upTo P me.val (enterList P y (bytes g.val) χ) x k) ∧
    Own P me.val (upTo P me.val (enterList P y (bytes g.val) χ) x k) fun d => listMask P d :: leafWires P d)
    _ _ _ _ (by simp) ⟨rfl, hw, h.stands, t⟩ ?_ ?_
  · rintro p it it' ⟨P', s, w⟩ hp e ⟨rfl, hw, hs, t⟩
    have hp : p.val < (dealers P').length := by simpa [hv] using hp
    dsimp only at hw hs t h hk hv
    generalize hx : upTo P' me.val (enterList P' y (bytes g.val) χ) x p.val = x' at hs t
    have h' : Linking P' s x' := ⟨W, h.framed, h.link, hs⟩
    have hd := dealerOk h.link hp
    simp only [link.State.prove_loop0.body, e, bind_tc_ok]
    step with dealer_at hv p hp as ⟨d, ed⟩
    rw [upTo_succ hp, hx, ← ed]
    rw [← ed] at hd
    split
    · rename_i c
      have c' : d.owner.val = me.val := by rw [c]
      have t' := t d (ed ▸ dealerAt_mem hp) c'
      obtain ⟨m1, m2, -⟩ := list_wires h.framed hd
      obtain ⟨d1, d2, d3, d4, -⟩ := depth_facts h.link hd
      rw [if_pos c']
      step with own_bases W h.link hd hk hw as ⟨P1, w1, e1, e2, e3⟩
      subst e1
      step with wires_spec h.framed hd as ⟨mo, em, eo⟩
      obtain ⟨mask, out⟩ := mo
      dsimp only at em eo
      step with coins_spec st g me 0 as ⟨coins, hc⟩
      step with value_is hs mask (em ▸ m1.1) as ⟨mv, hm⟩
      rw [em, m1.2.1, m1.2.2] at hm
      obtain ⟨k1, k2⟩ := hm.ksOf
      step as ⟨ms, hms⟩
      have e2' : Expanded P1 y (bytes g.val) χ {w1 with dealer := p} := ⟨e2.digest, e2.inverses, e2.tables, e2.fixed, e2.bases⟩
      step with proves_holds W _ _ _ _ _ _ _ _ _ d.depth ms coins _ _
        (pours_spec h' e2' hp ed (fun a ha => t' a (List.mem_cons_of_mem _ ha)) e3) (by omega) d2 d3 d4
        (by rw [hms, k2 (t' _ List.mem_cons_self)]) hc as ⟨list, _, hl, _⟩
      rw [filled_eq h.link hd, hms, k1, ← c'] at hl
      have lo : out.val < s.values.val.length := by rw [hs.values.1, eo]; exact m2.1
      step as ⟨_, back, _, hback⟩
      subst hback
      refine ⟨_, rfl, rfl, e2', ?_, own_enter t⟩
      refine hs.set_value (d := .K list) ?_ (by rw [alloc.vec.Vec.set_val_eq, eo])
      rw [m2.2.1, m2.2.2]
      refine ⟨rfl, ?_, hl⟩
      rw [← elsK_length, hl]
      exact (honestParts_holds _ _ _ _ _ 0).1
    · rename_i c
      rw [if_neg fun k => c (UScalar.eq_of_val_eq k)]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hw, hs, t⟩
  · rintro it it' ⟨P', s, w⟩ e ⟨-, hw, hs, -⟩
    simp only [link.State.prove_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hw, ?_⟩
    rwa [show (alloc.vec.Vec.len v).val = (dealers P).length by simp [hv], upTo_all] at hs

theorem proves : LinkProves := by
  rintro P s x st y y' x' me rid g h ⟨l1, l2, l3, -⟩ ⟨n1, n2, n3⟩ e
  simp only [linkProve] at e
  split at e
  · rename_i c
    obtain ⟨n, hn⟩ := c
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    unfold link.State.prove
    step with expand_spec h.showing y rid g n2 hn as ⟨w, hw⟩
    step with link_spec h.link as ⟨l, hl, _⟩
    step with dealers_prove h ⟨l1, l2, l3, n1⟩ me g hw l.dealers hl n3 as ⟨s', w', e1, e2⟩
    exact ⟨⟨l1, l2, l3, e1.digest, e1.inverses, e1.tables, e1.fixed, e1.bases⟩, e2⟩
  · cases e

end Refine.SeedEngine.Batch.Proof.Link
