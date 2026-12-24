import Refine.SeedEngineFirm.Proof.Account.Fold
import Refine.SeedEngineFirm.Proof.Account.Statement
/-! # The tail of an account -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend lend')
open Refine.Mldsa (Gives)
open Sheet (kept_on rules)
variable {v : firm.account.shape.Shape} {s : Shape}

deriving instance Inhabited for mldsa.keccak.Stream
theorem cut_get (l : List (List ℕ)) (b : Bytes) : (cutParts l b).length = l.length ∧ ∀ k (h : k < l.length),
    (cutParts l b)[k]! = (b.drop ((l.take k).map partBytes).sum).take (partBytes l[k]) := by
  induction l generalizing b with
  | nil => exact ⟨rfl, nofun⟩
  | cons a l ih =>
    refine ⟨by simp [cutParts, (ih _).1], fun k h => ?_⟩
    rcases k with _ | k
    · rfl
    · rw [cutParts, List.getElem!_cons_succ, (ih _).2 k (by simpa using h), List.drop_drop]; rfl
theorem scan_get (f : Bytes → Bytes → Bytes) (l : List Bytes) (a : Bytes) {k : ℕ} (h : k < l.length) :
    (l.scanl f a).tail[k]! = f ((l.take k).foldl f a) l[k]! := by
  induction l generalizing a k with
  | nil => cases h
  | cons x l ih =>
    have e (b : Bytes) : l.scanl f b = b :: (l.scanl f b).tail := by cases l <;> simp
    rw [List.scanl_cons, List.tail_cons, e]
    rcases k with _ | k
    · rfl
    · exact ih (f a x) (Nat.lt_of_succ_lt_succ h)
theorem mapM_snoc {α β : Type} {f : α → Option β} {l : List α} {k : ℕ} (h : k < l.length) {r : List β} (e : (l.take k).mapM f = some r) :
    (∀ y, f l[k] = some y → (l.take (k + 1)).mapM f = some (r ++ [y])) ∧ (f l[k] = none → l.mapM f = none) := by
  refine ⟨fun y c => by rw [List.take_succ_eq_append_getElem h, List.mapM_append, e]; simp [c], fun c => ?_⟩
  rw [← List.take_append_drop k l, List.mapM_append, e, List.drop_eq_getElem_cons h, List.mapM_cons, c]; rfl
/-- The vectors of all parts, and the coins after each. -/
def Chained (s : Shape) (k : ℕ) (all : List (List Vec)) (h : List Bytes) (d : List (alloc.vec.Vec store.Data)) (t : List mldsa.keccak.Stream) : Prop :=
  d.length = k ∧ t.length = k ∧ all.length = k ∧ ∀ l < k, (all[l]!.length = 7 ∧ Read (inputRings.zip s.parts[l]!) d[l]!.val all[l]!) ∧
    Gives t[l]! (coinsAfter h[l]!) 0
theorem snoc_get {α : Type} [Inhabited α] (l : List α) (a : α) (i : ℕ) : (l ++ [a])[i]! = if i = l.length then a else l[i]! := by
  split_ifs with c
  · simp [c]
  · by_cases d : i < l.length
    · simp [List.getElem?_append_left d]
    · rw [getElem!_neg, getElem!_neg] <;> simp <;> omega
theorem chain_spec (W : Words64) (h : IsShape v s) (parts : Slice (Array Usize 7#usize)) (e : parts.val.map (nats ·.val) = s.parts) (m : Slice U8)
    (hm : (s.parts.map partBytes).sum ≤ m.val.length) (st : Array U8 64#usize) (without) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 40) :
    let p := cutParts s.parts (bytes m.val); let g := (p.scanl nextDigest (bytes st.val)).tail
    firm.account.prover.chain parts m (st, without) out ⦃ r o => Matches (fun c all => Chained s s.parts.length all g c.all.val c.drawn.val ∧
      bytes o.val = bytes out.val ++ g.flatten ∧ o.val.length < 2 ^ 41) r
      (orElse .Malformed ((s.parts.zip p).mapM fun a => vectorsIn (inputRings.zip a.1) a.2)) ⦄ := by
  intro p g
  have := umax W
  have := parts_le h
  have := h.deep
  obtain ⟨lp, small⟩ := parts_small h
  obtain ⟨c1, c2⟩ := cut_get s.parts (bytes m.val)
  have l : parts.val.length = s.parts.length := by simp [← e]
  have lg : g.length = s.parts.length := by simp [g, p, c1]
  simp only [firm.account.prover.chain, uncurry_apply_pair]
  unfold firm.account.prover.chain_loop
  refine span_loop stepsSize _ (fun k (x : alloc.vec.Vec U8 × Array U8 64#usize × alloc.vec.Vec (alloc.vec.Vec store.Data) ×
    alloc.vec.Vec mldsa.keccak.Stream × Usize) => bytes x.1.val = bytes out.val ++ (g.take k).flatten ∧ x.1.val.length = out.val.length + 64 * k ∧
    bytes x.2.1.val = (p.take k).foldl nextDigest (bytes st.val) ∧ x.2.2.2.2.val = ((s.parts.take k).map partBytes).sum ∧
    ∃ all, ((s.parts.zip p).take k).mapM (fun a => vectorsIn (inputRings.zip a.1) a.2) = some all ∧ Chained s k all g x.2.2.1.val x.2.2.2.1.val) _ _ _ _
    ⟨by simp, rfl, rfl, rfl, [], rfl, rfl, rfl, rfl, nofun⟩ ?_ ?_
  · rintro i it it' ⟨o, d, all, dr, a⟩ - hi c ⟨h1, h2, h3, h4, vs, h5, h6, h7, h8, h9⟩
    replace hi : i.val < s.parts.length := by simpa [l] using hi
    have le := ((List.take_sublist (i.val + 1) s.parts).map partBytes).sum_le_sum fun _ _ => Nat.zero_le _
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at le
    dsimp only at h1 h2 h3 h4 h6 h7
    simp only [firm.account.prover.chain_loop.body, c, bind_tc_ok]
    have at' : Slice.index_usize parts i ⦃ x => nats x.val = s.parts[i.val] ⦄ := spec_mono (Slice.index_usize_spec _ i (by simp; omega)) fun x ex => by
      simp [ex, ← e]
    have sm := (small _ (List.getElem_mem hi)).2
    refine spec_bind at' fun x ex => spec_bind (bytes_spec W x (ex ▸ sm)) fun n hn => spec_bind at' fun y ey => ?_
    rw [ex] at hn
    refine range_bytes m a n (by omega) fun b hb lb => spec_bind (take_spec W y (ey ▸ sm) b (by rw [ey]; omega)) fun r hr => ?_
    rw [h4, hn, ← c2 _ hi] at hb
    have q := mapM_snoc (show i.val < (s.parts.zip p).length by simp [p, c1, hi]) h5
    rw [List.getElem_zip, ← get_eq (l := p), ← hb] at q
    rw [ey] at hr
    rcases z : vectorsIn (inputRings.zip s.parts[i.val]) (bytes b.val) with _ | w <;> rw [z] at hr <;> rcases r with u | u <;>
      simp only [branch_ok, branch_err, passed_on, bind_tc_ok]
    · cases hr
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [q.2 z]; exact hr⟩)
    swap
    · cases hr
    step as ⟨all', ha⟩
    refine range_bytes m a n (by omega) fun b' hb' _ => ?_
    rw [h4, hn, ← c2 _ hi] at hb'
    step as ⟨j, hj⟩
    refine spec_bind (Pₘ := fun x => x = true) ?_ ?_
    · split
      · exact (spec_ok _).2 rfl
      · exact kept_on rules.2.2.2.2 _ ((spec_ok _).2 rfl)
    rintro _ rfl
    simp only [firm.account.prover.step_on, if_true, lift, bind_tc_ok]
    refine spec_bind (step_spec d b') fun d' hd => spec_bind (add_bytes W o _ (by simp; omega)) fun o' ⟨o1, o2⟩ => spec_bind (coins_spec d') fun t ht => ?_
    have eg : g[i.val]! = bytes d'.val := by rw [hd, h3, hb']; exact scan_get _ _ _ (c1 ▸ hi)
    step as ⟨dr', hdr⟩
    step as ⟨a', ha'⟩
    refine .inl ⟨_, rfl, ?_, by simp at o2 ⊢; omega, ?_, ?_, vs ++ [w], q.1 w z, by simp [ha, h6], by simp [hdr, h7], by simp [h8], fun k hk => ?_⟩
    · rw [o1, h1, List.take_succ_eq_append_getElem (lg ▸ hi), ← get_eq, eg]; simp
    · rw [List.take_succ_eq_append_getElem (c1 ▸ hi), List.foldl_concat, ← h3, ← get_eq, ← hb', hd]
    · rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, ← h4, ha', hn]; rfl
    · simp only [ha, hdr, snoc_get, h6, h7, h8]
      split_ifs with c
      · rw [c, eg, get_eq hi]; exact ⟨hr, ht⟩
      · exact h9 k (by omega)
  · rintro it it' ⟨o, d, all, dr, a⟩ c ⟨h1, h2, -, -, vs, h5, h6⟩
    rw [show max (0#usize).val parts.len.val = s.parts.length by simp [l]] at h1 h2 h5 h6
    simp only [firm.account.prover.chain_loop.body, c, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h5
    exact (spec_ok _).2 ⟨_, rfl, by rw [h5]; exact ⟨h6, by rwa [List.take_of_length_le lg.le] at h1, by dsimp only at h2 ⊢; omega⟩⟩

theorem part_at (h : IsShape v s) {l i : ℕ} (hl : l ≤ s.levels) (hi : i < 6) : (inputRings.zip s.parts[1 + l]!)[1 + i]! = (accountRings[i]!,
    if l < s.blocks[i]!.length then 2 * (s.blocks[i]!)[l]! - 2 else if l = s.levels ∧ s.blocks[i]! ≠ [] then 1 else 0) := by
  have := h.six
  rw [Nat.add_comm 1 l, Shape.parts, List.getElem!_cons_succ, get_eq (l := List.map _ _) (by simp; omega), List.getElem_map, List.getElem_range, inputRings,
    List.zip_cons_cons, Nat.add_comm 1 i, List.getElem!_cons_succ, get_eq (by simp [accountRings]; omega), List.getElem_zip, List.getElem_map, ← get_eq, ← get_eq (l := s.blocks)]
variable (W : Words64) (H : Prove.Piled) (h : IsShape v s) {c p} (hc : ArePiles c p) (busy : Busy s p)
include W H h hc busy
theorem fold_all_spec (ch : firm.account.prover.Chain) {all g z} (hd : Chained s (s.levels + 2) all g ch.all.val ch.drawn.val ∨ ∃ t,
      Chained s (s.levels + 2) all g ch.all.val t ∧ ∃ x, ch.drawn.val = t.set 0 x)
    (hz : ((List.range s.levels).foldlM (fun c l => folded s l (fun i => (all[1 + l]!)[1 + i]!) g[1 + l]! c) p).run = some z) :
    firm.account.prover.fold_all v c ch ⦃ r c' ch' => Folded s z r c' ∧ ch'.all = ch.all ∧ ch'.drawn.val.length = s.levels + 2 ∧
      Gives ch'.drawn.val[s.levels + 1]! (coinsAfter g[s.levels + 1]!) 0 ⦄ := by
  have := umax W
  have := h.deep
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, e1, e2⟩ : ∃ t, Chained s (s.levels + 2) all g ch.all.val t ∧ ch.drawn.val.length = t.length ∧
      ∀ k, 1 ≤ k → ch.drawn.val[k]! = t[k]! := by
    rcases hd with c | ⟨t, c, x, e⟩
    · exact ⟨_, c, rfl, fun _ _ => rfl⟩
    · exact ⟨t, c, by simp [e], fun k hk => by simp [e, List.getElem?_set_ne (show 0 ≠ k by omega)]⟩
  rw [← h.levels] at hz
  unfold firm.account.prover.fold_all firm.account.prover.fold_all_loop
  refine tried_range _ _ (fun l (x : check.prove.Piles × firm.account.prover.Chain) y => ArePiles x.1 y ∧ Busy s y ∧ x.2.all = ch.all ∧
    x.2.drawn.val.length = t.length ∧ ∀ k, l + 1 ≤ k → x.2.drawn.val[k]! = t[k]!) (fun y (x : _ × _ × firm.account.prover.Chain) =>
      Folded s y x.1 x.2.1 ∧ x.2.2.all = ch.all ∧ x.2.2.drawn.val.length = s.levels + 2 ∧
        Gives x.2.2.drawn.val[s.levels + 1]! (coinsAfter g[s.levels + 1]!) 0) _ (c, ch) _ ⟨hc, busy, rfl, e1, e2⟩ hz ?_ ?_
  · rintro l it it' ⟨c, ch'⟩ y z hl e ⟨a1, a2, a3, a4, a5⟩ hz
    rw [h.levels] at hl
    dsimp only at a1 a3 a4 a5
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := h4 (1 + l.val) (by omega)
    simp only [firm.account.prover.fold_all_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (cell_spec ch'.all k (by rw [a3]; omega)) fun d hd => ?_
    rw [a3, hk] at hd
    rw [← hd] at b2 b3
    step as ⟨u, hu⟩
    step as ⟨k', hk'⟩
    refine spec_bind (lend' ch'.drawn k' (by omega)) fun ⟨st, back⟩ ⟨s1, s2⟩ => ?_
    rw [← get_eq, hk', a5 _ (by omega)] at s1
    refine spec_bind (fold_spec W H h a1 a2 l u ⟨by simp [hu]; omega, fun i R T _ C _ _ _ _ L hi lt => ?_⟩ (s1 ▸ b4) hz) ?_
    · have := b3 (1 + i.val) (by omega)
      rw [part_at h hl.le hi, if_pos lt, L.ring] at this
      rw [show u.val[i.val]! = d.val[1 + i.val]! by simp [hu, Nat.add_comm]]
      exact (L.carries.read (.inl rfl) this.1 this.2).imp_right And.left
    rintro ⟨r, c', st'⟩ hr
    have a6 (j) (hj : l.val + 1 + 1 ≤ j) : (back st').val[j]! = t[j]! := by
      rw [← a5 j (by omega), s2]; simp [List.getElem?_set_ne (show k'.val ≠ j by omega)]
    have a7 : (back st').val.length = t.length := by simp [s2, a4]
    rcases z with e | z
    · obtain rfl : r = _ := hr
      simp only [branch_err, passed_on, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, a3, a7.trans h2, by rw [a6 _ (by omega)]; exact (h4 _ (by omega)).2⟩
    · obtain ⟨rfl, hr⟩ := hr
      simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hr.1, hr.2, a3, a7, a6⟩
  · rintro it it' ⟨c, ch'⟩ y e ⟨a1, a2, a3, a4, a5⟩
    simp only [firm.account.prover.fold_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨rfl, a1, a2⟩, a3, a4.trans h2, by rw [a5 _ (by rw [h.levels])]; exact (h4 _ (by omega)).2⟩
theorem put_ends_spec (d : Slice store.Data) {x : List Vec} (hd : x.length = 7 ∧ Read (inputRings.zip s.parts[s.levels + 1]!) d.val x) {st g z}
    (hg : Gives st (coinsAfter g) 0) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 41) (hz : (deltas s (fun i => x[1 + i]!) true g
      (fun i y => encode 2 accountRings[i]! x[1 + i]! ++ encode 2 accountRings[i]! y) p).run = some z) :
    ∃ b, z = .ok b ∧ firm.account.prover.put_ends v c d st out ⦃ _ o => bytes o.val = bytes out.val ++ b ∧ o.val.length < 2 ^ 42 ⦄ := by
  rw [deltas_eq h] at hz
  obtain ⟨y, hy, rfl⟩ := map_some hz
  have := h.nodup.2.1
  suffices a : firm.account.prover.put_ends v c d st out ⦃ r => ∃ b, y = .ok b ∧ bytes r.2.val = bytes out.val ++ b.1 ∧ r.2.val.length < 2 ^ 42 ⦄ by
    obtain ⟨_, -, b, rfl, -⟩ := spec_imp_exists a
    exact ⟨_, rfl, spec_mono a fun _ ⟨_, e, c⟩ => by cases e; exact c⟩
  unfold firm.account.prover.put_ends firm.account.prover.put_ends_loop
  refine tried_loop s.rings _ _ (fun k (u : mldsa.keccak.Stream × alloc.vec.Vec U8) t => Gives u.1 (coinsAfter g) t.2 ∧
    bytes u.2.val = bytes out.val ++ t.1 ∧ u.2.val.length ≤ out.val.length + 2624 * k) (fun y (r : _ × alloc.vec.Vec U8) => ∃ b, y = .ok b ∧
      bytes r.2.val = bytes out.val ++ b.1 ∧ r.2.val.length < 2 ^ 42) _ (st, out) _ (len_nats h.rings) ⟨hg, by simp, by simp⟩ hy ?_ ?_
  · rintro k it it' ⟨st, o⟩ t z hk e ⟨a1, a2, a3⟩ hz
    dsimp only at a1 a2 a3
    simp only [firm.account.prover.put_ends_loop.body, e, bind_tc_ok]
    refine spec_bind (h.ring_at k hk) fun i ⟨ei, hi⟩ => spec_bind (rings_at i hi) fun r hr => ?_
    obtain ⟨R, T, _, C, get, set, see, put, L⟩ := lanes W H i hi
    have q := hd.2.2 (1 + i.val) (by omega)
    rw [Nat.add_comm s.levels, part_at h le_rfl hi, if_neg (by have := (h.block hi).2.2; omega), L.ring] at q
    obtain ⟨q1, q2, -⟩ := L.carries.read (.inl rfl) q.1 q.2
    have q3 : (C.values x[1 + i.val]!).length ≤ 1 := by rw [q2]; split_ifs <;> omega
    have at' {β} {f : store.Data → Result β} {post} (hf : f d.val[1 + i.val]! ⦃ post ⦄) :
        (do let j ← 1#usize + i; let x ← Slice.index_usize d j; f x) ⦃ post ⦄ :=
      spec_bind (Usize.add_spec (by have := usize_big; simp; omega)) fun j e => spec_bind (Residue.slice_at_spec d j (by rw [hd.2.1]; simp at e; omega))
        fun _ e' => by rw [e', e]; exact hf
    rw [← ei] at hz
    obtain ⟨y, j, rfl, hδ⟩ := L.delta hi hc busy _ (.inl q1) (fun ne c => by rw [c, if_pos ⟨rfl, ne⟩] at q2; cases q2) a1 hz
    rw [L.ring] at hr
    subst hr
    have b1 := ringBytes_le L.carries.ring.1.ok (C.values x[1 + i.val]!).length
    have b2 := ringBytes_le L.carries.ring.1.ok 1
    refine at' (spec_bind (L.carries.put o _ _ (.inl q1) (by omega) (by omega)) fun o1 e1 => spec_bind (rings_at i hi) fun r hr => at' ?_)
    have l1 := congrArg List.length e1
    simp only [bytes_length, List.length_append, L.carries.length] at l1
    rw [L.ring] at hr
    subst hr
    refine spec_bind hδ fun ⟨u, st'⟩ ⟨u1, u2⟩ => spec_bind (L.carries.put o1 _ _ (.inl u1) (by omega) (by simp)) fun o2 e2 => ?_
    have l2 := congrArg List.length e2
    simp only [bytes_length, List.length_append, L.carries.length, List.length_singleton] at l2
    exact (spec_ok _).2 ⟨_, rfl, u2, by rw [e2, e1, a2, L.carries.code, L.ring]; simp, by dsimp only; omega⟩
  · rintro it it' ⟨st, o⟩ t e ⟨-, a2, a3⟩
    simp only [firm.account.prover.put_ends_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, t, rfl, a2, by dsimp only at a3 ⊢; omega⟩
omit hc busy
theorem tail_of_spec (B : Prove.Books) (kid : Array U8 64#usize) (case : Slice U8) {a p} (ha : IsSheet a p) (small : entries p.book < 2 ^ 30)
    (hs : s.blocks = p.book.blocks ∧ s.inputs = p.book.shorts :: p.book.sizes.map (·[2]!)) (m : Slice U8) (hm : (s.parts.map partBytes).sum ≤ m.val.length)
    {z} (hz : (tailOf (bytes kid.val) (bytes case.val) p s (bytes m.val)).run = some z) :
    firm.account.prover.tail_of kid case a v m ⦃ r => Matches (fun o b => bytes o.val = b ∧ o.val.length < 2 ^ 42) r z ⦄ := by
  have := umax W
  have := h.deep
  have := h.levels
  have lp := (parts_small h).1
  unfold firm.account.prover.tail_of
  refine spec_bind (statement_spec W B kid case ha small) fun st hst => spec_bind (parts_spec W h) fun parts hp => spec_bind (tail_spec W h) fun n _ => ?_
  step as ⟨last, hl⟩
  refine spec_bind (head_spec h a.j) fun hd e0 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (add_bytes W _ _ (by simp)) fun o1 ⟨e1, l1⟩ => spec_bind (form_spec ha) fun f ef => spec_bind (add_bytes W _ _ (by simp at l1 ⊢; omega))
    fun o2 ⟨e2, l2⟩ => spec_bind (add_bytes W _ _ (by simp at l1 l2 ⊢; omega)) fun o3 ⟨e3, l3⟩ => ?_
  refine spec_bind (chain_spec W h parts.deref (by rwa [deref_val]) m hm st _ o3 (by simp at l1 l2 l3; omega)) ?_
  rintro ⟨r, o4⟩ hr
  rw [tailOf, ← hst] at hz
  obtain ⟨e, z1, rfl⟩ | ⟨all, z1, hz⟩ := bind_some hz <;> rw [lift_some z1] at hr <;> rcases r with ch | e'
  · cases hr
  · simp only [branch_err, passed_on, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 hr
  swap
  · cases hr
  obtain ⟨hch, e4, l4⟩ := hr
  rw [lp] at hch
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hch.2.2.2 0 (by omega)
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (cell_spec ch.all _ (by rw [hch.1]; simp)) fun d hd => ?_
  obtain ⟨len, ent⟩ := enter_spec W H B ha.book.1 ha.book.2.1 hs.2 d.deref (x := fun i => (all[0]!)[i]!) (by rw [deref_val, hd]; exact a2.trans a1) fun i hi => by
    have := a3 i (by omega)
    rw [show s.parts[0]! = s.inputs from rfl, get_eq (l := inputRings.zip _) (by simp [inputRings, accountRings, h.seven, hi]), List.getElem_zip, ← get_eq,
      ← get_eq (l := s.inputs)] at this
    exact ⟨_, _, _, _, .inl rfl, by rw [deref_val, hd]; exact this.1, le_rfl, fun c => c ▸ rfl, fun _ => this.2⟩
  have same := same_enter ha.book.2.1 len (sixOf fun i => (all[0]!)[1 + i]!)
  refine spec_bind ent fun b hb => spec_bind (lend' ch.drawn _ (by rw [hch.2.1]; simp)) fun ⟨s0, back⟩ ⟨s1, s2⟩ => spec_bind (noughts_spec W s) fun no hno => ?_
  obtain ⟨e, z2, rfl⟩ | ⟨first, z2, hz⟩ := bind_some hz <;> obtain ⟨q, z3, hw⟩ := weigh_spec W B hb (same.ok ha.book.2.1) (same.closed ha.book.2.2.1)
    (hs.1.trans (by rw [Book.blocks, Book.blocks, same.sizes])) (st := s0) (by rw [s1, ← get_eq]; exact a4) no hno a.without z2 <;> cases z3
  refine spec_bind hw fun ⟨c, s6⟩ ⟨w1, w2⟩ => ?_
  obtain ⟨e, z4, rfl⟩ | ⟨c', z4, hz⟩ := bind_some hz <;> refine spec_bind (fold_all_spec W H h w1 w2 { ch with drawn := back s6 }
    (.inr ⟨_, hch, s6, s2 s6⟩) z4) ?_ <;> rintro ⟨r, c1, ch'⟩ ⟨f1, f2, f3, f4⟩
  · obtain rfl : r = _ := f1
    simp only [branch_err, passed_on, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  obtain ⟨rfl, f5, f6⟩ := f1
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (cell_spec ch'.all last (by rw [f2, hch.1]; omega)) fun d' hd' => spec_bind (lend' ch'.drawn last (by omega)) fun ⟨s8, _⟩ ⟨s9, _⟩ => ?_
  have el : last.val = s.levels + 1 := by omega
  rw [f2, el] at hd'
  obtain ⟨e, z5, rfl⟩ | ⟨ends, z5, hz⟩ := bind_some hz <;> obtain ⟨b, z6, he⟩ := put_ends_spec W H h f5 f6 d'.deref
    (by rw [deref_val, hd']; exact (hch.2.2.2 _ (by omega)).1) (st := s8) (by rw [s9, ← get_eq, el]; exact f4) o4 l4 z5 <;> cases z6
  refine spec_bind he fun ⟨_, o5⟩ ⟨e5, l5⟩ => (spec_ok _).2 ?_
  rw [← Option.some.inj hz]
  exact ⟨by rw [e5, e4, e3, e2, e1, to_slice_val, to_slice_val, to_slice_val, e0, ef, ha.fixed.2.1]; rfl, l5⟩

end Refine.SeedEngineFirm.Proof.Account
