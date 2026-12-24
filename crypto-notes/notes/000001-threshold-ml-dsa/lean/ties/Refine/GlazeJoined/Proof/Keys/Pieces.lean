import Refine.GlazeJoined.Proof.Keys.Deal
import Refine.GlazeJoined.Proof.Base.Key
import Refine.Glaze.Proof.Answer.Respond
/-! # The keys of the pairs, pieces and deal -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff Runs Flow draws stream key_spec)
open Fips204 (real)
open glaze.dealer (Member)
open List (Forall₂)
variable {r : rows.Row}
attribute [local irreducible] Glaze.Runs

/-- The count of pairs whose lower party is below i. -/
def before (n : ℕ) : ℕ → ℕ | 0 => 0 | i + 1 => before n i + (n - i)
def order (n : ℕ) : List (ℕ × ℕ) := (List.range n ×ˢ List.range n).filter fun y => y.1 ≤ y.2
theorem place {n a b : ℕ} (hn : n ≤ 25) (h : a ≤ b) (hb : b < n) : (order n).idxOf (a, b) = before n a + (b - a) :=
  (by decide +kernel : ∀ n ≤ 25, ∀ x ∈ order n, (order n).idxOf x = before n x.1 + (x.2 - x.1)) n hn (a, b) (by simp [order]; omega)
/-- The table holds g. -/
def Table (n : ℕ) (P : Vec (Vec Pair)) (g : ℕ → ℕ → Bytes) : Prop :=
  P.val.length = n ∧ ∀ a < n, (P.val[a]!).val.length = n ∧ ∀ b < n, bytes ((P.val[a]!).val[b]!).val = g a b
theorem Table.set {n P g} (h : Table n P g) (i j : Usize) (hi : i.val < n) (hj : j.val < n) (x : Pair) :
    Table n (P.set i ((P.val[i.val]!).set j x)) fun a b => if a = i.val ∧ b = j.val then bytes x.val else g a b := by
  refine ⟨by simp [h.1], fun a ha => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, Glaze.Ans.get_set _ _ _ _ (by rw [h.1]; exact hi)]
  by_cases c : a = i.val
  · rw [if_pos c, alloc.vec.Vec.set_val_eq]
    refine ⟨by rw [List.length_set, (h.2 _ hi).1], fun b hb => ?_⟩
    rw [Glaze.Ans.get_set _ _ _ _ (by rw [(h.2 _ hi).1]; exact hj)]
    dsimp only
    by_cases c' : b = j.val
    · rw [if_pos c', if_pos ⟨c, c'⟩]
    · rw [if_neg c', if_neg fun z => c' z.2, c]; exact (h.2 _ hi).2 b hb
  · rw [if_neg c]
    exact ⟨(h.2 a ha).1, fun b hb => ((h.2 a ha).2 b hb).trans (if_neg fun z => c z.1).symm⟩
theorem Table.congr {n P g g'} (h : Table n P g) (e : ∀ a < n, ∀ b < n, g a b = g' a b) : Table n P g' :=
  ⟨h.1, fun a ha => ⟨(h.2 a ha).1, fun b hb => e a ha b hb ▸ (h.2 a ha).2 b hb⟩⟩
/-- One write at (i, j). -/
theorem row_mut {n g} {P : Vec (Vec Pair)} (h : Table n P g) (i j : Usize) (hi : i.val < n) (hj : j.val < n) :
    ∃ v back w back', alloc.vec.Vec.index_mut_usize P i = ok (v, back) ∧ alloc.vec.Vec.index_mut_usize v j = ok (w, back') ∧
      ∀ x, Table n (back (back' x)) fun a b => if a = i.val ∧ b = j.val then bytes x.val else g a b := by
  obtain ⟨⟨v, back⟩, e, ev, eb⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec P i (hi.trans_eq h.1.symm))
  have ev' : v = P.val[i.val]! := by rw [getElem!_pos P.val i.val (hi.trans_eq h.1.symm)]; exact ev
  obtain ⟨⟨w, back'⟩, e', -, eb'⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v j (ev' ▸ hj.trans_eq (h.2 _ hi).1.symm))
  refine ⟨v, back, w, back', e, e', fun x => ?_⟩
  replace eb : back = P.set i := eb
  replace eb' : back' = v.set j := eb'
  rw [eb, eb', ev']
  exact h.set i j hi hj x

/-- The keys drawn before the pair (i, j), from place s of the stream. -/
def drawn (n : ℕ) (f : Flow) (s i j a b : ℕ) : Bytes := if min a b < i ∨ min a b = i ∧ max a b < j then
  read f (s + 32 * (before n (min a b) + (max a b - min a b))) 32 else .replicate 32 0
theorem pairs_loop (r : rows.Row) (hn : r.core.n.val ≤ 25) {f s} (d) (P : zeroize.Zeroizing (Vec (Vec Pair))) (hd : Gives d f s)
    (hP : Table r.core.n.val P.val fun _ _ => .replicate 32 0) : keys.pieces_loop1 r ⟨0#usize, r.core.n⟩ d P ⦃ P' =>
      Table r.core.n.val P'.val fun a b => read f (s + 32 * (order r.core.n.val).idxOf (min a b, max a b)) 32 ⦄ := by
  set n := r.core.n.val with hN
  unfold keys.pieces_loop1
  refine index_loop _ (fun i (x : glaze.draw.Draw × zeroize.Zeroizing (Vec (Vec Pair))) =>
    Gives x.1 f (s + 32 * before n i) ∧ Table n x.2.val (drawn n f s i 0)) _ _ _ _ (by simp)
    ⟨by simpa [before] using hd, hP.congr fun a _ b _ => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro i it it' ⟨d, P⟩ hi e ⟨h1, h2⟩
    simp only [keys.pieces_loop1.body, e, bind_tc_ok]
    unfold keys.pieces_loop1_loop0
    refine spec_bind (index_loop _ (fun j (x : glaze.draw.Draw × zeroize.Zeroizing (Vec (Vec Pair))) => i.val ≤ j ∧
      Gives x.1 f (s + 32 * (before n i.val + (j - i.val))) ∧ Table n x.2.val (drawn n f s i.val j))
      (fun x => Gives x.1 f (s + 32 * before n (i.val + 1)) ∧ Table n x.2.val (drawn n f s (i.val + 1) 0)) _ _ _ hi.le
      ⟨le_rfl, by simpa using h1, h2.congr fun a _ b _ => if_congr (by omega) rfl rfl⟩ ?_ ?_) fun ⟨d', P'⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro j it it' ⟨d, P⟩ hj e ⟨h2, h3, h4⟩
      dsimp only at h3 h4
      simp only [keys.pieces_loop1_loop0.body, e, bind_tc_ok]
      step with key_spec d h3 as ⟨x, d', ex, g⟩
      obtain ⟨v, b1, w, b2, e1, e2, hQ⟩ := row_mut h4 i j hi hj
      obtain ⟨v', b3, w', b4, e3, e4, hQ'⟩ := row_mut (hQ x) j i hj hi
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair,
        alloc.vec.Vec.index_mut_slice_index, e1, e2, e3, e4]
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_, (hQ' x).congr fun a _ b _ => ?_⟩
      · rwa [show s + 32 * (before n i.val + (j.val + 1 - i.val)) = s + 32 * (before n i.val + (j.val - i.val)) + 32 by omega]
      · unfold drawn
        by_cases c : a = j.val ∧ b = i.val ∨ a = i.val ∧ b = j.val
        · have m : min a b = i.val ∧ max a b = j.val := by omega
          rw [m.1, m.2, if_pos (show i.val < i.val ∨ i.val = i.val ∧ j.val < j.val + 1 by omega), ← ex]
          by_cases c1 : a = j.val ∧ b = i.val
          · rw [if_pos c1]
          · rw [if_neg c1, if_pos (c.resolve_left c1)]
        · rw [if_neg fun z => c (.inl z), if_neg fun z => c (.inr z)]
          exact if_congr (by omega) rfl rfl
    · rintro it it' ⟨d, P⟩ e ⟨h2, h3, h4⟩
      simp only [keys.pieces_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h3, h4.congr fun a ha b hb => if_congr (by omega) rfl rfl⟩
  · rintro it it' ⟨d, P⟩ e ⟨h1, h2⟩
    simp only [keys.pieces_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h2.congr fun a ha b hb => ?_⟩
    rw [drawn, if_pos (by omega), place hn (by omega) (by omega)]
theorem vec_clone {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (v : Vec T) : alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := inst.clone) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem members_loop (hw : Words64) (n : Usize) (hn : n.val ≤ 25) (x : zeroize.Zeroizing (Vec (Vec Ints)))
    (P : zeroize.Zeroizing (Vec (Vec Pair))) (lx : x.val.val.length = n.val) (lP : P.val.val.length = n.val) (v : Vec Member)
    (hv : v.val = []) : keys.pieces_loop2 ⟨0#usize, n⟩ x P v ⦃ M => M.val.length = n.val ∧ ∀ i < n.val, ∀ m ∈ M.val[i]?,
      m.id.val = i ∧ m.share = x.val.val[i]! ∧ m.rest = x.val.val[i]! ∧ m.scale.val = 1 ∧ m.pairs = P.val.val[i]! ⦄ := by
  have big := hw.max
  unfold keys.pieces_loop2
  refine index_loop _ (fun k (M : Vec Member) => M.val.length = k ∧ ∀ i < k, ∀ m ∈ M.val[i]?,
      m.id.val = i ∧ m.share = x.val.val[i]! ∧ m.rest = x.val.val[i]! ∧ m.scale.val = 1 ∧ m.pairs = P.val.val[i]!) _ _ _ _ (by simp)
    ⟨by simp [hv], nofun⟩ ?_ ?_
  · rintro i it it' M hi e ⟨h1, h2⟩
    simp only [keys.pieces_loop2.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, alloc.vec.Vec.index_slice_index,
      Glaze.Dealer.clone_rows, clone_pairs]
    step with Glaze.Comb.vec_read x.val i (by omega) as ⟨a, ea⟩
    step with Glaze.Comb.vec_read x.val i (by omega) as ⟨b, eb⟩
    step with Glaze.Comb.vec_read P.val i (by omega) as ⟨c, ec⟩
    step as ⟨M', eM⟩
    refine ⟨_, rfl, by simp [eM, h1], fun j hj m hm => ?_⟩
    rw [eM] at hm
    by_cases c' : j = i.val
    · rw [c', ← h1, List.getElem?_concat_length, Option.mem_def, Option.some.injEq] at hm
      subst hm
      exact ⟨c'.symm, c' ▸ ea, c' ▸ eb, rfl, c' ▸ ec⟩
    · rw [List.getElem?_append_left (by omega)] at hm
      exact h2 j (by omega) m hm
  · rintro it it' M e h
    simp only [keys.pieces_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem pieces_runs (hw : Words64) (hr : IsRow r) (h : r.core.t = r.core.n) (seed) :
    Runs (keys.pieces r seed) (deal r (bytes seed.val)) fun x y => y.Held r.core x.1 x.2.val := by
  have big := hw.max
  have n25 := (row_sizes hr).signers.2.2.2.1
  obtain ⟨fm, w⟩ := whole_row hr h
  have lk : (par (setOf r.core.format)).l = 7 ∧ (par (setOf r.core.format)).k = 8 := by rw [fm]; decide
  have pv : pieceVariances r = ((1000 ^ 2, 10 ^ 6), 663 ^ 2, 10 ^ 6) := by simp only [pieceVariances, w]; decide
  unfold keys.pieces deal
  simp only [pv, lk.1, lk.2]
  refine Runs.step ?_; step as ⟨L, eL⟩
  refine Runs.step ?_; step as ⟨K, eK⟩
  rw [lk.1] at eL; rw [lk.2] at eK
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new, ct.open, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.step (spec_mono (draw_new_spec (named "glaze-joined/deal" (by simp)) _ (by simp)) fun d hd => ?_)
  have hd : Gives d (stream cshake "glaze-joined/deal" [bytes seed.val]) 0 := by simpa [parts, Array.make] using hd
  refine sampler_spec w L K eL eK _ _ _ fun s hs => ?_
  refine Runs.step ?_; step as ⟨m, em⟩
  refine Runs.step ?_; step with Steers.fresh_rows core.clone.CloneI64 (fun _ => rfl) 0#i64 m as ⟨sum, ls, h0⟩
  refine Runs.bind (pieces_loop hw hs r.core.n L K n25 ⟨eL, eK⟩ d hd _ rfl sum (by omega) fun j hj c hc => h0 j (by omega) c hc) ?_
  rintro ⟨d1, X, s1⟩ ⟨xs, i⟩ ex ⟨g1, eX, sh, l1, e1⟩
  have lx : xs.length = r.core.n.val := Glaze.draws_length ex
  dsimp only at g1 eX sh l1 e1
  refine Runs.some ?_
  simp only [uncurry_apply_pair]
  step with key_spec d1 g1 as ⟨rho, d2, er, g2⟩
  have small : ∀ x ∈ s1.val.deref.val, Small 49 (ip x) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj : j < 15 := by simpa [l1] using hj
    refine small_iff.2 fun c hc => ?_
    have := total_le sh hj ⟨c, hc⟩
    rw [← e1 j hj, lx] at this
    simp only [deref_val, ← getElem!_pos s1.val.val j (by omega)]
    exact this.trans_lt (by omega)
  obtain ⟨p, ep, pf, kp, low, o3, o1, o2⟩ := spec_imp_exists (of_key_spec hw r.core.format rho s1.val.deref (by simp [l1, lk]) small)
  rw [ep, bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ r.core.n (Glaze.Steer.clone_array _ (fun _ => rfl) _)) fun v1 ⟨e3, l3⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ r.core.n (clone_pairs _)) fun v2 ⟨e4, l4⟩ => ?_
  step with pairs_loop r n25 d2 ⟨v2⟩ g2 ⟨l4, fun a ha => by
    rw [e4, getElem!_pos _ a (by simpa using ha), List.getElem_replicate]
    refine ⟨l3, fun b hb => ?_⟩
    rw [e3, getElem!_pos _ b (by simpa using hb), List.getElem_replicate, Array.repeat_val]
    exact (by decide : bytes (List.replicate 32 0#u8) = List.replicate 32 0)⟩ as ⟨P, hT⟩
  have lX : X.val.val.length = r.core.n.val := by rw [← lx, ← eX, List.length_map]
  step with members_loop hw r.core.n n25 X P lX hT.1 (alloc.vec.Vec.with_capacity _ r.core.n) rfl as ⟨M, lM, hM⟩
  have et (A : Matrix r.core.format) : image A (total xs) = image A fun j => ip s1.val.deref.val[j]! := by
    rw [deref_val]
    exact congrArg₂ (fun a b => Fips204.add (Fips204.matrixVector _ (Fips204.modq (.ofFn a))) (Fips204.modq (.ofFn b)))
      (funext fun j => (e1 _ (by have := j.isLt; omega)).symm) (funext fun j => (e1 _ (by have := j.isLt; omega)).symm)
  refine ⟨⟨pf, by rw [Deal.matrix]; dsimp only; rw [← er]; exact kp, by rw [o3, er], low⟩, ?_, ?_⟩
  · dsimp only [Deal.matrix]
    rw [← er, show (fun j => Vector.ofFn fun c => (xs.map fun x => (x[j]!)[c]).sum) = total xs from rfl, et]
    exact ⟨o1, o2⟩
  · refine List.ext_getElem (by simp [lM, lx]) fun j h1 h2 => ?_
    have hj : j < r.core.n.val := by simpa [lM] using h1
    obtain ⟨m1, m2, m3, m4, m5⟩ := hM j hj _ (List.getElem?_eq_getElem (by omega))
    have ej : (X.val.val[j]!).val.map ip = xs[j] := by simp only [← eX, List.getElem_map, getElem!_pos X.val.val j (by omega)]
    rw [List.getElem_map, List.getElem_mapIdx, m1, m2, m3, m4, m5, ej]
    refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (List.ext_getElem (by rw [strs, List.length_map, (hT.2 j hj).1]; simp) fun b h3 h4 => ?_))))
    have hb : b < r.core.n.val := by simpa using h4
    rw [List.getElem_map, List.getElem_range]
    refine Eq.trans ?_ ((hT.2 j hj).2 b hb)
    rw [getElem!_pos (P.val.val[j]!).val b (by rw [(hT.2 j hj).1]; exact hb)]
    exact List.getElem_map ..
theorem deals : Deals := by
  intro _ l fresh row f hw C hp l2 hrow r
  have big := hw.max
  have l0 : 0 < l.rows.val.length := List.length_pos_iff.2 fun e => C.1 (by rw [e]; rfl)
  have at' (n) (hn : n ∈ l.rows.val) : l.row n = ok (some (row n)) := ok_of (spec_mono (row_spec l n) fun o ho => (ho _).2 ⟨hn, (hrow n hn).1⟩)
  have m0 : l.rows.val[0]! ∈ l.rows.val := by rw [getElem!_pos _ 0 l0]; exact List.getElem_mem l0
  have hr : IsRow r := (hrow _ m0).1.1
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (seed_spec hw l row fresh (Array.repeat 64#usize 0#u8) C l2 fun n hn => (hrow n hn).1)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (blank_spec fresh.to_slice)
  rw [show fresh.to_slice.val = fresh.val by simp] at hz
  have gate : keys.deal l fresh = if z = true then ok (.Err .Unsupported) else keys.dealt l fresh := by
    unfold keys.deal
    simp only [lift, bind_tc_ok, ez]
  by_cases live : ∃ b ∈ bytes fresh.val, b ≠ 0
  case neg => rw [if_neg fun h => live h.2, gate, if_pos (by cases z with | true => rfl | false => exact absurd (hz.1 rfl) live)]
  have head : keys.deal l fresh = if r.core.t != r.core.n then ok (.Err .Unsupported) else keys.pieces r a >>= fun x =>
      keys.dealt_loop ⟨0#usize, l.rows.len⟩ l.form l.rows l.sets x.1 x.2 (alloc.vec.Vec.with_capacity _ l.rows.len) := by
    rw [gate, hz.2 live, if_neg Bool.false_ne_true]
    unfold keys.dealt
    simp only [alloc.vec.Vec.index_slice_index, ok_of (Glaze.Comb.vec_read l.rows 0#usize l0), show (0#usize).val = 0 from rfl, at' _ m0, core.option.Option.ok_or, br_ok,
      bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair, ea]
    rfl
  rw [head, ← ha]
  split_ifs with D c c
  · exact absurd D.1 (by simpa using c)
  · have := pieces_runs hw hr D.1 a
    unfold Glaze.Runs at this
    split
    · rename_i e
      rw [e] at this
      rw [show keys.pieces r a = _ from this]; exact bind_tc_div _
    · rename_i y e
      rw [e] at this
      obtain ⟨⟨p, M⟩, e', held⟩ := spec_imp_exists this
      refine ⟨p, M.val, held, ?_⟩
      rw [e', bind_tc_ok]
      obtain ⟨pf, kp, -⟩ := held.key
      unfold keys.dealt_loop
      refine told_loop l.rows.val (fun n => entries (row n) l (f n).check p (y.matrix _) none M.val) (fun E z => AreEntries (row z.1) p M.val E z.2) _ (by simp)
        (fun v => (p, v)) _ (fun _ _ h => ⟨rfl, h⟩) _ _ rfl (fun i it it' v hi lv e => ?_) fun it it' v e => by simp [keys.dealt_loop.body, e]
      have mi : l.rows.val[i.val]! ∈ l.rows.val := by rw [getElem!_pos l.rows.val _ hi]; exact List.getElem_mem _
      have : l.rows.val.length ≤ Usize.max := l.rows.property
      simp only [keys.dealt_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, uncurry_apply_pair]
      rw [ok_of (Glaze.Comb.vec_read l.rows i hi), bind_tc_ok]
      refine spec_bind (check_spec hw l _ p (y.matrix _) none M.deref (by rw [pf]; exact kp) (at' _ mi) ((hrow _ mi).1.2.2 ▸ hp) (hrow _ mi).2) fun z hz => ?_
      rw [deref_val, Option.map_none] at hz
      obtain z | z := z <;> rcases c : entries (row l.rows.val[i.val]!) l (f _).check p (y.matrix _) none M.val with e | κ <;> rw [c] at hz <;>
        simp only [Told] at hz <;> simp only [br_ok, br_err, pass_err, bind_tc_ok]
      · step as ⟨v', ev⟩
        exact ⟨_, _, rfl, ev, hz⟩
      · rw [hz, spec_ok]
  · rfl
  · exact absurd ⟨UScalar.eq_of_val_eq (by simpa using c), live⟩ D

end Refine.GlazeJoined.Held
