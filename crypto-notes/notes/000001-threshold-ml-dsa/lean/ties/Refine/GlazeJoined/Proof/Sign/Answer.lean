import Refine.GlazeJoined.Proof.Sign.Respond
import Refine.Glaze.Proof.PoolSteps.Ready
/-! # Answer -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem fours_ne (a b : Fours) (ha : Words a.val) (hb : Words b.val) :
    core.array.equality.PartialEqArray.ne glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ r => r = true ↔ fourOf a ≠ fourOf b ⦄ := by
  rw [Glaze.PoolSteps.array_ne_fp, spec_ok, decide_eq_true_eq, not_iff_not]
  refine ⟨fun e => e ▸ rfl, fun e => Std.Array.ext _ _ ?_⟩
  have := congrArg List.ofFn e
  rw [four_list, four_list] at this
  exact List.ext_getElem (by simp) fun i h1 h2 => (Glaze.fp_inj (ha _ (List.getElem_mem _)) (hb _ (List.getElem_mem _))).1
    (by simpa using List.getElem_of_eq this (show i < _ by simpa using h1))
theorem mapM_snoc {α β : Type} (f : α → Option β) (l : List α) (x : α) : (l ++ [x]).mapM f = (l.mapM f).bind fun a => (f x).map (a ++ [·]) := by
  rw [List.mapM_append]; cases l.mapM f <;> cases h : f x <;> simp [h]
theorem mapM_none {α β : Type} (f : α → Option β) (l : List α) (k : ℕ) (h : (l.take k).mapM f = none) : l.mapM f = none := by
  rw [← List.take_append_drop k l, List.mapM_append, h]; rfl
/-- Reads n strings, each after its length in two bytes. -/
def frames (n : ℕ) : Glaze.Parse (List Bytes) := (List.range n).mapM fun _ => do Glaze.Parse.take (← Glaze.Parse.num 2)
theorem frames_succ (n : ℕ) (x : Bytes) : (frames (n + 1)).run x = ((frames n).run x).bind fun y =>
    if 2 ≤ y.2.length ∧ number (y.2.take 2) ≤ y.2.length - 2 then
      some (y.1 ++ [(y.2.drop 2).take (number (y.2.take 2))], (y.2.drop 2).drop (number (y.2.take 2))) else none := by
  rw [frames, List.range_succ, List.mapM_append, StateT.run_bind, frames]
  refine congrArg _ (funext fun y => ?_)
  simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, Glaze.Parse.num, StateT.run_map, bind_assoc, StateT.run_pure]
  simp only [StateT.run, Glaze.Parse.take]
  by_cases c : 2 ≤ y.2.length
  · by_cases c' : number (y.2.take 2) ≤ y.2.length - 2 <;> simp [c, c']
  · simp [c]
theorem frames_none {n m : ℕ} (h : n ≤ m) {x} (e : (frames n).run x = none) : (frames m).run x = none := by
  induction h with
  | refl => exact e
  | step _ ih => rw [frames_succ, ih]; rfl
theorem opened_length {H L s B y} (h : verify H L s B = some (some y)) : y.1.length = L.block.hash ∧ y.2.length = L.block.hash := by
  unfold verify at h
  split at h
  · cases h
  split at h
  split at h
  · cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  split at h <;> cases h
  exact ⟨Glaze.Argument.read_length .., Glaze.Argument.read_length ..⟩

variable [Ext]
theorem read_links_spec (w64 : Words64) (b : Slice U8) (t : Usize) (h : t.val ≤ 25 ∧ b.val.length = 22 * t.val) : sign.read_links b t ⦃ o =>
    o.map (·.val.map fourOf) = ((cut 22 t.val (bytes b.val)).mapM fun x => (unpackF 4 x).map Glaze.four) ∧
    ∀ v ∈ o, v.val.length = t.val ∧ ∀ x ∈ v.val, Words x.val ⦄ := by
  have := usize_big
  have hL := LINK_val
  unfold sign.read_links sign.read_links_loop
  generalize hf : (fun x => (unpackF 4 x).map Glaze.four) = f
  refine span_loop stepsSize _ (fun k (v : Vec Fours) => ((cut 22 t.val (bytes b.val)).take k).mapM f = some (v.val.map fourOf) ∧ v.val.length = k ∧
    ∀ x ∈ v.val, Words x.val) _ _ _ _ (by simp) ?_ ?_
  · rintro i it it' v - hi nx ⟨h1, h2, h3⟩
    simp only [sign.read_links_loop.body, nx, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [hL]; scalar_tac)) fun a ea => spec_bind (Usize.add_spec (by scalar_tac)) fun j ej => ?_
    have ej : j.val = i.val + 1 := ej
    refine spec_bind (Usize.mul_spec (by rw [hL]; scalar_tac)) fun c ec => ?_
    rw [hL] at ea ec
    refine spec_bind (slice_range b a c (by omega)) fun s es => spec_bind (get_fps_spec w64 s (by simp [es]; omega) _) fun o ⟨e1, e2⟩ => ?_
    have nx : ((cut 22 t.val (bytes b.val)).take (i.val + 1)).mapM f = (o.map fun x => Glaze.four (x.val.map fp)).map (v.val.map fourOf ++ [·]) := by
      rw [List.take_succ_eq_append_getElem (by simpa [cut] using hi), mapM_snoc, h1, ← hf]
      simp only [cut, List.getElem_map, List.getElem_range, Option.bind_some]
      rw [show ((bytes b.val).drop (22 * i.val)).take 22 = bytes s.val by
        rw [es, bytes_take, bytes_drop, show c.val - a.val = 22 by omega, ea, Nat.mul_comm], ← show _ = unpackF 4 _ from e1]
      cases o <;> rfl
    cases o with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq]
      exact (spec_ok _).2 (.inr ⟨_, rfl, (mapM_none _ _ _ nx).symm, nofun⟩)
    | some x =>
      obtain ⟨w, l⟩ := e2 x rfl
      have l : x.val.length = 4 := l
      simp only [branch_some, bind_tc_ok]
      refine spec_bind (vec_at x _ (by simp [l])) fun f0 g0 => spec_bind (vec_at x _ (by simp [l])) fun f1 g1 => spec_bind (vec_at x _ (by simp [l])) fun f2 g2 =>
        spec_bind (vec_at x _ (by simp [l])) fun f3 g3 => spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev => ?_
      have ex : (Array.make 4#usize [f0, f1, f2, f3] : Fours).val = x.val := List.ext_getElem (by simp [l]) fun i h _ => by
        have : i < 4 := by simpa using h
        interval_cases i <;> simp [g0, g1, g2, g3]
      refine (spec_ok _).2 (.inl ⟨_, rfl, by rw [nx, ev, List.map_append, List.map_singleton, fourOf, ex]; rfl, by simp [ev, h2], fun y hy => ?_⟩)
      rw [ev] at hy
      rcases List.mem_append.1 hy with q | q
      · exact h3 y q
      · rw [List.mem_singleton.1 q, ex]; exact w
  · rintro it it' v nx ⟨h1, h2, h3⟩
    simp only [sign.read_links_loop.body, nx, bind_tc_ok]
    rw [List.take_of_length_le (by simp [cut])] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1.symm, fun _ e => by cases e; exact ⟨by simpa using h2, h3⟩⟩

def piece (B : Bytes) (s : Usize × Usize) : Bytes := (B.drop s.1.val).take (s.2.val - s.1.val)
theorem spans_spec (w : Usize.max = 2 ^ 64 - 1) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (a n : Usize) (ha : a.val ≤ msg.val.length) (hn : n.val ≤ 2 ^ 10) :
    sign.spans msg a n ⦃ o => o.map (·.val.map (piece (bytes msg.val))) = Pool.framed n.val ((bytes msg.val).drop a.val) ∧
      ∀ v ∈ o, v.val.length = n.val ∧ ∀ s ∈ v.val, s.1.val ≤ s.2.val ∧ s.2.val ≤ msg.val.length ⦄ := by
  have out (h : (frames n.val).run ((bytes msg.val).drop a.val) = none) : none = Pool.framed n.val ((bytes msg.val).drop a.val) := by
    rw [Pool.framed, ← frames, Glaze.Parse.all, h]; rfl
  unfold sign.spans sign.spans_loop
  refine span_loop stepsSize _ (fun k (s : Vec (Usize × Usize) × Usize) => s.1.val.length = k ∧ s.2.val < 2 ^ 33 ∧
    (∀ x ∈ s.1.val, x.1.val ≤ x.2.val ∧ x.2.val ≤ s.2.val) ∧ (frames k).run ((bytes msg.val).drop a.val) =
      if s.2.val ≤ msg.val.length then some (s.1.val.map (piece (bytes msg.val)), (bytes msg.val).drop s.2.val) else none) _ _ _ _
    ⟨rfl, by scalar_tac, by simp, by rw [if_pos ha]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨v, p⟩ - hi nx ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [sign.spans_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun q eq => ?_
    have eq : q.val = p.val + 2 := eq
    split
    · refine (spec_ok _).2 (.inr ⟨_, rfl, out (frames_none hi ?_), nofun⟩)
      rw [frames_succ, h4]
      split
      · rw [Option.bind_some, if_neg (by simp; scalar_tac)]
      · rfl
    have le : p.val + 2 ≤ msg.val.length := by scalar_tac
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun q1 e1 => spec_bind (Slice.index_usize_spec msg p (by scalar_tac)) fun x ex =>
      spec_bind (Usize.add_spec (by scalar_tac)) fun q2 e2 => spec_bind (Slice.index_usize_spec msg q2 (by scalar_tac)) fun y ey => ?_
    have e1 : q1.val = p.val + 2 := e1
    have e2 : q2.val = p.val + 1 := e2
    have ln := le_two x y
    have lt : (UScalar.cast .Usize (core.num.U16.from_le_bytes (Array.make 2#usize [x, y]))).val < 2 ^ 16 := by scalar_tac
    generalize UScalar.cast .Usize _ = len at ln lt ⊢
    rw [show [x, y] = (msg.val.drop p.val).take 2 by simp only [ex, ey, e2]; exact two_at _ _ (by omega), bytes_take, bytes_drop] at ln
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun e ee => spec_bind (Usize.add_spec (by scalar_tac)) fun q3 e3 =>
      spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev => (spec_ok _).2 (.inl ⟨_, rfl, by simp [ev, h1], by scalar_tac, fun z hz => ?_, ?_⟩)
    · rw [ev] at hz
      rcases List.mem_append.1 hz with c | c
      · have := h3 z c; dsimp only; omega
      · rw [List.mem_singleton.1 c]; scalar_tac
    · have e3 : q3.val = p.val + 2 := e3
      rw [frames_succ, h4, if_pos (by omega), Option.bind_some]
      simp only [← ln, List.length_drop, bytes_length, List.drop_drop, ev, List.map_append, List.map_singleton, piece, e3, ee, e1]
      refine if_congr (by omega) ?_ rfl
      rw [Nat.add_sub_cancel_left, Nat.add_assoc]
  · rintro it it' ⟨v, p⟩ nx ⟨h1, h2, h3, h4⟩
    simp only [sign.spans_loop.body, nx, bind_tc_ok]
    simp only [show max (0#usize).val n.val = n.val by simp] at h1 h3 h4
    split
    · rename_i c
      have c : p.val = msg.val.length := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ?_, fun _ e => by cases e; exact ⟨h1, c ▸ h3⟩⟩
      rw [Pool.framed, ← frames, Glaze.Parse.all, h4, if_pos c.le, List.drop_of_length_le (by simp [c])]; rfl
    · rename_i c
      have c : p.val ≠ msg.val.length := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ?_, nofun⟩
      split at h4
      · obtain ⟨x, y, e⟩ := List.exists_cons_of_length_pos (l := (bytes msg.val).drop p.val) (by simp; omega)
        rw [Pool.framed, ← frames, Glaze.Parse.all, h4, e]; rfl
      · exact out h4

theorem sum_links_spec (links : Vec Fours) (t : Usize) (h : links.val.length = t.val ∧ ∀ x ∈ links.val, Words x.val) :
    sign.Pool.answer_loop0 ⟨0#usize, t⟩ links (Array.repeat 4#usize glaze_proof.field.Fp.ZERO) ⦃ r =>
      Words r.val ∧ fourOf r = (links.val.map fourOf).sum ⦄ := by
  have at' (a : Fours) (j : Fin 4) : fourOf a j = fp a.val[j.val]! := by simp [fourOf, Glaze.four]
  unfold sign.Pool.answer_loop0
  refine index_loop _ (fun k (r : Fours) => Words r.val ∧ fourOf r = ((links.val.take k).map fourOf).sum) _ _ _ _ (by simp)
    ⟨fun x hx => by rw [Array.repeat_val] at hx; rw [List.eq_of_mem_replicate hx]; exact Glaze.zero_canon,
      funext fun j => by fin_cases j <;> simp [at', Glaze.zero_fp]⟩ ?_ ?_
  · rintro l it it' r hl nx ⟨h1, h2⟩
    have hl : l.val < links.val.length := h.1 ▸ hl
    simp only [sign.Pool.answer_loop0.body, nx, bind_tc_ok]
    refine spec_bind (?_ : WP.spec _ fun s : Fours => Words s.val ∧ fourOf s = fourOf r + fourOf links.val[l.val]) fun s ⟨a, b⟩ =>
      (spec_ok _).2 ⟨_, rfl, a, by rw [b, h2, List.take_succ_eq_append_getElem hl, List.map_append, List.sum_append]; simp⟩
    unfold sign.Pool.answer_loop0_loop0
    refine index_loop _ (fun k (s : Fours) => Words s.val ∧ ∀ j : Fin 4, fourOf s j = fourOf r j + if j.val < k then fourOf links.val[l.val] j else 0)
      _ _ _ _ (by simp) ⟨h1, by simp⟩ ?_ ?_
    · rintro j it it' s hj nx ⟨a, b⟩
      have hj : j.val < 4 := hj
      simp only [sign.Pool.answer_loop0_loop0.body, nx, bind_tc_ok]
      refine spec_bind (Array.index_mut_usize_spec s j (by simpa using hj)) ?_
      rintro ⟨x, back⟩ ⟨ex, rfl⟩
      refine spec_bind (vec_at links l hl) fun y ey => spec_bind (Array.index_usize_spec y j (by simpa using hj)) fun z ez =>
        spec_bind (Glaze.add_assign_spec x z (a _ (ex ▸ List.getElem_mem _)) (h.2 y (ey ▸ List.getElem_mem _) _ (ez ▸ List.getElem_mem _))) fun u ⟨c, e⟩ =>
        (spec_ok _).2 ⟨_, rfl, fun v hv => ?_, fun i => ?_⟩
      · rcases List.mem_or_eq_of_mem_set (by simpa using hv) with q | rfl
        exacts [a v q, c]
      · have := b i
        rw [at' s] at this
        by_cases q : j.val = i.val
        · rw [if_neg (by omega), add_zero] at this
          rw [if_pos (by omega), ← this, ← ey, at', at' y]
          simp [← q, hj, e, ex, ez]
        · rw [show (if i.val < j.val + 1 then fourOf links.val[l.val] i else 0) = _ from if_congr (show _ ↔ i.val < j.val by omega) rfl rfl, ← this, at']
          simp [List.getElem_set_ne q]
    · rintro it it' s nx ⟨a, b⟩
      simp only [sign.Pool.answer_loop0_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a, funext fun j => by rw [b j, if_pos (show j.val < (4#usize).val from j.isLt)]; rfl⟩
  · rintro it it' r nx ⟨h1, h2⟩
    simp only [sign.Pool.answer_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [h2, List.take_of_length_le h.1.le]⟩

end Refine.GlazeJoined.Sign
