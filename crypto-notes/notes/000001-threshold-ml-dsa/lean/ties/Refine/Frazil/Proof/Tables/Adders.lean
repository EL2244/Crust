import Refine.Frazil.Proof.Tables.Shared
/-! # Adders follow their script -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.tables (Gates Value Terms Table)
open frazil.tables.levers (Deeper Lanes)
variable {C B S : Type} [Inhabited B] (L : Lanes C S B) (c : C)

/-- Terms that form can close. -/
def Closes (x : Terms B) : Prop := x.linear.val.length < 2 ^ 30 ∧ (x.one = true → x.products.val ≠ [] ∨ x.linear.val ≠ [])
theorem kepts_sim (G : Gates C B) (terms : alloc.vec.Vec (Terms B)) (hl : terms.val.length < 2 ^ 20) (h : ∀ t ∈ terms.val, Closes t) :
    Sim (tables.levers.kept G c terms) ((terms.val.map form).mapM (kept (calls G)) c) (Same id terms.val.length) := by
  let : Inhabited (Terms B) := ⟨⟨.new _, .new _, false⟩⟩
  have := small_max
  unfold tables.levers.kept tables.levers.kept_loop
  refine .step (P := fun _ => True) (by step*) fun _ _ => ?_
  rw [mapM_eq, List.foldlM_map, foldlM_index, foldlM_run]
  refine Sim.loop _ _ (fun k (s : C × alloc.vec.Vec (Terms B) × _) t => s.2.1.val.length = terms.val.length ∧
    (∀ j, k ≤ j → s.2.1.val[j]? = terms.val[j]?) ∧ Same id k (s.2.2, s.1) t) _ terms.len ?_ ?_ _ 0#usize _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, by simp [Same, alloc.vec.Vec.with_capacity]⟩
  · rintro i it it' ⟨c, v, out⟩ ⟨u, c'⟩ hi e ⟨k1, k2, e1, e2, e3⟩
    simp only [List.map_id] at k1 k2 e1 e2 e3
    subst e1 e3
    have hi : i.val < terms.val.length := by simpa using hi
    simp only [tables.levers.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (P := fun x => x.1 = terms.val[i.val]! ∧ ∀ y, (x.2 y).val = v.val.set i.val y) ?_ ?_
    · step as ⟨x, a1, a2⟩
      have := k2 _ le_rfl
      simp_all
    rintro ⟨t, back⟩ ⟨a1, a2⟩
    dsimp only at a1 a2
    simp only [uncurry_apply_pair]
    refine .step (new_spec _) fun t0 _ => ?_
    simp only [core.mem.replace, uncurry_apply_pair]
    have ht := h t (by rw [a1, ← index_eq _ _ hi]; exact List.getElem_mem _)
    rw [← a1, kept, run_bind, bind_assoc]
    refine .bind' (form_sim G c t none ht.1 fun o => (ht.2 o).imp_right .inl) ?_
    rintro ⟨⟨p, l⟩, c1⟩ _ rfl
    refine .bind' (keep_sim G c1 p rfl l) ?_
    rintro ⟨x, c2⟩ _ rfl
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨out', e'⟩
    refine ⟨_, rfl, by simp [a2, k1], fun j hj => ?_, by simp [Same, e', e2]⟩
    rw [← k2 j (by omega)]
    exact (congrArg (·[j]?) (a2 t0)).trans (List.getElem?_set_ne (by omega))
  · rintro it it' ⟨c, v, out⟩ u e h
    exact ⟨_, by simp only [tables.levers.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair], h.2.2⟩

/-- The sum and n carries of a column, in one state. -/
def Column (n : ℕ) (a : (B × alloc.vec.Vec (Terms B)) × C) (b : (B × List (Form B)) × C) : Prop :=
  a.1.1 = b.1.1 ∧ Same form n (a.1.2, a.2) (b.1.2, b.2) ∧ ∀ t ∈ a.1.2.val, Short t 1 ∧ t.one = false
theorem column_sim (bits : Slice B) {l : List B} (hl : bits.val = l) (h0 : l ≠ []) (h : l.length < 2 ^ 19) :
    Sim (tables.levers.column L.GatesInst c bits) (column (wide L) l c) (Column (l.length / 2)) := by
  subst hl
  have := small_max
  have h1 := List.length_pos_iff.2 h0
  unfold tables.levers.column column tables.levers.column_loop
  refine .step (P := fun x => x = bits.val[0]!) (by step as ⟨x, e⟩; rw [e, index_eq]) fun x hx => ?_
  refine .step (P := fun n => n.val = bits.val.length - 1) (by step*) fun a ha => ?_
  refine .step (P := fun n => n.val = (bits.val.length - 1) / 2) (by step*) fun n hn => ?_
  rw [run_bind, foldlM_run, List.range_eq_range']
  refine .bind' (R := fun a b => Column ((bits.val.length - 1) / 2) (a.2, a.1) b) (Sim.loop _ _
    (fun k (s : C × B × _) t => Column k (s.2, s.1) t) _ n ?_ ?_ _ 0#usize _ _ (by simp [hn]) ⟨hx, by simp [Same], by simp⟩) ?_
  · rintro k it it' ⟨c, s, out⟩ ⟨⟨_, _⟩, _⟩ hk e ⟨rfl, ⟨rfl, e2, rfl⟩, e3⟩
    dsimp only at e2 e3
    simp only [tables.levers.column_loop.body, tables.levers.carry, e, bind_tc_ok, uncurry_apply_pair, run_map, run_bind, lift, wide_sum]
    refine .step (P := fun n => n.val = 2 * k.val) (by step*) fun a ha => ?_
    refine .step (P := fun n => n.val = 2 * k.val + 1) (by step*) fun b hb => ?_
    refine .step (P := fun y => y = bits.val[2 * k.val + 1]!) (by step as ⟨y, e⟩; rw [e, index_eq, hb]) fun y hy => ?_
    refine .step (P := fun n => n.val = 2 * k.val) (by step*) fun a ha => ?_
    refine .step (P := fun n => n.val = 2 * k.val + 2) (by step*) fun b hb => ?_
    refine .step (P := fun z => z = bits.val[2 * k.val + 2]!) (by step as ⟨z, e⟩; rw [e, index_eq, hb]) fun z hz => ?_
    rw [← hy, ← hz]
    simp only [show ∀ h, (Array.make 3#usize [s, y, z] h).index_usize 0#usize = ok s ∧ (Array.make 3#usize [s, y, z] h).index_usize 1#usize = ok y ∧
      (Array.make 3#usize [s, y, z] h).index_usize 2#usize = ok z by simp [Array.index_usize, Array.make], bind_tc_ok, bind_assoc]
    refine .bind' (sum_sim _ c _ (array_val _ _) false) ?_
    rintro ⟨u, c1⟩ _ rfl
    simp only [uncurry_apply_pair, bind_assoc]
    refine .bind' (sum_sim _ c1 _ (array_val _ _) false) ?_
    rintro ⟨v, c2⟩ _ rfl
    simp only [uncurry_apply_pair, bind_tc_ok]
    refine .step (alloc.vec.Vec.push_spec _ _ (by omega)) fun o ho => ?_
    refine .bind' (sum_sim _ c2 _ (array_val _ _) false) ?_
    rintro ⟨s', c3⟩ _ rfl
    refine .ret ⟨_, rfl, rfl, ⟨by simp [ho, form, into_val], by simp [ho, e2], rfl⟩, fun t ht => ?_⟩
    rcases List.mem_append.1 (ho ▸ ht) with m | m
    · exact e3 t m
    · rw [List.mem_singleton.1 m]; simp [Short, into_val]
  · rintro it it' ⟨c, s, out⟩ u e h
    exact ⟨(c, s, out), by simp only [tables.levers.column_loop.body, e, bind_tc_ok, uncurry_apply_pair], hn ▸ h⟩
  rintro ⟨c1, s, out⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, ⟨rfl, e2, rfl⟩, e3⟩
  dsimp only at e2 e3
  simp only [uncurry_apply_pair]
  refine .step (P := fun b => b = true ↔ bits.val.length % 2 = 0) (by simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]) fun b hb => ?_
  by_cases e : bits.val.length % 2 = 0
  · rw [if_pos (hb.2 e), if_pos e, run_map]
    refine .step (P := fun n => n.val = bits.val.length - 1) (by step*) fun a ha => ?_
    refine .step (P := fun y => y = bits.val.getLast!) (by step as ⟨y, e⟩; simp [e, ha, List.getLast?_eq_getElem?, h1]) fun y hy => ?_
    rw [← hy]
    simp only [show ∀ h, (Array.make 2#usize [s, y] h).index_usize 0#usize = ok s ∧ (Array.make 2#usize [s, y] h).index_usize 1#usize = ok y by
      simp [Array.index_usize, Array.make], bind_tc_ok, lift, wide_sum]
    refine .step (alloc.vec.Vec.push_spec _ _ (by omega)) fun o ho => ?_
    refine .bind' (sum_sim _ c1 _ (array_val _ _) false) ?_
    rintro ⟨s', c3⟩ _ rfl
    refine .ret ⟨rfl, ⟨by simp [ho, form, into_val], by simp [ho, e2]; omega, rfl⟩, fun t ht => ?_⟩
    rcases List.mem_append.1 (ho ▸ ht) with m | m
    · exact e3 t m
    · rw [List.mem_singleton.1 m]; simp [Short, into_val]
  · rw [if_neg (mt hb.1 e), if_neg e]
    exact .ret ⟨rfl, ⟨rfl, by dsimp only; omega, rfl⟩, e3⟩

theorem add_sim (bits : alloc.vec.Vec B) (x : B) (shown : alloc.vec.Vec S) (h : bits.val.length < 2 ^ 18) (hs : shown.val.length < 2 ^ 20) :
    Sim (tables.levers.add L c bits x shown) (addColumn (wide L) bits.val x c) fun a b =>
      a.1.val = b.1.1 ∧ a.1.val.length = (bits.val.length + 1) / 2 ∧ a.2.1 = b.2 ∧ a.2.2.val = shown.val ++ [b.1.2] := by
  have := small_max
  unfold tables.levers.add addColumn
  refine .step (P := fun n => n.val = bits.val.length % 2) (by step*) fun n hn => ?_
  have closes : ∀ v : alloc.vec.Vec (Terms B), (∀ t ∈ v.val, Short t 1 ∧ t.one = false) → ∀ t ∈ v.val, Closes t :=
    fun v k t m => ⟨(k t m).1.2.trans_lt (by norm_num), fun o => by simp [(k t m).2] at o⟩
  by_cases e : bits.val.length % 2 = 1
  · simp only [if_pos e, if_pos (show n = 1#usize by scalar_tac), bind_tc_ok, uncurry_apply_pair, run_bind, if_true, lift, wide_ops, run_map, bind_assoc]
    refine .bind' (column_sim L c _ (deref_val bits) (by rintro k; simp [k] at e) (by omega)) ?_
    rintro ⟨⟨s, v⟩, c1⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, ⟨rfl, e2, rfl⟩, e3⟩
    dsimp only at e2 e3
    refine .bind' (kepts_sim c1 _ v (by omega) (closes v e3)) ?_
    rintro ⟨out, c2⟩ ⟨_, _⟩ ⟨rfl, e4, rfl⟩
    simp only [uncurry_apply_pair, List.map_id] at e4 ⊢
    refine .bind' (sum_sim _ c2 _ (array_val _ _) false) ?_
    rintro ⟨s', c3⟩ _ rfl
    simp only [uncurry_apply_pair, bind_tc_ok]
    refine .bind' (Sim.refl _) ?_
    rintro ⟨r, c4⟩ _ rfl
    simp only [uncurry_apply_pair]
    refine .bind' (Sim.refl _) ?_
    rintro ⟨m, c5⟩ _ rfl
    simp only [uncurry_apply_pair, bind_assoc]
    refine .bind' (sum_sim _ c5 _ (array_val _ _) false) ?_
    rintro ⟨y, c6⟩ _ rfl
    refine .last ?_
    simp only [uncurry_apply_pair, bind_assoc]
    step as ⟨o, ho⟩
    step as ⟨o', ho'⟩
    exact ⟨ho, by simp [ho, e4, e2]; omega, ho'⟩
  · simp only [if_neg e, if_neg (show ¬ n = 1#usize by scalar_tac), bind_tc_ok, uncurry_apply_pair, run_bind, wide_ops, run_map, bind_assoc]
    refine .step (alloc.vec.Vec.push_spec _ _ (by omega)) fun b hb => ?_
    simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false]
    refine .bind' (column_sim L c _ ((deref_val b).trans hb) (by simp) (by simp; omega)) ?_
    rintro ⟨⟨s, v⟩, c1⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, ⟨rfl, e2, rfl⟩, e3⟩
    simp only [List.length_append, List.length_singleton] at e2 e3
    refine .bind' (kepts_sim c1 _ v (by omega) (closes v e3)) ?_
    rintro ⟨out, c2⟩ ⟨_, _⟩ ⟨rfl, e4, rfl⟩
    simp only [uncurry_apply_pair, List.map_id] at e4 ⊢
    refine .bind' (Sim.refl _) ?_
    rintro ⟨r, c4⟩ _ rfl
    refine .last ?_
    simp only [uncurry_apply_pair]
    step as ⟨o', ho'⟩
    exact ⟨by omega, ho'⟩

/-- The opened bits and the forms of the top step, which have no constant. -/
def Added (n : ℕ) (a : (alloc.vec.Vec S × alloc.vec.Vec (Terms B)) × C) (b : (List S × List (Form B)) × C) : Prop :=
  a.1.1.val = b.1.1 ∧ a.1.2.val.map form = b.1.2 ∧ a.2 = b.2 ∧ a.1.1.val.length = n ∧ a.1.2.val ≠ [] ∧ a.1.2.val.length ≤ 2 ^ 16 ∧
    ∀ t ∈ a.1.2.val, Short t 1 ∧ t.one = false
theorem adders_sim (hc : Copies L) (x pieces : Slice B) (up : alloc.vec.Vec B) (n : ℕ) (h0 : x.val ≠ []) (hn : 0 < n)
    (hp : pieces.val.length = n * x.val.length) (h : pieces.val.length + up.val.length < 2 ^ 16) :
    Sim (tables.levers.adders L c x pieces up) (adders (wide L) x.val pieces.val up.val c) (Added x.val.length) := by
  have := small_max
  have h1 := List.length_pos_iff.2 h0
  have n1 : n ≤ pieces.val.length := hp ▸ Nat.le_mul_of_pos_right _ h1
  have n2 : x.val.length ≤ pieces.val.length := hp ▸ Nat.le_mul_of_pos_left _ hn
  have q : pieces.val.length / x.val.length = n := by rw [hp, Nat.mul_div_cancel _ h1]
  unfold tables.levers.adders adders tables.levers.adders_loop
  refine .step (P := fun s => s.val = n) (by step as ⟨s, e⟩; simpa [q] using e) fun sets hs => ?_
  simp only [q, run_bind]
  rw [show x.val.zipIdx = (List.range' 0 x.val.length).map fun i => (x.val[i]!, i) from
    List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h], List.foldlM_map, foldlM_run]
  refine .bind' (R := fun a b => a.2.1.val = b.1.1 ∧ a.2.2.val = b.1.2 ∧ a.1 = b.2 ∧ a.2.2.val.length = x.val.length ∧ 0 < a.2.1.val.length ∧
      a.2.1.val.length ≤ 2 ^ 16) (Sim.loop _ _ (fun k (s : C × alloc.vec.Vec B × alloc.vec.Vec S) t => s.2.1.val = t.1.1 ∧ s.2.2.val = t.1.2 ∧ s.1 = t.2 ∧
      s.2.2.val.length = k ∧ (0 < k → 0 < s.2.1.val.length) ∧ s.2.1.val.length ≤ 2 ^ 16) _ x.len ?_ ?_ _ 0#usize _ _ (by simp)
      ⟨rfl, rfl, rfl, rfl, by simp, by dsimp only; omega⟩) ?_
  · rintro i it it' ⟨c, u, shown⟩ ⟨⟨_, _⟩, _⟩ hi e ⟨rfl, rfl, rfl, e1, -, e2⟩
    dsimp only at e1 e2
    have hi : i.val < x.val.length := by simpa using hi
    have le : n * (i.val + 1) ≤ pieces.val.length := hp ▸ Nat.mul_le_mul_left _ hi
    have le' : n * i.val + n = n * (i.val + 1) := (Nat.mul_succ ..).symm
    simp only [tables.levers.adders_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (P := fun a => a.val = n * i.val) (by
      have : sets.val * i.val ≤ Usize.max := by rw [hs]; omega
      step as ⟨a, e⟩; rw [e, hs]) fun a ha => ?_
    refine .step (P := fun a => a.val = i.val + 1) (by step*) fun b hb => ?_
    refine .step (P := fun a => a.val = n * (i.val + 1)) (by
      have : sets.val * b.val ≤ Usize.max := by rw [hs, hb]; omega
      step as ⟨a, e⟩; rw [e, hs, hb]) fun d hd => ?_
    refine .step (P := fun s => s.val = (pieces.val.drop (n * i.val)).take n) (by
      have : a.val ≤ d.val ∧ d.val ≤ pieces.length := by simp only [Slice.length]; omega
      step as ⟨s, e, _⟩; rw [e, ha, hd, List.slice, ← le', Nat.add_sub_cancel_left]) fun s hs' => ?_
    have ls : s.val.length = n := by rw [hs', List.length_take, List.length_drop]; omega
    refine .step (P := fun v => v.val = s.val) (spec_mono (alloc.slice.Slice.to_vec_spec _ s fun y _ => hc y) fun v hv => by rw [hv]; rfl) fun v hv => ?_
    refine .step (P := fun v' => v'.val = v.val ++ u.val) (spec_mono (extend_spec' _ hc v _ (by simp only [deref_val, hv]; omega)) fun v' hv' => by rw [hv', deref_val]) fun v' hv' => ?_
    refine .step (P := fun y => y = x.val[i.val]!) (by step as ⟨y, e⟩; rw [e, index_eq]) fun y hy => ?_
    have lv : v'.val.length = n + u.val.length := by rw [hv', hv, List.length_append, ls]
    rw [← hy, ← hs', ← hv, ← hv']
    refine .bind' (add_sim L c v' y shown (by omega) (by omega)) ?_
    rintro ⟨u', c1, shown'⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, a1, rfl, a2⟩
    dsimp only at a1 a2
    exact .ret ⟨_, rfl, rfl, a2, rfl, by simp [a2, e1], fun _ => by dsimp only; omega, by dsimp only; omega⟩
  · rintro it it' ⟨c, u, shown⟩ t e h
    exact ⟨(c, u, shown), by simp only [tables.levers.adders_loop.body, e, bind_tc_ok, uncurry_apply_pair], h.1, h.2.1, h.2.2.1, by simpa using h.2.2.2.1,
      h.2.2.2.2.1 (by simpa using h1), h.2.2.2.2.2⟩
  rintro ⟨c1, u, shown⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, e1, e2, e3⟩
  dsimp only at e1 e2 e3
  simp only [uncurry_apply_pair]
  refine .bind' (column_sim L c1 _ (deref_val u) (List.length_pos_iff.1 e2) (by omega)) ?_
  rintro ⟨⟨s, v⟩, c2⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, ⟨rfl, a2, rfl⟩, a3⟩
  dsimp only at a2 a3
  refine .last ?_
  simp only [uncurry_apply_pair, lift, bind_tc_ok, alloc.vec.Vec.append]
  rw [dif_pos (by simp [into_val]; omega), bind_tc_ok]
  refine (spec_ok _).2 ⟨rfl, by simp [into_val, form], rfl, e1, by simp [into_val], by simp [into_val]; omega, fun t ht => ?_⟩
  simp only [alloc.vec.Vec.from_val, into_val, List.singleton_append, List.mem_cons] at ht
  rcases ht with rfl | m
  · simp [Short, into_val]
  · exact a3 t m

omit [Inhabited B] in
theorem runs_fit (W : SeedEngine.Words64) {g : Usize} (hg : g.val < 2 ^ 32) : g.val * 64 ≤ Usize.max := by
  have : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
  omega
theorem leverScripts_holds : LeverScripts := fun W _ _ _ _ L c =>
  ⟨fun _ _ _ h => ⟨width_spec h, split_spec h, own_bits_spec h, coin_bits_spec h, fun own coins g h1 h2 h3 hg =>
      ⟨((shared_sim L c g (runs_fit W hg) h own coins h1 h2 h3).mono fun _ _ r => Prod.ext r.1.1 r.1.2.2).eq,
        fun _ e => (shared_sim L c g (runs_fit W hg) h own coins h1 h2 h3).of_ok (P := fun r => r.1.val.length = _ ∧ ∀ x ∈ r.1.val, x.one = false)
          (fun _ _ r => ⟨r.1.2.1, fun x m => (r.2 x m).2⟩) e⟩⟩,
    fun l h1 h2 => ((kepts_sim c _ l (by omega) h2).mono fun _ _ r => Prod.ext (by simpa using r.1) r.2.2).eq,
    fun x pieces up n hc h0 hn hp h => ⟨((adders_sim L c hc x pieces up n h0 hn hp h).mono fun _ _ r => Prod.ext (Prod.ext r.1 r.2.1) r.2.2.1).eq,
      fun _ e => (adders_sim L c hc x pieces up n h0 hn hp h).of_ok (fun _ _ r => r.2.2.2.1) e⟩⟩

end Refine.Frazil.Tables.Proof
