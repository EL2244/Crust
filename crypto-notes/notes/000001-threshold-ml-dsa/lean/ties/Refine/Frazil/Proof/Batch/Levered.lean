import Refine.Frazil.Proof.Batch.Squared
/-! # Nonces through adders follow their scripts -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical ControlFlow
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout Builder)
open frazil.tables (Table Constants Terms)
open seed_engine.program (Plan Program Wire Public)
open Script Tables Tables.Proof Refine.Frazil.Proof
variable {p : Profile} {k : Constants} {o : Order}

theorem pieces_sim (row : Tabled p) (b : Builder) (columns lanes : Usize) (hc : columns.val ≤ 6) (w : U64) :
    Sim (batch.levers.Builder.pieces b p columns lanes w) ((List.range (columns.val * p.n.val)).mapM
      (fun c => call fun _ P => Program.source P (.One (set (2 ^ (c % p.n.val)))) .Bit (word lanes.val)) b) (Same id (columns.val * p.n.val)) := by
  have := row.sizes
  have := row.late_eq
  have le : columns.val * p.n.val ≤ 6 * 25 := Nat.mul_le_mul hc (by omega)
  unfold batch.levers.Builder.pieces batch.levers.Builder.pieces_loop0
  refine .step (Usize.mul_spec (by scalar_tac)) fun _ _ => .step (Usize.mul_spec (x := columns) (y := p.n) (by scalar_tac)) fun n hn => ?_
  rw [mapM_eq, List.range_eq_range', foldlM_run]
  refine .left (R := fun a s => Same id (columns.val * p.n.val) (a.2, a.1) s) (Sim.loop _ _
    (fun k (s : Builder × alloc.vec.Vec Wire) t => Same id k (s.2, s.1) t) _ n ?_ ?_ _ 0#usize _ _ (by simp [hn]) ⟨by simp, by simp, rfl⟩) ?_
  · rintro i it it' ⟨c, v⟩ ⟨l, c'⟩ hi e ⟨h1, h2, rfl⟩
    dsimp only at h1 h2
    simp only [batch.levers.Builder.pieces_loop0.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (P := fun x => x.val = i.val % p.n.val) (by step*) fun x hx => ?_
    have lt : x.val < 25 := by have := Nat.mod_lt i.val (show 0 < p.n.val by omega); omega
    refine .step (P := fun y => y.val = 2 ^ x.val) (by
      step as ⟨y, hy, _⟩
      rw [hy, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by rw [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by norm_num) (by simp; omega))]) fun y hy => ?_
    refine .bind' (call_sim (by rw [word_self, ← hx, ← set_of hy])) ?_
    rintro ⟨u, q⟩ _ rfl
    refine .step (alloc.vec.Vec.push_spec v u (by scalar_tac)) fun v' hv => .ret ⟨_, rfl, ?_, ?_, rfl⟩
    · simp [hv, ← h1]
    · simp [hv, h2]
  · rintro it it' ⟨c, v⟩ t e h
    exact ⟨(c, v), by simp only [batch.levers.Builder.pieces_loop0.body, e, bind_tc_ok, uncurry_apply_pair], hn ▸ h⟩
  rintro ⟨c, v⟩ s h
  simp only [uncurry_apply_pair]
  refine spec_bind (show rule.PIECES ⦃ _ => True ⦄ by unfold rule.PIECES; step*) fun i _ => ?_
  simp only [holds_eq, bind_tc_ok, if_true]
  unfold batch.levers.Builder.pieces_loop1
  rw [loop.eq_def]
  obtain ⟨⟨x, it'⟩, e1, rfl, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨0#usize, 0#usize⟩ (by simp))
  simp only [batch.levers.Builder.pieces_loop1.body, e1, bind_tc_ok, uncurry_apply_pair, bind_ok]
  exact (spec_ok _).2 h

theorem signed_sim (b : Builder) (bits : Slice Wire) (sign : Wire) (h : bits.val.length < 2 ^ 20) :
    Sim (batch.levers.Builder.signed b bits sign) (bits.val.mapM (fun x => gates.sum [x, sign] false) b >>= fun x =>
      gates.sum [sign] true x.2 >>= fun y => ok (x, y)) fun a s => a.1.val = s.1.1 ++ [s.2.1] ∧ a.1.val.length = bits.val.length + 1 ∧ a.2 = s.2.2 := by
  have := big
  unfold batch.levers.Builder.signed batch.levers.Builder.signed_loop
  refine .step (Usize.add_spec (by scalar_tac)) fun _ _ => ?_
  rw [mapM_eq, foldlM_index, foldlM_run, ← calls_eq]
  refine .bind' (R := fun a s => Same id bits.val.length (a.2, a.1) s) (Sim.loop _ _
    (fun k (s : Builder × alloc.vec.Vec Wire) t => Same id k (s.2, s.1) t) _ bits.len ?_ ?_ _ 0#usize _ _ (by simp) ⟨by simp, by simp, rfl⟩) ?_
  · rintro i it it' ⟨c, v⟩ ⟨l, c'⟩ hi e ⟨h1, h2, rfl⟩
    dsimp only at h1 h2
    have hi : i.val < bits.val.length := by simpa using hi
    simp only [batch.levers.Builder.signed_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map, Std.lift]
    refine .step (P := fun x => x = bits.val[i.val]!) (by step as ⟨x, e⟩; rw [e, index_eq]) fun x hx => ?_
    refine .bind' (sum_sim builder c _ (by rw [array_val, hx]) false) ?_
    rintro ⟨u, q⟩ _ rfl
    refine .step (alloc.vec.Vec.push_spec v u (by omega)) fun v' hv => .ret ⟨_, rfl, ?_, ?_, rfl⟩
    · simp [hv, ← h1]
    · simp [hv, h2]
  · rintro it it' ⟨c, v⟩ t e h
    exact ⟨(c, v), by simp only [batch.levers.Builder.signed_loop.body, e, bind_tc_ok, uncurry_apply_pair], h⟩
  rintro ⟨c, v⟩ ⟨_, _⟩ ⟨rfl, h2, rfl⟩
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok] at h2 ⊢
  refine .bind' (sum_sim builder c _ (array_val _ _) true) ?_
  rintro ⟨u, q⟩ _ rfl
  exact .step (alloc.vec.Vec.push_spec v u (by omega)) fun v' hv => .ret ⟨by simp [hv], by simp [hv, h2], rfl⟩

theorem bind_two {α β β' γ δ : Type} {x : Result α} {y : Result β} {z : β → Result β'} {f : α → Result γ} {g : β → β' → Result δ} {R S}
    (h : Sim x (y >>= fun a => z a >>= fun b => ok (a, b)) R) (h' : ∀ c a b, R c (a, b) → Sim (f c) (g a b) S) :
    Sim (Std.bind x f) (y >>= fun a => z a >>= g a) S := by
  simpa only [bind_assoc, bind_tc_ok] using Sim.bind' (g := fun q => g q.1 q.2) h fun c q r => h' c q.1 q.2 r
theorem foldlM_const {m : Type → Type} [Monad m] {ι τ : Type} (l : List ι) (f : τ → m τ) (t : τ) :
    l.foldlM (fun t _ => f t) t = (List.replicate l.length ()).foldlM (fun t _ => f t) t := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => simp only [List.foldlM_cons, List.length_cons, List.replicate_succ, ih]
theorem added_sim (hk : tables.constants p.row = ok k) (row : Tabled p) (b : Builder) (a lanes : Usize) (ha : a.val < 2) (hl : lanes.val < 2 ^ 20) (w : U64) (z) :
    Sim (batch.levers.Builder.added b p a lanes w z) (added p k a.val lanes.val b) fun x s =>
      Parted x s ∧ s.1.2.shown.val.length = 5 + a.val ∧ s.1.2.pieces.val.length = (5 + a.val) * p.n.val := by
  have := row.sizes
  have := row.late_eq
  have := big
  unfold batch.levers.Builder.added added
  simp only [run_bind, run_map]
  refine .bind' (sources_sim hk b false a lanes ha hl) ?_
  rintro ⟨fair, b1⟩ ⟨x, _⟩ ⟨h1, rfl, h2⟩
  refine .bind' (fair_sim b1 1#usize lanes) ?_
  rintro ⟨sign, b2⟩ ⟨_, _⟩ ⟨rfl, l1, rfl⟩
  simp only [uncurry_apply_pair, List.map_id] at l1 ⊢
  refine .step (ring_less a ha) fun r hr => .step (width_eq a ha) fun n hn => .step (Usize.sub_spec (x := r) (y := n) (by omega)) fun i hi => ?_
  refine .step (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac)) fun above hab => .step (width_eq a ha) fun n' hn' => ?_
  have hab : above.val = ringBits p a.val - half p - (4 + a.val) - 1 ∧ 10 ≤ above.val := by scalar_tac
  refine .step (P := fun c => c.val = 4 + a.val + 1) (by step*) fun c hc => ?_
  rw [← hc, ← hab.1]
  refine .bind' (pieces_sim row b2 c lanes (by omega) w) ?_
  rintro ⟨pieces, b3⟩ ⟨_, _⟩ ⟨rfl, l2, rfl⟩
  refine .bind' (forms_sim hk b3 false a ha fair h1 h2) ?_
  rintro ⟨sums, b4⟩ ⟨_, _⟩ ⟨⟨rfl, l3, rfl⟩, h4⟩
  simp only [uncurry_apply_pair, List.map_id] at l2 l3 h4 ⊢
  have ks := kepts_sim b4 builder sums (by omega) fun t m => ⟨(h4 t m).1.2.trans_lt (by norm_num), fun e => by simp [(h4 t m).2] at e⟩
  rw [calls_eq] at ks
  refine .bind' ks ?_
  rintro ⟨bits, b5⟩ ⟨_, _⟩ ⟨rfl, l4, rfl⟩
  simp only [uncurry_apply_pair, List.map_id] at l4 ⊢
  refine .step (P := fun y => y = sign.val[0]!) (by step as ⟨y, e⟩; rw [e, index_eq]) fun y hy => ?_
  have sg := signed_sim b5 bits.deref y (by rw [dval]; omega)
  rw [dval] at sg
  rw [← hy]
  refine bind_two sg ?_
  rintro ⟨xs, b6⟩ ⟨u, _⟩ ⟨top, _⟩ ⟨e5, l5, rfl⟩
  simp only [uncurry_apply_pair, pulls_half, bind_tc_ok] at e5 l5 ⊢
  refine .step (P := fun f => f.val = if Pulls p 1 then [] else sign.val) (by split <;> simp_all) fun first hf => ?_
  have lp : pieces.val.length = p.n.val * (4 + a.val + 1) := by rw [l2, hc, Nat.mul_comm]
  have lp' : p.n.val * (4 + a.val + 1) ≤ 25 * 6 := Nat.mul_le_mul (by omega) (by omega)
  have ad := adders_sim laneCalls b6 (fun _ => rfl) xs.deref pieces.deref first p.n.val (by rw [dval, e5]; simp) (by omega)
    (by rw [dval, dval, lp, l5, l4, l3]) (by rw [dval, hf]; split <;> simp <;> omega)
  rw [wide_eq, dval, dval, hf, e5, ← e5] at ad
  rw [← e5]
  refine .bind' ad ?_
  rintro ⟨⟨shown, tops⟩, b7⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, a1, a2, a3, a4⟩
  simp only [uncurry_apply_pair] at a1 a2 a3 a4 ⊢
  refine .bind' (lift_sim b7 above lanes) ?_
  rintro ⟨l, b8⟩ _ rfl
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
  have pos := List.length_pos_iff.2 a2
  unfold batch.levers.Builder.added_loop
  rw [show ((tops.val.map form).tail.mapM fun _ => newLift (above.val - 1) lanes.val) = (List.range' 1 (tops.val.length - 1)).mapM fun _ =>
    newLift (above.val - 1) lanes.val by rw [mapM_eq, mapM_eq, foldlM_const, foldlM_const (List.range' _ _)]; simp, mapM_eq, foldlM_run]
  refine .bind' (R := fun a s => a.2.val = l :: s.1 ∧ a.2.val.length = tops.val.length ∧ a.1 = s.2) (Sim.loop _ _
    (fun k (s : Builder × alloc.vec.Vec Lift) t => s.2.val = l :: t.1 ∧ s.2.val.length = k ∧ s.1 = t.2) _ tops.len ?_ ?_ _ 1#usize _ _ (by simp; omega)
    ⟨into_val _ _, by rw [into_val]; rfl, rfl⟩) ?_
  · rintro i it it' ⟨c, v⟩ ⟨l', c'⟩ hi e ⟨h1, h2, rfl⟩
    dsimp only at h1 h2
    have hi : i.val < tops.val.length := by simpa using hi
    simp only [batch.levers.Builder.added_loop.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .step (P := fun j => j.val = above.val - 1) (by step*) fun j hj => ?_
    rw [← hj]
    refine .bind' (lift_sim c j lanes) ?_
    rintro ⟨u, q⟩ _ rfl
    exact .step (alloc.vec.Vec.push_spec v u (by omega)) fun v' hv => .ret ⟨_, rfl, by simp [hv, h1], by simp [hv, h2], rfl⟩
  · rintro it it' ⟨c, v⟩ t e h
    exact ⟨(c, v), by simp only [batch.levers.Builder.added_loop.body, e, bind_tc_ok, uncurry_apply_pair], h.1, by simpa using h.2.1, h.2.2⟩
  rintro ⟨b9, all⟩ ⟨rest, _⟩ ⟨c1, c2, rfl⟩
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair] at c1 c2 ⊢
  refine .bind' (under_sim (pre := []) (post := []) _ tops none all.slice 0#usize
    (fun t ht => ⟨(a4 t ht).1.mono (by norm_num), fun e => by simp [(a4 t ht).2] at e⟩)
    (by rw [List.nil_append, List.append_nil]; exact c1) rfl (by rw [← c1, c2])) ?_
  rintro ⟨r, b10, out⟩ s ⟨e1, e2, e3, -⟩
  refine .ret ⟨⟨by simpa using e3, e1, e2, by simp only [vector_val]⟩, ?_, ?_⟩ <;> simp only [vector_val]
  · omega
  · rw [lp, Nat.mul_comm]; congr 1; omega

theorem either_sim (hk : tables.constants p.row = ok k) (row : Tabled p) (hr : Redraws p) (b : Builder) (a lanes : Usize) (ha : a.val < 2)
    (hl : lanes.val < 2 ^ 20) (w : U64) : Sim (batch.levers.Builder.either b p (o.short, a) lanes w ⟨vector [], vector []⟩) (anyPart p k o a.val lanes.val b)
      fun x s => Parted x s ∧ if Pulls p 2 ∧ ¬ o.short then s.1.2.shown.val.length = 5 + a.val ∧ s.1.2.pieces.val.length = (5 + a.val) * p.n.val
        else s.1.1.1.length = 5 + a.val ∧ s.1.2 = ⟨vector [], vector []⟩ := by
  unfold batch.levers.Builder.either anyPart
  simp only [uncurry_apply_pair, pulls_adders, bind_tc_ok, hr, not_true, if_false]
  by_cases c : Pulls p 2 ∧ ¬ o.short
  · simp only [if_pos c]
    simp only [c.1, decide_true, if_true, if_neg c.2]
    exact added_sim hk row b a lanes ha hl w _
  · simp only [if_neg c]
    split_ifs with x y
    · exact squared_sim hk b a lanes ha hl w
    · exact absurd ⟨of_decide_eq_true x, y⟩ c
    · exact squared_sim hk b a lanes ha hl w

/-- The numbers of lifts, pieces and opened bits. -/
def FitNonces (p : Profile) (o : Order) (l : Nonces) : Prop := (¬ (Pulls p 2 ∧ ¬ o.short) → (ofNonces l 0).length = 5 ∧ (ofNonces l 1).length = 6) ∧
  ∀ a < 2, if Pulls p 2 ∧ ¬ o.short then (shownOf l a).length = 5 + a ∧ (piecesOf l a).length = (5 + a) * p.n.val else shownOf l a = [] ∧ piecesOf l a = []
theorem levered_sim (hk : tables.constants p.row = ok k) (row : Tabled p) (hr : Redraws p) (b : Builder) (count : Usize) (hc : count.val ≤ 128) (w : U64) :
    Sim (batch.levers.Builder.levered b p o.short count w) (nonces p k o count.val b) fun x s => x = s ∧ FitNonces p o x.1 := by
  unfold batch.levers.Builder.levered nonces
  simp only [run_bind, nothing_added, bind_tc_ok]
  refine .step (places_spec 0#usize (by simp)) fun a ha => .step (Usize.mul_spec (x := a) (y := count) (by
    rw [show a.val = 1280 from ha]; scalar_tac)) fun la hla => ?_
  rw [show a.val = 1280 from ha] at hla
  rw [← hla]
  refine .step (P := fun x => x.1 = ⟨vector [], vector []⟩ ∧ ∀ y, (x.2 y).val = [y, ⟨vector [], vector []⟩]) (by
    step as ⟨x, h1, h2⟩; simp [h1, h2, make_val]) ?_
  rintro ⟨_, back⟩ ⟨rfl, hb⟩
  refine .bind' (either_sim hk row hr b 0#usize la (by simp) (by omega) w) ?_
  rintro ⟨⟨first, early⟩, b1, a₁⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨rfl, rfl, rfl, rfl⟩, l1⟩
  refine .step (places_spec 1#usize (by simp)) fun c hc' => .step (Usize.mul_spec (x := c) (y := count) (by
    rw [show c.val = 1536 from hc']; scalar_tac)) fun lc hlc => ?_
  rw [show c.val = 1536 from hc'] at hlc
  rw [← hlc]
  refine .step (P := fun x => x.1 = ⟨vector [], vector []⟩ ∧ ∀ y, (x.2 y).val = [a₁, y]) (by
    have e : (back a₁).val = _ := hb a₁
    step as ⟨x, h1, h2⟩; simp [h1, h2, e]) ?_
  rintro ⟨_, back'⟩ ⟨rfl, hb'⟩
  refine .bind' (either_sim hk row hr b1 1#usize lc (by simp) (by omega) w) ?_
  rintro ⟨⟨second, late⟩, b2, a₂⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨rfl, rfl, rfl, rfl⟩, l2⟩
  refine .step (ring_spec p 0#usize (by simp)) fun n hn => .step (Usize.mul_spec (x := profile.BOTH) (y := count) (by
    rw [BOTH_val]; scalar_tac)) fun lx hlx => .step (core.cmp.Ord.max.trait_default_Usize.spec early late) fun m hm => ?_
  have hm : m.val = max early.val late.val := by rw [hm]; simp
  rw [BOTH_val] at hlx
  simp only [call, run_bind, map_bind, given, opens, ← hm, ← hlx, ← show n.val = ringBits p 0 from hn, word_self, word_zero, set_self,
    ← word_of BOTH_val]
  refine .bind' (.refl _) ?_
  rintro ⟨x, c1⟩ _ rfl
  refine .bind' (.refl _) ?_
  rintro ⟨key, c2⟩ _ rfl
  refine .step (Usize.mul_spec (x := 256#usize) (y := count) (by scalar_tac)) fun lm hlm => ?_
  rw [← word_of (show lm.val = 256 * count.val by simpa using hlm)]
  refine .bind' (.refl _) ?_
  rintro ⟨minus, c3⟩ _ rfl
  simp only [uncurry_apply_pair, Script.star, toVec_nil]
  refine .bind' (.refl _) ?_
  rintro ⟨shown, c4⟩ _ rfl
  simp only [uncurry_apply_pair, run_pure, map_ok, vector_val]
  have eb : back' a₂ = .make 2#usize [a₁, a₂] := Aeneas.Std.Array.ext _ _ ((hb' a₂).trans (make_val _ _).symm)
  rw [eb]
  dsimp only at l1 l2
  refine .ret ⟨rfl, fun c => ?_, fun a ha => ?_⟩
  · rw [if_neg c] at l1 l2
    exact ⟨by simpa [ofNonces, make_val] using l1.1, by simpa [ofNonces, make_val] using l2.1⟩
  · obtain ⟨e1, e2⟩ := (added_two (l := ⟨.make 2#usize [first, second], x, key, minus, shown, .make 2#usize [a₁, a₂]⟩) (x := a₁) (y := a₂) rfl ha).1 ⟨rfl, rfl⟩
    rw [← e1, ← e2]
    interval_cases a <;> split_ifs at l1 l2 ⊢ <;> simp_all [vector]

end Refine.Frazil.Batch
