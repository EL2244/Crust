import Refine.Glaze.Proof.Draw.Hashes
/-! # Hashes and draws -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

private theorem below32 (f : Flow) (i : ℕ) : below 32 f i = some (number (read f i 8) % 32, i + 8) := by
  refine firstKept_first ?_
  have := number_lt (read f i 8)
  rw [if_pos]
  simpa [Mldsa.read] using this
@[step] theorem toss_of_spec (hw : Words64) (seed) (party k : Usize) : session.toss_of seed party k ⦃ t =>
    (t.shift.val, t.shift2.val) = shifts cshake (bytes seed.val) party.val k.val ∧ t.shift.val < 32 ∧ t.shift2.val < 32 ⦄ := by
  unfold session.toss_of
  simp only [lift, bind_tc_ok]
  refine spec_bind (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, eight_bytes, Array.from_val] at hd
  have r1 := below_runs d 32#u64 hd (by simp) (by simp)
  rw [show (32#u64).val = 32 from rfl, below32] at r1
  refine spec_bind r1 ?_
  rintro ⟨x, d1⟩ ⟨hx, h1⟩
  have r2 := below_runs d1 32#u64 h1 (by simp) (by simp)
  rw [show (32#u64).val = 32 from rfl, below32] at r2
  refine spec_bind r2 ?_
  rintro ⟨y, d2⟩ ⟨hy, -⟩
  dsimp only at hx hy
  have bx : x.val < 32 := hx ▸ Nat.mod_lt _ (by norm_num)
  have by' : y.val < 32 := hy ▸ Nat.mod_lt _ (by norm_num)
  have c : ∀ z : U64, z.val < 32 → (UScalar.cast .Usize z).val = z.val := fun z hz => by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt (hz.trans_le ?_)
    rw [show UScalarTy.Usize.numBits = 64 from hw]; norm_num
  refine (spec_ok _).2 ?_
  dsimp only
  rw [c x bx, c y by']
  exact ⟨by rw [hx, hy]; rfl, bx, by'⟩

/-- One draw below P, as an element. -/
private def oneF (f : Flow) (j : ℕ) : Option (F × ℕ) := (below Moulin.P f j).map fun (x, k) => ((x : F), k)
private theorem drawF_eq (f : Flow) (n i : ℕ) : drawF f n i = draws (oneF f) n i := rfl
/-- The three lines that draw an element. -/
private theorem one_runs {γ δ : Type} {f j} (d) (h : Gives d f j) (k : Fp → draw.Draw → Result γ) (g : F × ℕ → Option δ)
    (R : γ → δ → Prop) (hk : ∀ x d' j', Canon x → Gives d' f j' → Runs (k x d') (g (fp x, j')) R) :
    Runs (do let i ← params.P; let (i1, d1) ← draw.Draw.below d i; let x ← glaze_proof.field.Fp.new i1; k x d1)
      (oneF f j >>= g) R := by
  refine Runs.step ?_; step as ⟨p, hp⟩
  have r := below_runs d p h (by rw [hp]; decide) (by rw [hp]; decide)
  rw [hp] at r
  rw [oneF, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind r ?_
  rintro ⟨x, d1⟩ ⟨y, j'⟩ - ⟨hx, hd⟩
  refine Runs.step ?_; step as ⟨z, c, hz⟩
  dsimp only at hx hd
  simpa [← hx, ← hz] using hk z d1 j' c hd
private theorem draws_succ {α : Type} (draw : ℕ → Option (α × ℕ)) (n i : ℕ) :
    draws draw (n + 1) i = draws draw n i >>= fun p => draw p.2 >>= fun q => some (p.1 ++ [q.1], q.2) := rfl
private theorem draws_three {α : Type} (draw : ℕ → Option (α × ℕ)) (i : ℕ) : draws draw 3 i =
    draw i >>= fun a => draw a.2 >>= fun b => draw b.2 >>= fun c => some ([a.1, b.1, c.1], c.2) := by
  simp [draws, Option.bind_assoc]
private theorem draws_four {α : Type} (draw : ℕ → Option (α × ℕ)) (i : ℕ) : draws draw 4 i =
    draw i >>= fun a => draw a.2 >>= fun b => draw b.2 >>= fun c => draw c.2 >>= fun e => some ([a.1, b.1, c.1, e.1], e.2) := by
  simp [draws, Option.bind_assoc]
private theorem draws_add {α : Type} (draw : ℕ → Option (α × ℕ)) (n m i : ℕ) :
    draws draw (n + m) i = draws draw n i >>= fun p => (draws draw m p.2).map fun q => (p.1 ++ q.1, q.2) := by
  induction m with
  | zero => cases draws draw n i <;> simp [draws]
  | succ m ih =>
    rw [← Nat.add_assoc, draws_succ, ih]
    cases draws draw n i with
    | none => rfl
    | some p =>
      simp only [draws_succ, Option.bind_eq_bind, Option.bind_some]
      cases draws draw m p.2 with
      | none => rfl
      | some q => cases h : draw q.2 <;> simp [h]
/-- Draws in groups of m. -/
private theorem draws_mul {α : Type} (draw : ℕ → Option (α × ℕ)) (m n i : ℕ) :
    draws draw (m * n) i = (draws (draws draw m) n i).map fun p => (p.1.flatten, p.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, draws_add, ih, draws_succ]
    cases draws (draws draw m) n i with
    | none => rfl
    | some p => cases h : draws draw m p.2 <;> simp [h]

theorem link_challenge_runs (seed) : Runs (session.link_challenge seed) (linkChallenge cshake (bytes seed.val))
    fun r y => Canons r.val ∧ fourOf r = y := by
  unfold session.link_challenge
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_)
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] at hd
  rw [linkChallenge, drawF_eq, draws_four]
  simp only [Option.bind_eq_bind, Option.map_bind, Function.comp_def, Option.map_some]
  refine one_runs d hd _ _ _ fun a d1 j1 ca h1 => one_runs d1 h1 _ _ _ fun b d2 j2 cb h2 => one_runs d2 h2 _ _ _ fun c d3 j3 cc h3 =>
    one_runs d3 h3 _ _ _ fun e d4 j4 ce _ => Runs.ok ⟨?_, ?_⟩
  · intro w hw
    simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · simp only [fourOf, Array.make, Array.from_val, List.map_cons, List.map_nil]

private theorem three_append (x y : List F) (h : x.length = 3) : three (x ++ y) = three x := by
  unfold three
  congr 1
  funext j
  rw [getElem!_pos (x ++ y) _ (by simp; omega), getElem!_pos x _ (by omega), List.getElem_append_left]
private theorem three_flatten (L : List (List F)) (h : ∀ x ∈ L, x.length = 3) :
    ((List.range L.length).map fun i => three (L.flatten.drop (3 * i))) = L.map three := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hx := h x (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, ← ih fun y hy => h y (by simp [hy]),
      List.flatten_cons, Nat.mul_zero, List.drop_zero, three_append _ _ hx]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm, ← hx, List.drop_append,
      List.drop_eq_nil_of_le (by omega)]
    simp
theorem coefficients_runs (hw : Words64) (seed) (n : Usize) (hn : n.val < 2 ^ 40) :
    Runs (link.coefficients seed n) (coefficients cshake (bytes seed.val) n.val)
      fun r y => Rows r.val ∧ r.val.map threeOf = y ∧ r.length = 4 * n.val := by
  unfold link.coefficients
  have hm := hw.max
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_)
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] at hd
  refine Runs.step ?_; step as ⟨i, hi⟩
  refine Runs.step ?_; step as ⟨m, em⟩
  rw [coefficients, drawF_eq, show 12 * n.val = 3 * m.val by omega, draws_mul, Option.map_map]
  generalize stream cshake "glaze/check-coefficients" [bytes seed.val] = f at hd ⊢
  have main : Runs (link.coefficients_loop ⟨0#usize, m⟩ d (alloc.vec.Vec.with_capacity _ i)) (draws (draws (oneF f) 3) m.val 0)
      fun r y => Rows r.val ∧ r.val.map (·.val.map fp) = y.1 ∧ r.val.length = m.val := by
    unfold link.coefficients_loop
    refine Runs.draws_loop _ _ (fun xs j s => Gives s.1 f j ∧ Rows s.2.val ∧ s.2.val.map (·.val.map fp) = xs) _ m _ 0
      ⟨hd, by simp [Rows], by simp⟩ ?_ ?_
    · rintro k it it' ⟨s, out⟩ xs j hk e hx ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have lo : out.val.length = k.val := by rw [← hx, ← h3, List.length_map]
      simp only [link.coefficients_loop.body, e, bind_tc_ok]
      rw [draws_three]
      refine one_runs s h1 _ _ _ fun a d1 j1 ca h1 => one_runs d1 h1 _ _ _ fun b d2 j2 cb h2' => one_runs d2 h2' _ _ _
        fun c d3 j3 cc h3' => ?_
      refine Runs.step ?_; step as ⟨o, ho⟩
      refine Runs.ok ⟨_, rfl, h3', ?_, ?_⟩
      · intro r hr
        rw [ho, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact h2 r hr
        · intro w hw
          simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
      · rw [ho, List.map_append, h3]
        simp only [Array.make, Array.from_val, List.map_cons, List.map_nil]
    · rintro it it' ⟨s, out⟩ xs j e hx ⟨h1, h2, h3⟩
      simp only [link.coefficients_loop.body, e, bind_tc_ok]
      exact ⟨out, rfl, h2, h3, by rw [← hx, ← h3, List.length_map]⟩
  cases e : draws (draws (oneF f) 3) m.val 0 with
  | none => rw [e] at main; exact main
  | some y =>
    rw [e] at main
    refine spec_mono main ?_
    rintro r ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by simpa [em] using h3⟩
    have : y.1.length = 4 * n.val := by rw [← h2, List.length_map, h3, em]
    simp only [Function.comp]
    rw [← this, three_flatten _ (by rw [← h2]; simp), ← h2, List.map_map]
    rfl

private theorem threeOf_coords (a : Std.Array Fp 3#usize) : threeOf a = Moulin.coords.symm fun j => fp a.val[j.val]! := by
  unfold threeOf three
  congr 1
  funext j
  have : j.val < a.val.length := by simp
  rw [getElem!_pos (a.val.map fp) _ (by simp), getElem!_pos a.val _ this, List.getElem_map]
private theorem pad_runs {f} (me other : Usize) (pad : Std.Array Fp 3#usize) (d) (hd : Gives d f 0) (hp : Canons pad.val) :
    Runs (link.check_pad_loop0_loop0 ⟨0#usize, 3#usize⟩ me pad other d)
      (((drawF f 3 0).map fun x => three x.1).map fun x => if me.val < other.val then threeOf pad + x else threeOf pad - x)
      fun r y => Canons r.val ∧ threeOf r = y := by
  have main : Runs (link.check_pad_loop0_loop0 ⟨0#usize, 3#usize⟩ me pad other d) (draws (oneF f) 3 0)
      fun r y => Canons r.val ∧ ∀ c < 3, fp r.val[c]! =
        if me.val < other.val then fp pad.val[c]! + y.1[c]! else fp pad.val[c]! - y.1[c]! := by
    unfold link.check_pad_loop0_loop0
    refine Runs.draws_loop _ _ (fun xs j s => Gives s.2 f j ∧ Canons s.1.val ∧ ∀ c < 3, fp s.1.val[c]! =
      if c < xs.length then (if me.val < other.val then fp pad.val[c]! + xs[c]! else fp pad.val[c]! - xs[c]!) else fp pad.val[c]!) _
      3#usize _ 0 ⟨hd, hp, by simp⟩ ?_ ?_
    · rintro k it it' ⟨a, s⟩ xs j hk e hx ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have hk : k.val < 3 := hk
      have hk' : k.val < a.val.length := by simpa using hk
      simp only [link.check_pad_loop0_loop0.body, e, bind_tc_ok]
      rw [show oneF f j = oneF f j >>= some by simp]
      refine one_runs s h1 _ _ _ fun x d1 j1 cx g1 => ?_
      have ak : fp a.val[k.val] = fp pad.val[k.val]! := by
        have := h3 k.val hk
        rwa [if_neg (by omega), getElem!_pos a.val _ hk'] at this
      have ck : Canon a.val[k.val] := h2 _ (List.getElem_mem hk')
      refine Runs.step (spec_mono (P₀ := fun v => Canon v ∧ fp v =
        if me.val < other.val then fp pad.val[k.val]! + fp x else fp pad.val[k.val]! - fp x) ?_ ?_)
      · split
        · rename_i c
          step as ⟨u, hu⟩
          subst hu
          refine spec_mono (add_spec _ x ck cx) fun v hv => ⟨hv.1, by rw [hv.2, ak, if_pos (by scalar_tac)]⟩
        · rename_i c
          step as ⟨u, hu⟩
          subst hu
          refine spec_mono (sub_spec _ x ck cx) fun v hv => ⟨hv.1, by rw [hv.2, ak, if_neg (by scalar_tac)]⟩
      · rintro v ⟨cv, hv⟩
        refine Runs.step ?_; step as ⟨b, hb⟩
        refine Runs.ok ⟨_, rfl, g1, ?_, ?_⟩
        · intro w hw
          rw [hb, Array.set_val_eq] at hw
          rcases List.mem_or_eq_of_mem_set hw with h | rfl
          · exact h2 w h
          · exact cv
        · intro c hc
          have hc' : c < a.val.length := by simpa using hc
          dsimp only
          rw [hb, Array.set_val_eq, getElem!_pos _ c (by simpa using hc), List.getElem_set, List.length_append, List.length_singleton, hx]
          by_cases z : k.val = c
          · subst z
            rw [if_pos rfl, if_pos (by omega), hv, getElem!_pos (xs ++ _) _ (by simp; omega), List.getElem_append_right (by omega)]
            simp [hx]
          · rw [if_neg z, ← getElem!_pos a.val c hc', h3 c hc, hx]
            by_cases z' : c < k.val
            · rw [if_pos z', if_pos (show c < k.val + 1 by omega), getElem!_pos (xs ++ _) _ (by simp; omega),
                List.getElem_append_left (by omega), getElem!_pos xs _ (by omega)]
            · rw [if_neg z', if_neg (show ¬ c < k.val + 1 by omega)]
    · rintro it it' ⟨a, s⟩ xs j e hx ⟨h1, h2, h3⟩
      simp only [link.check_pad_loop0_loop0.body, e, bind_tc_ok]
      refine ⟨a, rfl, h2, fun c hc => ?_⟩
      have hx : xs.length = 3 := hx
      rw [h3 c hc, if_pos (by omega)]
  rw [drawF_eq]
  cases e : draws (oneF f) 3 0 with
  | none => rw [e] at main; exact main
  | some y =>
    rw [e] at main
    refine spec_mono main ?_
    rintro r ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    dsimp only
    rw [threeOf_coords, threeOf_coords]
    unfold three
    split
    · rename_i c
      rw [← map_add]; congr 1; funext j
      rw [h2 j j.isLt, if_pos c]; rfl
    · rename_i c
      rw [← map_sub]; congr 1; funext j
      rw [h2 j j.isLt, if_neg c]; rfl
/-- A loop over an iterator whose turns may not end. -/
theorem Runs.yields_loop {I T σ τ γ : Type} {next : I → Result (Option T × I)} (body : I × σ → Result (ControlFlow (I × σ) γ))
    (g : τ → T → Option τ) (R : σ → τ → Prop) (post : γ → τ → Prop) {a l} (ha : Yields next a l)
    (hs : ∀ x ∈ l, ∀ it it' s t, next it = .ok (Option.some x, it') → R s t →
      Runs (body (it, s)) (g t x) fun r t' => ∃ s', r = .cont (it', s') ∧ R s' t')
    (hd : ∀ it it' s t, next it = .ok (none, it') → R s t → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y t ⦄) :
    ∀ s t, R s t → Runs (loop body (a, s)) (l.foldlM g t) post := by
  induction ha with
  | nil e =>
    intro s t h
    rw [loop_turn]
    refine Runs.step (spec_mono (hd _ _ s t e h) ?_)
    rintro _ ⟨y, rfl, h⟩
    exact Runs.ok h
  | cons e _ ih =>
    intro s t h
    rw [loop_turn, List.foldlM_cons]
    refine Runs.bind (hs _ (by simp) _ _ s t e h) ?_
    rintro _ t' - ⟨s', rfl, h⟩
    exact ih (fun x hx => hs x (by simp [hx])) s' t' h
theorem check_pad_runs (pairs : Slice Seed) (me : Usize) (set : Slice Usize) (pool view) (h : ∀ j ∈ nats set.val, j < pairs.length) :
    Runs (link.check_pad pairs me set pool view)
      (checkPad cshake (strs pairs.val) me.val (nats set.val) (bytes pool.val) (bytes view.val))
      fun r y => Canons r.val ∧ threeOf r = y := by
  unfold link.check_pad
  refine Runs.step ?_; step as ⟨z, cz, hz⟩
  simp only [bind_tc_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  unfold link.check_pad_loop0
  rw [checkPad, nats, List.foldlM_map]
  refine Runs.yields_loop _ _ (fun s t => Canons s.val ∧ threeOf s = t) _ (yields_slice_zero set) ?_ ?_ _ _ ⟨?_, ?_⟩
  · rintro x hx it it' s t e ⟨h1, rfl⟩
    have hp : x.val < pairs.val.length := h _ (List.mem_map_of_mem hx)
    simp only [link.check_pad_loop0.body, e, bind_tc_ok]
    show Runs (if x = me then _ else _) _ _
    by_cases c : x = me
    · rw [if_pos c, if_pos (by rw [c])]
      exact Runs.ok ⟨s, rfl, h1, rfl⟩
    · rw [if_neg c, if_neg fun z => c (UScalar.eq_of_val_eq z)]
      refine Runs.step (spec_mono (P₀ := fun p => p.1.val = min me.val x.val ∧ p.2.val = max me.val x.val) ?_ ?_)
      · split <;> simp only [spec_ok] <;> scalar_tac
      rintro ⟨lo, hi⟩ ⟨e1, e2⟩
      dsimp only at e1 e2
      refine Runs.step ?_; step as ⟨a, ha⟩
      simp only [lift, bind_tc_ok]
      refine Runs.step (spec_mono (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_)
      simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, two_bytes, e1, e2, ha] at hd
      rw [← strs_index _ _ hp] at hd
      have := pad_runs me x s d hd h1
      rw [pairPad]
      generalize Option.map _ (Option.map _ _) = o at this ⊢
      cases o with
      | none => rw [show link.check_pad_loop0_loop0 _ me s x d = .div from this]; exact bind_tc_div _
      | some y => exact spec_bind this fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
  · rintro it it' s t e hs
    simp only [link.check_pad_loop0.body, e, bind_tc_ok]
    exact ⟨s, rfl, hs⟩
  · intro w hw
    simp only [Array.repeat_val, List.mem_replicate] at hw
    exact hw.2 ▸ cz
  · rw [threeOf_coords, ← map_zero Moulin.coords.symm]
    congr 1; funext j
    rw [getElem!_pos _ _ (by simp)]
    simp only [Array.repeat_val, List.getElem_replicate]
    simpa using hz

@[step] theorem cell_pad_spec (_ : Words64) (pool) (party block : Usize) (seed) (attempt k : Usize) (bits : U32) (hk : k.val ≤ 8)
    (hb : bits.val ≤ 15) : session.cell_pad pool party block seed attempt k bits ⦃ v => nats v.val =
      cellPad cshake (bytes pool.val) party.val block.val (bytes seed.val) attempt.val (k.val * 256) bits.val ⦄ := by
  unfold session.cell_pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, two_bytes, eight_bytes] at hd
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  rw [cellPad, ← hn]
  generalize stream cshake "glaze/cell-pad" _ = f at hd ⊢
  unfold session.cell_pad_loop
  refine index_loop _ (fun j s => Gives s.1 f (2 * j) ∧
    nats s.2.1.val = (List.range j).map fun x => number (read f (2 * x) 2) % 2 ^ bits.val) _ _ _ _ (by simp) ⟨hd, by simp [nats]⟩ ?_ ?_
  · rintro j it it' ⟨s, out, b⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    have lo : out.val.length = j.val := by simpa using congrArg List.length h2
    simp only [session.cell_pad_loop.body, e, bind_tc_ok]
    step as ⟨t, back, ht, hback⟩
    have l2 : t.length = 2 := by simp [ht]
    step with fill_spec s t h1 as ⟨s1, y, g1, g2, g3⟩
    rw [l2] at g1 g2 g3
    simp only [lift, bind_tc_ok]
    step as ⟨m, hm⟩
    have vm : m.val = 2 ^ bits.val := by
      rw [hm, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    have : 0 < 2 ^ bits.val := by positivity
    step as ⟨m1, hm1⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by rw [Nat.mul_succ]; exact g3, ?_⟩
    rw [List.range_succ, List.map_append, ← h2, ho, nats_append, List.map_singleton]
    congr 1
    simp only [nats, List.map_singleton]
    rw [Scalar.and_low (k := bits.val) (by omega), u16_from_le, hback, back_val _ _ g1, g2]
  · rintro it it' ⟨s, out, b⟩ e ⟨-, h2⟩
    simp only [session.cell_pad_loop.body, e, bind_tc_ok]
    exact ⟨out, rfl, h2⟩

private theorem number_append (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [List.cons_append, number_cons, number_cons, ih, List.length_cons, pow_succ]; ring
private theorem halves_spec (b : Std.Array U8 10#usize) : session.pair_mask_loop0_loop0 ⟨0#usize, 5#usize⟩ b 0#u64 0#u64 ⦃ lo hi =>
    lo.val = number ((bytes b.val).take 5) ∧ hi.val = number (((bytes b.val).drop 5).take 5) ⦄ := by
  unfold session.pair_mask_loop0_loop0
  have lb : (bytes b.val).length = 10 := by simp
  refine index_loop _ (fun j s => s.1.val = number ((bytes b.val).take j) ∧ s.2.val = number (((bytes b.val).drop 5).take j)) _ _ _ _
    (by simp) (by simp [number]) ?_ ?_
  · rintro j it it' ⟨lo, hi⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hj : j.val < 5 := hj
    have key : ∀ (l : Bytes) (acc w : U64) (x : U8) (hl : j.val < l.length), acc.val = number (l.take j.val) → l[j.val] = byte x →
        w.val = (UScalar.cast .U64 x).val <<< (8 * j.val) % U64.size → (acc ||| w).val = number (l.take (j.val + 1)) := by
      intro l acc w x hl ha hx hw
      have bx : x.val < 256 := (byte x).isLt
      have p : (256 : ℕ) ^ j.val = 2 ^ (8 * j.val) := by rw [pow_mul]; norm_num
      have lt : acc.val < 2 ^ (8 * j.val) := by
        have := number_lt (l.take j.val)
        rwa [List.length_take, Nat.min_eq_left hl.le, p, ← ha] at this
      have p32 : 2 ^ (8 * j.val) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have vw : w.val = x.val * 2 ^ (8 * j.val) := by
        rw [hw, Nat.shiftLeft_eq, show (UScalar.cast .U64 x).val = x.val by simp]
        exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; nlinarith)
      rw [Scalar.or_high lt vw, List.take_succ_eq_append_getElem hl, number_append, hx, number_one, List.length_take,
        Nat.min_eq_left hl.le, p, ← ha]
      ring
    simp only [session.pair_mask_loop0_loop0.body, e, lift, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨s, hs⟩
    step as ⟨w, hw⟩
    step as ⟨j5, h5⟩
    step as ⟨y, hy⟩
    step as ⟨s', hs'⟩
    step as ⟨w', hw'⟩
    refine ⟨_, rfl, key _ lo w x (by omega) h1 (by simp [bytes, hx]) (by rw [hw, hs]),
      key _ hi w' y (by simp; omega) h2 (by simp [bytes, hy, h5]) (by rw [hw', hs'])⟩
  · rintro it it' ⟨lo, hi⟩ e h
    simp only [session.pair_mask_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
@[step] theorem pair_mask_spec (_ : Words64) (key content) (attempt l : Usize) (hl : l.val ≤ 8) :
    session.pair_mask key content attempt l ⦃ v => ints v.val = (List.range (l.val * 256)).map fun x =>
      ((mask cshake (bytes key.val) (bytes content.val) attempt.val x).val : ℤ) ⦄ := by
  unfold session.pair_mask
  simp only [lift, bind_tc_ok]
  refine spec_bind (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, eight_bytes] at hd
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  simp only [mask, ← hn, ZMod.val_natCast]
  generalize stream cshake "glaze/mask" _ = f at hd ⊢
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℤ, ∀ x, ((number (read f (10 * x) 10) % q : ℕ) : ℤ) = G x := ⟨_, fun _ => rfl⟩
  simp only [hG]
  unfold session.pair_mask_loop0
  refine index_loop _ (fun j s => Gives s.1 f (10 * j) ∧ ints s.2.1.val = (List.range j).map G) _ _ _ _ (by simp)
    ⟨hd, rfl⟩ ?_ ?_
  · rintro j it it' ⟨s, out, b⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    have lo : out.val.length = j.val := by simpa using congrArg List.length h2
    simp only [session.pair_mask_loop0.body, e, bind_tc_ok]
    step as ⟨t, back, ht, hback⟩
    have l2 : t.length = 10 := by simp [ht]
    step with fill_spec s t h1 as ⟨s1, y, g1, g2, g3⟩
    rw [l2] at g1 g2 g3
    step with halves_spec (back y) as ⟨a, c, ha, hc⟩
    rw [hback, back_val _ _ g1, g2] at ha hc
    have lr : (read f (10 * j.val) 10).length = 10 := by simp [Mldsa.read]
    generalize ez : read f (10 * j.val) 10 = z at ha hc lr
    have ba : a.val < 256 ^ 5 := by have := number_lt (z.take 5); rwa [List.length_take, lr, ← ha] at this
    have bc : c.val < 256 ^ 5 := by have := number_lt ((z.drop 5).take 5); rwa [List.length_take, List.length_drop, lr, ← hc] at this
    have whole : number z = a.val + 2 ^ 40 * c.val := by
      rw [List.take_of_length_le (by simp; omega)] at hc
      conv_lhs => rw [← List.take_append_drop 5 z, number_append, ← ha, ← hc, List.length_take, lr]
      norm_num
    have hq : 0 < q := by decide
    step as ⟨u1, e1⟩
    step as ⟨u2, e2⟩
    have v2 : u2.val = 2 ^ 40 := by rw [e2]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
    step as ⟨u3, e3⟩
    have := Nat.mod_lt c.val hq
    have := Nat.mod_lt u2.val hq
    have := Nat.mod_lt a.val hq
    step as ⟨u4, b4, e4⟩
    step as ⟨u5, e5⟩
    step as ⟨u6, b6, e6⟩
    step as ⟨u7, e7⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by rw [Nat.mul_succ]; exact g3, ?_⟩
    have v6 : u6.val = number z % q := by
      rw [← Nat.mod_eq_of_lt b6, ← ZMod.natCast_eq_natCast_iff' u6.val (number z) q, e6, e4, e1, e3, e5, v2, whole,
        ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, add_comm, mul_comm]
    have b7 : u6.val < 8380417 := b6
    have v7 : u7.val = u6.val := by
      rw [e7, UScalar.hcast_val_eq]
      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
    rw [List.range_succ, List.map_append, ← h2, ho, List.map_singleton, ← hG, ez, ← v6, ← v7]
    simp [ints]
  · rintro it it' ⟨s, out, b⟩ e ⟨-, h2⟩
    simp only [session.pair_mask_loop0.body, e, bind_tc_ok]
    exact ⟨out, rfl, h2⟩

end Refine.Glaze
