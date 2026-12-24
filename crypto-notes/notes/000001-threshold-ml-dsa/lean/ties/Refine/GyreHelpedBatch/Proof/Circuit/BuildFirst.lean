import Refine.GyreHelpedBatch.Proof.Circuit.BuildBase
/-! # Round 0: squares -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}

/-- A loop that fills a list with fresh values. -/
theorem draw_loop {σ : Type} (body : Span × σ × shows.Fresh → Result (ControlFlow (Span × σ × shows.Fresh) (σ × shows.Fresh)))
    (get : σ → alloc.vec.Vec U32) (put : σ → alloc.vec.Vec U32 → σ) (gp : ∀ s v, get (put s v) = v) (pp : ∀ s v w, put (put s v) w = put s w)
    (pg : ∀ s, put s (get s) = s) (n : Usize) (s : σ) (f : shows.Fresh) {l : List Fq} (hl : Holds f.values.val l)
    (hf : f.next.val < 2 ^ 51) (hn : n.val < 2 ^ 20) (hs : (get s).val.length = n.val)
    (turn : ∀ i it it' s f, nextOf it = ok (some i, it') → body (it, s, f) = do
      let (a, f') ← f.take
      let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) (get s) i
      ok (.cont (it', put s (back a), f')))
    (stop : ∀ it it' s f, nextOf it = ok (none, it') → body (it, s, f) = ok (.done (s, f))) :
    loop body (⟨0#usize, n⟩, s, f) ⦃ y => ∃ v : alloc.vec.Vec U32, y.1 = put s v ∧ v.val.length = n.val ∧
      (∀ i < n.val, Is v.val[i]! (l.getD (f.next.val + i) 0)) ∧ y.2.values = f.values ∧ y.2.next.val = f.next.val + n.val ⦄ := by
  refine index_loop body (fun k y => ∃ v : alloc.vec.Vec U32, y.1 = put s v ∧ v.val.length = n.val ∧
    (∀ i < k, Is v.val[i]! (l.getD (f.next.val + i) 0)) ∧ y.2.values = f.values ∧ y.2.next.val = f.next.val + k) _ _ n _ (by simp)
    ⟨get s, (pg s).symm, hs, by simp, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, f'⟩ hi e ⟨v, rfl, h1, h2, h3, h4⟩
    dsimp only at h3 h4
    rw [turn i it it' _ _ e, gp]
    refine spec_bind (fresh_take f' (h3 ▸ hl) (by omega)) ?_
    rintro ⟨a, f''⟩ ⟨ha, e1, e2⟩
    refine spec_bind (put_spec v i (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    refine (spec_ok _).2 ⟨_, rfl, back a, pp .., by simp [hb, h1], fun j hj => ?_, e1.trans h3, by dsimp only; omega⟩
    rw [hb, get_set (by omega)]
    split_ifs with c
    · rw [c, ← h4]; exact ha
    · exact h2 j (by omega)
  · rintro it it' ⟨s', f'⟩ e h
    rw [stop it it' _ _ e]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem squares_spec (h : Inv t A kid τ an 0 0 x) (hd : x.dests.val = []) (f : shows.Fresh) (hf : Feeds f τ 98416) :
    x.squares f ⦃ v x' f' => Made t A kid τ an 0 (v, x') ∧ f'.values = f.values ∧ f'.next.val = f.next.val + 98416 ⦄ := by
  obtain ⟨l, hl, hn, hτ⟩ := hf
  have len := h.fix.len
  unfold circuit.Attempts.squares
  step as ⟨i, hi⟩
  refine spec_bind (draw_loop _ (·.bit) (fun s v => { s with bit := v }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) i x f hl
    (by omega) (by omega) (by rw [hi]; exact len.1) (fun i it it' s f e => by
      simp only [circuit.Attempts.squares_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun it it' s f e => by
      simp only [circuit.Attempts.squares_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]) ?_
  rintro ⟨_, f1⟩ ⟨vb, rfl, b1, b2, b3, b4⟩
  dsimp only at b3 b4
  simp only [Std.uncurry_apply_pair]
  step as ⟨i1, hi1⟩
  refine spec_bind (draw_loop _ (·.trit) (fun s v => { s with trit := v }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) i1 _ f1
    (b3 ▸ hl) (by omega) (by omega) (by rw [hi1]; exact len.2.2.2.2.1) (fun i it it' s f e => by
      simp only [circuit.Attempts.squares_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun it it' s f e => by
      simp only [circuit.Attempts.squares_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]) ?_
  rintro ⟨_, f2⟩ ⟨vt, rfl, t1, t2, t3, t4⟩
  dsimp only at t3 t4
  simp only [Std.uncurry_apply_pair]
  step as ⟨i2, hi2⟩
  refine spec_bind (draw_loop _ (·.t) (fun s v => { s with t := v }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) i2 _ f2
    (t3.trans b3 ▸ hl) (by omega) (by omega) (by rw [hi2]; exact len.2.2.2.2.2.2.2.1) (fun i it it' s f e => by
      simp only [circuit.Attempts.squares_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun it it' s f e => by
      simp only [circuit.Attempts.squares_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]) ?_
  rintro ⟨_, f3⟩ ⟨vc, rfl, c1, c2, c3, c4⟩
  dsimp only at c3 c4
  simp only [Std.uncurry_apply_pair]
  step as ⟨i3, hi3⟩
  refine room_spec h.fix i3 _ hi3 (by norm_num) _ _ fun o ho => ?_
  have h₀ : Inv t A kid τ an 0 0 { x with bit := vb, trit := vt, t := vc, opened := o } :=
    ⟨⟨h.fix.range, h.fix.view, h.fix.lanes, h.fix.mat, h.fix.kid, h.fix.handed, h.fix.sizes, by
      have := h.fix.lens; rw [len.1, len.2.2.2.2.1, len.2.2.2.2.2.2.2.1] at this
      dsimp only; rw [b1, t1, c1, hi, hi1, hi2]; exact this⟩, h.round, by omega, by omega, by omega, by omega,
      by omega, h.void, h.kept, by omega, by omega⟩
  have dr : Drawn τ { x with bit := vb, trit := vt, t := vc, opened := o } :=
    ⟨fun p => by have := bi_lt p; rw [fresh_bit, ← hτ _ (by omega)]; exact b2 _ (by omega),
      fun p => by have := ti_lt p; rw [fresh_trit, ← hτ _ (by omega), ← add_assoc, ← hi, ← b4]; exact t2 _ (by omega),
      fun c => by
        have := ci_lt c
        rw [fresh_cand, ← hτ _ (by omega), show f.next.val + (90966 + ci c) = f2.next.val + ci c by omega]; exact c2 _ (by omega)⟩
  replace hd : ({ x with bit := vb, trit := vt, t := vc, opened := o } : circuit.Attempts).dests.val = [] := hd
  replace ho : ({ x with bit := vb, trit := vt, t := vc, opened := o } : circuit.Attempts).opened.val.length = _ := ho
  generalize ({ x with bit := vb, trit := vt, t := vc, opened := o } : circuit.Attempts) = x₀ at h₀ dr hd ho ⊢
  have drawn {y v p} (ha : Acc t A τ an x₀ y v p) : y.bit = x₀.bit ∧ y.trit = x₀.trit :=
    ⟨congrArg (·.bit) ha.same, congrArg (·.trit) ha.same⟩
  step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  step as ⟨n, hn1⟩
  let S (p : BitPlace) : Nm := .inr (.square p)
  let T (p : TritPlace) : Nm := .inl (.tritSq p)
  let G (p : TestPlace) : Nm := .inl (.testSq p)
  refine spec_bind (Pₘ := fun (z : circuit.Attempts × alloc.vec.Vec shows.Show) => Acc t A τ an x₀ z.1 z.2.val (bitList.map S)) ?_ ?_
  · unfold circuit.Attempts.squares_loop3
    refine list_loop _ bitList bi _ n (by simp) (range0 map_bi hn1)
      (fun p (s : circuit.Attempts × _) => Acc t A τ an x₀ s.1 s.2.val (p.map S)) _ _ (acc_nil hd) ?_ ?_
    · rintro j it it' ⟨y, v⟩ p c hp hj e ha
      dsimp only at ha
      have hl : p.map S ++ [S c] <+: names 0 := by rw [names]; exact pre1 hp S _ _
      simp only [circuit.Attempts.squares_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair, (drawn ha).1]
      have rd := spec_mono (at_spec x₀.bit j (by rw [h₀.fix.len.1, hj]; exact bi_lt c)) fun u (e : u = _) =>
        show Is u (fresh τ (.bit c)) by rw [e, hj]; exact dr.bit c
      refine spec_bind rd fun u hu => spec_bind rd fun w hw => spec_bind (show_product _ hu hw) fun s hs => ?_
      refine spec_bind (push_acc ha _ hl rfl hs.1 (small_one ..) (by simp [hs.2, S]) (.Square j) (congrArg Sum.inr hj)) ?_
      rintro ⟨y', v'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
    · rintro it it' ⟨y, v⟩ e ha
      simp only [circuit.Attempts.squares_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  rintro ⟨y1, v1⟩ ha1
  simp only [Std.uncurry_apply_pair]
  step as ⟨n, hn2⟩
  refine spec_bind (Pₘ := fun (z : circuit.Attempts × alloc.vec.Vec shows.Show) =>
    Acc t A τ an x₀ z.1 z.2.val (bitList.map S ++ tritList.map T)) ?_ ?_
  · unfold circuit.Attempts.squares_loop4
    refine list_loop _ tritList ti _ n (by simp) (range0 map_ti hn2)
      (fun p (s : circuit.Attempts × _) => Acc t A τ an x₀ s.1 s.2.val (bitList.map S ++ p.map T)) _ _ (by simpa using ha1) ?_ ?_
    · rintro j it it' ⟨y, v⟩ p c hp hj e ha
      dsimp only at ha
      have hl : bitList.map S ++ p.map T ++ [T c] <+: names 0 := by rw [names]; exact pre2 hp T _ _
      simp only [circuit.Attempts.squares_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair, (drawn ha).2]
      have rd := spec_mono (at_spec x₀.trit j (by rw [h₀.fix.len.2.2.2.2.1, hj]; exact ti_lt c)) fun u (e : u = _) =>
        show Is u (fresh τ (.trit c)) by rw [e, hj]; exact dr.trit c
      refine spec_bind rd fun u hu => spec_bind rd fun w hw => spec_bind (show_product _ hu hw) fun s hs => ?_
      refine spec_bind (push_acc ha _ hl rfl hs.1 (small_one ..) (by simp [hs.2, T]) (.TritSquare j)
        (by simp [code, place', slot, T, hj])) ?_
      rintro ⟨y', v'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
    · rintro it it' ⟨y, v⟩ e ha
      simp only [circuit.Attempts.squares_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  rintro ⟨y2, v2⟩ ha2
  simp only [Std.uncurry_apply_pair]
  step as ⟨n, hn3⟩
  unfold circuit.Attempts.squares_loop5
  refine list_loop _ testList gi _ n (by simp) (range0 map_gi hn3)
    (fun p (s : circuit.Attempts × shows.Fresh × _) => Acc t A τ an x₀ s.1 s.2.2.val (bitList.map S ++ tritList.map T ++ p.map G) ∧
      s.2.1.values = f.values ∧ s.2.1.next.val = f.next.val + 93808 + p.length) _ _
    ⟨by simpa using ha2, c3.trans (t3.trans b3), by simp only [List.length_nil]; omega⟩ ?_ ?_
  · rintro j it it' ⟨y, g, v⟩ p c hp hj e ⟨ha, g1, g2⟩
    dsimp only at ha g1 g2
    have hl' : bitList.map S ++ tritList.map T ++ p.map G ++ [G c] <+: names 0 := by rw [names]; exact pre3 hp G _
    have hc : gi c = p.length := by
      obtain ⟨q, e⟩ := hp
      have := num_get map_gi (i := p.length) (by rw [← e]; simp)
      simpa [← e] using this
    have := gi_lt c
    simp only [circuit.Attempts.squares_loop5.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (fresh_take g (g1 ▸ hl) (by omega)) ?_
    rintro ⟨u, g'⟩ ⟨hu, e1, e2⟩
    have hu : Is u (fresh τ (.test c)) := by rw [fresh_test, ← hτ _ (by omega), ← add_assoc, hc, ← g2]; exact hu
    refine spec_bind (show_product _ hu hu) fun s hs => ?_
    refine spec_bind (push_acc ha _ hl' rfl hs.1 (small_one ..) (by simp [hs.2, G]) (.TestSquare j)
      (by simp [code, place', slot, G, hj])) ?_
    rintro ⟨y', v'⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h', e1.trans g1, by simp only [List.length_append, List.length_singleton]; omega⟩
  · rintro it it' ⟨y, g, v⟩ e ⟨ha, g1, g2⟩
    simp only [circuit.Attempts.squares_loop5.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ha.done h₀ dr fun _ => ho, g1, by rw [g2, length_testList]⟩
end Refine.GyreHelpedBatch.Attempt
