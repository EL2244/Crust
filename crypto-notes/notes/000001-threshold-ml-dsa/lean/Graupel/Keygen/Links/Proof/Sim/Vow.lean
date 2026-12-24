import Graupel.Keygen.Links.Proof.Sim.PadLaw
/-! # The commitments of round 30 and their openings in round 31 -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (shareBits)
open Whole.Order (update_twice)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early} {W : World Λ} {i : Party} {a : Seat Λ} {w : View}

section
variable {E : Evaluator} {F : Primitives E} (y : Whole.Message) (t : Tables Λ)
theorem speak_vow : a.speak T N 30 = prim (.vow a.me a.hist (Seat.share T { a with round := 30 } 31)) >>= fun c =>
    (fun t => ({ vow := c, tags := t }, { a with round := 30, vow := c })) <$> a.tagsTo N (.vow c) := by
  simp only [Seat.speak, bind_pure_comp]; rfl
theorem speak_opening : a.speak T N 31 = prim (.reveal a.me) >>= fun r =>
    (fun t => ({ opening := r, tags := t }, { a with round := 31, opening := r })) <$> a.tagsTo N (.opening r) := by
  simp only [Seat.speak, bind_pure_comp]; rfl
theorem dress_vow : dress T N C F a.face 30 y t = sample (unif Vow) >>= fun c =>
    (fun r => ({ vow := c, tags := r.1 }, { a.face with round := 30, vow := c }, r.2)) <$> running T N C F (a.tagsTo N (.vow c)) t := rfl
theorem dress_opening : dress T N C F a.face 31 y t = sample (unif Digest) >>= fun z =>
    (fun r => ({ opening := z, tags := r.1 }, { a.face with round := 31, opening := z }, r.2)) <$>
      running T N C F (a.tagsTo N (.opening z)) { t with com := (update t.com (Λ.sid a.hist.1, a.me, z)
        (a.vow.1, a.vow.2 - shareBits (y.padded + t.sides N C a.me 31 a.hist.back).2.2.2)) } := rfl
end

/-! ## Round 30 -/
theorem World.Ready.vowed (c : W.Core T N C v) (r : W.Ready T N C v i 30 a w) {x u : Padded} (y : Vow)
    (hu : u ∈ (if W.m.t.Split N C i 31 a.hist then unif Padded else .pure 0).support) :
    W.Spoke T N C v i 30 a w x { a with round := 30, vow := y } { W.m.fixedAt i 31 a.hist (W.s.share T i w 31) u with
      vowed := update W.m.vowed i (some (Λ.sid a.hist.1, y, W.m.t.sides N C i 31 a.hist, none)) } := by
  have two : ∀ {β : Type} (f : ℕ → Party → β) (z : β) ι j, j ≠ i ∨ slot ι ≠ 30 → update f 31 (update (f 31) i z) ι j = f ι j :=
    fun f z ι j n => (update_twice ..).trans (if_neg fun q => n.elim (· q.2) fun n => n (by rw [q.1]; rfl))
  have one : ∀ {β : Type} (f : ℕ → Party → β) (z : β), update f 31 (update (f 31) i z) 31 i = z :=
    fun f z => (update_twice ..).trans (if_pos ⟨rfl, rfl⟩)
  refine ⟨rfl, ⟨fun _ => ⟨rfl, rfl⟩, by omega⟩, by omega, ⟨rfl, c.fine⟩, fun ι j n => ⟨two _ _ ι j n, two _ _ ι j n, two _ _ ι j n⟩,
    fun _ _ _ => rfl, ⟨fun j n => update_of_ne (n.resolve_right (by omega)) .., fun _ => update_self ..⟩, fun _ _ _ _ _ => id, .refl _,
    fun _ => .inl, fun _ => .inl, by unfold PadRound; omega, by omega, fun _ => ⟨one _ _, one _ _, ?_⟩, by omega⟩
  split_ifs at hu with s
  swap
  · exact .inl ((one _ _).trans ((PMF.mem_support_pure_iff ..).1 hu))
  obtain ⟨j, hj, z, e, n⟩ := s
  rcases l : W.log j 30 with _ | h
  · rw [Option.mem_def, ((c.now j).unfixed 31 l).2] at e; cases e
  rw [Option.mem_def, ((c.sent _ _ _ l).vow rfl).2.1] at e
  cases e
  refine .inr ⟨j, mem_of_mem_erase hj, h, l, fun q => n ?_⟩
  have rr := r.round
  obtain ⟨g, l'⟩ := Option.isSome_iff_exists.1 (c.logged (j := i) (ι := 29) (by omega) (by omega) (by omega))
  exact Prod.ext ((((c.sent _ _ _ l').weights rfl) j (mem_of_mem_erase hj)).2 (mem_erase.1 hj).1) q
/-- **The commitments.** -/
theorem speaks_vow : Speaks 30 := by
  intro Λ T N C loads E F v W i a w m n g l _ c r _ e
  obtain rfl := e (by omega)
  obtain rfl := r.me
  have rr := r.round
  refine .right fun u _ => ?_
  rw [speak_vow, dress_vow, r.share c (by omega), lawWith_seq, lawWith_sample_seq, lower_prim, Mid.answer]
  simp only [(((c.now a.me).vowed (by omega)).1 (by omega) :), Mid.fix_new _ _ r.mem ((c.now a.me).unfixed 31 (r.fresh c le_rfl)).1,
    PMF.bind_map, PMF.bind_bind, comp_def, lawWith_map]
  refine .left fun z hz => .same fun y _ => ?_
  have k := c.send (u := u) r (r.vowed c y hz)
  have et : W.m.t.bare = (W.m.fixedAt a.me 31 a.hist (W.s.share T a.me w 31) z).t.bare := by
    simp only [Tables.bare, Mid.fixedAt, update_idem]
  rw [et]
  refine Exact.map (Exact.imp (tags_tied (loads := loads) (F := F) k a (.vow y)
    ⟨(update_twice ..).trans (if_pos ⟨rfl, rfl⟩), by simp only [World.sends, update_self]⟩ _) ?_)
  rintro y - _ - ⟨rfl, o, k'⟩
  exact ⟨rfl, rfl, o, _, _, rfl, k'⟩

/-! ## Round 31 -/
theorem Views.vows {o : Answers} {l : List (Λ.Past ⊕ Part)} (h : Views o l 31 w) : ∃ w₀ c, Views o l.tail 30 w₀ ∧ w = { w₀ with commits := c } := by
  generalize e : 31 = ι at h
  cases h with
  | start => omega
  | next x t => obtain rfl := Nat.succ_injective e; generalize Part.reply .. = y at t; cases t; exact ⟨_, _, x, rfl⟩
/-- All honest parties have committed on one view, which differs from the view of the opening in the commitments alone. -/
theorem World.Ready.fixed (c : W.Core T N C v) (r : W.Ready T N C v i 31 a w) : ∃ w₀, Views W.o (W.a i).hist.2 30 w₀ ∧
    w.padName 31 = w₀.padName 31 ∧ ∀ j ∈ honest N C, W.m.fixed 31 j = some (W.s.share T j w 31) := by
  obtain ⟨w₀, y, p, q⟩ := r.hist.2.vows
  obtain ⟨z, -, e⟩ := r.view.2 rfl
  have name : w.padName 31 = w₀.padName 31 := by rw [e, q]; rfl
  rw [← r.hist.1 (by omega)]
  refine ⟨w₀, p, name, fun j hj => ?_⟩
  have s := c.sent _ _ _ ((r.vows rfl).2 j hj).1
  obtain ⟨w', x, x', -⟩ := s.view
  rw [← r.hist.1 (by omega)] at x
  rw [(s.vow rfl).1, x' (by omega), (x.unique p).2, Order.share_padName name]; rfl
theorem World.Ready.opens (c : W.Core T N C v) (r : W.Ready T N C v i 31 a w) (l : ∀ j ∈ (honest N C).erase i, (W.m.shown 31 j).isSome) :
    ∀ j ∈ (honest N C).erase i, ∃ w', W.s.sent j 31 = some w' ∧ w'.padName 31 = w.padName 31 ∧
      W.m.fixed 31 j = some (W.s.share T j w 31) ∧ W.m.shown 31 j = some (W.s.pads j 31) := fun j hj => by
  obtain ⟨w₀, p, name, f⟩ := r.fixed c
  obtain ⟨h, e⟩ := c.of_shown (l j hj)
  have s := c.sent _ _ _ e
  obtain ⟨w', x, -, x'⟩ := s.view
  obtain ⟨κ, -, x'⟩ := x' rfl
  obtain ⟨w₁, y, p', rfl⟩ := x.vows
  have b : h.back = (W.a i).hist := Option.some.inj ((s.back (by omega)).symm.trans ((r.vows rfl).2 j (mem_of_mem_erase hj)).1)
  rw [← b] at p
  obtain rfl : w₁ = w₀ := (p'.unique p).2
  exact ⟨_, x', name.symm, f j (mem_of_mem_erase hj), (s.opening rfl).2.2.1⟩
theorem World.Core.opened (c : W.Core T N C v) (x : Padded) (y : Digest) (o) :
    W.Spoke T N C v i 31 a w x { a with round := 31, opening := y } { W.m.shownAt i 31 x with
      t := { W.m.t with com := (update W.m.t.com (Λ.sid a.hist.1, i, y)
        (a.vow.1, a.vow.2 - shareBits (x + W.m.t.sides N C i 31 a.hist.back).2.2.2)) }
      vowed := update W.m.vowed i o } :=
  ⟨rfl, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, by omega, ⟨rfl, c.fine⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ n => (update_twice ..).trans (if_neg fun q => n.elim (· q.2) (· q.1)),
    ⟨fun j n => update_of_ne (n.resolve_right (by omega)) .., by omega⟩,
    fun _ _ _ _ n e => (update_of_ne (fun q => n (congrArg (·.2.1) q)) ..).trans e, .refl _, fun _ => .inl, fun _ => .inl,
    by unfold PadRound; omega, by omega, by omega, fun _ => ⟨(update_twice W.m.shown 31 31 i i (some x)).trans (if_pos ⟨rfl, rfl⟩), update_self ..⟩⟩
/-- **The openings.** -/
theorem speaks_opening : Speaks 31 := by
  intro Λ T N C loads E F v W i a w m n g l _ c r _ e
  obtain rfl := e (by omega)
  obtain rfl := r.me
  have rr := r.round
  obtain ⟨-, -, -, f⟩ := r.fixed c
  have more : W.m.more 31 a.me = 0 := by
    rcases ((c.sent _ _ _ ((r.vows rfl).2 _ r.mem).1).vow rfl).2.2 with e | ⟨k, hk, h, e, n⟩
    · exact e
    · exact absurd (Option.some.inj (e.symm.trans ((r.vows rfl).2 k hk).1)) n
  have vowed := ((c.now a.me).vowed (by omega)).2 (by omega)
  rw [← r.hist.1 (by omega), ← r.kept.1] at vowed
  rw [speak_opening, lawWith_seq, lower_prim, Mid.answer]
  simp only [dress_opening, vowed, Mid.reveal_new r.mem (f _ r.mem) ((c.now a.me).unsent 31 (r.fresh c le_rfl)).2, more, add_zero, lawWith_sample_seq,
    PMF.bind_map, PMF.bind_bind, comp_def, lawWith_map, Order.send_padded]
  refine Exact.bind (last_tie (World.padded_free (a := a) (w := w) c (.inr rfl)) fun l => World.padded_last r.mem (r.opens c l)) ?_
  rintro x - u - e
  refine .same fun y _ => ?_
  have k := c.send (u := u) r (c.opened _ y (some (Λ.sid a.hist.1, a.vow, W.m.t.sides N C a.me 31 a.hist.back, some y)))
  rw [e] at k ⊢
  refine Exact.map (Exact.imp (tags_tied (loads := loads) (F := F) k a (.opening y)
    ⟨(update_twice ..).trans (if_pos ⟨rfl, rfl⟩), by simp only [World.sends, update_self]⟩ _) ?_)
  rintro y - _ - ⟨rfl, o, k'⟩
  exact ⟨rfl, rfl, o, _, _, rfl, k'⟩
end Graupel.Keygen.Links
