import Refine.Yedoma.Proof.Keygen.Calls
import Refine.Yedoma.Proof.Lines.Follow
/-! # The code of the steps in one slot follows them -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Deal
open yedoma.seed_engine.program
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Form View Dot Family Factors Parties)
open Builder (on)
open Refine.SeedEngine (Words64)

/-- The claims on the parts below. -/
structure Below : Prop where (builder : BuilderFollows) (builds : DealBuilds) (lanes : OnLanes) (pieces : Pieces.PiecesFollow)
def firstOf (f : keygen.First) : First := .of f.count f.lines f.trits f.opened
variable [X : Engine] (W : Words64) (B : Below) {c : gates.Builder} {b : Builder}

omit X in
theorem size_le {n slots s : ℕ} (h : 0 < slots) : Pieces.size n slots s ≤ n := by
  unfold Pieces.size
  have : n * (s + 1) / slots ≤ n * s / slots + n := by
    calc n * (s + 1) / slots ≤ (n * s + n * slots) / slots := Nat.div_le_div_right (by nlinarith)
      _ = n * s / slots + n := Nat.add_mul_div_right _ _ h
  omega
omit X in
theorem key_val : profile.KEY.val = 2816 := by simp [profile.KEY]
omit X in
theorem low_val : profile.LOW.val = 1536 := by simp [profile.LOW]
include W B
omit X in
theorem count_spec (l : deal.Lines) (h : (Lines.of l).count < lanes) : deal.Lines.count l ⦃ r => r.val = (Lines.of l).count ⦄ :=
  ((B.lanes W).1 l).1 (by have := lanes_le; omega)
theorem turn_call (s : Usize) (h : Builder.turnTo s.val (.of c) = some ((), b)) : gates.Builder.turn_to c s ⦃ c' => Builder.of c' = b ⦄ :=
  ((B.builder W).2.2 c).2.1 s b h

theorem first_follows {d D D' x} (hd : IsDealing d D) (p : profile.Profile) (s : Usize) (h0 : 0 < p.slots.val) (hs : s.val < 32)
    (run : first (.of p) s.val D (.of c) = some ((x, D'), b)) :
    keygen.first c d p s ⦃ f c' d' => firstOf f = x ∧ Builder.of c' = b ∧ IsDealing d' D' ⦄ := by
  simp only [first, run_bind, run_get, run_need, run_pure, Prod.mk.injEq, Option.some.injEq] at run
  obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨long, D1⟩, b1, e1, _, b1, ⟨h5, -, rfl⟩, ⟨short, D2⟩, b2, e2, _, b3, e3, a, b4, e4, sq, b5, e5, cu, b6, e6,
    b6, b6, ⟨rfl, rfl⟩, o, b7, e7, ⟨rfl, rfl⟩, rfl⟩ := run
  dsimp only at *
  have hk := key_val
  have big := usize_big
  have hsp : seed_engine.roots.SPARES.val = 8 := by simp [seed_engine.roots.SPARES]
  have ha : 2 * short.count + 8 < lanes := by
    by_contra h
    simp [on, Build.source, answers, h] at e4
  unfold keygen.first
  have hp : (if p.slots > 1#usize then ok 1#usize else ok p.n : Result Usize) ⦃ r => r.val = if 1 < p.slots.val then 1 else p.n.val ⦄ := by
    by_cases h : 1 < p.slots.val
    · rw [if_pos (by scalar_tac), if_pos h]; simp
    · rw [if_neg (by scalar_tac), if_neg h]; simp
  step with hp as ⟨parts, hparts⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have le : i4.val ≤ i2.val := by rw [hi4, hi2, hi3, hi1, hi]; exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  step as ⟨n, hn, _⟩
  have en : n.val = Pieces.size 2816 p.slots.val s.val := by rw [hn, hi4, hi2, hi3, hi1, hi, hk]; rfl
  step with groups_spec n (en ▸ size_le h0) as ⟨g, hg⟩
  step as ⟨s1, hs1⟩
  step with (B.builds W d D hd c).1 s true s1 .First (by simp [hs1, lanes]) (long, D1) b1
    (by simpa [hs1, Pool.of, hg, en, Profile.of] using e1) as ⟨l, d1, c1, el, hd1, ec1⟩
  cases el; cases ec1
  step with count_spec W B l (by omega) as ⟨i6, hi6⟩
  have := lanes_le
  step as ⟨i7, hi7⟩
  step as ⟨s2, hs2⟩
  step with (B.builds W d1 D1 hd1 c1).1 s false s2 .No (by simp [hs2, lanes]) (short, D2) b2
    (by simpa [hs2, Pool.of, hi7, hi6] using e2) as ⟨l', d2, c2, el, hd2, ec2⟩
  cases el; cases ec2
  step with turn_call W B s e3 as ⟨c3, ec3⟩
  cases ec3
  step with count_spec W B l' (by omega) as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step with source_call e4 i10 (by omega) as ⟨a', p1, ea, eb⟩
  cases ea; cases eb
  step with product_spec a a as ⟨f, ef⟩
  cases ef
  have k5 := keep_call e5
  dsimp only [Builder.of] at k5
  step with k5 as ⟨a', p2, ea, eb⟩
  cases ea; cases eb
  step with product_spec a sq as ⟨f, ef⟩
  cases ef
  have k6 := open_call (c := { c3 with program := p2 }) e6 0#usize rfl
  dsimp only [Builder.of] at k6
  step with k6 as ⟨a', p3, ea, eb⟩
  cases ea; cases eb
  step with count_spec W B l (by omega) as ⟨i11, hi11⟩
  step with (B.pieces W).2.1 { c3 with program := p3 } parts c3.narrow i11 2#usize o b7
    (by rw [hparts, hi11]; exact e7) as ⟨v, c4, ev, ec⟩
  exact ⟨by simp [firstOf, First.of, en, ev, Profile.of], ec, hd2⟩

omit W B X in
theorem parts_follows (bits : Slice Wire) (k n : Usize) (hk : k.val < 4) {σ : Type} {s t : σ} {l}
    (run : ((List.range 5).mapM fun i => do pure (← entry bits.val (4 * i + k.val), 0, n.val) : Does σ _) s = some (l, t)) :
    keygen.five_loop ⟨0#usize, 5#usize⟩ bits k n (alloc.vec.Vec.new _) ⦃ v => runs v.val = l ∧ t = s ⦄ := by
  unfold keygen.five_loop
  refine map_follows _ _ _ (fun x y t => runs x.val = y ∧ t = s) _ _ _ (by simp) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' x y t z u hi e hy ⟨rfl, rfl⟩ run
    simp only [List.getElem_range, run_bind, run_entry, run_pure, Prod.mk.injEq, Option.some.injEq] at run
    obtain ⟨w, _, ⟨h, e1⟩, rfl, rfl⟩ := run
    obtain ⟨rfl, rfl⟩ := e1
    have : x.val.length = i.val := by simpa [runs] using hy
    have big := usize_big
    simp only [List.length_range] at hi
    simp only [keygen.five_loop.body, e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨w, hw⟩
    step as ⟨o, ho⟩
    simp [runs, ho, hw, hi2, hi1]
  · rintro it it' x e h
    simpa [keygen.five_loop.body, e] using h

omit W B in
theorem words_short {D : Dealing} {L w b'} (run : D.words L b = some (w, b')) : ∀ x ∈ w, x.length ≤ 32 := by
  rw [Dealing.words, mapM_as_fold] at run
  refine foldlM_keeps (fun _ a _ => ∀ x ∈ a, x.length ≤ 32) run (by simp) fun i h a s a' t hp e => ?_
  obtain ⟨x, _, e, e'⟩ := run_map.1 e
  cases e'
  have := mapM_length e
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · exact hp y h
  · cases List.mem_singleton.1 h
    rw [this, List.length_range, width]; split <;> omega

theorem folds_follows {d D y} (hd : IsDealing d D) {code} (hc : IsCode code D.code) (l l' : deal.Lines) {x : First}
    (hl : x.long = .of l) (hl' : x.short = .of l') (run : folds D x (.of c) = some (y, b)) :
    keygen.folds c d code l l' ⦃ r c' => r.1.val = y.1 ∧ r.2.val = y.2 ∧ Builder.of c' = b ⦄ := by
  simp only [folds, run_bind, run_need, hl, hl', Prod.mk.injEq] at run
  obtain ⟨w, b1, e1, bits, b2, e2, _, b2, ⟨hn, -, rfl⟩, four, b3, e3, w', b4, e4, e5⟩ := run
  have T := (B.builder W).1
  have short (v : alloc.vec.Vec (alloc.vec.Vec Wire)) {w} (e : columnsOf v.val = w) (h : ∀ x ∈ w, x.length ≤ 32) :
      ∀ x ∈ (alloc.vec.Vec.deref v).val, x.val.length ≤ 32 := fun x m => h _ (e ▸ List.mem_map_of_mem (by simpa using m))
  unfold keygen.folds
  step with (B.builds W d D hd c).2.2 l w b1 e1 as ⟨v, c1, ev, ec⟩
  cases ec
  step with ((Proof.linesFollow _ _ _ _ _ _ _ T c1 _ rfl).2 code _ hc hd.2.1 v.deref (short v ev (words_short e1))).2.2.2.2 bits b2
    (by simpa [ev] using e2) as ⟨vb, c2, eb, ec⟩
  cases ec; cases eb
  step with count_spec W B l hn as ⟨n, en⟩
  have loop : keygen.folds_loop ⟨0#usize, 4#usize⟩ c2 vb n (alloc.vec.Vec.new _) ⦃ c' v => v.val = four ∧ Builder.of c' = b3 ⦄ := by
    unfold keygen.folds_loop
    refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ Builder.of x.1 = t) _ _ _ (by simp) e3 ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨c, out⟩ y t z u hi e hy ⟨rfl, rfl⟩ run
      obtain ⟨l, _, e1, e2⟩ := run_bind.1 run
      simp only [List.length_range] at hi
      have big := usize_big
      simp only [keygen.folds_loop.body, keygen.five, e, bind_tc_ok, bind_assoc]
      step with parts_follows vb.deref i n hi (l := l) (by simpa [en] using e1) as ⟨ps, ep, et⟩
      cases et
      step with T.concat c _ ps.deref rfl z u (by simpa [ep] using e2) as ⟨w, c', ew, ec⟩
      step as ⟨o, ho⟩
      exact ⟨_, rfl, by simp [ho, ew], ec⟩
    · rintro it it' ⟨c, out⟩ e h
      simpa [keygen.folds_loop.body, e] using h
  step with loop as ⟨c3, vf, ef, ec⟩
  cases ec; cases ef
  step with (B.builds W d D hd c3).2.2 l' w' b4 e4 as ⟨v', c4, ev', ec⟩
  cases ec
  step as ⟨s2, hs2⟩
  step with ((Proof.linesFollow _ _ _ _ _ _ _ T c4 _ rfl).2 code _ hc hd.2.1 v'.deref (short v' ev' (words_short e4))).2.2.1 s2
    (by simp [hs2]) y b (by simpa [ev', hs2] using e5) as ⟨m, c5, em, em', ec⟩
  step as ⟨s3, hs3⟩
  step with alloc.slice.Slice.to_vec_spec Public.Insts.CoreCloneClone s3 (fun _ _ => rfl) as ⟨v, hv⟩
  exact ⟨em, by rw [← em']; have := congrArg (·.val) (hv.symm.trans hs3); simp at this; exact this, ec⟩

end Refine.Yedoma.Keygen
