import Refine.GraupelKeygen.Proof.Program.Rows
import Refine.GraupelKeygen.Proof.Program.Gadgets
import Refine.GraupelKeygen.Proof.Program.Points
/-! # Tools for rounds 6 to 8 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program.Mid
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Layout
open Refine.MoulinUnaided.Prog hiding St Go cell unit Val MasksAt SegsAre CmpsAre Wired take_spec round_spec numbers_spec bits_spec result_spec push_spec
open Refine.MoulinUnaided.Wire (Abort)
open graupel_keygen (draws.places.MAIN draws.places.GAMMA slots.ROW slots.POINTS program.POLYNOMIALS program.Secrets)
variable {R : Prog.Run} {p p' : program.Program} {ls ms : List Line} {l : Line} {h c d n : ℕ} {u v : program.Wires} {X : ℕ → Val}
  {m : gadgets.Masks} {C : gadgets.Comparisons} {x : program.Secrets}

theorem main_is : draws.places.MAIN.val = 61440 := by unfold draws.places.MAIN; rfl
theorem gamma_is : draws.places.GAMMA.val = 128 := by unfold draws.places.GAMMA; rfl
theorem row_is : slots.ROW.val = 256 := by unfold slots.ROW; rfl
theorem points_is : slots.POINTS.val = 119 := by unfold slots.POINTS; rfl
theorem polys_is : program.POLYNOMIALS.val = 11 := by unfold program.POLYNOMIALS; rfl
theorem deref_is {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp
theorem all_rdy (w : p.waiting.val = []) (ws : program.Wires) : Rdys p ws := fun _ _ => rdy_of_none w _
theorem snoc_get {α : Type} [Inhabited α] {k : ℕ} {l : List α} {w : α} {P : ℕ → α → Prop} (hl : l.length = k) {i : ℕ} (hi : i < k + 1)
    (old : i < k → P i l[i]!) (new : P k w) : P i (l ++ [w])[i]! := by
  by_cases e : i = k
  · subst e; rwa [show (l ++ [w])[i]! = w by rw [← hl]; simp]
  · rw [prefix_get (List.prefix_append l [w]) (by omega)]; exact old (by omega)
theorem front (hp : ls ++ ms <+: order) : ls <+: order := (List.prefix_append _ _).trans hp
theorem go_of {c'} (e : Later R p p') (s : St R p' (ls ++ ms) h c') (hc : c' ≤ c + d) : Go R p p' ls ms h c d := ⟨e, s.weaken hc⟩

/-! ## Lists of ready wires -/
def Wired (R : Prog.Run) (p : program.Program) (l : List U32) (n : ℕ) (X : ℕ → Val) : Prop :=
  l.length = n ∧ ∀ i < n, Is R p l[i]! (X i) ∧ Rdy p l[i]!.val
theorem Wired.nil : Wired R p [] 0 X := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Wired.push {l w} (a : Wired R p l n X) (hw : Is R p w (X n) ∧ Rdy p w.val) : Wired R p (l ++ [w]) (n + 1) X :=
  ⟨by simp [a.1], fun i hi => snoc_get (P := fun i (w : U32) => Is R p w (X i) ∧ Rdy p w.val) a.1 hi (a.2 i) hw⟩
theorem Wired.mono {l} (a : Wired R p l n X) (e : Later R p p') : Wired R p' l n X :=
  ⟨a.1, fun i hi => ⟨(a.2 i hi).1.mono e, e.rdy _ (a.2 i hi).1.1 (a.2 i hi).2⟩⟩

/-! ## The masks of squares -/
/-- The masks that the lines ls took. -/
abbrev taken (ls : List Line) : ℕ := total (ls.filter Line.Squares)
theorem taken_skip (h : l.Squares = false) : taken (ls ++ [l]) = taken ls := by simp [taken, List.filter_append, h]
theorem taken_add (h : l.Squares = true) : taken (ls ++ [l]) = taken ls + l.len := by simp [taken, total, List.filter_append, h]
theorem taken_le (hp : ls <+: order) : taken ls ≤ 183945 := by
  obtain ⟨t, e⟩ := hp
  have all : taken order = 183945 := by decide +kernel
  rw [← all, ← e]
  simp only [taken, total, List.filter_append, List.map_append, List.sum_append]; omega

variable [graupel_keygen.Ext]
theorem h_at (g : Formed R p) (a : Has R p u n X) (r : Rdys p u) {i : Usize} (hi : i.val < n) :
    p.at u i ⦃ w => Is R p w (X i) ∧ Rdy p w.val ⦄ :=
  spec_mono (at_spec g a.valid (a.len ▸ hi)) fun w ⟨e, lt⟩ => ⟨⟨lt, e ▸ a.den i hi⟩, e ▸ r i (a.len ▸ hi)⟩
theorem h_slice (g : Formed R p) (a : Has R p u n X) {s e : Usize} (hs : s.val ≤ e.val) (he : e.val ≤ n) :
    u.slice s e ⦃ r => Has R p r (e.val - s.val) (fun i => X (s.val + i)) ∧ (Rdys p u → Rdys p r) ⦄ :=
  spec_mono (slice_spec g a.valid hs (a.len ▸ he)) fun r ⟨b, _⟩ => ⟨b.has fun i hi => a.den _ (by omega), fun y i hi => by
    rw [b.len] at hi; rw [b.wire i hi]; exact y _ (by rw [a.len]; omega)⟩
theorem a_slice (g : Formed R p) {f : ℕ → ℕ} (a : At p u n f) {s e : Usize} (hs : s.val ≤ e.val) (he : e.val ≤ n) :
    u.slice s e ⦃ r => At p r (e.val - s.val) fun i => f (s.val + i) ⦄ :=
  spec_mono (slice_spec g a.valid hs (a.len ▸ he)) fun r ⟨b, _⟩ => b.congr fun i hi => a.wire _ (by omega)
theorem h_list (s : St R p ls h c) {w : Slice U32} (a : Wired R p w.val n X) (hc : c + (n + 1) < 2 ^ 31) :
    p.list w ⦃ y => Go R p y.2 ls [] h c (n + 1) ∧ Has R y.2 y.1 n X ∧ Rdys y.2 y.1 ⦄ := by
  refine spec_mono (list_spec s.good (fun b hb => ?_) (s.room (a.1 ▸ hc))) fun y ⟨q, b⟩ => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := (a.2 i (a.1 ▸ hi)).1.1; rwa [getElem!_pos w.val i hi] at this
  · rw [a.1] at q b
    have a' := a.mono q.toLater
    exact ⟨s.quiet q, b.has fun i hi => (a'.2 i hi).1.2, fun i hi => by
      rw [b.len] at hi; rw [b.wire i hi]; exact (a'.2 i hi).2⟩
theorem take_line (g : Formed R p) (hp : ls ++ [l] <+: order) (sq : l.Squares = true) (a : MasksAt p m (taken ls)) {k : Usize}
    (hk : k.val = l.len) : m.take k ⦃ y => At p y.1 l.len (fun i => free (l.blind + i)) ∧ MasksAt p y.2 (taken (ls ++ [l])) ⦄ := by
  have := taken_le hp
  rw [taken_add sq] at this ⊢
  refine spec_mono (take_spec g a (hk ▸ this)) fun y hy => ?_
  rw [hk] at hy; rw [blind_eq hp]; exact hy
/-- Round r of the comparisons with P. -/
theorem range_round (s : St R p ls h c) {r : ℕ} (hr : r < 5) (hp : ls ++ [.range r] <+: order)
    (a : CmpsAre R p C ((List.range 6).map (ranges R.vals · r)) True) (hm : MasksAt p m (taken ls)) (hc : c + 2 ^ 12 < 2 ^ 31) :
    C.round p m ⦃ z => Go R p z.2.1 ls [.range r] h c (2 ^ 12) ∧
      CmpsAre R z.2.1 z.1 ((List.range 6).map (ranges R.vals · (r + 1))) False ∧ MasksAt z.2.1 z.2.2 (taken (ls ++ [.range r])) ⦄ := by
  have J : 0 < joins r ∧ joins r ≤ 21 := by interval_cases r <;> decide
  have := taken_le hp
  rw [taken_add rfl] at this ⊢
  refine spec_mono (round_spec s hp rfl a J (fun y hy => ?_) (by simp) (by simp [Line.len]) (fun i hi => ?_) hm (blind_eq hp) this hc)
    fun z ⟨g, b, k⟩ => ⟨g, ?_, k⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    exact segments_length _ _ _ (by simp [digits]) hr.le
  · have lt : i / joins r < 6 := (Nat.div_lt_iff_lt_mul J.1).2 hi
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range]; rfl
  · refine (congrArg (CmpsAre R _ _ · False) (List.ext_getElem (by simp) fun i _ _ => ?_)).mp b
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]; rfl
theorem product_masks_spec (g : Formed R p) (a : At p x.products.val[0]! 153728 (twin · 0) ∧ At p x.products.val[1]! 153728 (twin · 1))
    {first count : Usize} (hn : count.val = n) (hf : first.val + n ≤ 153728) :
    graupel_keygen.program.Secrets.product_masks x first count ⦃ y =>
      At p y.val[0]! n (fun i => twin (first.val + i) 0) ∧ At p y.val[1]! n fun i => twin (first.val + i) 1 ⦄ := by
  unfold graupel_keygen.program.Secrets.product_masks
  refine spec_bind (Pl.array_at _ (by simp)) ?_
  rintro _ rfl
  refine spec_bind (Pl.add_is (n := first.val + n) (by omega) (by omega)) fun i hi => ?_
  refine spec_bind (a_slice g a.1 (by omega) (by omega)) fun w hw => ?_
  refine spec_bind (Pl.array_at _ (by simp)) ?_
  rintro _ rfl
  refine spec_bind (Pl.add_is (n := first.val + n) (by omega) (by omega)) fun j hj => ?_
  refine spec_bind (a_slice g a.2 (by omega) (by omega)) fun w' hw' => ?_
  rw [show i.val - first.val = n by omega] at hw
  rw [show j.val - first.val = n by omega] at hw'
  exact spec.ret ⟨hw, hw'⟩

/-! ## The places of the long row -/
theorem ok_at : graupel_keygen.draws.places.OK ⦃ r => r.end.val = 138240 ⦄ := by
  unfold graupel_keygen.draws.places.OK draws.places.MAIN graupel_keygen.draws.places.OPENING; step*
theorem g_at : graupel_keygen.draws.places.G ⦃ r => r.end.val = 143040 ⦄ := by
  unfold graupel_keygen.draws.places.G graupel_keygen.draws.places.LOCK_KEYS graupel_keygen.draws.places.LOCK_KEY
  refine spec_bind ok_at fun _ _ => spec_bind ok_at fun _ _ => ?_
  step*
theorem g_ok_at : graupel_keygen.draws.places.G_OK ⦃ r => r.end.val = 219840 ⦄ := by
  unfold graupel_keygen.draws.places.G_OK graupel_keygen.draws.places.LOCK_KEYS graupel_keygen.draws.places.OPENING
  refine spec_bind g_at fun _ _ => spec_bind g_at fun _ _ => ?_
  step*
theorem s_at : graupel_keygen.draws.places.S ⦃ r => r.start.val = 219840 ∧ r.end.val = 222656 ⦄ := by
  unfold graupel_keygen.draws.places.S graupel_keygen.draws.places.SIGNING
  refine spec_bind g_ok_at fun _ _ => spec_bind g_ok_at fun _ _ => ?_
  step*
theorem a_at : graupel_keygen.draws.places.A ⦃ r => r.start.val = 222656 ⦄ := by
  unfold graupel_keygen.draws.places.A draws.places.GAMMA
  refine spec_bind s_at fun _ _ => spec_bind s_at fun _ _ => ?_
  step*
theorem sk2_at : graupel_keygen.draws.places.SK2 ⦃ r => r.start.val = 61440 ⦄ := by
  unfold graupel_keygen.draws.places.SK2 draws.places.MAIN; step*
theorem sk_at : graupel_keygen.draws.places.SK.start.val = 0 := by unfold graupel_keygen.draws.places.SK; rfl
theorem secret_sk (V) {i : ℕ} (hi : i < 61440) : secret V (0 + i) = sk V 3 i := by
  rw [secret, if_pos (by omega), Nat.zero_add]
theorem secret_square (V) {i : ℕ} (hi : i < 61440) : secret V (61440 + i) = skSquare V i := by
  rw [secret, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem secret_signing (V) {i : ℕ} (hi : i < 2816) : secret V (219840 + i) = signing V i := by
  rw [secret, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left]
theorem secret_gram (V) {i : ℕ} (hi : i < 128) : secret V (222656 + i) = gram V i := by
  rw [secret, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), Nat.add_sub_cancel_left]

/-! ## The state after a round -/
theorem inv_next (a : Inv R p n x) (e : Later R p p') (h6 : 6 ≤ n) (h8 : n ≤ 8) {i z w t corr pts g gs ns}
    (hi : i.val + 4 = n + 1) (sets : SetsAre z.val (before n ++ rounds n)) (squares : MasksAt p' m (taken (before n ++ rounds n)))
    (hw : Has R p' w 61440 (sk R.vals 3)) (mirror : n = 6 → Has R p' corr 1408 fun i => times R.vals .mirror (152320 + i) i)
    (points : n = 7 → Has R p' pts 121856 (square R.vals .points))
    (gram : 7 ≤ n → Has R p' g 128 (gram R.vals) ∧ Has R p' gs 127 (square R.vals .squares))
    (norm : n = 8 → Has R p' ns 61440 (square R.vals .norm))
    (rs : CmpsAre R p' C ((List.range 6).map (ranges R.vals · (n - 4))) False) :
    Inv R p' (n + 1) { x with
      round := i, sets := z, squares := m, trits := t, sk := w, square_points := pts, correlation := corr, a := g, a_squares := gs
      norm_squares := ns, tests := { x.tests with ranges := C } } where
  round := hi
  sets := before_succ (n := n) (by omega) ▸ sets
  maps := a.maps
  squares := before_succ (n := n) (by omega) ▸ squares
  products := ⟨a.products.1.mono e, a.products.2.mono e⟩
  thinning := fun j hj => let ⟨t, k, b⟩ := a.thinning j hj; ⟨t, k, b.sources.mono e, b.masks.mono e, b.inverses.mono e⟩
  trit_twins := ⟨a.trit_twins.1.mono e, a.trit_twins.2.mono e⟩
  sk := by rw [show min (n + 1 - 4) 3 = 3 by omega]; exact hw
  okey := a.okey.mono e
  lockKey := a.lockKey.mono e
  candidates := ⟨a.candidates.1.mono e, a.candidates.2⟩
  start := fun k => by omega
  pairs := fun _ => (a.pairs (by omega)).mono e
  trits := fun k => by omega
  cubes := fun k => by omega
  locks := fun k => by omega
  mirror := fun k => mirror (by omega)
  points := fun k => points (by omega)
  gram := fun k => gram (by omega)
  norm := fun k => norm (by omega)
  ranges := by rw [if_neg (by omega), show min (n + 1 - 5) 5 = n - 4 by omega]; exact rs
  good := fun k => by omega
  chosen := fun k => by omega
  ends := by
    have b := a.ends.mono e
    rw [if_pos (by omega)] at b ⊢; exact b
/-- The comparisons before round n, which have all returned. -/
theorem ranges_now (a : Inv R p n x) (w : p.waiting.val = []) (h6 : 6 ≤ n) (h8 : n ≤ 8) :
    CmpsAre R p x.tests.ranges ((List.range 6).map (ranges R.vals · (n - 5))) True := by
  have b := a.ranges.ready w
  rwa [if_neg (by omega), show min (n - 5) 5 = n - 5 by omega] at b
/-- A stage of the rounds 6 to 8: the steps on keys, and then a round of the comparisons with P. -/
theorem stage_mid {Q} {k : ℕ} (hr : x.round.val + 1 = k) (h3 : 3 ≤ k) (h5 : k ≤ 5)
    (H : ∀ i : Usize, i.val = k → graupel_keygen.program.Secrets.key_steps { x with round := i } p ⦃ z => match z.1 with
      | .Ok _ => z.2.1.round.val = k ∧ gadgets.Comparisons.round z.2.1.tests.ranges z.2.2 z.2.1.squares ⦃ y =>
          Q (.Ok true, { z.2.1 with squares := y.2.2, tests := { z.2.1.tests with ranges := y.1 } }, y.2.1) ⦄
      | .Err e => Q (.Err e, z.2.1, z.2.2) ⦄) : graupel_keygen.program.Secrets.stage x p ⦃ Q ⦄ := by
  unfold graupel_keygen.program.Secrets.stage
  refine spec_bind (Pl.add_is (n := k) (by simpa using hr) (by omega)) fun i hi => spec_bind (H i hi) ?_
  rintro ⟨r, y, p2⟩ b
  rcases r with _ | e
  · obtain ⟨e, b⟩ := b
    dsimp only at e b
    refine spec_bind (branch_ok _) ?_
    rintro _ rfl
    have c2 : 2#usize ≤ y.round := by scalar_tac
    have c6 : y.round ≤ 6#usize := by scalar_tac
    have n2 : ¬ y.round = 2#usize := by scalar_tac
    dsimp only
    split
    · omega
    · omega
    · omega
    · omega
    rw [if_pos c2, if_pos c6, if_neg n2]
    simp only [bind_tc_ok]
    refine spec_bind b ?_
    rintro ⟨C, p4, m⟩ q
    exact spec.ret q
  · refine spec_bind (branch_err e) ?_
    rintro _ rfl
    refine spec_bind (residual_err e) ?_
    rintro _ rfl
    exact spec.ret b
end Refine.GraupelKeygen.Program.Mid
