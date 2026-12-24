import Refine.MoulinUnaided.Proof.Program.Carry
/-! # What rows keep after the final check, and a row times its key -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext] {V : View} {R : Run} {p : program.Program} {ls ms : List Lab} {h c n w m : ℕ} {ρ : ℕ → RowId}
  {S : mac.Placed} {sets : List mac.Placed} {v : program.Wires} {X : ℕ → Lin} {k : Kind}

/-- All links of the rows have returned, and so has each tie that the run shows. -/
def Settled (V : View) (n : ℕ) (ρ : ℕ → RowId) (ls : List Lab) : Prop :=
  ∀ r < n, (∀ i, V.Shows (.tie (.mask (ρ r) i)) → Lab.tie (.mask (ρ r) i) ∈ ls) ∧
    ∀ u l, V.Shows (.tie (.key (ρ r) u l)) → Lab.tie (.key (ρ r) u l) ∈ ls
theorem share_base (g : Good R p) {x : U32} (hx : x.val ≤ oneAt p) : p.share x ⦃ y => Word y (R.σ x.val) ⦄ :=
  have b := g.toFormed.den_base hx
  share_spec g ⟨b.2.2, b.1⟩ b.2.1
theorem place_eq (x : RowId) {i : ℕ} (hi : i < x.size) : k.place (Fin.ofNat x.size i) = Fin.ofNat _ (i / k.c) := Fin.ext (by
  simp only [Kind.place, Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ((Nat.div_le_self i k.c).trans_lt hi)])
theorem Sited.row_uses (a : Sited k S n w ρ) {r i : ℕ} (hr : r < n) (hi : i < w) (l : Fin 3) :
    (Pr.row (ρ r) l (.ofNat _ i)).Uses k := by
  have lt := (a.uses r hr).2 ▸ hi
  refine ⟨⟨(a.uses r hr).1, ?_⟩, (a.uses r hr).1⟩
  rw [place_eq _ lt, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.div_le_self i k.c).trans_lt lt)]; exact (span_lt lt).2
/-- The value that links the key beside mask i to the key of its row. -/
def linkOf (V : View) (x : RowId) (l : Fin 3) (i : ℕ) : Fp :=
  if (V.k.place (Fin.ofNat x.size i)).val = 0 then 0 else V.tie (.key x (V.k.place (.ofNat _ i)) l)

variable (T : Told V R) (s : St V R p ls h c)
include T s
theorem share_name {x : Name} (hx : x.Uses V.k) {y : U32} (e : y.val = V.k.address x) :
    p.share y ⦃ z => Word z (ev V.k (atom (.cell x)) R.σ) ⦄ := by
  have := address_below T.valid hx
  rw [ev_name hx, ← e]
  exact share_base s.good (by rw [s.oneAt, oneOf]; omega)
theorem heard_spec (hp : ls <+: plan V) {l : Lab} (hl : l ∈ ls.take h) {x : Usize} (e : x.val = spotOf V ls l) :
    p.opened x ⦃ y => Word y (V.sh l) ⦄ := by
  have mem := List.mem_of_mem_take hl
  have lt : ls.idxOf l < h := by
    have := List.idxOf_lt_length_of_mem hl
    rw [← List.take_append_drop h ls, List.idxOf_append_of_mem hl]; simp at this; omega
  obtain ⟨a, b⟩ := s.value T hp (List.getElem?_idxOf mem) lt
  rw [← b, ← spotOf, ← e]
  exact opened_spec s.good.toFormed (e ▸ a)
variable (a : Carried V S n w ρ ls) (hp : ls <+: plan V) (done : Settled V n ρ (ls.take h)) {r i l : Usize}
  (hr : r.val < n) (hi : i.val < w)
include a hp done hr hi
theorem tie_value : S.tie p r i ⦃ y => Word y (V.tie (maskAt (ρ r) i)) ⦄ := by
  have none : mac.NONE.val = U32.max := by unfold mac.NONE; simp [U32.rMax, U32.max_eq]
  unfold mac.Placed.tie
  refine carried_cell a.toSited hr hi fun x hx lt => spec_bind (index_at _ lt) fun y hy => ?_
  have e := a.tie r hr i hi
  dsimp only at e
  rw [← hx, ← hy] at e
  by_cases b : Lab.tie (maskAt (ρ r) i) ∈ ls
  · rw [if_pos b] at e
    have small := (Go.refl s).small
    have := List.idxOf_lt_length_of_mem b
    rw [if_neg fun z => by rw [z, none, spotOf, U32.max_eq] at e; simp only [next] at small; omega]
    simp only [Std.lift, bind_tc_ok]
    exact heard_spec T s hp ((done r hr).1 _ (T.shows (ls := []) hp b)) ((castSize y).trans e)
  · rw [if_neg b] at e
    rw [if_pos (UScalar.eq_of_val_eq (e.trans none.symm))]
    refine spec.ret (fp_zero.congr (T.rest _ fun z => b ?_).symm)
    exact List.mem_of_mem_take ((done r hr).1 _ ((mem_plan T.valid _).1 z))
theorem link_value (hl : l.val < 3) : S.link p r i l ⦃ y => Word y (linkOf V (ρ r) ⟨l, hl⟩ i) ⦄ := by
  have lt := (a.uses r hr).2 ▸ hi
  have sp := span_lt (k := V.k) hi
  have pv : (Fin.ofNat (ρ r).size (i.val / V.k.c)).val = i.val / V.k.c := Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt lt)
  unfold mac.Placed.link linkOf
  rw [place_eq _ lt, pv]
  refine spec_bind (width_spec T.valid a.toSited hr) fun x hx => ?_
  have iff := (hx.2 _ hi).2.2
  by_cases z : i.val / V.k.c = 0
  · rw [if_pos (show i < x from iff.2 z), if_pos z]; exact spec.ret fp_zero
  · rw [if_neg (show ¬ i < x from mt iff.1 z), if_neg z]
    have got := (done r hr).2 (.ofNat _ (i.val / V.k.c)) ⟨l, hl⟩
      ⟨⟨(a.uses r hr).1, by rw [pv, (a.uses r hr).2]; exact sp.2⟩, by simp only [Mask.round, pv, if_neg z]; omega, by simp⟩
    have e := a.link r hr _ sp.1 (by omega) ⟨l, hl⟩ (List.mem_of_mem_take got)
    have small := (Go.refl s).small
    have := List.idxOf_lt_length_of_mem (List.mem_of_mem_take got)
    refine spec_bind (slot_spec' T.valid a.toSited hr hi) fun y hy => ?_
    refine spec_bind (index_at _ (by rw [hy, a.links]; exact a.slot_lt hr sp.1)) fun z hz => ?_
    rw [hy] at hz
    rw [← hz] at e
    have := castSize z
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by simp only [next, spotOf] at small e; scalar_tac)) fun u hu => ?_
    exact heard_spec T s hp got (by rw [← e, hu, this])
omit hp done in
theorem held_value (hl : l.val < 3) :
    S.held p r i l ⦃ y => y.val = prodAt V.k (.row (ρ r) ⟨l, hl⟩ (.ofNat _ i)) ∧ y.val < oneAt p ⦄ := by
  obtain ⟨j, -, b⟩ := T.joins (a.row_uses hr hi ⟨l, hl⟩)
  have := s.good.toFormed.wires_lt
  have := (s.good.toFormed.den_base (w := oneAt p) le_rfl).2.2
  rw [← s.oneAt] at b
  unfold mac.Placed.held
  refine spec_bind (key_beside_spec T.valid a.toSited hr hi hl) fun x hx => ?_
  rw [← place_eq _ ((a.uses r hr).2 ▸ hi)] at hx
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (mask_spec T.valid a.toSited hr hi) fun y hy => ?_
  refine spec_bind (product_spec s.layout (by rw [castSize, castSize, hx, hy]; exact j)) fun z hz => ?_
  rw [castSize, hx] at hz
  have e : z.val = prodAt V.k (.row (ρ r) ⟨l, hl⟩ (.ofNat _ i)) := hz
  exact spec_mono (slot_spec (by omega)) fun u hu => by omega
theorem mac_value (hl : l.val < 3) : S.mac p r i l ⦃ y => Word y (ev V.k (V.rowProd (ρ r) ⟨l, hl⟩ (.ofNat _ i)) R.σ) ⦄ := by
  unfold mac.Placed.mac
  refine spec_bind (held_value T s a hr hi hl) fun x hx => ?_
  refine spec_bind (share_base s.good hx.2.le) fun f hf => ?_
  refine spec_bind (link_value T s a hp done hr hi hl) fun f1 h1 => ?_
  refine spec_bind (mask_spec T.valid a.toSited hr hi) fun y hy => ?_
  refine spec_bind (share_name T s (a.mask_uses hr _) hy) fun f2 h2 => ?_
  refine spec_bind (fp_mul h1 h2) fun f3 h3 => spec_mono (fp_add hf h3) fun f4 h4 => h4.congr ?_
  rw [View.rowProd, map_add, map_smul, ev_prod (a.row_uses hr hi _), hx.1]; rfl
omit hr hi
theorem placed_keep {least : Bool} (hl : R.σ (oneOf V.k) = least.toNat) : S.keep p ⦃ y => Stores y least (rowsAt V R n w ρ) ⦄ := by
  have rows := a.rows; have wide := a.masks
  have fit : n * w ≤ Usize.max := a.carried ▸ S.carried.property
  have few := a.rows_small T.valid
  unfold mac.Placed.keep mac.Placed.keep_loop0 mac.Placed.keep_loop1
  refine spec_bind (Usize.mul_spec (by rw [rows, wide]; exact fit)) fun count hc => ?_
  rw [rows, wide] at hc
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (push_loop Elt (fun u : alloc.vec.Vec moulin_core.field.F3 => u.val) (rowsAt V R n w ρ).key _ rows rfl
    (fun r it it' u hr e hu => ?_) fun it it' u e => ?_) fun keys hk => ?_
  · have use (l : Fin 3) : (Name.mask (.key (ρ r) (ρ r).first l)).Uses V.k :=
      ⟨(a.uses r hr).1, (a.uses r hr).2 ▸ (show V.k.c * 0 < w from a.size_pos hr)⟩
    simp only [mac.Placed.keep_loop0.body, e, bind_tc_ok]
    refine spec_bind (key_spec T.valid a.toSited hr (by decide)) fun x0 h0 => spec_bind (share_name T s (use _) h0) fun f0 g0 => ?_
    refine spec_bind (key_spec T.valid a.toSited hr (by decide)) fun x1 h1 => spec_bind (share_name T s (use _) h1) fun f1 g1 => ?_
    refine spec_bind (key_spec T.valid a.toSited hr (by decide)) fun x2 h2 => spec_bind (share_name T s (use _) h2) fun f2 g2 => ?_
    refine spec_bind (secret_push _ _ _ (by scalar_tac)) fun u' h' => spec.ret ⟨u', _, rfl, h', Elt.make ?_ ?_ ?_⟩
    all_goals simp only [rowsAt, LinearEquiv.apply_symm_apply]; assumption
  · simp only [mac.Placed.keep_loop0.body, e, bind_tc_ok]; rfl
  refine spec_bind (index_loop _ (fun t (z : alloc.vec.Vec U64 × alloc.vec.Vec moulin_core.field.F3 × alloc.vec.Vec U64) =>
      Upto Word t z.1.val (flat (rowsAt V R n w ρ).mask) ∧ Upto Elt t z.2.1.val (flat (rowsAt V R n w ρ).mac) ∧
      Upto Word t z.2.2.val (flat (rowsAt V R n w ρ).tie))
    (fun z => Upto Word (n * w) z.1.val (flat (rowsAt V R n w ρ).mask) ∧ Upto Elt (n * w) z.2.1.val (flat (rowsAt V R n w ρ).mac) ∧
      Upto Word (n * w) z.2.2.val (flat (rowsAt V R n w ρ).tie)) _ _ _ (by simp) ⟨.nil, .nil, .nil⟩ ?_ ?_) ?_
  · rintro t it it' ⟨u0, u1, u2⟩ ht e ⟨b0, b1, b2⟩
    rw [hc] at ht
    have pos : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at ht
    have l0 := b0.1; have l1 := b1.1; have l2 := b2.1
    dsimp only at b0 b1 b2 l0 l1 l2
    simp only [mac.Placed.keep_loop1.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    step as ⟨i, hi⟩
    rw [wide] at hr hi
    have r_lt : r.val < n := hr ▸ (Nat.div_lt_iff_lt_mul pos).2 ht
    have i_lt : i.val < w := hi ▸ Nat.mod_lt _ pos
    have at' {α : Type} (f : Fin n → Fin w → α) : flat f ⟨t, ht⟩ = f ⟨r, r_lt⟩ ⟨i, i_lt⟩ :=
      flat_eq f ht _ _ (by simp only [hr, hi]; exact (Nat.div_add_mod' _ _).symm)
    refine spec_bind (mask_spec T.valid a.toSited r_lt i_lt) fun x hx => spec_bind (share_name T s (a.mask_uses r_lt _) hx) fun f hf => ?_
    refine spec_bind (secret_push _ _ _ (by omega)) fun v0 e0 => ?_
    refine spec_bind (mac_value T s a hp done r_lt i_lt (by decide)) fun f0 g0 => ?_
    refine spec_bind (mac_value T s a hp done r_lt i_lt (by decide)) fun f1 g1 => ?_
    refine spec_bind (mac_value T s a hp done r_lt i_lt (by decide)) fun f2 g2 => ?_
    refine spec_bind (secret_push _ _ _ (by omega)) fun v1 e1 => ?_
    refine spec_bind (tie_value T s a hp done r_lt i_lt) fun f4 g4 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 e2 => spec.ret ⟨(v0, v1, v2), rfl, ?_, ?_, ?_⟩
    · exact e0 ▸ b0.push ht (by rw [at']; exact hf)
    · refine e1 ▸ b1.push ht ?_
      rw [at']
      refine Elt.make ?_ ?_ ?_
      all_goals simp only [rowsAt, LinearEquiv.apply_symm_apply]; assumption
    · exact e2 ▸ b2.push ht (by rw [at']; exact g4)
  · rintro it it' ⟨u0, u1, u2⟩ e b
    simp only [mac.Placed.keep_loop1.body, e, bind_tc_ok]
    rw [hc] at b
    exact spec.ret ⟨_, rfl, b⟩
  rintro ⟨u0, u1, u2⟩ ⟨b0, b1, b2⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (one_spec s.good.toFormed) fun x hx => spec_bind (share_base s.good hx.le) fun f hf => spec.ret
    ⟨wide, ?_, b2.below, hk.elts, b0.below, b1.elts⟩
  rw [hx, s.oneAt, hl] at hf
  rw [show f.val = _ from hf]
  cases least
  · simp
  · exact ZMod.val_one _
omit a hp done
/-- The key of the tag row times the value that mask i carries. -/
def keyed (V : View) (l : Fin 3) (i : ℕ) : Lin := V.tie (maskAt .tag i) • alpha .tag l + V.rowProd .tag l (.ofNat _ i)
theorem fps_snoc {u u' : List U64} {t : ℕ} {x : ℕ → Fp} {y : U64} (b : Fps u t x) (e : u' = u ++ [y]) (hy : Word y (x t)) :
    Fps u' (t + 1) x := by
  refine ⟨by simp [e, b.1], fun i hi => ?_⟩
  by_cases z : i = t
  · rw [e, z, ← b.1, show u.length = u.length + 0 from rfl, append_at _ _ (by simp), b.1]; exact hy
  · rw [e, prefix_get (List.prefix_append _ _) (by rw [b.1]; omega)]; exact b.2 i (by omega)
theorem times_key_spec (a : Carried V S 1 2946 (fun _ => .tag) ls) (hp : ls <+: plan V)
    (done : Settled V 1 (fun _ => .tag) (ls.take h)) (hl : l.val < 3) (hc : c + 14736 < 2 ^ 31) :
    S.times_key p l ⦃ y => Go V R p y.2 ls [] h c 14736 ∧ Means V R y.2 y.1 2946 (keyed V ⟨l, hl⟩) ∧ Rdys y.2 y.1 ⦄ := by
  have wide := a.masks
  have z : (0#usize).val < 1 := by decide
  unfold mac.Placed.times_key mac.Placed.times_key_loop
  refine spec_bind (index_loop _ (fun t (u : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U64 × alloc.vec.Vec U64) =>
      nats u.1.val = (List.range t).map (fun i => prodAt V.k (.row .tag ⟨l, hl⟩ (.ofNat _ i))) ∧
      nats u.2.1.val = (List.range t).map (fun i => V.k.address (.mask (maskAt .tag i))) ∧
      Fps u.2.2.1.val t (linkOf V .tag ⟨l, hl⟩) ∧ Fps u.2.2.2.val t fun i => V.tie (maskAt .tag i))
    (fun u => nats u.1.val = (List.range 2946).map (fun i => prodAt V.k (.row .tag ⟨l, hl⟩ (.ofNat _ i))) ∧
      nats u.2.1.val = (List.range 2946).map (fun i => V.k.address (.mask (maskAt .tag i))) ∧
      Fps u.2.2.1.val 2946 (linkOf V .tag ⟨l, hl⟩) ∧ Fps u.2.2.2.val 2946 fun i => V.tie (maskAt .tag i)) _ _ _ (by simp)
    ⟨rfl, rfl, ⟨rfl, nofun⟩, rfl, nofun⟩ ?_ ?_) ?_
  · rintro t it it' ⟨u0, u1, u2, u3⟩ ht e ⟨b0, b1, b2, b3⟩
    rw [wide] at ht
    have l0 := nats_len b0; have l1 := nats_len b1; have l2 := b2.1; have l3 := b3.1
    dsimp only at l0 l1 l2 l3
    simp only [mac.Placed.times_key_loop.body, e, bind_tc_ok]
    refine spec_bind (held_value T s a z ht hl) fun x0 h0 => spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v0 e0 => ?_
    refine spec_bind (mask_spec T.valid a.toSited z ht) fun x1 h1 =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v1 e1 => ?_
    refine spec_bind (link_value T s a hp done z ht hl) fun x2 h2 =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v2 e2 => ?_
    refine spec_bind (tie_value T s a hp done z ht) fun x3 h3 => spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v3 e3 => ?_
    exact spec.ret ⟨(v0, v1, v2, v3), rfl, nats_snoc b0 e0 h0.1, nats_snoc b1 e1 h1, fps_snoc T s b2 e2 h2, fps_snoc T s b3 e3 h3⟩
  · rintro it it' ⟨u0, u1, u2, u3⟩ e b
    simp only [mac.Placed.times_key_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, wide ▸ b⟩
  rintro ⟨u0, u1, u2, u3⟩ ⟨b0, b1, b2, b3⟩
  have use (i) (hi : i < 2946) := a.row_uses Nat.one_pos hi ⟨l, hl⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (store_spec s.good (s := u2.deref) (by simpa using b2) (s.room (by omega))) ?_
  rintro ⟨k1, p1⟩ ⟨q1, h1⟩
  have g1 := s.quiet q1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (store_spec q1.good (s := u3.deref) (by simpa using b3) (g1.st0.room (by omega))) ?_
  rintro ⟨k2, p2⟩ ⟨q2, h2⟩
  have g2 := g1.first0 (g1.st0.quiet q2)
  simp only [Std.uncurry_apply_pair]
  have low (i) (hi : i < 2946) : prodAt V.k (.row .tag ⟨l, hl⟩ (.ofNat _ i)) ≤ oneOf V.k := (T.joins (use i hi)).2.2.le
  refine spec_bind (list_at q2.good (l := u0.deref) (by simpa using nats_len b0) (fun i hi => by simpa using nats_get b0 hi)
    (fun i hi => (q2.good.toFormed.den_base (g2.st0.oneAt ▸ low i hi)).2.2) (g2.st0.room (by omega))) ?_
  rintro ⟨w1, p3⟩ ⟨q3, a3⟩
  have g3 := g2.first0 (g2.st0.quiet q3.quiet)
  have m3 := At.base (R := R) q3.good.toFormed a3 fun i hi => g3.st0.oneAt ▸ low i hi
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (list_names T.valid q3.good g3.st0.oneAt b1 (fun i _ => a.mask_uses Nat.one_pos i) (g3.st0.room (by omega))) ?_
  rintro ⟨w2, p4⟩ ⟨q4, n4⟩
  have g4 := g3.first0 (g3.st0.quiet q4.quiet)
  have m4 := n4.means T g4.st0
  have ku : (Name.mask (.key .tag RowId.tag.first ⟨l, hl⟩)).Uses V.k := ⟨trivial, by show V.k.c * 0 < 2946; omega⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (factor_one R p4 0 2946) fun f hf => ?_
  refine spec_bind (factor_stored R 0 fp_one (h1.mono ((q2.toLater.trans q3.later).trans q4.later))) fun f1 hf1 => ?_
  refine spec_bind (key_spec T.valid a.toSited z hl) fun x hx => ?_
  have xb := q4.good.toFormed.den_base (w := x.val) (by
    have := address_below T.valid ku; rw [g4.st0.oneAt, oneOf, hx]; omega)
  refine spec_bind (repeat_spec q4.good.toFormed xb.2.2 (by omega)) fun w3 a5 => ?_
  refine spec_bind (factor_stored R 0 fp_one (h2.mono (q3.later.trans q4.later))) fun f2 hf2 => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (m_lanes g4.st0 (m := 3) (n := 2946) (top := 0) rfl (by omega)
    (F := fun j i => if j = 0 then 1 else if j = 1 then 1 * linkOf V .tag ⟨l, hl⟩ i else 1 * V.tie (maskAt .tag i))
    (Z := fun j i => if j = 0 then prod (.row .tag ⟨l, hl⟩ (.ofNat _ i)) else if j = 1 then MoulinUnaided.Layout.cell (maskAt .tag i)
      else alpha .tag ⟨l, hl⟩) (Nat.zero_le _) (fun j hj => ?_) (by omega)) fun y hy => ⟨g4.first0 hy.1, hy.2.1.ext fun i _ => ?_,
        hy.2.2 (Nat.zero_le _) fun j hj => ?_⟩
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact ⟨(m3.1.mono q4.later).congr fun i hi => (ev_prod (use i hi)).symm, hf.1⟩
    · exact ⟨m4.1, hf1⟩
    · exact ⟨(wide ▸ a5).has fun _ _ => by rw [xb.1, hx]; exact (ev_cell ku).symm, hf2⟩
  · simp only [sum_range_succ, sum_range_zero, keyed, View.rowProd, linkOf]
    simp only [if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_smul, one_mul, zero_add, maskAt]
    abel
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact m3.2.mono m3.1.valid q4.later
    · exact m4.2
    · exact show Rdys p4 w3 from fun i hi => by rw [show wireAt p4 w3 i = _ from a5.wire i (a5.len ▸ hi)]; exact xb.2.1
omit T s in
theorem vals_pow (l a j : Fin 3) : Moulin.coords (Moulin.Proof.Y ^ (l.val + a.val)) j =
    if a.val = (j.val + 3 - l.val) % 3 then (if l.val > j.val then 7 else 1) else 0 := by
  have low (e : Fin 3) : Moulin.coords (Moulin.Proof.Y ^ e.val) = Pi.single e 1 := by
    rw [← LinearEquiv.eq_symm_apply, Moulin.Proof.elem_eq, sum_eq_single e (fun b _ n => by simp [n]) (by simp)]; simp
  have cube : Moulin.Proof.Y ^ 3 = (7 : Moulin.Fp) • (1 : Moulin.F) := by
    have := AdjoinRoot.eval₂_root (Polynomial.X ^ 3 - Polynomial.C (7 : Moulin.Fp))
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at this
    rw [this, Algebra.smul_def, mul_one]; rfl
  by_cases b : l.val + a.val < 3
  · rw [low ⟨_, b⟩, Pi.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · rw [show l.val + a.val = 3 + (l.val + a.val - 3) by omega, pow_add, cube, smul_mul_assoc, one_mul, map_smul,
      low ⟨_, by omega⟩, Pi.smul_apply, Pi.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp
omit T s in
theorem tags_eq {b : ℕ} (hb : b < 982) (j : Fin 3) : V.tags (.ofNat _ b) j =
    ∑ l : Fin 3, (if l.val > j.val then 7 else 1 : Fp) • keyed V l ((j.val + 3 - l.val) % 3 + 3 * b) := by
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single (⟨(j.val + 3 - l.val) % 3, by omega⟩ : Fin 3) (fun a _ n => by
    rw [vals_pow, if_neg fun e => n (Fin.ext e), zero_smul]) (by simp), vals_pow, if_pos rfl, keyed, maskAt,
    Ord.ofNat_eq (a := (j.val + 3 - l.val) % 3 + 3 * b) (n := RowId.tag.size)
      ⟨3 * (Fin.ofNat 982 b).val + (j.val + 3 - l.val) % 3, by have := (Fin.ofNat 982 b).2; show _ < 2946; omega⟩
      (by show _ % 2946 = 3 * (b % 982) + _; omega)]
omit T s in
theorem key_rows_val : placement.KEY_ROWS ⦃ r => r.val = 982 ⦄ := by
  unfold placement.KEY_ROWS placement.KEY_VECTOR
  step*
theorem m_stride {u : program.Wires} (hu : Means V R p u n X) (rdy : Rdys p u) {first step count : Usize} (hn : count.val = m)
    (hi : ∀ i < m, first.val + step.val * i < n) (hc : c + (m + 1) < 2 ^ 31) :
    p.stride u first step count ⦃ y => Go V R p y.2 ls [] h c (m + 1) ∧
      Means V R y.2 y.1 m (fun i => X (first.val + step.val * i)) ∧ Rdys y.2 y.1 ⦄ := by
  subst hn
  refine spec_mono (stride_spec s.good hu.valid (fun pos => hu.len ▸ hi _ (by omega)) (s.room hc)) fun y ⟨q, b⟩ =>
    ⟨s.quiet q, b.has fun i lt => ?_, fun i lt => ?_⟩
  · rw [q.toLater.den _ (hu.valid.below _ (hu.len ▸ hi i lt)), hu.den _ (hi i lt)]
  · have lt := b.len ▸ lt
    rw [b.wire i lt]
    exact q.toLater.rdy _ (hu.valid.below _ (hu.len ▸ hi i lt)) (rdy _ (hu.len ▸ hi i lt))
theorem key_macs_spec (a : Carried V S 1 2946 (fun _ => .tag) ls) (hp : ls <+: plan V)
    (done : Settled V 1 (fun _ => .tag) (ls.take h)) (hc : c + 2 ^ 16 < 2 ^ 31) :
    load.key_macs p S ⦃ y => Go V R p y.2 ls [] h c (2 ^ 16) ∧ ∀ j : Fin 3,
      Means V R y.2 y.1.val[j]! 982 (fun b => V.tags (.ofNat _ b) j) ∧ Rdys y.2 y.1.val[j]! ⦄ := by
  have keys := keys_val
  unfold load.key_macs load.key_macs_loop0
  refine spec_bind (times_key_spec T s a hp done (by decide) (by omega)) ?_
  rintro ⟨w0, p0⟩ ⟨g0, m0, r0⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (times_key_spec T g0.st0 a hp done (by decide) (by omega)) ?_
  rintro ⟨w1, p1⟩ ⟨g1, m1, r1⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (times_key_spec T g1.st0 a hp done (by decide) (by omega)) ?_
  rintro ⟨w2, p2⟩ ⟨g2, m2, r2⟩
  simp only [Std.uncurry_apply_pair]
  have g := (g0.first0 g1).first0 (by simpa only [Nat.add_assoc] using g2)
  have each (l : Fin 3) : Means V R p2 (Array.make 3#usize [w0, w1, w2]).val[l.val]! 2946 (keyed V l) ∧
      Rdys p2 (Array.make 3#usize [w0, w1, w2]).val[l.val]! := by
    have l01 := g1.later.trans g2.later
    fin_cases l
    exacts [⟨m0.mono l01, r0.mono m0.valid l01⟩, ⟨m1.mono g2.later, r1.mono m1.valid g2.later⟩, ⟨m2, r2⟩]
  generalize Array.make 3#usize [w0, w1, w2] = K at each
  refine index_loop _ (fun t (z : program.Program × Array program.Wires 3#usize) => Later R p2 z.1 ∧
      Go V R p z.1 ls [] h c (44208 + 3935 * t) ∧ ∀ j : Fin 3, j.val < t →
      Means V R z.1 z.2.val[j]! 982 (fun b => V.tags (.ofNat _ b) j) ∧ Rdys z.1 z.2.val[j]!) _ _ _ _ (by simp)
    ⟨.refl _ _, g, nofun⟩ ?_ ?_
  · rintro t it it' ⟨q, out⟩ ht e ⟨l2, gq, got⟩
    rw [keys] at ht
    dsimp only at l2 gq got
    simp only [load.key_macs_loop0.body, e, bind_tc_ok]
    unfold load.key_macs_loop0_loop0
    have fits : c + (44208 + 3935 * t.val + 983 * 3) + (3 + 982 + 1) < 2 ^ 31 :=
      lt_of_le_of_lt (by clear hc; omega) hc
    let I (j : ℕ) (z : program.Program × alloc.vec.Vec program.Input) := Later R q z.1 ∧
      Go V R p z.1 ls [] h c (44208 + 3935 * t.val + 983 * j) ∧ z.2.val.length = j ∧ ∀ l < j,
        (Means V R z.1 z.2.val[l]!.wires 982 (fun b => keyed V (.ofNat _ l) ((t.val + 3 - l) % 3 + 3 * b)) ∧
          Scales R z.1 z.2.val[l]!.factor 0 982 fun _ => if l > t.val then 7 else 1) ∧ Rdys z.1 z.2.val[l]!.wires
    refine spec_bind (index_loop _ I (I 3) _ _ _ (by simp) ⟨.refl _ _, gq, rfl, nofun⟩ ?_ ?_) ?_
    · rintro j jt jt' ⟨q1, u⟩ hj e' ⟨l3, g3, len, held⟩
      rw [keys] at hj
      dsimp only at l3 g3 len held
      simp only [load.key_macs_loop0_loop0.body, e', bind_tc_ok]
      step as ⟨x, hx⟩
      rw [← getElem!_pos K.val _ (by simpa using hj)] at hx
      step as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      have h2 : i2.val = (t.val + 3 - j.val) % 3 := by rw [h2, h1, hi, keys]
      refine spec_bind key_rows_val fun i3 h3 => ?_
      obtain ⟨k1, k2⟩ := each ⟨j, hj⟩
      have l4 := l2.trans l3
      refine spec_bind (m_stride T g3.st0 (hx ▸ k1.mono l4) (hx ▸ k2.mono k1.valid l4) h3 (fun b hb => by rw [keys]; omega)
        (by omega)) ?_
      rintro ⟨y, q2⟩ ⟨g4, y1, y2⟩
      have tail (f : U64) (hf : Word f (if j.val > t.val then 7 else 1 : Fp)) : (do
          let f1 ← program.Factor.number f
          let u1 ← alloc.vec.Vec.push u ({ wires := y, factor := f1 } : program.Input)
          ok (ControlFlow.cont (jt', q2, u1) : ControlFlow _ (program.Program × alloc.vec.Vec program.Input))) ⦃ r =>
            ∃ s', r = .cont (jt', s') ∧ I (j.val + 1) s' ⦄ := by
        refine spec_bind (factor_number R q2 0 982 hf) fun f1 h1 => ?_
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun u1 hu => spec.ret ⟨(q2, u1), rfl, l3.trans g4.later,
          by simpa only [Nat.mul_succ, Nat.add_assoc] using g3.first0 g4, by simp [hu, len], fun l hl => ?_⟩
        dsimp only
        by_cases z : l = j.val
        · rw [hu, z, ← len, show u.val.length = u.val.length + 0 from rfl, append_at _ _ (by simp), len]
          exact ⟨⟨y1.ext fun b _ => by rw [h2, keys, Ord.ofNat_eq ⟨j, hj⟩ (by dsimp only; omega)]; rfl, h1⟩, y2⟩
        · rw [hu, prefix_get (List.prefix_append _ _) (by omega)]
          obtain ⟨⟨o1, o2⟩, o3⟩ := held l (by omega)
          exact ⟨⟨o1.mono g4.later, o2.mono g4.later le_rfl⟩, o3.mono o1.valid g4.later⟩
      simp only [Std.uncurry_apply_pair]
      split
      · rename_i b
        exact spec_bind (fp_from_i64 _) fun f hf => tail f (hf.congr (by rw [if_pos (show j.val > t.val from b)]; rfl))
      · rename_i b
        exact spec_bind (fp_from_i64 _) fun f hf => tail f (hf.congr (by rw [if_neg (show ¬ j.val > t.val from b)]; rfl))
    · rintro jt jt' ⟨q1, u⟩ e' b
      simp only [load.key_macs_loop0_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨_, rfl, keys ▸ b⟩
    rintro ⟨q1, u⟩ ⟨l3, g3, len, held⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (m_lanes g3.st0 (inputs := u.deref) (m := 3) (n := 982) (top := 0) (by simpa using len) (by omega) (Nat.zero_le _)
      (F := fun l _ => if l > t.val then 7 else 1) (Z := fun l b => keyed V (.ofNat _ l) ((t.val + 3 - l) % 3 + 3 * b))
      (fun l hl => by rw [deref_val]; exact (held l hl).1) fits) ?_
    rintro ⟨y, q2⟩ ⟨g4, y1, y2⟩
    simp only [Std.uncurry_apply_pair]
    step as ⟨out', ho⟩
    have l5 := l3.trans g4.later
    refine ⟨(q2, out'), rfl, l2.trans l5, (g3.first0 g4).weaken (by omega), fun j hj => ?_⟩
    have e : out'.val = out.val.set t.val y := by simp [ho]
    dsimp only
    simp only [Fin.getElem!_fin]
    rw [e, get_set]
    split
    · rename_i b
      refine ⟨y1.ext fun i hi => ?_, y2 (Nat.zero_le _) fun l hl => by rw [deref_val]; exact (held l hl).2⟩
      rw [tags_eq hi, ← b.1, Finset.sum_range]
      exact sum_congr rfl fun l _ => by rw [Ord.ofNat_val]
    · rename_i b
      obtain ⟨o1, o2⟩ := got j (by have : t.val < out.val.length := by simpa using ht
                                   omega)
      exact ⟨o1.mono l5, o2.mono o1.valid l5⟩
  · rintro it it' ⟨q, out⟩ e ⟨-, gq, got⟩
    simp only [load.key_macs_loop0.body, e, bind_tc_ok]
    rw [keys] at gq got
    exact spec.ret ⟨_, rfl, gq.weaken (by omega), fun j => got j j.2⟩
end Refine.MoulinUnaided.Prog
