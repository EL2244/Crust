import Refine.RimeEarned.Proof.Steer.Score
/-! # The search for an offset -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

namespace Steer
theorem nats_iff {ty} {n} {l : List (UScalar ty)} {f} : NatsAre n l f ↔ l.length = n ∧ ∀ j < n, (l[j]!).val = f j := by
  unfold NatsAre nats
  refine ⟨fun h => ?_, fun ⟨hl, h⟩ => List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_⟩
  · have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun p hp => ?_⟩
    have := congrArg (·[p]?) h
    simpa [hp, hl, getElem!_pos l p (hl ▸ hp)] using this
  · have hj : j < l.length := by simpa using h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← h j (hl ▸ hj), getElem!_pos l j hj]
/-- A place of the layout is the phase of the product with X^e. -/
theorem Laid.rot {v : List U16} {a : Poly} (h : Laid v a.val) (ha : Red a) {e i : ℕ} (he : e < 512) (hi : i < 256) :
    (v[512 - e + i]!).val = RimeCapped.Group.phase (RimeCapped.Group.rot (rq a) e i).val := by
  have hq : q = 8380417 := rfl
  have at' (k : ℕ) (hk : k < 256) : (rq a)[k]! = ((a.val[k]!).val : Fq) := by rw [getElem!_pos (rq a) k hk, rq, Vector.getElem_ofFn]
  have val (k : ℕ) (hk : k < 256) : (((a.val[k]!).val : ℕ) : Fq).val = (a.val[k]!).val := ZMod.val_cast_of_lt (ha k hk)
  rw [h.2 _ (by omega), RimeCapped.Group.rot]
  split_ifs with c d d
  · omega
  · rw [at' _ (by omega), ZMod.neg_val', val _ (by omega), show (i + 512 - e) % 512 - 256 = (512 - e + i) % 256 by omega]
  · rw [at' _ d, val _ d, show (i + 512 - e) % 512 = (512 - e + i) % 256 by omega]
  · omega
/-- The phase of a sum before any offset. -/
def first' (ρ : Row) (base : List ℕ) (p : ℕ) : ℕ := (base[p]! % ρ.L * 65536 + ρ.L / 2) / ρ.L
/-- The image of centre b, and the screen on an index. -/
def centreImage (g : Group) (F : File) (base : List ℕ) (b : ℕ) : ℕ → ℕ := F.image g (RimeCappedLevers.File.lift (F.centred g b base) b)
def Screened (g : Group) (F : File) (base : List ℕ) (e : ℕ) : Prop :=
  ∀ r ∈ Icc 1 (g.ρ.k - 1), ∑ p ∈ Ico 256 (256 * (r + 1)), g.rough F base e p ≤ g.screen r
theorem image_at {v : List U32} {O} (h : IsImage ρ v O) {p} (hp : p < ρ.nP) : v.length = ρ.nP ∧ (v[p]!).val = O p ∧ O p < q :=
  ⟨(nats_iff.1 h.1).1, (nats_iff.1 h.1).2 p hp, h.2 p hp⟩
theorem phases_sum (hρ : ρ.Sizes) (st : Slice U16) (hs : st.val.length = ρ.nP - 256) (o : Slice U32) {O} (ho : IsImage ρ o.val O) (n : Usize)
    (hn : n.val = ρ.nP - 256) (v : alloc.vec.Vec U16) (hv : v.val.length = ρ.nP - 256) : steer.Steering.screen_loop0 ⟨0#usize, n⟩ st o v
      ⦃ r => r.val.length = ρ.nP - 256 ∧ ∀ p < ρ.nP - 256, (r.val[p]!).val = ((st.val[p]!).val + RimeCapped.Group.phase (O (256 + p))) % 65536 ⦄ := by
  have zP := hρ.nP
  have big := usize_big
  unfold steer.Steering.screen_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U16) => y.val.length = ρ.nP - 256 ∧ ∀ p < k, (y.val[p]!).val =
    ((st.val[p]!).val + RimeCapped.Group.phase (O (256 + p))) % 65536) _ _ _ _ (by simp) ⟨hv, nofun⟩ ?_ ?_
  · rintro p it it' y hp ee ⟨h1, h2⟩
    have hp : p.val < ρ.nP - 256 := hn ▸ hp
    obtain ⟨lo, eo, ro⟩ := image_at ho (p := 256 + p.val) (by omega)
    simp only [steer.Steering.screen_loop0.body, ee, bind_tc_ok, lift]
    refine spec_bind (Basics.slice_index st p (by omega)) fun i a0 => ?_
    step as ⟨i1, e1⟩
    refine spec_bind (Basics.slice_index o i1 (by omega)) fun i2 a2 => ?_
    rw [e1] at a2
    step with phase_spec i2 (by rw [a2, eo]; exact ro) as ⟨i3, e3⟩
    step as ⟨old, back, eo', eb⟩
    refine ⟨_, rfl, by simp [eb, h1], fun j hj => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split_ifs with c
    · rw [c, core.num.U16.wrapping_add_val_eq, s16, a0, e3, a2, eo]
    · exact h2 j (by omega)
  · rintro it it' y ee ⟨h1, h2⟩
    simp only [steer.Steering.screen_loop0.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, hn ▸ h2⟩
theorem row_of {v : List Poly} {n : ℕ} {P : Vector Rq n} (h : vq v n = P) {r : ℕ} (hr : r < n) : rq v[r]! = P[r]! := by
  rw [← h, getElem!_pos (vq v n) r hr]; simp [vq]
theorem screen_spec (h : IsRow x g.ρ) {F s} (S : IsSteering g.ρ (imageOf g F) s) {base} (st : Slice U16) (hs : st.val.length = g.ρ.nP - 256)
    (hb : ∀ p < g.ρ.nP - 256, (st.val[p]!).val = first' g.ρ base (256 + p)) {b} (o : Slice U32)
    (ho : IsImage g.ρ o.val (centreImage g F base b)) :
    steer.Steering.screen s x st o ⦃ r => nats r.val = (List.range 512).filter fun e => Screened g F base (512 * b + e) ⦄ := by
  have zk := h.sizes.k
  have zP := h.sizes.nP
  unfold steer.Steering.screen
  step as ⟨z, ez, lz⟩
  step with phases_sum h.sizes st hs o ho st.len hs z (lz.trans hs) as ⟨u, lu, eu⟩
  unfold steer.Steering.screen_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec Usize) => nats y.val = (List.range k).filter fun e => Screened g F base (512 * b + e)) _ _ _ _
    (by simp) (by simp [nats]) ?_ ?_
  · intro e0 it it' y h0 ee h1
    have h0 : e0.val < 512 := h0
    simp only [steer.Steering.screen_loop1.body, ee, bind_tc_ok]
    step with passes_spec h S u.deref (by simpa using lu) e0 h0 as ⟨c, eb⟩
    have same : (c = true ↔ Screened g F base (512 * b + e0.val)) := by
      rw [eb, Screened]
      refine forall₂_congr fun r hr => ?_
      rw [screen_eq, Finset.sum_Ico_eq_sum_range, show 256 * (r + 1) - 256 = 256 * r by omega]
      refine iff_of_eq (congrArg (· ≤ _) (Finset.sum_congr rfl fun p hp => ?_))
      have hr := Finset.mem_Icc.1 hr
      have hp : p < g.ρ.nP - 256 := by have := Finset.mem_range.1 hp; omega
      have p5 : p / 256 < g.ρ.k - 1 := by omega
      have r0 := (S.first.2 _ p5).rot (S.image.2.1.2 _ (by omega)) h0 (Nat.mod_lt p (by norm_num))
      rw [turned, deref_val, eu p hp, hb p hp, r0, row_of S.image.2.2 (by omega), ← spot_mod, Nat.mod_add_mod, spot_mod,
        Group.rough, show (512 * b + e0.val) / 512 = b by omega, show (512 * b + e0.val) % 512 = e0.val by omega,
        show (256 + p) / 256 = p / 256 + 1 by omega, show (256 + p) % 256 = p % 256 by omega]
      rfl
    have ly : y.val.length ≤ 512 := by
      have := congrArg List.length h1
      have l2 := List.length_filter_le (fun e => decide (Screened g F base (512 * b + e))) (List.range e0.val)
      simp only [nats_length, List.length_range] at this l2; omega
    have big := usize_big
    rw [List.range_succ, List.filter_append, ← h1]
    split <;> rename_i d
    · step as ⟨y', ey⟩
      exact ⟨_, rfl, by rw [ey, nats_append, List.filter_cons_of_pos (by simpa using same.1 d)]; simp [nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa using fun a => d (same.2 a))]; simp⟩
  · intro it it' y ee h1
    simp only [steer.Steering.screen_loop1.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem start_spec (h : IsRow x ρ) (base : Slice U16) (hb : base.val.length = ρ.nP) (n : Usize) (hn : n.val = ρ.nP)
    (v : alloc.vec.Vec U16) (hv : v.val = []) : steer.Steering.steer_loop0 ⟨256#usize, n⟩ base x.l v ⦃ r => r.val.length = ρ.nP - 256 ∧
      ∀ p < ρ.nP - 256, (r.val[p]!).val = first' ρ (nats base.val) (256 + p) ⦄ := by
  have hL := (h.sizes).L
  have hl := h.l
  have zP := h.sizes.nP
  unfold steer.Steering.steer_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U16) => 256 + y.val.length = k ∧
    ∀ p < y.val.length, (y.val[p]!).val = first' ρ (nats base.val) (256 + p)) _ _ _ _ (by simp [hn]; omega) ⟨by simp [hv], by simp [hv]⟩ ?_ ?_
  · rintro p it it' y hp ee ⟨h1, h2⟩
    have big := usize_big
    simp only [steer.Steering.steer_loop0.body, ee, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    step as ⟨i2, e2⟩
    have r : i2.val < ρ.L := by rw [e2, hl]; exact Nat.mod_lt _ (by omega)
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨y', ey⟩
    have small : i6.val < 65536 := by
      rw [e6, hl, Nat.div_lt_iff_lt_mul (by omega)]; omega
    have a0 : (nats base.val)[p.val]! = i.val := by
      rw [getElem!_pos (nats base.val) _ (by simp; omega), ei]; simp [nats]
    refine ⟨_, rfl, by simp [ey]; omega, fun j hj => ?_⟩
    rw [ey, List.length_append, List.length_singleton] at hj
    rw [ey, push_get]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [if_pos c]; exact h2 j c
    · rw [if_neg (by omega), if_pos rfl, cast16' _ small, first', h1, a0, e6, e5, e3, e4, e2, from32, hl]
  · rintro it it' y ee ⟨h1, h2⟩
    simp only [steer.Steering.steer_loop0.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, fun p hp => h2 p (by omega)⟩
/-- The score reads the image on the scored rows alone. -/
theorem score_congr (g : Group) (base) {O O' : ℕ → ℕ} (h : ∀ p, 256 ≤ p → p < g.ρ.nP → O p = O' p) : g.score base O = g.score base O' :=
  sum_congr rfl fun p hp => by rw [mem_Ico] at hp; simp only [Group.gain, h p hp.1 hp.2]
theorem image_lt (F : File) (g : Group) (u p) : F.image g u p < q := by
  have : (0 : ℤ) < (q : ℕ) := by decide
  have := Int.emod_lt_of_pos (entries (g.A.times u) p - F.high p) this
  unfold File.image; omega
theorem exact_spec (h : IsRow x g.ρ) {F s} (S : IsSteering g.ρ (imageOf g F) s) (base : Slice U16) (hb : base.length = g.ρ.nP) {b} (hb' : b < 128)
    (o : Slice U32) (ho : IsImage g.ρ o.val (centreImage g F (nats base.val) b)) (e : Usize) (he : e.val < 512) : steer.Steering.exact s x base o e
      ⦃ r => r.val = g.score (nats base.val) (F.off g (512 * b + e.val) (nats base.val)).2 ⦄ := by
  let O := centreImage g F (nats base.val) b
  let O' := (F.off g (512 * b + e.val) (nats base.val)).2
  unfold steer.Steering.exact steer.Steering.exact_loop
  have zk := h.sizes.k
  have zP := h.sizes.nP
  step as ⟨v, ev⟩
  have en : v.len.val = g.ρ.nP := by
    have : v.val = o.val := by rw [ev]; rfl
    exact (congrArg List.length this).trans (nats_iff.1 ho.1).1
  generalize v.len = n at en
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U32) => 256 ≤ k ∧ IsImage g.ρ y.val fun p => if 256 ≤ p ∧ p < k then O' p else O p)
    (fun y => IsImage g.ρ y.val fun p => if 256 ≤ p ∧ p < g.ρ.nP then O' p else O p) _ _ _ (by simp [en]; omega) ⟨le_rfl, ?_⟩ ?_ ?_)
    fun y hy => ?_
  · rw [show v.val = o.val by rw [ev]; rfl, show (fun p => if 256 ≤ p ∧ p < (256#usize).val then O' p else O p) = O from
      funext fun p => if_neg (by simp)]
    exact ho
  · rintro p it it' y hp ee ⟨h0, h1⟩
    have hp : p.val < g.ρ.nP := en ▸ hp
    obtain ⟨ly, ey, ry⟩ := image_at h1 hp
    rw [if_neg (by omega)] at ey ry
    simp only [steer.Steering.exact_loop.body, ee, bind_tc_ok]
    refine spec_bind (Basics.vec_index y p (by omega)) fun i a0 => ?_
    step as ⟨i1, e1⟩
    refine spec_bind (Basics.vec_index s.image i1 (by rw [S.image.1]; omega)) fun a ea => ?_
    step as ⟨i2, e2⟩
    rw [e1] at ea
    refine spec_bind (Files.turned_spec a (ea ▸ S.image.2.1.2 _ (by omega)) e i2 he (by omega)) fun i3 ⟨r3, e3⟩ => ?_
    refine spec_bind (Mldsa.add_spec i i3 (by rw [a0, ey]; exact ry) r3) fun i4 ⟨r4, e4⟩ => ?_
    step as ⟨old, back, eo', eb⟩
    have key : i4.val = O' p.val := by
      have := Images.off_image F g (by omega) (512 * b + e.val) (by omega) (nats base.val) hp
      rw [show (512 * b + e.val) / 512 = b by omega, show (512 * b + e.val) % 512 = e.val by omega] at this
      have z : (i4.val : Fq) = (O' p.val : ℕ) := by
        rw [e4, e3, a0, ey, ea, row_of S.image.2.2 (by omega), e2]; exact this.symm
      have := congrArg ZMod.val z
      rwa [ZMod.val_cast_of_lt r4, ZMod.val_cast_of_lt (show O' p.val < q from image_lt ..)] at this
    refine ⟨_, rfl, by omega, nats_iff.2 ⟨by simp [eb, ly], fun j hj => ?_⟩, fun j hj => ?_⟩
    · rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      split_ifs with c d d
      · rw [c, key]
      · omega
      · rw [(image_at h1 hj).2.1, if_pos (by omega)]
      · rw [(image_at h1 hj).2.1, if_neg (by omega)]
    · dsimp only; split <;> exact image_lt ..
  · rintro it it' y ee ⟨-, h1⟩
    simp only [steer.Steering.exact_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, en ▸ h1⟩
  refine spec_bind (gains_spec h base y.deref hb (by rw [deref_val]; exact hy)) fun w ew => ?_
  have lw : w.val.length = g.ρ.nP - 256 := (nats_iff.1 ew).1
  refine spec_mono (score_spec h w.deref (by simp [lw]; omega)) fun r hr => ?_
  rw [hr, deref_val, ew, score_eq h.1]
  exact score_congr g _ fun p a c => if_pos ⟨a, c⟩
/-- The first entry of least value among those of value at most S, with one more entry. -/
theorem best_next (f : ℕ → ℕ) (S : ℕ) (l : List ℕ) (e : ℕ) : let b := (l.filter (f · ≤ S)).argmin f
    ((l ++ [e]).filter (f · ≤ S)).argmin f = if f e < b.elim (S + 1) f then some e else b := by
  intro b
  have hb : ∀ c ∈ b, f c ≤ S := fun c hc => by simpa using (List.mem_filter.1 (List.argmin_mem hc)).2
  rw [List.filter_append]
  by_cases c : f e ≤ S
  · rw [List.filter_cons_of_pos (by simpa using c), List.filter_nil, List.argmin_concat]
    cases h : b with
    | none => simp only [b] at h; simp [h]; omega
    | some a => simp only [b] at h; simp [h]; congr
  · rw [List.filter_cons_of_neg (by simpa using c), List.filter_nil, List.append_nil, if_neg]
    cases h : b with
    | none => simp; omega
    | some a => have := hb a h; simp; omega
/-- y holds the first entry of least value among those of l with a value of at most S, or S + 1 if there is none. -/
def Leads (f : ℕ → ℕ) (S : ℕ) (l : List ℕ) (y : steer.Best) : Prop := let b := (l.filter (f · ≤ S)).argmin f
  y.score.val = b.elim (S + 1) f ∧ ∀ e ∈ b, y.index.val = e
theorem better_spec (h : IsGroup gx g) {f F} (hf : IsFile f F) (hk : F.k = g.ρ.k) {s} (S : IsSteering g.ρ (imageOf g F) s) (base : Slice U16)
    (hb : base.length = g.ρ.nP) (st : Slice U16) (hs : st.val.length = g.ρ.nP - 256)
    (hst : ∀ p < g.ρ.nP - 256, (st.val[p]!).val = first' g.ρ (nats base.val) (256 + p))
    (b : Usize) (hb' : b.val < 128) (y : steer.Best) {l}
    (hy : Leads (fun e => g.score (nats base.val) (F.off g e (nats base.val)).2) g.ρ.S0 l y) : steer.Steering.better s gx f base st b y
      ⦃ (Leads (fun e => g.score (nats base.val) (F.off g e (nats base.val)).2) g.ρ.S0
        (l ++ ((List.range 512).filter fun e => Screened g F (nats base.val) (512 * b.val + e)).map (512 * b.val + ·)) ·) ⦄ := by
  have zP := h.row.sizes.nP
  have big := usize_big
  unfold steer.Steering.better steer.Steering.better_loop
  refine spec_bind (Files.centre_for_spec h hf hk b hb' base (by omega)) fun a ha =>
    spec_bind (Files.image_spec h hf hk a ha b hb') fun o ho => ?_
  clear hk
  refine spec_bind (screen_spec h.row S st hs hst o.deref (by rw [deref_val]; exact ho)) fun left el => ?_
  rw [← el]
  have small (k : ℕ) (hk : k < left.val.length) : (left.val[k]).val < 512 := by
    have : (left.val[k]).val ∈ nats left.val := List.mem_map_of_mem (List.getElem_mem hk)
    rw [el] at this; exact List.mem_range.1 (List.mem_of_mem_filter this)
  generalize hF : (fun e => g.score (nats base.val) (F.off g e (nats base.val)).2) = sc at hy ⊢
  refine index_loop _ (fun k (z : steer.Best) => Leads sc g.ρ.S0 (l ++ ((nats left.val).take k).map (512 * b.val + ·)) z) _ _ _ _
    (by simp) (by simpa using hy) ?_ ?_
  · rintro k it it' z hk ee ⟨h1, h2⟩
    have hk : k.val < left.val.length := by simpa using hk
    simp only [steer.Steering.better_loop.body, ee, bind_tc_ok]
    step as ⟨e, ee'⟩
    have he : e.val < 512 := ee' ▸ small _ hk
    refine spec_bind (exact_spec h.row S base hb hb' o.deref (by rw [deref_val]; exact ho) e he) fun r hr => ?_
    replace hr : r.val = sc (512 * b.val + e.val) := by rw [hr, ← hF]
    have nx : l ++ ((nats left.val).take (k.val + 1)).map (512 * b.val + ·) =
        l ++ ((nats left.val).take k.val).map (512 * b.val + ·) ++ [512 * b.val + e.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), ee']; simp [nats]
    have bn := best_next sc g.ρ.S0 (l ++ ((nats left.val).take k.val).map (512 * b.val + ·)) (512 * b.val + e.val)
    dsimp only at bn
    rw [← h1, ← hr] at bn
    split <;> rename_i c
    · step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      simp only [lift, bind_tc_ok]
      have : (UScalar.cast .U16 i3).val = 512 * b.val + e.val := by
        rw [UScalar.cast_val_eq, e3, e1, e2, ← ee']; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      unfold Leads
      rw [nx, bn, if_pos (show r.val < z.score.val from c)]
      exact ⟨hr, fun e' he' => by cases he'; exact this⟩
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      unfold Leads
      rw [nx, bn, if_neg (show ¬ r.val < z.score.val from c)]
      exact ⟨h1, h2⟩
  · rintro it it' z ee hz
    simp only [steer.Steering.better_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hz⟩
theorem filter_next (P : ℕ → Prop) (b : ℕ) : (List.range (512 * (b + 1))).filter (P ·) =
    (List.range (512 * b)).filter (P ·) ++ ((List.range 512).filter fun e => P (512 * b + e)).map (512 * b + ·) := by
  rw [Nat.mul_succ, List.range_add, List.filter_append, List.filter_map]; rfl
end Steer
open Steer
theorem steering_returns (h : IsGroup gx g) {f F} (hf : IsFile f F) (_hk : F.k = g.ρ.k) : ∃ s, steer.Steering.new gx f = ok s :=
  let ⟨s, e, _⟩ := spec_imp_exists (Steer.new_spec h hf); ⟨s, e⟩
theorem steer_spec (h : IsGroup gx g) {f F} (hf : IsFile f F) (hk : F.k = g.ρ.k) {s} (hs : steer.Steering.new gx f = ok s) (base : Slice U16)
    (hb : base.length = g.ρ.nP) : steer.Steering.steer s gx f base ⦃ r => r.map (·.val) = g.steer F (nats base.val) ⦄ := by
  have S : IsSteering g.ρ (imageOf g F) s := by have := new_spec h hf; rwa [hs, spec_ok] at this
  obtain ⟨-, -, hS, -⟩ := rows_scores g.ρ h.row.1
  have s0 := h.row.s0
  unfold steer.Steering.steer
  refine spec_bind (row_places_spec h.row) fun i ei => ?_
  step as ⟨top, et⟩
  refine spec_bind (row_places_spec h.row) fun i1 e1 => ?_
  step with start_spec h.row base hb i1 e1 _ (with_capacity_val i) as ⟨st, ls, es⟩
  unfold steer.Steering.steer_loop1
  let sc (e : ℕ) := g.score (nats base.val) (F.off g e (nats base.val)).2
  refine spec_bind (index_loop _ (fun k (y : steer.Best) => Leads sc g.ρ.S0 ((List.range (512 * k)).filter (Screened g F (nats base.val) ·)) y)
    (Leads sc g.ρ.S0 ((List.range (512 * 128)).filter (Screened g F (nats base.val) ·))) _ _ _ (by simp) ⟨by simp [et, s0], by simp⟩ ?_ ?_) ?_
  · intro b it it' y hb' ee hy
    simp only [steer.Steering.steer_loop1.body, ee, bind_tc_ok]
    refine spec_bind (better_spec h hf hk S base hb st.deref (by simpa using ls) (by simpa using es) b hb' y hy) fun z hz => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rwa [filter_next]⟩
  · intro it it' y ee hy
    simp only [steer.Steering.steer_loop1.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  · rintro y ⟨h1, h2⟩
    have e : g.steer F (nats base.val) =
        (((List.range (512 * 128)).filter (Screened g F (nats base.val) ·)).filter (sc · ≤ g.ρ.S0)).argmin sc := by
      unfold Group.steer
      rw [show 512 * 128 = 65536 from rfl]
      generalize List.range 65536 = l
      rw [List.filter_filter]
      refine congrArg (List.argmin _) (List.filter_congr fun e _ => ?_)
      rw [Bool.and_comm, ← Bool.decide_and, decide_eq_decide]
      rfl
    rw [e]
    generalize hz : List.argmin sc _ = z at h1 h2
    cases z with
    | none => rw [if_neg (by rw [UScalar.le_equiv, h1, s0]; simp)]; exact (spec_ok _).2 rfl
    | some a =>
      have : sc a ≤ g.ρ.S0 := by simpa using (List.mem_filter.1 (List.argmin_mem hz)).2
      rw [if_pos (by rw [UScalar.le_equiv, h1, s0, Option.elim_some]; exact this)]
      exact (spec_ok _).2 (congrArg some (h2 a rfl))
end Refine.RimeEarned
