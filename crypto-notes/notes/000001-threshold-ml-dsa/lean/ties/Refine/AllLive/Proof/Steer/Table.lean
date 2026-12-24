import Refine.AllLive.Proof.Steer.Base
import Refine.Mldsa.Proof.Ntt
import Fips204.Statement.Model
/-! # steer.rs: the tables, the phases of W, the offset and the integer root -/
namespace AllLive.Tie.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel
open Rime (Phase phase turn co phases cells nearest times conj least shiftOf)
open Refine.Mldsa (Poly SignedPoly Red rq ri si centre1 norm1 intProduct AllUnder AllRed vq vi IsMatrix)

/-- The phase of a value in [0, q). -/
def ph (x : ℕ) : ZMod (2 ^ 16) := ((x * 2 ^ 16 + q / 2) / q : ℕ)
theorem phase_spec (x : U32) : all_live.steer.phase x ⦃ r => ((r.val : ℕ) : ZMod (2 ^ 16)) = ph x.val ⦄ := by
  have hx : (UScalar.cast .U64 x).val = x.val := by scalar_tac
  have hb : x.val < 2 ^ 32 := by scalar_tac
  unfold all_live.steer.phase
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a, ha⟩
  have ha' : a.val = 65536 := by rw [ha]; simp [U64.size, U64.numBits]
  clear ha
  refine spec_bind (U64.mul_spec (by rw [ha', hx, U64.max_eq]; omega)) fun b hb' => spec_bind steer_q fun u hu => ?_
  step as ⟨c, hc⟩
  rw [ha', hx] at hb'
  refine spec_bind (U64.add_spec (by rw [U64.max_eq]; omega)) fun d hd => spec_bind steer_q fun v hv => ?_
  step as ⟨f, hf⟩
  rw [UScalar.cast_val_eq]
  refine (ZMod.natCast_mod _ _).trans ?_
  rw [ph, hf, hd, hc, hb', hu, hv]; rfl
theorem co_spec (v : U16) : all_live.steer.co v ⦃ r => r.val = co (v.val : ℕ) ⦄ := by
  unfold all_live.steer.co
  step*
  have e : ((v.val : ZMod (2 ^ 16)) + 8).val = (v.val + 8) % 2 ^ 16 := by
    rw [← ZMod.val_natCast]; push_cast; rfl
  simp only [co, UScalar.cast_val_eq, *, Nat.shiftRight_eq_div_pow, core.num.U16.wrapping_add_val_eq]
  simp [U16.size, U16.numBits]
theorem phases_spec (p : Poly) :
    all_live.steer.phases p ⦃ r => ∀ k < 256, (((r.val[k]!).val : ℕ) : ZMod (2 ^ 16)) = ph (p.val[k]!).val ⦄ := by
  unfold all_live.steer.phases all_live.steer.phases_loop
  refine spec_mono (fill_loop _ (fun k (x : U16) => ((x.val : ℕ) : ZMod (2 ^ 16)) = ph (p.val[k]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' o _ hi e _ _
    unfold all_live.steer.phases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index p i hi) fun x hx => spec_bind (phase_spec x) fun y hy => ?_
    exact spec_bind (Array.update_spec o i y (by simpa using hi)) fun o1 h1 => (spec_ok _).2 ⟨y, by rw [hy, hx], by rw [h1]⟩
  · intro it it' o e
    unfold all_live.steer.phases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem column_row_spec (p : Poly) : all_live.steer.column_row p ⦃ r => ∀ k < 256, ∀ j < 3,
    (((r.val[256 * j + k]!).val : ℕ) : ZMod (2 ^ 16)) = if j = 1 then ph (p.val[k]!).val else -ph (p.val[k]!).val ⦄ := by
  have hneg : ∀ x : U16, (((core.num.U16.wrapping_sub 0#u16 x).val : ℕ) : ZMod (2 ^ 16)) = -((x.val : ℕ) : ZMod (2 ^ 16)) := fun x => by
    have hx : x.val ≤ 2 ^ 16 := by scalar_tac
    have : (core.num.U16.wrapping_sub 0#u16 x).val = (2 ^ 16 - x.val) % 2 ^ 16 := by
      simp [core.num.U16.wrapping_sub_val_eq, U16.size, U16.numBits]
    rw [this, ZMod.natCast_mod, Nat.cast_sub hx, ZMod.natCast_self, zero_sub]
  unfold all_live.steer.column_row all_live.steer.column_row_loop
  refine spec_bind (phases_spec p) fun a ha => ?_
  refine range_loop _ 256 (fun i (x : Array U16 768#usize) => ∀ k < i, ∀ j < 3,
    (((x.val[256 * j + k]!).val : ℕ) : ZMod (2 ^ 16)) = if j = 1 then ph (p.val[k]!).val else -ph (p.val[k]!).val) _ _ _ rfl (by simp)
    none_yet ?_ ?_
  · intro i it it' o hi e h3
    unfold all_live.steer.column_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (array_index a i hi) fun x hx => spec_bind (Array.update_spec o i _ (by scalar_tac)) fun o1 h1 => ?_
    refine spec_bind (array_index a i hi) fun y hy => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (Array.update_spec o1 i1 _ (by scalar_tac)) fun o2 h2 => spec_bind (array_index a i hi) fun z hz => ?_
    step as ⟨i2, hi2⟩
    refine spec_bind (Array.update_spec o2 i2 _ (by scalar_tac)) fun o3 h4 => (spec_ok _).2 ⟨_, rfl, fun m hm j hj => ?_⟩
    rw [h4, array_set _ _ (by scalar_tac), h2, array_set _ _ (by scalar_tac), h1, array_set _ _ (by scalar_tac)]
    by_cases c : m = i.val
    · subst c
      have := ha _ hi
      subst hx hy hz
      split_ifs <;> first | omega | exact this | rw [hneg, this]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h3 m (by omega) j hj
  · intro it o e h3
    unfold all_live.steer.column_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩
theorem coarse_row_spec (r : Array U16 768#usize) :
    all_live.steer.coarse_row r ⦃ o => ∀ i < 768, (o.val[i]!).val = co ((r.val[i]!).val : ℕ) ⦄ := by
  unfold all_live.steer.coarse_row all_live.steer.coarse_row_loop
  refine spec_mono (fill_loop _ (fun i (x : U8) => x.val = co ((r.val[i]!).val : ℕ)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' s _ hi e _ _
    unfold all_live.steer.coarse_row_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index r i hi) fun x hx => spec_bind (co_spec x) fun y hy => ?_
    exact spec_bind (Array.update_spec s i y (by simpa using hi)) fun o1 h1 => (spec_ok _).2 ⟨y, hx ▸ hy, by rw [h1]⟩
  · intro it it' s e
    unfold all_live.steer.coarse_row_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem fine_spec (x : I32) (h : -4096 ≤ x.val ∧ x.val < 4097) :
    all_live.steer.fine x ⦃ r => r.val = (x.val * 2 ^ 19 + q / 2) / q ∧ r.val.natAbs ≤ 257 ⦄ := by
  have h0 : (IScalar.cast .I64 x).val = x.val := by simp
  unfold all_live.steer.fine
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind steer_q fun u hu => ?_
  have h1 : (UScalar.hcast .I64 u).val = 8380417 := by
    rw [(spec_ok _).1 (UScalar.hcast_inBounds_spec .I64 u (by scalar_tac)), hu]; rfl
  step as ⟨a, ha⟩
  have h2 : ((IScalar.hcast .U64 a).val : ℤ) = x.val + 8380417 := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega)]; omega
  step as ⟨b, hb⟩
  have hb' : b.val = 524288 := by rw [hb]; simp [U64.size, U64.numBits]
  clear hb
  refine spec_bind (U64.mul_spec (by rw [hb', U64.max_eq]; omega)) fun c hc => spec_bind steer_q fun v hv => ?_
  rw [hb'] at hc
  step as ⟨d, hd⟩
  refine spec_bind (U64.add_spec (by rw [U64.max_eq]; omega)) fun e he => spec_bind steer_q fun w hw => ?_
  step as ⟨f, hf⟩
  rw [he, hd, hc, hv, hw] at hf
  have h3 : (UScalar.hcast .I64 f).val = f.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  step as ⟨g, hg⟩
  have hg' : g.val = 524288 := by rw [hg]; simp [I64.size, I64.numBits]; rfl
  clear hg
  step as ⟨k, hk⟩
  have h4 : (IScalar.cast .I16 k).val = k.val := by
    rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  rw [h4]; simp only [q]; omega
theorem low_row_spec (p : SignedPoly) (h : ∀ k < 256, -4096 ≤ (p.val[k]!).val ∧ (p.val[k]!).val < 4097) :
    all_live.steer.low_row p ⦃ r => ∀ k < 256, ∀ j < 2, (r.val[256 * j + k]!).val =
      if j = 1 then ((p.val[k]!).val * 2 ^ 19 + q / 2) / q else -(((p.val[k]!).val * 2 ^ 19 + q / 2) / q) ⦄ := by
  unfold all_live.steer.low_row all_live.steer.low_row_loop
  refine range_loop _ 256 (fun i (x : Array I16 512#usize) => ∀ k < i, ∀ j < 2, (x.val[256 * j + k]!).val =
    if j = 1 then ((p.val[k]!).val * 2 ^ 19 + q / 2) / q else -(((p.val[k]!).val * 2 ^ 19 + q / 2) / q))
    _ _ _ rfl (by simp) none_yet ?_ ?_
  · intro i it it' o hi e h3
    unfold all_live.steer.low_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index p i hi) fun x hx => spec_bind (fine_spec x (hx ▸ h _ hi)) fun y hy => ?_
    obtain ⟨hy, hb⟩ := hy
    refine spec_bind (HNeg.hNeg.step y fun e => by scalar_tac) fun z hz => ?_
    refine spec_bind (Array.update_spec o i z (by scalar_tac)) fun o1 h1 => ?_
    step as ⟨i1, hi1⟩
    refine spec_bind (Array.update_spec o1 i1 y (by scalar_tac)) fun o2 h2 => (spec_ok _).2 ⟨_, rfl, fun m hm j hj => ?_⟩
    rw [h2, array_set _ _ (by scalar_tac), h1, array_set _ _ (by scalar_tac)]
    by_cases c : m = i.val
    · subst c
      rw [← hx]
      split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega)]; exact h3 m (by omega) j hj
  · intro it o e h3
    unfold all_live.steer.low_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩
theorem vec_phases_spec (w : Slice Poly) {W : Vec 6 Fq} (hw : Holds 6 w.val W) :
    all_live.steer.vec_phases w ⦃ r => Phased r.val (phase W) ⦄ := by
  obtain ⟨hl, hr⟩ := hw
  unfold all_live.steer.vec_phases all_live.steer.vec_phases_loop
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun o ho => ?_
  have hol : o.val.length = 6 := by simp [ho, hl]
  refine spec_mono (fill_list (fun x : alloc.vec.Vec (Array U16 256#usize) => x.val) _ (fun l x => ∀ k < 256,
    (((x.val[k]!).val : ℕ) : ZMod (2 ^ 16)) = ph (at2 w.val l k).val) _ _ _ (by simp) (by simp [hol, hl]) ?_ ?_)
    fun r hr' => ⟨hr'.1.trans hol, fun p => ?_⟩
  · intro i it it' s _ hi e hs _ _
    have hi' : i.val < 6 := by simpa [hl] using hi
    unfold all_live.steer.vec_phases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index w i (by omega)) fun x hx => spec_bind (phases_spec x) fun y hy => ?_
    refine spec_bind (vec_put s i (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    exact (spec_ok _).2 ⟨_, y, by rw [hx] at hy; exact hy, hb y, rfl⟩
  · intro it it' s e
    unfold all_live.steer.vec_phases_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
  · have d := p.divNat.isLt
    refine (hr'.2.1 _ (Nat.zero_le _) (by simpa [hl] using d) _ p.modNat.isLt).trans ?_
    rw [hr p]; rfl
theorem monomial_spec (e : Usize) (h : e.val < 512) : all_live.steer.monomial e ⦃ r => ∀ k < 256,
    (r.val[k]!).val = if e.val = k then 1 else if e.val = k + 256 then 8380416 else 0 ⦄ := by
  have h0 : ∀ k < 256, ((Array.repeat 256#usize 0#u32).val[k]!).val = 0 := fun k hk => by rw [repeat_get _ _ hk]; rfl
  unfold all_live.steer.monomial
  dsimp only
  generalize Array.repeat 256#usize 0#u32 = z at h0 ⊢
  refine spec_bind (Pₘ := fun x : U32 => x.val = if e.val < 256 then 1 else 8380416) ?_ fun x hx => ?_
  · split
    · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
    · refine spec_bind steer_q fun u hu => spec_bind (UScalar.cast_inBounds_spec .U32 u (by scalar_tac)) fun v hv => ?_
      step as ⟨y, hy⟩
      rw [if_neg (by scalar_tac)]; omega
  · step as ⟨j, hj⟩
    refine spec_mono (Array.update_spec _ j _ (by scalar_tac)) fun r hr k hk => ?_
    rw [hr, array_set _ _ (by scalar_tac), apply_ite UScalar.val, h0 k hk, hx]
    split_ifs <;> first | rfl | omega
/-- An entry of the matrix, out of the transform. -/
theorem entry_spec (a : mldsa.ring.Matrix) {B : Vector (Vector Fips204.Rq 5) 6} (h : IsMatrix a B) (r s : Usize)
    (hr : r.val < 6) (hs : s.val < 5) : all_live.steer.entry a r s ⦃ x =>
      ∀ k : Fin 256, (x.val[k.val]!).val = (Fips204.toMat B ⟨r.val, hr⟩ ⟨s.val, hs⟩ k).val ⦄ := by
  obtain ⟨h1, h2⟩ := h.2.2.2.2 ⟨r.val, hr⟩
  unfold all_live.steer.entry
  refine spec_bind (array_index a.rows r (by simp; omega)) fun u hu => spec_bind (array_index u s (by simp; omega)) fun p hp => ?_
  rw [hu] at hp
  refine spec_mono (Refine.Mldsa.intt_spec p (hp ▸ h1.2 _ hs)) fun x ⟨hx, ex⟩ k => ?_
  have e : rq p = B[(⟨r.val, hr⟩ : Fin 6)][(⟨s.val, hs⟩ : Fin 5)] := by rw [← h2, hp]; simp [vq]
  rw [Fips204.toMat, ← e, ← ex]
  simp only [rq, Fin.getElem_fin, Vector.getElem_ofFn]
  exact (ZMod.val_natCast_of_lt (hx _ k.isLt)).symm
theorem root_spec (x : U64) (h : x.val < 2 ^ 32) : all_live.steer.root x ⦃ r => r.val = x.val.sqrt ⦄ := by
  unfold all_live.steer.root all_live.steer.root_loop
  refine span_loop steps32 _ (fun i (r : U64) => r.val * r.val ≤ x.val ∧ x.val < (r.val + 2 ^ (16 - i)) ^ 2 ∧ r.val + 2 ^ (16 - i) ≤ 2 ^ 16)
    _ _ _ _ ⟨Nat.zero_le _, h.trans_le (by decide), by decide⟩ ?_ ?_
  · rintro i it it' r - hi e ⟨h1, h2, h3⟩
    have hi' : i.val < 16 := hi
    have e2 : 2 ^ (16 - i.val) = 2 * 2 ^ (16 - (i.val + 1)) := by rw [← pow_succ']; congr 1; omega
    unfold all_live.steer.root_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    have hb' : b.val = 2 ^ (16 - (i.val + 1)) := by
      have : 2 ^ j.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using this)]; congr 1; omega
    rw [e2] at h2 h3
    generalize 2 ^ (16 - (i.val + 1)) = t at *
    step as ⟨n, hn⟩
    have hn' : n.val ≤ 65536 := by omega
    refine spec_bind (U64.mul_spec (by rw [U64.max_eq]; nlinarith)) fun m hm => ?_
    split
    · rename_i c
      have c : m.val ≤ x.val := c
      exact (spec_ok _).2 (.inl ⟨_, rfl, hm ▸ c, by rw [hn, hb']; rwa [show r.val + t + t = r.val + 2 * t by omega], by omega⟩)
    · rename_i c
      have c : ¬ m.val ≤ x.val := c
      exact (spec_ok _).2 (.inl ⟨_, rfl, h1, by rw [hm, hn, hb'] at c; rw [sq]; omega, by omega⟩)
  · rintro it it' r e ⟨h1, h2, -⟩
    unfold all_live.steer.root_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Nat.eq_sqrt'.2 ⟨by rwa [sq], h2⟩⟩
/-- Row l of the four tables. -/
def RowIs (A : Mat) (key : Vec 6 Fq) (l : ℕ) (a b : Array U16 768#usize) (c : Array U8 768#usize) (d : Array I16 512#usize) : Prop :=
  ∀ p : Fin (6 * 256), p.divNat.val = l → (∀ j < 3, (((a.val[256 * j + p.modNat.val]!).val : ℕ) : ZMod (2 ^ 16)) =
    if j = 1 then phase (fun p => A p.divNat 0 p.modNat) p else -phase (fun p => A p.divNat 0 p.modNat) p) ∧
  (∀ j < 3, (((b.val[256 * j + p.modNat.val]!).val : ℕ) : ZMod (2 ^ 16)) =
    if j = 1 then phase (fun p => A p.divNat 1 p.modNat) p else -phase (fun p => A p.divNat 1 p.modNat) p) ∧
  (∀ i < 768, (c.val[i]!).val = co ((a.val[i]!).val : ℕ)) ∧
  ∀ j < 2, (d.val[256 * j + p.modNat.val]!).val = if j = 1 then fine key p else -fine key p
theorem push_get {T : Type} [Inhabited T] {l : List T} {n : ℕ} (h : l.length = n) (x : T) (j : ℕ) (hj : j < n + 1) :
    (l ++ [x])[j]! = if j = n then x else l[j]! := by
  subst h
  split_ifs with c
  · subst c; simp
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
/-- The tables for the matrix of B, out of the transform, and the low part of key. -/
theorem table_spec (a : mldsa.ring.Matrix) (t0 : Slice SignedPoly) {B : Vector (Vector Fips204.Rq 5) 6} {key : Vec 6 Fq}
    (ha : IsMatrix a B) (hl : t0.val.length = 6) (hk : ∀ p : Fin (6 * 256), (at2 t0.val p.divNat p.modNat).val = low key p) :
    all_live.steer.table a t0 ⦃ t => IsTable t (Fips204.toMat B) key ⦄ := by
  generalize hA : Fips204.toMat B = A
  unfold all_live.steer.table all_live.steer.table_loop
  refine spec_bind (range_loop _ 6 (fun i (x : alloc.vec.Vec (Array U16 768#usize) × alloc.vec.Vec (Array U16 768#usize) ×
      alloc.vec.Vec (Array U8 768#usize) × alloc.vec.Vec (Array I16 512#usize)) => x.1.val.length = i ∧ x.2.1.val.length = i ∧
      x.2.2.1.val.length = i ∧ x.2.2.2.val.length = i ∧ ∀ l < i, RowIs A key l x.1.val[l]! x.2.1.val[l]! x.2.2.1.val[l]! x.2.2.2.val[l]!)
    (fun x => IsTable ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ A key) _ _ (by unfold params.K; rfl) (Nat.zero_le _)
    ⟨rfl, rfl, rfl, rfl, none_yet⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a1, a2, a3, a4⟩ hi e ⟨l1, l2, l3, l4, h3⟩
    have big := usize_big
    unfold all_live.steer.table_loop.body
    dsimp only at l1 l2 l3 l4 h3 ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (entry_spec a ha i 0#usize hi (by decide)) fun p hp => spec_bind (column_row_spec p) fun b1 hb1 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec a1 b1 (by omega)) fun c1 hc1 => ?_
    refine spec_bind (entry_spec a ha i 1#usize hi (by decide)) fun p' hp' => spec_bind (column_row_spec p') fun b2 hb2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec a2 b2 (by omega)) fun c2 hc2 => ?_
    refine spec_bind (vec_index c1 i (by rw [hc1]; simp; omega)) fun b hb => ?_
    rw [hc1, push_get l1 _ _ (by omega), if_pos rfl] at hb
    rw [hA] at hp hp'
    refine spec_bind (coarse_row_spec b) fun b3 hb3 => spec_bind (alloc.vec.Vec.push_spec a3 b3 (by omega)) fun c3 hc3 => ?_
    refine spec_bind (slice_index t0 i (by omega)) fun u hu => spec_bind (low_row_spec u fun k hk' => ?_) fun b4 hb4 => ?_
    · have := hk (finProdFinEquiv (⟨_, hi⟩, ⟨k, hk'⟩))
      rw [(pair_div _ _).1, (pair_div _ _).2, at2] at this
      rw [hu, this, low_form, modpm]; split_ifs <;> omega
    refine spec_bind (alloc.vec.Vec.push_spec a4 b4 (by omega)) fun c4 hc4 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_, fun l hl' => ?_⟩ <;>
      dsimp only
    · rw [hc1, List.length_append, l1]; rfl
    · rw [hc2, List.length_append, l2]; rfl
    · rw [hc3, List.length_append, l3]; rfl
    · rw [hc4, List.length_append, l4]; rfl
    rw [hc1, hc2, hc3, hc4, push_get l1 _ _ hl', push_get l2 _ _ hl', push_get l3 _ _ hl', push_get l4 _ _ hl']
    split_ifs with c
    · subst c
      intro z hz
      have hz' : (⟨_, hi⟩ : Fin 6) = z.divNat := Fin.ext hz.symm
      refine ⟨fun j hj => ?_, fun j hj => ?_, hb ▸ hb3, fun j hj => ?_⟩
      · rw [hb1 _ z.modNat.isLt j hj, hp z.modNat, hz']; rfl
      · rw [hb2 _ z.modNat.isLt j hj, hp' z.modNat, hz']; rfl
      · have := hk z
        rw [at2, hz, ← hu] at this
        rw [hb4 _ z.modNat.isLt j hj, this, low_form]; rfl
    · exact h3 l (by omega)
  · rintro it ⟨a1, a2, a3, a4⟩ e ⟨l1, l2, l3, l4, h⟩
    unfold all_live.steer.table_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨l1, fun p => (h _ p.divNat.isLt p rfl).1⟩, ⟨l2, fun p => (h _ p.divNat.isLt p rfl).2.1⟩, ⟨l3, l4⟩,
      fun l hl => (h l hl (finProdFinEquiv (⟨l, hl⟩, 0)) (congrArg Fin.val (pair_div _ _).1)).2.2.1, fun p => (h _ p.divNat.isLt p rfl).2.2.2⟩
  · rintro ⟨a1, a2, a3, a4⟩ h
    exact (spec_ok _).2 h
theorem offset_spec (kappa : U32) {κ : Fin 4096} (h : kappa.val = κ.val) :
    all_live.steer.offset kappa ⦃ r => Holds 5 r.val (shiftOf κ) ⦄ := by
  have hκ := κ.isLt
  have hc : (UScalar.cast .Usize kappa).val = κ.val := by simp [h]
  have h0 (k : ℕ) (hk : k < 256) : ((Array.repeat 256#usize 0#u32).val[k]!).val = 0 := by rw [repeat_get _ _ hk]; rfl
  unfold all_live.steer.offset
  dsimp only
  generalize Array.repeat 256#usize 0#u32 = z at h0 ⊢
  obtain ⟨_, ez, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 z fun _ _ => rfl)
  refine spec_bind (alloc.vec.from_elem_spec _ z params.L ez) fun y ⟨hy, _⟩ => ?_
  rw [show params.L.val = 5 by unfold params.L; rfl] at hy
  have ly : y.val.length = 5 := by rw [hy, List.length_replicate]
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (monomial_spec i (by omega)) fun a ha => spec_bind (vec_put' y 0#usize (by rw [ly]; decide)) ?_
  rintro ⟨_, back⟩ ⟨-, hb⟩
  step as ⟨j, hj⟩
  refine spec_bind (monomial_spec j (by omega)) fun b hb' => ?_
  refine spec_bind (vec_put' (back a) 1#usize (by rw [hb, List.length_set, ly]; decide)) ?_
  rintro ⟨_, back'⟩ ⟨-, hb2⟩
  have e : (back' b).val = [a, b, z, z, z] := by rw [hb2, hb, hy]; rfl
  rw [hc] at hi hj
  refine (spec_ok _).2 ⟨by rw [e]; rfl, fun p => ?_⟩
  have hv : (at2 (back' b).val p.divNat p.modNat).val =
      if p.divNat = 0 then (a.val[p.modNat.val]!).val else if p.divNat = 1 then (b.val[p.modNat.val]!).val else 0 := by
    rw [e, ← h0 _ p.modNat.isLt, at2]
    generalize p.divNat = l
    fin_cases l <;> rfl
  have m1 : (1 : Fq).val = 1 := rfl
  have m2 : (-1 : Fq).val = 8380416 := by decide +kernel
  simp only [shiftOf, hv, ha _ p.modNat.isLt, hb' _ p.modNat.isLt, hi, hj, apply_ite ZMod.val, m1, m2, ZMod.val_zero]
end AllLive.Tie.Steer
