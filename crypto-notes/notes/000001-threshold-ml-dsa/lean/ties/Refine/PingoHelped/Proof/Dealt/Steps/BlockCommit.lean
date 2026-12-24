import Refine.PingoHelped.Proof.Dealt.Steps.Frame
/-! # Commit on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)
open pingo (wire.Reader)
open ControlFlow
namespace Cm
open Refine.Pingo

/-- The cells of attempt k take those of the nonce. -/
theorem cells_loop (hw : Words64) (bits : U32) (hb16 : bits.val ≤ 16) (n : Usize) (hn : n.val = 1536) (cells : zeroize.Zeroizing (alloc.vec.Vec U32)) (k : Usize)
    (nonce : glaze.nonce.Nonce) (h6 : nonce.cells.length = 6) (hk : k.val < 2 ^ 16) (hl : (k.val + 1) * 1536 ≤ cells.val.length)
    (hc : ∀ i < cells.val.length, (cells.val.val[i]!).val < 2 ^ bits.val) :
    dealt.session.block.Pool.commit_loop0_loop0 ⟨0#usize, n⟩ bits cells k nonce ⦃ r y => y = nonce ∧ r.val.length = cells.val.length ∧ ∀ i < cells.val.length,
      (r.val.val[i]!).val = if k.val * 1536 ≤ i ∧ i < (k.val + 1) * 1536 then
        ((cells.val.val[i]!).val + (nonce.cells.val.flatMap (nats ·.val))[i - k.val * 1536]!) % 2 ^ bits.val else (cells.val.val[i]!).val ⦄ := by
  have m := hw.max
  unfold dealt.session.block.Pool.commit_loop0_loop0
  refine index_loop _ (fun x (r : zeroize.Zeroizing (alloc.vec.Vec U32)) => r.val.length = cells.val.length ∧ ∀ i < cells.val.length,
    (r.val.val[i]!).val = if k.val * 1536 ≤ i ∧ i < k.val * 1536 + x then
      ((cells.val.val[i]!).val + (nonce.cells.val.flatMap (nats ·.val))[i - k.val * 1536]!) % 2 ^ bits.val else (cells.val.val[i]!).val) _ _ _ _
    (by simp) ⟨rfl, fun i _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro x it it' r hx e ⟨h1, h2⟩
    simp only [dealt.session.block.Pool.commit_loop0_loop0.body, e, bind_tc_ok, Cm.deref_mut]
    step with Nm.cells_val as ⟨c, ec⟩
    step as ⟨p, ep⟩
    step as ⟨a, ea⟩
    rw [ep, ec] at ea
    step as ⟨v, ev⟩
    subst ev
    have la : a.val < r.val.val.length := by simp only [alloc.vec.Vec.length] at h1 hl; omega
    step as ⟨u, eu⟩
    step as ⟨q, eq⟩
    step as ⟨w, ew⟩
    step as ⟨j, ej⟩
    step as ⟨z, ez⟩
    step as ⟨z', ez'⟩
    have vu : u.val = (cells.val.val[a.val]!).val := by
      rw [eu, ← getElem!_pos r.val.val _ la, h2 _ (by simp only [alloc.vec.Vec.length] at h1 ⊢; omega), if_neg (by omega)]
    have bu := hc a.val (by simp only [alloc.vec.Vec.length] at h1 ⊢; omega)
    have vz : z'.val = (nonce.cells.val.flatMap (nats ·.val))[x.val]! := by
      rw [Cm.flat_bang _ _ (by simp only [alloc.vec.Vec.length] at h6; omega), ez', U16.cast_U32_val_eq, ez, ew,
        getElem!_pos _ _ (by simp; omega)]
      simp only [eq, ej]
    have bz : z'.val < 2 ^ 16 := by rw [ez', U16.cast_U32_val_eq]; exact z.hBounds
    have p16 : 2 ^ bits.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hb16
    step as ⟨s, es⟩
    step as ⟨o, eo, _⟩
    have eo : o.val = 2 ^ bits.val := by
      rw [eo, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by rw [show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]; omega)
    have : 1 ≤ o.val := eo ▸ Nat.one_le_two_pow
    step as ⟨o1, eo1⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨t, et⟩
    refine ⟨_, rfl, by simp [hb, h1], fun i hi => ?_⟩
    have vt : t.val = s.val % 2 ^ bits.val := by rw [et, UScalar.val_and, eo1, eo]; exact Nat.and_two_pow_sub_one_eq_mod _ _
    simp only [hb, alloc.vec.Vec.set_val_eq]
    by_cases c : i = a.val
    · subst c
      rw [getElem!_pos _ _ (by simpa using la), List.getElem_set_self, if_pos (by omega), vt, es, vu, vz, ea, Nat.add_sub_cancel_left]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, h2 i hi]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [dealt.session.block.Pool.commit_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, h1, fun i hi => ?_⟩
    rw [h2 i hi]; exact if_congr (by omega) rfl rfl

/-- The first part of the nonce modulo q. -/
theorem first_loop (nonce : glaze.nonce.Nonce) (h5 : 5 ≤ nonce.y.length) (hy : ∀ p ∈ nonce.y.val, ∀ v ∈ p.val, |v.val| < 2 ^ 49)
    (first : zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) (h0 : first.val.val = []) :
    dealt.session.block.Pool.commit_loop0_loop1 ⟨0#usize, 5#usize⟩ nonce first ⦃ r =>
      Five r.val.val fun x => (((nonce.y.val[x.val / 256]!).val[x.val % 256]!).val : Fq) ⦄ := by
  unfold dealt.session.block.Pool.commit_loop0_loop1
  refine index_loop _ (fun l (r : zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) => r.val.val.length = l ∧ ∀ i < l, Mldsa.Red r.val.val[i]! ∧
    ∀ j < 256, (((r.val.val[i]!).val[j]!).val : Fq) = ((nonce.y.val[i]!).val[j]!).val) _ _ _ _ (by simp) ⟨by simp [h0], by simp⟩ ?_ ?_
  · rintro l it it' r hl e ⟨h1, h2⟩
    have hl : l.val < 5 := by simpa using hl
    simp only [dealt.session.block.Pool.commit_loop0_loop1.body, e, bind_tc_ok, Cm.deref_mut]
    have ly : l.val < nonce.y.val.length := by simp only [alloc.vec.Vec.length] at h5; omega
    step as ⟨a, ea⟩
    have sm : Glaze.Small 49 (Glaze.ip a) := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := Vector.mem_iff_getElem.1 hv
      simp only [Glaze.ip, Vector.getElem_ofFn]
      rw [getElem!_pos _ _ (by simpa using hj)]
      exact hy _ (ea ▸ List.getElem_mem ly) _ (List.getElem_mem _)
    step with Glaze.Comb.fips_reduce_spec a sm as ⟨b, r1, r2⟩
    have := @usize_big
    step as ⟨v, ev⟩
    refine ⟨_, rfl, by simp [ev, h1], fun i hi => ?_⟩
    simp only [ev]
    by_cases c : i < l.val
    · rw [List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      exact h2 i c
    · obtain rfl : i = l.val := by omega
      rw [List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega), h1, Nat.sub_self]
      refine ⟨r1, fun j hj => ?_⟩
      have := congrArg (·[j]) r2
      simp only [Mldsa.rq, Glaze.ip, Fips204.toRq, Vector.getElem_ofFn, Vector.getElem_map] at this
      rw [getElem!_pos nonce.y.val _ ly, ← ea]
      exact this
  · rintro it it' r e ⟨h1, h2⟩
    simp only [dealt.session.block.Pool.commit_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using h1, ⟨by simp [h1], fun i hi => (h2 i (by simpa using hi)).1⟩, funext fun x => ?_⟩
    exact (h2 _ (by have := x.2; simp; omega)).2 _ (Nat.mod_lt _ (by norm_num))

/-- A loop over a list whose turns draw from a stream. -/
theorem mapM_fold {ζ β : Type} (l : List ζ) (g : ζ → Dr β) (y : List β) (i : ℕ) :
    l.foldlM (fun (y : List β × ℕ) z => (g z y.2).map fun r => (y.1 ++ [r.1], r.2)) (y, i) = (l.mapM g i).map fun r => (y ++ r.1, r.2) := by
  induction l generalizing y i with
  | nil => simp [StateT.pure, pure]
  | cons a l ih =>
    rw [List.foldlM_cons, List.mapM_cons]
    show _ = ((g a i).bind fun r => (l.mapM g r.2).bind fun s => some (r.1 :: s.1, s.2)).map _
    rcases g a i with _ | r
    · rfl
    · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih]
      rcases l.mapM g r.2 with _ | s <;> simp

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ}
/-- What the draws of attempt k meet. -/
def Good (S : Signer) (O : Outside) (tr : Bytes) (b k : ℕ) (z : Try) : Prop := FixedIn z.fixed ∧ O.Gave z.latent ∧
  z.latent.shell.val < 16 ∧ |z.latent.rho.val| < 2 ^ 119 ∧ ∃ w ∈ O.twist tr b k S.j, z.void = O.void w
/-- The lists after k attempts. -/
def After (S : Signer) (O : Outside) (tr : Bytes) (b : ℕ) (l : List (attempt.Fixed × Bytes)) (pad : ℕ → ℕ) (k : ℕ) (fixed : List attempt.Fixed)
    (cells : alloc.vec.Vec U32) (void : List Bool) (nonces : List (zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)))
    (latents : List glaze.latent.Latent) (y : List (Try × List ℕ)) : Prop :=
  y.length = k ∧ fixed = y.map (·.1.fixed) ++ (l.drop k).map (·.1) ∧ void = y.map (·.1.void) ∧ latents = y.map (·.1.latent) ∧
  List.Forall₂ (fun v z => Five v.val.val z.1.nonce) nonces y ∧ cells.length = l.length * 1536 ∧ (y.flatMap (·.2)).length = k * 1536 ∧
  (∀ i < l.length * 1536, (cells.val[i]!).val = if i < k * 1536 then (pad i + (y.flatMap (·.2))[i]!) % 2 ^ S.cell else pad i) ∧
  (∀ j z, y[j]? = some z → Good S O tr b j z.1) ∧ y.map (·.1.salt) = (l.take k).map (·.2)

theorem main_loop (c : Ctx key S O live ℓ) (ready : dealt.session.Ready) (b party n : Usize) (hp : party.val = S.j)
    (l : List (attempt.Fixed × Bytes)) (hn : n.val = l.length) (hl : l.length < 2 ^ 16) (fixed : alloc.vec.Vec attempt.Fixed)
    (hi : ∀ z ∈ l, FixedIn z.1 ∧ ∃ f i j, O.fix f i = some (z.1, j)) (f : Flow) (d) (hd : Gives d f 48)
    (pad : ℕ → ℕ) (hpad : ∀ i, pad i < 2 ^ S.cell) (cells) (latents)
    (h0 : After S O (bytes ready.tr.val) b.val l pad 0 fixed.val cells.val [] [] latents.val []) :
    Runs (dealt.session.block.Pool.commit_loop0 ⟨0#usize, n⟩ key.turn party ready b key.group.val key.group.val.plan.row.cell fixed d cells
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) latents)
      (l.zipIdx.mapM (fun z => do
        let w ← StateT.lift (O.twist (bytes ready.tr.val) b.val z.2 S.j)
        let l ← O.latent z.1.1 w f
        let n ← O.nonce l.1 f
        pure ((⟨l.2, z.1.2, O.void w, l.1, n.1⟩ : Try), n.2) : _ → Dr _) 48)
      fun r y => r.1 = ready ∧ r.2.1 = key.group.val ∧
        After S O (bytes ready.tr.val) b.val l pad l.length r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.1.val r.2.2.2.2.2.1.val r.2.2.2.2.2.2.val y.1 := by
  obtain ⟨cb, cs⟩ := c.isKey.group.cell
  have fold := mapM_fold l.zipIdx (fun z => do
        let w ← StateT.lift (O.twist (bytes ready.tr.val) b.val z.2 S.j)
        let l ← O.latent z.1.1 w f
        let n ← O.nonce l.1 f
        pure ((⟨l.2, z.1.2, O.void w, l.1, n.1⟩ : Try), n.2) : _ → Dr _) [] 48
  simp only [List.nil_append, Prod.mk.eta, Option.map_id'] at fold
  rw [← fold]
  unfold dealt.session.block.Pool.commit_loop0
  refine Runs.zip_loop l _ _ (fun k s y => Gives s.2.1 f y.2 ∧
    After S O (bytes ready.tr.val) b.val l pad k s.1.val s.2.2.1.val s.2.2.2.1.val s.2.2.2.2.1.val s.2.2.2.2.2.val y.1) _ n hn _ _ ⟨hd, h0⟩ ?_ ?_
  · rintro k it it' ⟨fixed, d, cells, void, nonces, latents⟩ ⟨y, i⟩ hk e ⟨g, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    dsimp only at g a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⊢
    simp only [dealt.session.block.Pool.commit_loop0.body, e, bind_tc_ok]
    have shape : ((do
        let w ← StateT.lift (O.twist (bytes ready.tr.val) b.val k.val S.j)
        let x ← O.latent l[k.val].1 w f
        let n ← O.nonce x.1 f
        pure ((⟨x.2, l[k.val].2, O.void w, x.1, n.1⟩ : Try), n.2) : Dr _) i).map (fun r => (y ++ [r.1], r.2)) =
        (O.twist (bytes ready.tr.val) b.val k.val S.j >>= fun w => O.latent l[k.val].1 w f i >>= fun x => O.nonce x.1.1 f x.2 >>= fun n =>
          some (y ++ [((⟨x.1.2, l[k.val].2, O.void w, x.1.1, n.1.1⟩ : Try), n.1.2)], n.2)) := by
      show (((O.twist (bytes ready.tr.val) b.val k.val S.j).bind fun w => some (w, i)).bind fun w => (O.latent l[k.val].1 w.1 f w.2).bind fun x =>
        (O.nonce x.1.1 f x.2).bind fun n => some (((⟨x.1.2, l[k.val].2, O.void w.1, x.1.1, n.1.1⟩ : Try), n.1.2), n.2)).map _ = _
      simp only [Option.bind_assoc, Option.bind_some, Option.map_bind, Option.bind_eq_bind, Function.comp_def, Option.map_some]
    rw [shape]
    refine Runs.bind (hp ▸ c.meets.twist ready.tr b k party) ?_
    rintro w _ hw ⟨rfl, s2, -⟩
    have big := @usize_big
    have lv : void.val.length = k.val := by simp [a3, a1]
    have ll : latents.val.length = k.val := by simp [a4, a1]
    have ln : nonces.val.length = k.val := a5.length_eq.trans a1
    rw [s2, bind_tc_ok]
    refine Runs.step ?_; step as ⟨void1, v1⟩
    have lf : k.val < fixed.val.length := by rw [a2]; simp; omega
    refine Runs.step ?_; step as ⟨xb, ex, hback⟩
    obtain ⟨x, back⟩ := xb
    dsimp only at ex hback
    simp only [uncurry_apply_pair]
    obtain rfl : x = l[k.val].1 := by simp [ex, a2, List.getElem_append_right, a1]
    have dw : O.Drew l[k.val].1 w := ⟨(hi _ (List.getElem_mem hk)).2, _, _, _, _, hw⟩
    refine Runs.bind (c.meets.latent d f i _ w g dw) ?_
    rintro ⟨x, d1, f1⟩ ⟨_, i1⟩ hx ⟨rfl, g1, m1, m2, l1, l2, l3⟩
    dsimp only at g1 m1 m2 l1 l2 l3 ⊢
    refine Runs.step ?_
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice I128) x.g ⟨256#usize⟩ ⦃ s => s.val = x.g.val.take 256 ⦄ := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
      rw [if_pos (by simp only [alloc.vec.Vec.length] at l1; show 256 ≤ x.g.val.length; omega)]
      simp only [spec_ok, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero]; rfl
    refine spec_mono cut fun s es => ?_
    have gave : O.Gave x := ⟨_, w, f, i, f1, i1, dw, hx⟩
    refine Runs.bind (c.meets.nonce d1 f i1 x s g1 es gave) ?_
    rintro ⟨z, d2⟩ ⟨⟨y1, y2⟩, i2⟩ - ⟨g2, n1, n2, n3, n4, n5⟩
    dsimp only at g2 n1 n2 n3 n4 n5 ⊢
    refine Runs.some ?_
    step with Nm.cells_val as ⟨q, eq⟩
    have small : ∀ i < cells.val.length, (cells.val.val[i]!).val < 2 ^ key.group.val.plan.row.cell.val := fun i hi => by
      rw [a8 i (a6 ▸ hi), cb]; split
      · exact Nat.mod_lt _ (by positivity)
      · exact hpad i
    step with cells_loop c.words _ (by omega) q eq cells k z n2 (by omega) (by rw [a6]; exact Nat.mul_le_mul_right _ hk) small as ⟨cells1, z', b0, b1, b2⟩
    subst b0
    step as ⟨first, e1⟩
    step with first_loop z' n1 n3 first (by rw [e1]; rfl) as ⟨first1, e2⟩
    step as ⟨latents1, v2⟩
    step as ⟨nonces1, v3⟩
    have l6 : y2.length = 1536 := by rw [← n4, Cm.flat_length]; simp only [alloc.vec.Vec.length] at n2; omega
    refine ⟨_, rfl, g2, by simp [a1], ?_, by simp [v1, a3], by simp [v2, a4], ?_, b1.trans a6, by simp [a7, l6]; omega, fun j hj => ?_, fun j u hu => ?_, ?_⟩
    · simp only [hback, alloc.vec.Vec.set_val_eq, a2, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rw [List.set_append_right _ _ (by simp [a1]), List.drop_eq_getElem_cons hk, List.length_map, a1, Nat.sub_self]; rfl
    · rw [v3]; exact List.rel_append a5 (.cons (n5 ▸ e2) .nil)
    · rw [b2 j (a6 ▸ hj), a8 j hj, List.flatMap_append, List.flatMap_singleton, n4, cb]
      by_cases c1 : j < k.val * 1536
      · rw [if_neg (by omega), if_pos c1, if_pos (c1.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))), List.getElem!_eq_getElem?_getD (l := _ ++ _),
          List.getElem?_append_left (by rw [a7]; exact c1), ← List.getElem!_eq_getElem?_getD]
      by_cases c2 : j < (k.val + 1) * 1536
      · rw [if_pos ⟨by omega, c2⟩, if_neg c1, if_pos c2, List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega),
          ← List.getElem!_eq_getElem?_getD, a7]
      · rw [if_neg (by omega), if_neg c1, if_neg c2]
    · by_cases c1 : j < y.length
      · exact a9 j u (by rwa [List.getElem?_append_left c1] at hu)
      · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hu
        split_ifs at hu with c2
        cases hu
        obtain rfl : j = k.val := by omega
        have fi := (hi _ (List.getElem_mem hk)).1
        exact ⟨⟨m1 ▸ fi.1, m2 ▸ fi.2⟩, gave, l2, l3, w, hp ▸ hw, rfl⟩
    · rw [List.map_append, a10, List.take_succ_eq_append_getElem hk, List.map_append]; rfl
  · rintro it it' ⟨fixed, d, cells, void, nonces, latents⟩ y e h
    simp only [dealt.session.block.Pool.commit_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h.2⟩
end Cm

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live p s} (c : Ctx key S O live p.layout) (h : Stands S O live key p s)
include c h
theorem commit_step (x : Slice U8) (fresh) : Runs (dealt.session.block.Pool.commit p x fresh)
    (S.blocking (fun y tr _ _ b => S.commit O y tr b (bytes fresh.val)) (bytes x.val) s) (Gave (Stands S O live key)) := by
  unfold dealt.session.block.Pool.commit
  obtain rfl := h.1
  simp only [Cm.arc, bind_tc_ok]
  refine Runs.step (spec_mono (party_spec c) fun party hp => ?_)
  split <;> try exact unready h (by simp [*]) _ _
  rename_i pool ready he
  obtain ⟨y, tr, linked, v, rfl, hs⟩ := h.ready he
  obtain rfl : bytes ready.tr.val = tr := hs.2.1
  refine block_frame h.1 h.2.1 hs x _ _ (fun e q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r hb _ _ _ l hu hr ha
  have hq : bytes q.pid.val = y.pid := hr.1
  have lq : q.blocks.val.length = S.blocks := hr.2.2.2.2.2.2.2.2.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.blocks[b.val]! = v at hu ha ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok (Leaves.err hr) | skip
  rename_i early e
  have hw := c.words
  have mx := hw.max
  obtain ⟨cb, cs⟩ := c.isKey.group.cell
  simp only [Signer.commit, run_bind, run_done]
  refine Runs.step (spec_mono (done_spec l) ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hr)
  simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_ends, rows.Plan.impl.row,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  rw [Option.bind_map, ← hu.1]
  refine Runs.bind (hq ▸ fix_runs c q.pid b early.seed.val p.layout.attempts c.layout.2.1) ?_
  rintro ⟨fixed, salts⟩ l hfx ⟨f1, f2, f3, f4⟩
  dsimp only at f1 f2
  simp only [Function.comp, Option.bind_map]
  refine Runs.step (spec_mono (draws_spec c q.pid b 5#u8 fresh) fun d hd => ?_)
  rw [hq, show byte 5#u8 = 5 from rfl] at hd
  simp only [zeroize.Zeroizing.new, Cm.deref_mut, bind_tc_ok, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut,
    lift, ct.open]
  refine Runs.step (spec_mono (Glaze.fill_spec d _ hd) ?_)
  rintro ⟨d1, s1⟩ ⟨g1, g2, g3⟩
  have l48 : (Array.repeat 48#usize 0#u8).to_slice.length = 48 := by simp
  rw [l48] at g1 g2 g3
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (input_spec hw q.pid _ (by simp)) fun v hv => ?_)
  have hv : bytes (alloc.vec.Vec.deref v).val = input y.pid [b.val, S.j] := by simpa [nats, hq, hp] using hv
  have lp : y.pid.length = 64 := by rw [← hq]; simp
  have lv : (alloc.vec.Vec.deref v).length = 68 := by simpa [input, lp, two] using congrArg List.length hv
  have na : p.layout.attempts.val = l.length := c.layout.2.1.trans f3.symm
  have ll : l.length < 2 ^ 16 := f3 ▸ c.layout.2.2.2.1
  refine Runs.step (spec_mono (commit_is hw c.isKey.group c.layout _ _ (by unfold Short; omega)) ?_)
  rintro ⟨cm, cells⟩ ⟨c1, c2⟩
  have sd : bytes ((Array.repeat 48#usize 0#u8).from_slice s1).val = read (S.draws y.pid b.val 5 (bytes fresh.val)) 0 48 := by
    rw [Glaze.back_val _ _ g1, g2]
  simp only [uncurry_apply_pair]
  rw [hv, sd] at c1 c2
  generalize read (S.draws y.pid b.val 5 (bytes fresh.val)) 0 48 = sdv at *
  generalize hnm : input y.pid [b.val, S.j] = nm' at *
  have lc : cells.val.length = l.length * 1536 := by rw [f3, Nat.mul_comm]; simpa [nats] using congrArg List.length c2
  refine Runs.bind (Cm.main_loop c ready b party _ hp l na ll fixed f4 _ d1 g3 (S.pad nm' sdv) (fun i => Nat.mod_lt _ (by positivity))
    ⟨cells⟩ _ ⟨rfl, by simpa using f1, rfl, rfl, .nil, lc, rfl, fun i hi => ?_, by simp, rfl⟩) ?_
  · have := congrArg (·[i]?) c2
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (lc ▸ hi), List.getElem?_range (show i < 1536 * S.size by omega), Option.map_some] at this
    rw [if_neg (by omega), getElem!_pos cells.val i (lc ▸ hi)]
    exact Option.some.inj this
  rintro ⟨_, _, fixed1, cells2, void, nonces, latents⟩ ⟨z, iz⟩ - ⟨rfl, rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⊢
  refine Runs.some ?_
  step with cells_len_is hw c.isKey.group c.layout as ⟨i2, hi2⟩
  have : i2.val < 2 ^ 32 := by rw [hi2]; unfold Group.cellsLength; rcases cs with e | e <;> rw [e] <;> omega
  step as ⟨i4, hi4⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i4) cm.to_slice (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨out1, ho1⟩
  have ce : nats cells2.val.val = (z.flatMap (·.2)).mapIdx fun i c => (S.pad nm' sdv i + c) % 2 ^ S.cell := by
    refine List.ext_getElem (by simpa [nats, a7] using a6) fun i h1 h2 => ?_
    have hi : i < l.length * 1536 := by simpa [a7] using h2
    have := a8 i hi
    rw [if_pos hi, getElem!_pos cells2.val.val i (by simpa [nats] using h1), getElem!_pos _ i (by omega)] at this
    simpa [nats] using this
  have l2 : (alloc.vec.Vec.deref cells2.val).length = l.length * 1536 := by simpa using a6
  have sm : ∀ u ∈ (alloc.vec.Vec.deref cells2.val).val, u.val < 2 ^ p.key.val.group.val.plan.row.cell.val := fun u hu => by
    have : u.val ∈ nats cells2.val.val := List.mem_map_of_mem (by simpa using hu)
    rw [ce, List.mem_mapIdx] at this
    obtain ⟨i, _, e⟩ := this
    rw [← e, cb]; exact Nat.mod_lt _ (by positivity)
  step with pack_spec hw p.key.val.group.val.plan.row.cell (by omega) (alloc.vec.Vec.deref cells2.val) out1 sm
    (by rw [l2]; simp [ho1, alloc.vec.Vec.with_capacity]; omega) as ⟨out2, ho2⟩
  step as ⟨_, back, _, hb1⟩
  refine Leaves.put (u := .Committed early ⟨fixed1, salts, void, latents, nonces, ⟨(Array.repeat 48#usize 0#u8).from_slice s1⟩, cm⟩) hr hb (by simp)
    ⟨hu, ⟨by simp [a1, f3], by simp [a2], ?_, by simp [a3], by simp [a4], List.forall₂_map_right_iff.2 a5, fun k u hu => ?_⟩, sd, c1⟩
    (ha (by simp)) (by simp [hb1]) ?_
  · rw [f2, List.map_map]; simpa [Function.comp_def] using a10.symm
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    exact a9 k u hu
  · rw [ho2, ho1, l2, ← ce, cb, Group.cellWidths, f3, Nat.mul_comm]; simp [c1, alloc.vec.Vec.with_capacity]

end Refine.PingoHelped.Dealt
