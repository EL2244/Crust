import Refine.Pingo.Proof.Steps.Frame
import Refine.Glaze.Proof.Combine.Finish
/-! # The loops of Commit -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
namespace Cm

theorem deref_mut {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem arc {T : Type} (A : Type) (x : alloc.sync.Arc T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref A x = ok x.val := rfl
theorem flat_bang (l : List (Std.Array U16 256#usize)) (x : ℕ) (h : x / 256 < l.length) :
    (l.flatMap (nats ·.val))[x]! = ((l[x / 256]'h).val[x % 256]!).val := by
  induction l generalizing x with
  | nil => simp at h
  | cons a l ih =>
    have la : (nats a.val).length = 256 := by simp [nats]
    rw [List.flatMap_cons]
    by_cases c : x < 256
    · have e : x / 256 = 0 := by omega
      simp only [e, List.getElem_cons_zero, Nat.mod_eq_of_lt c]
      rw [getElem!_pos a.val x (by simpa using c), List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simp [nats, c]
    · have e : x / 256 = (x - 256) / 256 + 1 := by omega
      have h' : (x - 256) / 256 < l.length := by simp at h; omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), la, ← List.getElem!_eq_getElem?_getD, ih _ h']
      simp only [e, List.getElem_cons_succ, show (x - 256) % 256 = x % 256 by omega]
theorem flat_length (l : List (Std.Array U16 256#usize)) : (l.flatMap (nats ·.val)).length = 256 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [nats] at ih ⊢; omega

/-- The cells of attempt k take those of the nonce. -/
theorem cells_loop (hw : Words64) (n : Usize) (hn : n.val = 1536) (cells : zeroize.Zeroizing (alloc.vec.Vec U32)) (k : Usize)
    (nonce : glaze.nonce.Nonce) (h6 : nonce.cells.length = 6) (hk : k.val < 2 ^ 16) (hl : (k.val + 1) * 1536 ≤ cells.val.length)
    (hc : ∀ i < cells.val.length, (cells.val.val[i]!).val < 1024) :
    session.Pool.commit_loop0_loop0 ⟨0#usize, n⟩ cells k nonce ⦃ r y => y = nonce ∧ r.val.length = cells.val.length ∧ ∀ i < cells.val.length,
      (r.val.val[i]!).val = if k.val * 1536 ≤ i ∧ i < (k.val + 1) * 1536 then
        ((cells.val.val[i]!).val + (nonce.cells.val.flatMap (nats ·.val))[i - k.val * 1536]!) % 1024 else (cells.val.val[i]!).val ⦄ := by
  have m := hw.max
  unfold session.Pool.commit_loop0_loop0
  refine index_loop _ (fun x (r : zeroize.Zeroizing (alloc.vec.Vec U32)) => r.val.length = cells.val.length ∧ ∀ i < cells.val.length,
    (r.val.val[i]!).val = if k.val * 1536 ≤ i ∧ i < k.val * 1536 + x then
      ((cells.val.val[i]!).val + (nonce.cells.val.flatMap (nats ·.val))[i - k.val * 1536]!) % 1024 else (cells.val.val[i]!).val) _ _ _ _
    (by simp) ⟨rfl, fun i _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro x it it' r hx e ⟨h1, h2⟩
    simp only [session.Pool.commit_loop0_loop0.body, e, bind_tc_ok, deref_mut]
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
      rw [flat_bang _ _ (by simp only [alloc.vec.Vec.length] at h6; omega), ez', U16.cast_U32_val_eq, ez, ew,
        getElem!_pos _ _ (by simp; omega)]
      simp only [eq, ej]
    have bz : z'.val < 2 ^ 16 := by rw [ez', U16.cast_U32_val_eq]; exact z.hBounds
    step as ⟨s, es⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨t, et⟩
    refine ⟨_, rfl, by simp [hb, h1], fun i hi => ?_⟩
    have vt : t.val = s.val % 1024 := by rw [et, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 10
    simp only [hb, alloc.vec.Vec.set_val_eq]
    by_cases c : i = a.val
    · subst c
      rw [getElem!_pos _ _ (by simpa using la), List.getElem_set_self, if_pos (by omega), vt, es, vu, vz, ea, Nat.add_sub_cancel_left]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, h2 i hi]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [session.Pool.commit_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, h1, fun i hi => ?_⟩
    rw [h2 i hi]; exact if_congr (by omega) rfl rfl

/-- The first part of the nonce modulo q. -/
theorem first_loop (nonce : glaze.nonce.Nonce) (h5 : 5 ≤ nonce.y.length) (hy : ∀ p ∈ nonce.y.val, ∀ v ∈ p.val, |v.val| < 2 ^ 49)
    (first : zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) (h0 : first.val.val = []) :
    session.Pool.commit_loop0_loop1 ⟨0#usize, 5#usize⟩ nonce first ⦃ r =>
      Five r.val.val fun x => (((nonce.y.val[x.val / 256]!).val[x.val % 256]!).val : Fq) ⦄ := by
  unfold session.Pool.commit_loop0_loop1
  refine index_loop _ (fun l (r : zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) => r.val.val.length = l ∧ ∀ i < l, Mldsa.Red r.val.val[i]! ∧
    ∀ j < 256, (((r.val.val[i]!).val[j]!).val : Fq) = ((nonce.y.val[i]!).val[j]!).val) _ _ _ _ (by simp) ⟨by simp [h0], by simp⟩ ?_ ?_
  · rintro l it it' r hl e ⟨h1, h2⟩
    have hl : l.val < 5 := by simpa using hl
    simp only [session.Pool.commit_loop0_loop1.body, e, bind_tc_ok, deref_mut]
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
    simp only [session.Pool.commit_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using h1, ⟨by simp [h1], fun i hi => (h2 i (by simpa using hi)).1⟩, funext fun x => ?_⟩
    exact (h2 _ (by have := x.2; simp; omega)).2 _ (Nat.mod_lt _ (by norm_num))

variable {Γ : Family} [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live}
omit [pingo.Ext] in
theorem draws_mem {α : Type} {draw : ℕ → Option (α × ℕ)} {n i p} (h : Glaze.draws draw n i = some p) : ∀ a ∈ p.1, ∃ i j, draw i = some (a, j) := by
  induction n generalizing i p with
  | zero => cases h; simp
  | succ n ih =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact ih hx a ha
    · exact ⟨_, y.2, by rw [List.mem_singleton.1 ha]; exact hy⟩
omit [pingo.Ext] in
theorem fixes_mem {pid b seed l} (h : K.fixes O pid b seed = some l) : ∀ z ∈ l, ∃ f i j, O.fix f i = some (z.1, j) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  intro z hz
  obtain ⟨i, j, e⟩ := draws_mem hp z hz
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  exact ⟨_, i, x.2, hx⟩
/-- What the draws of attempt k meet. -/
def Good (K : Signer Γ) (O : Outside) (tr : Bytes) (b k : ℕ) (z : Attempt) : Prop :=
  ∃ w, ∃ _ : Flow, ∃ _ _ : ℕ, O.twist tr b k (K.party K.j) = some w ∧ True ∧
    z.latent.shell.val = Scores.shell (Scores.rank z.fixed.u.val w.shift.val) ∧
    Squares.least z.latent.shell.val ≤ (z.latent.rho.val + 2 ^ 99) / 2 ^ 100 ∧ (z.latent.rho.val + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends z.latent.shell.val ∧
    z.void = O.void w ∧ z.latent.g.length = 257 ∧ ∀ v ∈ z.latent.g.val, |v.val| < 2 ^ 96
/-- The lists after k attempts. -/
def After (K : Signer Γ) (O : Outside) (tr : Bytes) (b : ℕ) (l : List (latent.Fixed × Bytes)) (pad : ℕ → ℕ) (k : ℕ)
    (cells : alloc.vec.Vec U32) (void : List Bool) (nonces : List (zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)))
    (latents : List glaze.latent.Latent) (y : List (Attempt × List ℕ)) : Prop :=
  y.length = k ∧ y.map (fun z => (z.1.fixed, z.1.salt)) = l.take k ∧ void = y.map (·.1.void) ∧ latents = y.map (·.1.latent) ∧
  List.Forall₂ (fun v z => Five v.val.val z.1.nonce) nonces y ∧ cells.length = l.length * 1536 ∧ (y.flatMap (·.2)).length = k * 1536 ∧
  (∀ i < l.length * 1536, (cells.val[i]!).val = if i < k * 1536 then (pad i + (y.flatMap (·.2))[i]!) % 1024 else pad i) ∧
  ∀ j z, y[j]? = some z → Good K O tr b j z.1

theorem main_loop (c : Ctx key K O live) (ready : session.Ready) (b party n : Usize) (hp : party.val = K.party K.j) (t : pingo.key.Turn) (m : ℕ)
    (ht : key.turns.val[m]? = some (some t)) (l : List (latent.Fixed × Bytes)) (hn : n.val = l.length) (hl : l.length < 2 ^ 16)
    (fixed : alloc.vec.Vec latent.Fixed) (hf : fixed.val = l.map (·.1)) (hi : ∀ z ∈ l, ∃ f i j, O.fix f i = some (z.1, j)) (f : Flow) (d) (hd : Gives d f 48)
    (pad : ℕ → ℕ) (hpad : ∀ i, pad i < 1024) (cells) (latents) (h0 : After K O (bytes ready.tr.val) b.val l pad 0 cells.val [] [] latents.val []) :
    Runs (session.Pool.commit_loop0 ⟨0#usize, n⟩ key.group ready b party t fixed d cells (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) latents)
      (l.zipIdx.foldlM (fun (y : List (Attempt × List ℕ) × ℕ) z => do
        let w ← O.twist (bytes ready.tr.val) b.val z.2 (K.party K.j)
        let x ← O.latent z.1.1 w f y.2
        let n ← O.nonce m x.1 f x.2
        pure (y.1 ++ [(⟨z.1.1, z.1.2, O.void w, x.1, n.1.1⟩, n.1.2)], n.2)) ([], 48))
      fun r y => r.1 = ready ∧ After K O (bytes ready.tr.val) b.val l pad l.length r.2.1.val r.2.2.1.val r.2.2.2.1.val r.2.2.2.2.val y.1 := by
  unfold session.Pool.commit_loop0
  refine Runs.zip_loop l _ _ (fun k s y => Gives s.1 f y.2 ∧
    After K O (bytes ready.tr.val) b.val l pad k s.2.1.val s.2.2.1.val s.2.2.2.1.val s.2.2.2.2.val y.1) _ n hn _ _ ⟨hd, h0⟩ ?_ ?_
  · rintro k it it' ⟨d, cells, void, nonces, latents⟩ ⟨y, i⟩ hk e ⟨g, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    dsimp only at g a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
    simp only [session.Pool.commit_loop0.body, e, bind_tc_ok, arc]
    refine Runs.bind (hp ▸ c.meets.twist ready.tr b k party) ?_
    rintro w _ hw ⟨rfl, -, s2, -⟩
    have big := @usize_big
    refine Runs.step ?_
    have lf : k.val < fixed.val.length := by simpa [hf] using hk
    step as ⟨x, ex⟩
    obtain rfl : x = l[k.val].1 := by simp [ex, hf]
    have dw : O.Drew l[k.val].1 w := ⟨hi _ (List.getElem_mem hk), _, _, _, _, hw⟩
    refine Runs.bind (c.meets.latent d f i _ w g dw) ?_
    rintro ⟨x, d1⟩ ⟨_, i1⟩ hx ⟨rfl, g1, l1, l2, l3, l4, l5⟩
    dsimp only at g1 l1 l2 l3 l4 l5 ⊢
    refine Runs.step ?_
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice I128) x.g ⟨256#usize⟩ ⦃ s => s.val = x.g.val.take 256 ⦄ := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
      rw [if_pos (by simp only [alloc.vec.Vec.length] at l1; show 256 ≤ x.g.val.length; omega)]
      simp only [spec_ok, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero]; rfl
    refine spec_mono cut fun s es => ?_
    refine Runs.bind (c.meets.nonce d1 f i1 m t x s g1 ht es ⟨_, w, f, i, i1, dw, hx⟩) ?_
    rintro ⟨z, d2⟩ ⟨⟨y1, y2⟩, i2⟩ - ⟨g2, n1, n2, n3, n4, n5⟩
    dsimp only at g2 n1 n2 n3 n4 n5 ⊢
    refine Runs.some ?_
    step with Nm.cells_val as ⟨q, eq⟩
    have small : ∀ i < cells.val.length, (cells.val.val[i]!).val < 1024 := fun i hi => by
      rw [a8 i (a6 ▸ hi)]; split
      · exact Nat.mod_lt _ (by norm_num)
      · exact hpad i
    step with cells_loop c.words q eq cells k z n2 (by omega) (by rw [a6]; exact Nat.mul_le_mul_right _ hk) small as ⟨cells1, z', b0, b1, b2⟩
    subst b0
    step as ⟨first, e1⟩
    step with first_loop z' n1 n3 first (by rw [e1]; rfl) as ⟨first1, e2⟩
    rw [s2, bind_tc_ok]
    have lv : void.val.length = k.val := by simp [a3, a1]
    have ll : latents.val.length = k.val := by simp [a4, a1]
    have ln : nonces.val.length = k.val := a5.length_eq.trans a1
    step as ⟨void1, v1⟩
    step as ⟨latents1, v2⟩
    step as ⟨nonces1, v3⟩
    have l6 : y2.length = 1536 := by rw [← n4, flat_length]; simp only [alloc.vec.Vec.length] at n2; omega
    refine ⟨_, rfl, g2, by simp [a1], ?_, by simp [v1, a3], by simp [v2, a4], ?_, b1.trans a6, by simp [a7, l6]; omega, fun j hj => ?_, fun j u hu => ?_⟩
    · rw [List.map_append, a2, List.take_succ_eq_append_getElem hk]; rfl
    · rw [v3]; exact List.rel_append a5 (.cons (n5 ▸ e2) .nil)
    · rw [b2 j (a6 ▸ hj), a8 j hj, List.flatMap_append, List.flatMap_singleton, n4]
      by_cases c1 : j < k.val * 1536
      · rw [if_neg (by omega), if_pos c1, if_pos (c1.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))), List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by rw [a7]; exact c1),
          ← List.getElem!_eq_getElem?_getD]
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
        exact ⟨w, f, i, i1, hp ▸ hw, trivial, l2, l3, l4, rfl, l1, l5⟩
  · rintro it it' ⟨d, cells, void, nonces, latents⟩ y e h
    simp only [session.Pool.commit_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h.2⟩
end Cm

end Refine.Pingo
