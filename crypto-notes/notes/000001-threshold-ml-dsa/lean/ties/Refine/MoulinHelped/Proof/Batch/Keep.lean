import Refine.MoulinHelped.Proof.Batch.Stages
import Refine.MoulinHelped.Proof.Batch.Writes
open Refine.Moulin Moulin MoulinMajority MoulinHelped
/-! # What a plain batch keeps for each attempt -/
noncomputable section
namespace Refine.Helped.Plain
open Rust hiding le span_loop slice_eq array_eq Span nextOf
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {role : Role} {t : MoulinHelped.Task G} {i : Party G} {o : PartyState G} {K : ℕ}

theorem maskAt_left (l l' : List (Relation Affine)) (a) {j : ℕ} (h : j < l.length) : maskAt (l ++ l') a j = maskAt l a j := by
  rw [maskAt, assign_append, List.getD_append _ _ _ _ (by rw [assign_length]; exact h), maskAt]
theorem maskAt_right (l l' : List (Relation Affine)) (a) (j : ℕ) : maskAt (l ++ l') a (l.length + j) = maskAt l' (assign l a).2 j := by
  rw [maskAt, assign_append, List.getD_append_right _ _ _ _ (by rw [assign_length]; omega), assign_length, Nat.add_sub_cancel_left, maskAt]
theorem maskAt_same {l : List (Relation Affine)} {m} (h : ∀ c ∈ l, c.mask = m) (a) {j : ℕ} (hj : j < l.length) :
    maskAt l a j = m.elim 0 fun b => cell b (a b + j) := by
  rw [maskAt_eq _ _ hj, h _ (List.getElem_mem hj)]
  cases m with
  | none => rfl
  | some b => simp only [Option.elim]; rw [masksIn_all fun c hc => h c (List.mem_of_mem_take hc), if_pos rfl, List.length_take, min_eq_left hj.le]
theorem holdsQ_length {l : List U32} {n x} (h : HoldsQ l n x) : l.length = n := by simpa [nats] using congrArg List.length h
theorem holdsQ_piece {l : List U32} {n x} (h : HoldsQ l n x) {a k : ℕ} (hk : a + k ≤ n) {y : Vals} (e : ∀ j < k, (y j).2 = (x (a + j)).2) :
    HoldsQ (l.slice a (a + k)) k y := by
  have ln := holdsQ_length h
  refine List.ext_getElem (by simp [nats, List.slice, ln]; omega) fun j h1 h2 => ?_
  have hj : j < k := by simpa using h2
  have := congrArg (·[a + j]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show a + j < l.length by omega), List.getElem?_range (show a + j < n by omega),
    Option.map_some, Option.some.injEq] at this
  simp only [nats, List.slice, List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range, this, e j hj]
theorem candidate_nil {F : Type} {v : Slice F} (h : v.val = []) (c : Usize) : plain.Plain.candidate v c ⦃ s => s.val = [] ⦄ := by
  unfold plain.Plain.candidate
  step as ⟨b, hb⟩
  rw [if_pos (by simp [hb, h])]; exact (spec_ok _).2 h
theorem candidate_q {v : Slice U32} {n x} (h : HoldsQ v.val n x) (c : Usize) (hc : 2816 * c.val + 2816 ≤ n) {y : Vals}
    (e : ∀ j < 2816, (y j).2 = (x (2816 * c.val + j)).2) : plain.Plain.candidate v c ⦃ s => HoldsQ s.val 2816 y ⦄ := by
  have cd := coords; have := holdsQ_length h
  unfold plain.Plain.candidate
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb]; intro e; simp [e] at this; omega)]
  step as ⟨i, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  rw [cd] at h0 h2
  step as ⟨s, es⟩
  rw [es, show i2.val = i.val + 2816 by omega, h0]; exact holdsQ_piece h hc e
theorem points_of {role : Role} {l : List U64} {n f} {x : Vals} (h : if role = .follower then l = [] else Fps l n f) (e : ∀ k < n, f k = (x k).1) :
    PointsP role l n x := by
  unfold PointsP; split
  · next c => rwa [if_pos c] at h
  · next c => rw [if_neg c] at h; exact (h.congr e).holds

/-- No output is set. -/
def Blank (o : prepare.Outputs) : Prop := o.attempts.val = [] ∧ (show alloc.vec.Vec U64 from o.extra.1).val = [] ∧ (show alloc.vec.Vec U32 from o.extra.2).val = []
/-- The public values that all parties hold before step s. word holds the images. -/
structure Told (p : plain.Plain) (K : ℕ) (D : Data) (word : Vals) (s : ℕ) : Prop where
  images : 1 ≤ s → HoldsQ p.images.val (1536 * K) word
  nonces : 2 ≤ s → Fps p.nonces.val (2816 * K) fun n => shownIn D.y (n / 2816) (n % 2816)
  correlations : 3 ≤ s → ∃ cor, Fps p.correlations.val (256 * K) cor ∧ ∀ τ < K, ∀ k < 256,
    D.u τ k = cell true (5632 * K + 2816 + (256 * τ + k)) + cor (256 * τ + k) • (1 : Affine)
  blank : Blank p.outputs

theorem keep_loop_spec (hp : IsPlain t K) {p : plain.Plain} {D : Data} {word : Vals} (hT : Told p K D word 6) (e : prepare.Early)
    (ha : e.task.attempts.val = K) {r₃ : Broadcast G} (hA : AuditIs e.audit t r₃) {g : engine.Engine} (hg : Dealt role g t i o)
    (opened : alloc.vec.Vec U64) (z : List (Fp × Affine)) {y : ℕ → Fp} (ho : Fps opened.val (244 * K) y) (hs : ∀ j < 2 * K, shownOf z j = y j)
    (hz : ∀ j < 242 * K, heldOf z (2 * K + j) = cell true (5632 * K + 2816 + 256 * K + j) + y (2 * K + j) • (1 : Affine))
    (first : Usize) (hf : first.val = 5632 * K + 2816) : let out := lastOuts K (candidateOf t r₃) D z
    plain.Plain.keep_loop e ⟨0#usize, e.task.attempts⟩ p.images p.nonces p.correlations p.outputs.attempts e.audit opened g.sizes g.own g.work
      g.plain_q g.kept.1 g.kept.2 g.next_kept g.claim g.folded g.z g.h g.fits first ⦃ v => v.val.length = K ∧ ∀ τ (h : τ < v.val.length),
        Option.Rel (fun m x => MadeIs role ((keptOf t r₃ out).out i o) word τ x m) v.val[τ] (out.revealed τ) ⦄ := by
  intro out
  have E := evals_at (ptsOf t i o)
  have sz := hp.size; have cd := coords; have nv := Key.n_val'
  obtain ⟨cor, hc, hu⟩ := hT.correlations (by omega)
  have him := hT.images (by omega); have hn := hT.nonces (by omega)
  have cnt := hp.counts.2
  have c1 : (t.plan.count t true).1 = 6130 * K + 2824 + t.macCount.1 := by rw [cnt]
  unfold plain.Plain.keep_loop
  refine span_loop _ (fun n (v : alloc.vec.Vec (Option prepare.Made)) => v.val.length = n ∧ ∀ τ (h : τ < v.val.length),
      Option.Rel (fun m x => MadeIs role ((keptOf t r₃ out).out i o) word τ x m) v.val[τ] (out.revealed τ)) _ _ _ _ (by simp)
    ⟨by simp [hT.blank.1], fun τ h => absurd h (by simp [hT.blank.1])⟩ (fun τ it it' v _ hτ en I => ?_) fun it it' v en I => by
      unfold plain.Plain.keep_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ha ▸ I⟩
  obtain ⟨l, I⟩ := I
  have hτ : τ.val < K := ha ▸ hτ
  have push : ∀ x : Option prepare.Made, Option.Rel (fun m x => MadeIs role ((keptOf t r₃ out).out i o) word τ.val x m) x (out.revealed τ.val) →
      (do let v4 ← alloc.vec.Vec.push v x; ok (ControlFlow.cont (it', v4))) ⦃ r => ∃ s' : alloc.vec.Vec (Option prepare.Made),
        r = (ControlFlow.cont (it', s') : ControlFlow _ (alloc.vec.Vec (Option prepare.Made))) ∧ s'.val.length = τ.val + 1 ∧ ∀ τ (h : τ < s'.val.length),
        Option.Rel (fun m x => MadeIs role ((keptOf t r₃ out).out i o) word τ x m) s'.val[τ] (out.revealed τ) ⦄ := fun x hx =>
    spec_bind (push_eq v x (by omega)) fun v4 e4 => (spec_ok _).2 ⟨v4, rfl, by simp [e4, l], fun j hj => by
      simp only [e4] at hj ⊢
      by_cases c : j < v.val.length
      · rw [List.getElem_append_left c]; exact I j c
      · obtain rfl : j = τ.val := by simp at hj; omega
        rw [List.getElem_append_right (by omega)]; simpa using hx⟩
  obtain ⟨lt, el, l2⟩ := hp.live_lt hA τ.val hτ
  unfold plain.Plain.keep_loop.body
  simp only [en, bind_tc_ok, Moulin.secret_deref, Moulin.secret_new]
  step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  refine spec_bind (first_one_spec _ i2 i4 (n := 244 * K) (f := y) (by rw [deref_val]; exact ho) (by omega) (by omega)) fun c ⟨c0, c2, c3, c4⟩ => ?_
  step as ⟨lv, hlv⟩
  rw [← hlv] at el
  refine spec_bind (candidate_spec (by rw [deref_val]; exact hn) τ (by omega)) fun s8 h8 => spec_bind (fp_to_vec s8) fun told htold => ?_
  have ht : Fps told.val 2816 (shownIn D.y τ.val) := htold ▸ h8.congr fun k hk => by
    rw [show (2816 * τ.val + k) / 2816 = τ.val by omega, show (2816 * τ.val + k) % 2816 = k by omega]
  step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
  have fd : ([2 * τ.val, 2 * τ.val + 1].find? (shownOf z · = 1)) = if c.val = 2 * τ.val + 2 then none else some c.val := by
    simp only [List.find?_cons, List.find?_nil, hs _ (show 2 * τ.val < 2 * K by omega), hs _ (show 2 * τ.val + 1 < 2 * K by omega)]
    by_cases a0 : c.val = 2 * τ.val
    · have := c4 (by omega); rw [a0] at this; simp [this, a0]
    · have n0 := c3 (2 * τ.val) (by omega) (by omega)
      by_cases a1 : c.val = 2 * τ.val + 1
      · have := c4 (by omega); rw [a1] at this; simp [this, a1, n0]
      · simp [n0, c3 (2 * τ.val + 1) (by omega) (by omega), show c.val = 2 * τ.val + 2 by omega]
  have co : coinsOf K z τ.val = if c.val = 2 * τ.val + 2 then none else some (heldOf (((z.drop (2 * K)).drop (121 * c.val)).take 121)) := by
    rw [coinsOf, if_pos hτ, fd]; split <;> rfl
  split
  · next q =>
    refine push none ?_
    simp only [out, lastOuts, outsOf, co, if_pos (show c.val = 2 * τ.val + 2 by rw [q]; omega)]; exact .none
  next q =>
  have q' : c.val ≠ 2 * τ.val + 2 := fun e => q (UScalar.eq_of_val_eq (by omega))
  rw [if_neg q'] at co
  refine spec_bind Key.len_k fun i7 h7 => ?_
  step as ⟨i8, h8'⟩; step as ⟨i9, h9⟩
  refine spec_bind Key.len_k fun i10 h10 => ?_
  step as ⟨i11, h11⟩
  rw [h7] at h8'; rw [h10, h9] at h11
  have lim := holdsQ_length him
  refine spec_bind (vec_range _ i8 i11 (by omega) (by omega)) fun s9 e9 => spec_bind (to_vec_q s9) fun v4 e4 => ?_
  step as ⟨i12, h12⟩
  rw [cd] at h12
  refine spec_bind (hg.unmasked i12 _ (by rw [deref_val]; exact ht) (by omega)) fun s11 p11 => ?_
  step as ⟨i13, h13⟩; step as ⟨i14, h14⟩; step as ⟨i15, h15⟩; step as ⟨i16, h16⟩; step as ⟨i17, h17⟩
  rw [nv] at h13 h15 h17
  refine spec_bind (fps_vec_range hc i15 i17 256 (by omega) (by omega)) fun s12 p12 =>
    spec_bind (hg.unmasked i14 _ p12 (by omega)) fun s13 p13 => ?_
  step as ⟨i18, h18⟩; step as ⟨i19, h19⟩; step as ⟨i20, h20⟩; step as ⟨i21, h21⟩; step as ⟨i22, h22⟩; step as ⟨i23, h23⟩
  step as ⟨i24, h24⟩; step as ⟨i25, h25⟩; step as ⟨i26, h26⟩; step as ⟨i27, h27⟩; step as ⟨i28, h28⟩; step as ⟨i29, h29⟩
  step as ⟨i30, h30⟩; step as ⟨i31, h31⟩
  rw [nv] at h18; rw [h20] at h21; rw [h24] at h25; rw [h29, h28] at h30
  refine spec_bind (fps_vec_range ho i26 i31 121 (by omega) (by omega)) fun s14 p14 =>
    spec_bind (hg.unmasked i22 _ p14 (by omega)) fun s15 p15 => ?_
  have some' : out.revealed τ.val = some (shownIn D.y τ.val) := by simp only [out, lastOuts, outsOf, co]; rfl
  refine spec_bind (Pₘ := fun s => PointsQ role s.val 2816 ((keptOf t r₃ out).out i o (.nonce τ.val))) ?_ fun s17 p17 =>
    spec_bind (to_vec_q s17) fun v6 e6 => push _ ?_
  · unfold PointsQ
    split
    · next c => subst c; exact candidate_nil (by rw [deref_val]; exact hg.kept_nil.2) _
    · next c =>
      refine candidate_q (by rw [deref_val]; exact hg.keptQ c) lv (by rw [cnt]; dsimp only; omega) fun j hj => ?_
      simp only [keptOf, some', Option.isSome_some, hj, and_self, if_true, el]
  rw [some']
  refine .some ⟨?_, .inl ht.holds, points_of p11 fun k hk => ?_, points_of p13 fun k hk => ?_, points_of p15 fun k hk => ?_, e6 ▸ p17⟩
  · show HoldsQ v4.val _ _
    rw [e4, e9, show i11.val = i8.val + 1536 by omega, h8']; exact holdsQ_piece him (by omega) fun _ _ => rfl
  · simp only [keptOf, out, lastOuts, outsOf, co, Option.elim, noncesDone, nonceOf, below, if_pos hk, held_eq]
    rw [h12, el]; exact congrArg _ (mul_one _).symm
  · simp only [keptOf, out, lastOuts, outsOf, co, Option.elim, noncesDone, held_eq, hu τ.val hτ k hk]
    rw [h14, h13, hf, h15, Nat.add_assoc]; exact congrArg _ (mul_one _).symm
  · simp only [keptOf, out, lastOuts, outsOf, co, Option.getD_some, held_eq]
    rw [heldOf_piece _ _ _ _ hk, heldOf_drop, hz _ (by omega), show i22.val + k = 5632 * K + 2816 + 256 * K + (121 * c.val + k) by omega,
      show i26.val + k = 2 * K + (121 * c.val + k) by omega]
    exact congrArg _ (mul_one _).symm
end Refine.Helped.Plain
