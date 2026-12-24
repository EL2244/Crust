import Refine.RimeEarned.Proof.Fit
import Refine.RimeEarned.Proof.Moves
import Refine.RimeEarned.Proof.Pick.Value
import Refine.RimeEarned.Proof.Pick.Near
import Refine.RimeEarned.Proof.Pick.Score
import Refine.RimeEarned.Proof.Math.Ranks
/-! # Candidates and their ranks -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Choice
open Basics ControlFlow Picks
theorem rank_spec (v : Slice U32) {s : ℕ → ℕ} (hv : ∀ b < v.val.length, (v.val[b]!).val = s b) (a : Usize) (ha : a.val < v.val.length) :
    pick.rank v a ⦃ r => r.val = rank s v.val.length a.val ⦄ := by
  unfold pick.rank pick.rank_loop
  refine index_loop _ (fun k (c : Usize) => c.val = rank s k a.val ∧ c.val ≤ k) _ _ _ _ (by simp) ⟨rfl, le_rfl⟩ ?_ ?_
  · rintro b it it' c hb e ⟨c1, c2⟩
    have hb : b.val < v.val.length := by simpa using hb
    have := v.property
    simp only [pick.rank_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_index v b hb) fun y ey => spec_bind (slice_index v a ha) fun z ez => ?_
    have vy : y.val = s b.val := by rw [ey, hv _ hb]
    have vz : z.val = s a.val := by rw [ez, hv _ ha]
    refine spec_bind (Pₘ := fun r : Span × Bool => r.1 = it' ∧ (r.2 = true ↔ s b.val < s a.val ∨ s b.val = s a.val ∧ b.val < a.val)) ?_ ?_
    · split
      · next d => exact (spec_ok _).2 ⟨rfl, iff_of_true rfl (.inl (by rw [← vy, ← vz]; exact d))⟩
      · next d =>
        have d : ¬ s b.val < s a.val := by rw [← vy, ← vz]; exact d
        refine spec_bind (slice_index v b hb) fun y' ey' => spec_bind (slice_index v a ha) fun z' ez' => ?_
        rw [ey', ez', ← ey, ← ez]
        split
        · next d' => simp [d, ← vy, ← vz, d']
        · next d' =>
          have : s b.val ≠ s a.val := by rw [← vy, ← vz]; exact fun k => d' (UScalar.eq_of_val_eq k)
          simp [d, this]
    · rintro ⟨_, t⟩ ⟨rfl, ht⟩
      have : (core.convert.num.FromUsizeBool.from t).val = if s b.val < s a.val ∨ s b.val = s a.val ∧ b.val < a.val then 1 else 0 := by
        rw [bool_size, ← if_congr ht rfl rfl]; cases t <;> rfl
      dsimp only
      step as ⟨c', ec⟩
      refine ⟨_, rfl, by rw [ec, this, c1, rank, rank, sum_range_succ], ?_⟩
      split_ifs at this <;> omega
  · rintro it it' c e ⟨c1, -⟩
    simp only [pick.rank_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using c1⟩
theorem ranked_spec (v : Slice U32) {s : ℕ → ℕ} (hv : ∀ b < v.val.length, (v.val[b]!).val = s b) (u : Usize) (hu : u.val < v.val.length) :
    pick.ranked v u ⦃ r => r.val < v.val.length ∧ rank s v.val.length r.val = u.val ⦄ := by
  obtain ⟨a, ha, ea⟩ := rank_onto (s := s) hu
  unfold pick.ranked pick.ranked_loop
  refine index_loop _ (fun k (c : Usize) => a < k → c.val = a) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro b it it' c hb e hc
    have hb : b.val < v.val.length := by simpa using hb
    simp only [pick.ranked_loop.body, e, bind_tc_ok]
    refine spec_bind (rank_spec v hv b hb) fun r er => ?_
    split
    · next d => exact (spec_ok _).2 ⟨_, rfl, fun _ => rank_inj hb ha (by rw [← er, d, ea])⟩
    · next d =>
      refine (spec_ok _).2 ⟨_, rfl, fun k => hc ?_⟩
      have : a ≠ b.val := fun k => d (UScalar.eq_of_val_eq (by rw [er, ← k, ea]))
      omega
  · rintro it it' c e hc
    simp only [pick.ranked_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc (by simpa using ha)]; exact ⟨ha, ea⟩⟩

/-- c holds the ranks, the value and c' of a fit candidate, where M gives the ranks and ct the values. -/
def IsCandidate (φ : Fns) (ρ : Row) (M : ℕ → List ℕ) (ct : ℕ → Bytes) (c : pick.Candidate) (y : ℕ × R) : Prop :=
  (∀ i, c.n.val.testBit i ↔ i ∈ M y.1) ∧ bytes c.ctilde.val = ct y.1 ∧ IsFit ρ c.fit y.2 ∧ fit φ ρ (ct y.1) = some y.2
def AreCandidates (φ : Fns) (ρ : Row) (M : ℕ → List ℕ) (ct : ℕ → Bytes) (v : List pick.Candidate) (l : List (ℕ × R)) : Prop :=
  v.length = l.length ∧ ∀ i < l.length, IsCandidate φ ρ M ct v[i]! l[i]!
theorem candidates_spec (C : Laws φ) (h : IsGroup gx g) (mu) (w : Slice U8) (v : Slice I32) {W X N} (hw : IsHigh g.ρ w.val W)
    (hv : IsCentred g.ρ v.val X) {s} (hs : IsNear g.ρ s N) {M : ℕ → List ℕ}
    (hM : gx.moves.val.length = g.ρ.nl ∧ ∀ a < g.ρ.nl, ∀ i, (gx.moves.val[a]!).val.testBit i ↔ i ∈ M a) {ct : ℕ → Bytes}
    (hc : ∀ n, ct n = first (φ.shake (bytes mu.val ++ w1Encode g.ρ.P (polys g.ρ.k fun p => (W p + listed X N (M n) p) % 16)))
      (g.ρ.P.lambda / 4)) :
    pick.candidates gx mu w v s ⦃ r => AreCandidates φ g.ρ M ct r.val
      (((List.range g.ρ.nl).filterMap fun n => (fit φ g.ρ (ct n)).map (n, ·)).take g.ρ.ng) ⦄ := by
  have big := @usize_big
  have hg := h.row.ng
  have hz := h.row.sizes.pick
  have hn : gx.moves.len.val = g.ρ.nl := by rw [vec_len_val, hM.1]
  unfold pick.candidates pick.candidates_loop
  generalize hF : (fun n => (fit φ g.ρ (ct n)).map (n, ·)) = F
  refine loop.spec_decr_nat (fun y => g.ρ.nl - y.2.val) (fun y => y.2.val ≤ g.ρ.nl ∧ y.1.val.length ≤ g.ρ.ng ∧
    AreCandidates φ g.ρ M ct y.1.val ((List.range y.2.val).filterMap F)) _ _ _ ?_ ⟨by simp, by simp, by simp [AreCandidates]⟩
  rintro ⟨out, n⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold pick.candidates_loop.body
  dsimp only
  split
  · next c =>
    have c : n.val < g.ρ.nl := hn ▸ c
    split
    · next d =>
      have d : out.val.length < g.ρ.ng := by rw [← hg]; simpa using d
      refine spec_bind (vec_index gx.moves n (by omega)) fun b eb => ?_
      have hb := hM.2 _ c
      rw [← eb] at hb
      refine spec_bind (moved_spec w v hw hv hs b) fun m hm => ?_
      rw [move_listed X N b.hBounds hb] at hm
      refine spec_bind (tilde_spec h.row) fun len el => ?_
      refine spec_bind (value_spec C h.row.sizes mu _ (W := fun p => W p + listed X N (M n.val) p) (by rw [deref_val]; exact hm) len)
        fun t ht => ?_
      rw [el, ← hc] at ht
      refine spec_bind (fit_spec C h.row h.tables.2.2.2.1 t.deref) fun o ho => ?_
      rw [deref_val, ht] at ho
      refine spec_bind (Pₘ := fun r : alloc.vec.Vec pick.Candidate => r.val.length ≤ g.ρ.ng ∧
        AreCandidates φ g.ρ M ct r.val ((List.range (n.val + 1)).filterMap F)) ?_ fun r hr => ?_
      · rw [List.range_succ, List.filterMap_append, List.filterMap_cons, show F n.val = (fit φ g.ρ (ct n.val)).map (n.val, ·) by rw [← hF]]
        generalize hy : fit φ g.ρ (ct n.val) = y at ho
        cases ho with
        | none => exact (spec_ok _).2 ⟨h2, by simpa using h3⟩
        | some ho =>
          dsimp only
          refine spec_bind (vec_index gx.moves n (by omega)) fun b' eb' => ?_
          step as ⟨r, er⟩
          refine ⟨by rw [er]; simp; omega, by rw [er]; simp [h3.1], fun i hi => ?_⟩
          simp only [Option.map_some, List.filterMap_nil] at hi ⊢
          rw [er, get_concat, get_concat, h3.1]
          split
          · exact ⟨eb' ▸ hM.2 _ c, ht, ho, hy⟩
          · exact h3.2 i (by simp at hi; omega)
      · step as ⟨n', en⟩
        exact ⟨by omega, hr.1, by rw [en]; exact hr.2, by omega⟩
    · next d =>
      have d : ¬ out.val.length < g.ρ.ng := by rw [← hg]; simpa using d
      refine (spec_ok _).2 ?_
      dsimp only
      rwa [take_found F h1 (h3.1 ▸ h2) (.inr (by have := h3.1; omega))]
  · next c =>
    have c : ¬ n.val < g.ρ.nl := hn ▸ c
    refine (spec_ok _).2 ?_
    dsimp only
    rwa [take_found F h1 (h3.1 ▸ h2) (.inl (by omega))]
/-- The second loop of pick. -/
theorem scores_spec (hρ : ρ.Sizes) (low : alloc.vec.Vec SignedPoly) {T} (hl : Holds ρ.k low.val T ∧ Within (256 * ρ.k) 4096 T)
    (ws : alloc.vec.Vec pick.Width) {w} (hw : IsWidths ρ ws.val w) (v : alloc.vec.Vec I32) {X N} (hv : IsCentred ρ v.val X) {s}
    (hs : IsNear ρ s N) (f : alloc.vec.Vec pick.Candidate) {M ct l} (hf : AreCandidates φ ρ M ct f.val l) (o : alloc.vec.Vec U32) (ho : o.val = []) :
    pick.pick_loop1 ⟨0#usize, f.len⟩ low v s f ws o ⦃ r => r.val.length = l.length ∧ ∀ b < l.length, (r.val[b]!).val =
      ∑ p ∈ range ρ.nP, tri (w p) (G / 2 - |X p + times l[b]!.2 T p - G * listed X N (M l[b]!.1) p|) ⦄ := by
  unfold pick.pick_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = k ∧ ∀ b < k, (r.val[b]!).val =
      ∑ p ∈ range ρ.nP, tri (w p) (G / 2 - |X p + times l[b]!.2 T p - G * listed X N (M l[b]!.1) p|)) _ _ _ _ (by simp) ⟨by simp [ho], by simp⟩ ?_ ?_
  · rintro b it it' r hb e ⟨r1, r2⟩
    have hb : b.val < f.val.length := by simpa using hb
    have := f.property
    simp only [pick.pick_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_index f b hb) fun c ec => ?_
    have hc := hf.2 b.val (hf.1 ▸ hb)
    rw [← ec] at hc
    refine spec_bind (score_spec hρ _ (T := T) (by rw [deref_val]; exact hl) _ (by rw [deref_val]; exact hw) _ (by rw [deref_val]; exact hv) hs c
      hc.2.2.1.1) fun y ey => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, by rw [er]; simp [r1], fun j hj => ?_⟩
    rw [er, get_concat]
    split
    · next d => rw [d, r1, ey, move_listed X N c.n.hBounds hc.1]
    · exact r2 j (by omega)
  · rintro it it' r e hr
    simp only [pick.pick_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, hf.1] at hr⟩
end Choice
end Refine.RimeEarned
