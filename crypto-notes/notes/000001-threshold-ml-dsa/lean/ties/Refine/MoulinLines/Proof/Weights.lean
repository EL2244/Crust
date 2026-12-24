import Refine.MoulinLines.Proof.Sizes
/-! # The weights of the levels -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

namespace Fits
variable {D : profile.Profile} {M : Profile} {first : Fin 3 → M.Line} (F : Fits D M first) (G : Good M first)
include F G
open layout

omit F G in
theorem entry_eq {ty : UScalarTy} (t : Std.Array (Std.Array (UScalar ty) 6#usize) 3#usize) {c r : ℕ} (hc : c < t.val.length)
    (hr : r < t.val[c].val.length) : t.val[c].val[r].val = entryAt t c r := by
  rw [entryAt, getElem!_pos t.val c hc, getElem!_pos t.val[c].val r hr]
omit F G in
theorem startAt_mono (c : ℕ) : Monotone (startAt D c) := monotone_nat_of_le_succ fun _ => Nat.le_add_right ..
omit F G in
theorem pickAt_past {c k n : ℕ} (h : startAt D c n ≤ k) : pickAt D c k n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pickAt, if_neg (by omega), ih ((startAt_mono c n.le_succ).trans h)]
omit F G in
/-- One run sets the weight of the levels that it covers. -/
theorem run_spec {β : Type} (c k n s len : Usize) (w : U64) (it : β) (hc : c.val < 3) (hn : n.val < 6) (hl : s.val + len.val < 128) :
    (if k ≥ s then do
        let i ← s + len
        let i1 ← if k < i then do let a1 ← D.weights.index_usize c; a1.index_usize n else ok w
        ok (i1, it)
      else ok (w, it)) ⦃ (x : U64) (it' : β) => it' = it ∧
        x.val = if s.val ≤ k.val ∧ k.val < s.val + len.val then entryAt D.weights c.val n.val else w.val ⦄ := by
  split
  · step as ⟨i, hi⟩
    split
    · step as ⟨a, ha⟩
      step as ⟨x, hx⟩
      subst ha hx
      rw [if_pos (by scalar_tac), entry_eq]
    · simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, by rw [if_neg (by scalar_tac)]⟩
  · exact (spec_ok _).2 ⟨rfl, by rw [if_neg (by scalar_tac)]⟩
theorem weight_loop_spec (c k : Usize) (hc : c.val < 3) :
    Profile.weight_loop ⟨0#usize, profile.RUNS⟩ D c k 1#u64 profile.SHORT ⦃ r => r.val = pickAt D c.val k.val 6 ⦄ := by
  have six : profile.RUNS.val = 6 := by unfold profile.RUNS; rfl
  refine index_loop _ (fun n (s : U64 × Usize) => s.1.val = pickAt D c.val k.val n ∧ s.2.val = startAt D c.val n) _ _ _ _
    (by simp) ⟨rfl, by unfold profile.SHORT; rfl⟩ ?_ ?_
  · rintro n it it' ⟨w, s⟩ hn e ⟨hw, hs⟩
    dsimp only at hw hs ⊢
    have hl : startAt D c.val n.val + entryAt D.lengths c.val n.val ≤ M.length :=
      F.stop _ hc ▸ startAt_mono (D := D) _ (show n.val + 1 ≤ 6 by omega)
    have := G.length.2
    simp only [Profile.weight_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨len, hlen⟩
    replace hlen : len.val = entryAt D.lengths c.val n.val := by subst ha hlen; exact entry_eq ..
    step with run_spec c k n s len w it' hc (by omega) (by omega) as ⟨x, it2, h2, hx⟩
    step as ⟨s', hs'⟩
    exact ⟨_, by rw [h2], by rw [hx, hw, hs, hlen]; rfl, by rw [hs', hs, hlen]; rfl⟩
  · rintro it it' ⟨w, s⟩ e ⟨hw, -⟩
    simp only [Profile.weight_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, six ▸ hw⟩
theorem weight_spec (c k : Usize) : layout.Profile.weight D c k ⦃ r => r.val = levelWeight M first c.val k.val ⦄ := by
  have three : profile.KINDS.val = 3 := by unfold profile.KINDS; rfl
  unfold layout.Profile.weight
  split
  · rw [levelWeight, dif_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have hc : c.val < 3 := by scalar_tac
  refine spec_mono (weight_loop_spec F G c k hc) fun r hr => ?_
  by_cases hk : k.val < M.length
  · rw [hr, F.picks _ hc _ hk]
  · rw [hr, pickAt_past (by rw [F.stop _ hc]; omega), levelWeight, dif_pos hc, if_neg (by omega)]; rfl
/-- The words hold the first n entries of the table of weights. -/
def Weighted (M : Profile) (first : Fin 3 → M.Line) (n : ℕ) (v : alloc.vec.Vec U64) : Prop :=
  (nats v.val).map Nat.cast = (List.range n).map fun i => levelWeight M first (i % 4) (i / 4)
theorem level_spec (k four : Usize) (out : alloc.vec.Vec U64) (h4 : four.val = 4) (hk : k.val < M.length)
    (h : Weighted M first (4 * k.val) out) :
    Profile.level_weights_loop0_loop0 ⟨0#usize, four⟩ D.prime D.levels D.directions D.mixed D.counts D.weights D.lengths
      D.own_short D.own_long D.attempts D.variance D.noise out k ⦃ Weighted M first (4 * (k.val + 1)) ⦄ := by
  refine index_loop _ (fun c => Weighted M first (4 * k.val + c)) _ _ _ _ (by simp) h ?_ ?_
  · intro c it it' v hc e hv
    have := G.length.2
    have hl : v.val.length = 4 * k.val + c.val := by simpa using congrArg List.length hv
    simp only [Profile.level_weights_loop0_loop0.body, e, bind_tc_ok]
    step with weight_spec F G c k as ⟨x, hx⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [Weighted, hv', nats_append, List.map_append, hv, ← add_assoc, List.range_succ, List.map_append]
    simp only [nats, List.map_cons, List.map_nil, hx]
    rw [show (4 * k.val + c.val) % 4 = c.val by omega, show (4 * k.val + c.val) / 4 = k.val by omega]
  · intro it it' v e hv
    simp only [Profile.level_weights_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rwa [h4] at hv⟩
theorem level_weights_spec : Profile.level_weights D ⦃ Weighted M first (4 * M.length) ⦄ := by
  have three : profile.KINDS.val = 3 := by unfold profile.KINDS; rfl
  have := G.length.2; have := F.levels
  unfold Profile.level_weights
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  refine index_loop _ (fun k => Weighted M first (4 * k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' v hk e hv
    simp only [Profile.level_weights_loop0.body, e, bind_tc_ok]
    step as ⟨four, h4⟩
    step with level_spec F G k four v (by omega) (by omega) hv as ⟨v', hv'⟩
    exact ⟨_, rfl, hv'⟩
  · intro it it' v e hv
    simp only [Profile.level_weights_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, F.levels ▸ hv⟩
end Fits
end Refine.MoulinLines
