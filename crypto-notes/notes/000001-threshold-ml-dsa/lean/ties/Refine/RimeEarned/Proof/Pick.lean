import Refine.RimeEarned.Proof.Pick.Point
import Refine.RimeEarned.Proof.Pick.Found
/-! # The pick -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
theorem point_spec (h : IsRow x g.ρ) (base : Slice U16) (top : Slice U8) (sum fine : Slice U16) {u I} (o : Slice U32) {B : List ℕ}
    {pads : (ℕ → ℤ) × (ℕ → ℤ)} {j O}
    (hb : base.length = g.ρ.nP ∧ ∀ p < g.ρ.nP, (base.val[p]!).val = B[g.ρ.nP * j + p]! ∧ B[g.ρ.nP * j + p]! < 16 * g.ρ.steps p)
    (ht : top.length = g.ρ.nP ∧ ∀ p < g.ρ.nP, ((top.val[p]!).val : ℤ) = pads.1 (g.ρ.nP * j + p) % 16)
    (hs : sum.length = g.ρ.nR ∧ ∀ e ∈ nats sum.val, e < g.ρ.L'')
    (hf : fine.length = g.ρ.nR ∧ ∀ i < g.ρ.nR, ((fine.val[i]!).val : ℤ) = pads.2 (g.ρ.nR * j + i) ∧ pads.2 (g.ρ.nR * j + i) ≤ 17 * g.ρ.L'')
    (hu : IsPlaces g.ρ u I) (ho : IsImage g.ρ o.val O) : pick.point x base top sum fine u o
      ⦃ a => a.length = g.ρ.nP ∧ ∀ p < g.ρ.nP, ((a.val[p]!).val : ℤ) = g.point B pads j O I (nats sum.val) p ∧ (a.val[p]!).val < q ⦄ :=
  Choice.point_spec h base top sum fine o hb ht hs hf hu ho
theorem label_spec (C : Laws φ) (vw) (seeds : Slice U8) (j : Usize) (hs : seeds.length ≤ 2 ^ 20) (hj : j.val < 2 ^ 16) :
    pick.label vw seeds j ⦃ r => bytes r.val = φ.H "pick" [bytes vw.val, bytes seeds.val, le 2 j.val] ⦄ := Choice.label_spec C vw seeds j hs hj
open Basics Choice Picks in
theorem pick_spec (C : Laws φ) (h : IsGroup gx g) (mu label) (a : Slice U32) {A : ℕ → ℤ}
    (ha : a.length = g.ρ.nP ∧ ∀ p < g.ρ.nP, ((a.val[p]!).val : ℤ) = A p ∧ (a.val[p]!).val < q) {u I} (hu : IsPlaces g.ρ u I) :
    pick.pick gx mu label a u ⦃ (Option.Rel (IsPick φ g.ρ) · (g.pick φ (bytes mu.val) (number (bytes label.val)) A I)) ⦄ := by
  have z := h.row.sizes
  have hg := h.row.ng
  have hk := h.row.nk
  have zp := z.pick
  have hM : gx.moves.val.length = g.ρ.nl ∧ ∀ a < g.ρ.nl, ∀ i, (gx.moves.val[a]!).val.testBit i ↔ i ∈ moves[a]! := by
    have := moves_spec gx.row.listed (by rw [h.row.listed]; omega)
    rwa [h.tables.2.2.2.2.2.2, spec_ok, h.row.listed] at this
  generalize hm : (fun a : ℕ => moves[a]!) = M
  have hm' a := congrFun hm a
  simp only [hm'] at hM
  unfold pick.pick
  refine spec_bind (split_spec z a ha _ _ rfl rfl) fun ⟨w, v⟩ ⟨hw, hv⟩ => ?_
  generalize hX : (fun p => place (A p)) = X at hv
  generalize hW : (fun p => (A p + G / 2 - 1) / G) = W at hw
  have hw' : IsHigh g.ρ w.deref.val W := by rw [deref_val]; exact hw
  have hv' : IsCentred g.ρ v.deref.val X := by rw [deref_val]; exact hv
  refine spec_bind (near_spec z hu _ hv') fun s hs => ?_
  generalize hN : Group.near X I = N at hs
  generalize hc : (fun n => first (φ.shake (bytes mu.val ++ w1Encode g.ρ.P (polys g.ρ.k fun p => (W p + listed X N (M n) p) % 16)))
    (g.ρ.P.lambda / 4)) = ct
  refine spec_bind (candidates_spec C h mu _ _ hw' hv' hs hM (ct := ct) fun n => by rw [← hc]) fun f hf => ?_
  generalize hl' : (((List.range g.ρ.nl).filterMap fun n => (fit φ g.ρ (ct n)).map (n, ·)).take g.ρ.ng) = l at hf
  generalize hS : (fun y : ℕ × R => ∑ p ∈ range g.ρ.nP,
    tri (6 * g.ρ.T * 2 ^ 40 / g.ρ.weight I p).sqrt (G / 2 - |X p + times y.2 g.t₀ p - G * listed X N (M y.1) p|)) = S
  have e : g.pick φ (bytes mu.val) (number (bytes label.val)) A I = if l.length < g.ρ.ng then none else
      (l.find? fun y => l.countP (fun z => S z < S y ∨ S z = S y ∧ z.1 < y.1) = number (bytes label.val) % g.ρ.nk).map
        fun y => ⟨fun p => (W p + listed X N (M y.1) p) % 16, ct y.1, y.2⟩ := by
    subst hS hl' hc hN hW hX hm; rfl
  rw [e]
  dsimp only
  split
  · next c => rw [if_pos (by rw [← hf.1, ← hg]; simpa using c)]; exact (spec_ok _).2 .none
  next c =>
  have c : ¬ l.length < g.ρ.ng := by rw [← hf.1, ← hg]; simpa using c
  rw [if_neg c]
  refine spec_bind (widths_spec h.row hu) fun ws hws => ?_
  refine spec_bind (scores_spec z gx.low ⟨h.low.1, z.nP.2.2 ▸ h.low.2⟩ ws hws v hv hs f hf _ rfl) fun r ⟨r1, r2⟩ => ?_
  refine spec_bind (residue_spec label _ (by omega)) fun k ek => ?_
  have kl : k.val < g.ρ.nk := by rw [ek, hk]; exact Nat.mod_lt _ (by omega)
  refine spec_bind (ranked_spec r.deref (s := fun b => S l[b]!) (fun b hb => ?_) k (by rw [deref_val]; omega)) fun b ⟨b1, b2⟩ => ?_
  · rw [deref_val] at hb ⊢
    rw [r2 b (r1 ▸ hb), ← hS]
  rw [deref_val, r1] at b1 b2
  rw [find_rank l (hl' ▸ found_rises _ _ _) S (fun y z => S z < S y ∨ S z = S y ∧ z.1 < y.1) (fun _ _ => decide_eq_true_iff) _
    (fun _ => decide_eq_true_iff) (fun _ _ => rfl) b1 (by rw [b2, ek, hk])]
  refine spec_bind (vec_index f b (hf.1 ▸ b1)) fun y ey => ?_
  obtain ⟨y1, y2, y3, y4⟩ := hf.2 _ b1
  rw [← ey] at y1 y2 y3
  refine spec_bind (moved_spec _ _ hw' hv' hs y.n) fun m hm => ?_
  rw [move_listed X N y.n.hBounds y1] at hm
  refine spec_bind (rows_spec z m.deref (by rw [deref_val]; exact hm.1)) fun t ⟨t1, t2⟩ => ?_
  have clone {n : Usize} (a : Array U32 n) : core.array.CloneArray.clone core.clone.CloneU32 a = ok a := by
    obtain ⟨a', e', rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
    exact e'
  simp only [pick.Fit.Insts.CoreCloneClone.clone, clone, vec_clone, bind_tc_ok, spec_ok, Option.map_some]
  refine .some ⟨⟨t1, fun p hp => ⟨?_, Int.emod_lt_of_pos _ (by norm_num)⟩⟩, ⟨y2, by rw [← hc]; exact first_length _ _⟩, y3, y4⟩
  rw [t2 p hp, deref_val, hm.2 p hp]
end Refine.RimeEarned
