import Frm.InvLive
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Ky Pk In X O HX HY Ω Z A C α : Type} {D : Cls Ky Pk Unit In X O HX HY} {n : Nat}

/-- Run U at the adversary's interface, read the key and slot 0 for party i, and test them against the result of U. -/
def probe (i : Pt) (U : Prog A C α) (p : α → X → X → Bool) : Prog ((Pt × Nat) ⊕ A) (Option (Pub Pt Pk Unit × X) ⊕ C) Bool :=
  (inR U).bind fun d => .ask (.inl (i, 0)) fun r => .ask (.inl (i, 1)) fun r' => .ret <| match r, r' with
    | .inl (some a), .inl (some b) => p d a.2 b.2
    | _, _ => false
def seen (p : X → X → Bool) : Option (Pub Pt Pk Unit × X) → Option (Pub Pt Pk Unit × X) → Bool
  | some a, some b => p a.2 b.2
  | _, _ => false
theorem probe_run (R : Src Pt (Pub Pt Pk Unit) X A C) (rd : R.σ → SSt Pt Ky Unit X) (h : ∀ s q, R.hon s q = .pure (ans D (rd s) q.1 q.2, s))
    (i : Pt) (U : Prog A C α) (p) : ((probe i U p).out R.sys).Pr id =
      R.init.E fun s => (U.run R.adv s).E fun r => ind (seen (p r.1) (ans D (rd r.2) i 0) (ans D (rd r.2) i 1)) := by
  refine (E_out _ _ _).trans (E_congr _ fun s => (E_run_bind _ _ _ _ _).trans ((run_inR R U s _).trans (E_congr _ fun r => ?_)))
  simp only [Prog.run, E_bind, E_map, h, E_pure, id]
  cases ans D (rd r.2) i 0 <;> cases ans D (rd r.2) i 1 <;> rfl

theorem slot_zero (hn : 0 < n) {β : Type} (d : Dist β) (b : β) {G : β → Rat} (h0 : ∀ x, 0 ≤ G x) :
    (prodF (fun _ => d) (fun _ => b) (List.range n)).E (fun w => G (w 0)) ≤ d.E G ∧
      (d.mass = 1 → (prodF (fun _ => d) (fun _ => b) (List.range n)).E (fun w => G (w 0)) = d.E G) := by
  rw [prodF_extract _ _ List.nodup_range (List.mem_range.2 hn) b]
  simp only [setAt_self]
  refine ⟨E_mono _ fun x => E_le_const _ (h0 x) fun _ _ => Rat.le_refl, fun h => E_congr _ fun x => ?_⟩
  rw [E_const, prodF_mass _ fun j => by unfold setAt; split; exact mass_pure _; exact h, Rat.one_mul]

/-- **A simulator does not see the slots**: on the source, a test passes no more often than on a fresh slot. -/
theorem blind (hn : 0 < n) (σ : Simu A C (SA Pt) (SC Pk Unit)) (i : Pt) (U : Prog A C α) (p : α → X → X → Bool) {β : Ky → Rat}
    (h0 : ∀ k, 0 ≤ β k) (hβ : ∀ k d, (D.slot k).Pr (fun x => p d (D.kval k) x.2) ≤ β k) :
    ((probe i U p).out (σ.on (D.src n)).sys).Pr id ≤ D.gen.E β := by
  rw [probe_run (D := D) (σ.on (D.src n)) (·.2) (fun s q => by
    show Dist.map _ (Dist.pure _) = _
    simp [Dist.map, Dist.bind, Dist.pure])]
  refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_bind D.gen (fun k => (D.slots k n).map fun xs =>
    ({ k := k, xs := xs } : SSt Pt Ky Unit X)) _))) (E_mono _ fun k => ?_)
  let s0 : SSt Pt Ky Unit X := { k := k, xs := fun _ => ((), D.x0) }
  refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans (E_mono _ (g := fun xs => ((U.via σ.step σ.t0).run (D.src n).adv s0).E
    fun r => ind (p r.1.1 (D.kval k) (xs 0).2)) fun xs => ?_) ?_)
  · refine Rat.le_trans (le_of_eq' (E_run_via σ.step (D.src n).adv U σ.t0 _ _).symm) ?_
    refine run_sim (fun s s' : SSt Pt Ky Unit X => s.k = k ∧ s'.k = k ∧ s.xs = xs ∧ s'.given = s.given ∧ s'.sets = s.sets ∧ s'.handed = s.handed)
      (fun s s' q h f f' hf _ => ?_) _ { k := k, xs := xs } s0 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ _ _ (fun x t t' h => ?_) fun _ => ind_nonneg _
    · obtain ⟨k1, x1, g1, s1, h1⟩ := s; obtain ⟨k2, x2, g2, s2, h2⟩ := s'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [E_pure]
      cases q <;> dsimp only <;> (try split) <;> exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, -, rfl, -⟩ := h
      simp only [ans]
      split <;> split <;> (try cases t.sets 0) <;> first | exact Rat.le_refl | exact ind_nonneg _
  · rw [E_comm]
    exact E_le_const _ (h0 k) fun r _ => Rat.le_trans
      (slot_zero hn (D.slot k) _ (G := fun x => ind (p r.1.1 (D.kval k) x.2)) fun _ => ind_nonneg _).1 (hβ k _)
theorem error_ge {R : Src Pt (Pub Pt Pk Unit) X A C} {σ} {δ a b : Rat} (h : Realizes δ R σ (D.src n)) (T : Prog _ _ Bool)
    (ha : a ≤ (T.out R.sys).Pr id) (hb : (T.out (σ.on (D.src n)).sys).Pr id ≤ b) : a - b ≤ δ := by
  have : (T.out R.sys).Pr id ≤ (T.out (σ.on (D.src n)).sys).Pr id + δ := h _ T _ Ev.test_id
  grind

/-- See the opened values of run 0, fix f of them as the returned values, return the opened values, and have key and slot handed to party i. -/
def fetch (i : Pt) (z0 : Z) (f : Z → Z) : Prog (BA Pt Z) (BC Pk Z) Z :=
  .ask (.reveal 0) fun r => let z := match r with | .vals z => z | _ => z0
    .ask (.fix 0 (f z)) fun _ => .ask (.src (.give i)) fun _ => .ask (.src (.new 0 [i])) fun _ => .ask (.src (.hand 0 i)) fun _ => .ret z
/-- **On the true values the box hands out the outputs of the run**, exactly if these values pass the test. -/
theorem box_hands (hn : 0 < n) (B : Round D Ω Z) (hd : B.draw.mass = 1) (i : Pt) (p : Z → X → X → Bool) :
    ((probe i (fetch i B.z0 id) p).out (B.box n).sys).Pr id = D.gen.E fun k => B.draw.E fun w =>
      ind (decide (B.test (B.sh k w)) && p (B.sh k w) (D.kval k) (B.out w (B.sh k w))) := by
  rw [probe_run (D := D) (B.box n) (·.2.2) fun _ _ => rfl]
  refine (E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun k => (E_map _ _ _).trans ?_))
  rw [← (slot_zero hn B.draw B.w0 (G := fun w => ind (decide (B.test (B.sh k w)) && p (B.sh k w) (D.kval k) (B.out w (B.sh k w))))
    fun _ => ind_nonneg _).2 hd]
  refine E_congr _ fun w => ?_
  by_cases ht : B.test (B.sh k (w 0)) <;> simp [fetch, Round.box, Prog.run, Round.own, hn, ht, put, ans, seen]
theorem box_probe (hn : 0 < n) (B : Round D Ω Z) (hd : B.draw.mass = 1) (ht : ∀ z, B.test z) (i : Pt) (p : Z → X → X → Bool) :
    ((probe i (fetch i B.z0 id) p).out (B.box n).sys).Pr id =
      D.gen.E fun k => B.draw.E fun w => ind (p (B.sh k w) (D.kval k) (B.out w (B.sh k w))) := by
  rw [box_hands hn B hd]; simp [ht]

/-- The box without its check: slot a holds the outputs for the values that the adversary returns. -/
noncomputable def Round.loose (B : Round D Ω Z) (n : Nat) : Src Pt (Pub Pt Pk Unit) X (BA Pt Z) (BC Pk Z) where
  σ := Fx Z × (Nat → Ω) × SSt Pt Ky Unit X
  init := D.gen.bind fun k => (prodF (fun _ => B.draw) (fun _ => B.w0) (List.range n)).map fun w =>
    (fun _ => none, w, { k := k, xs := fun _ => ((), D.x0) })
  hon s q := .pure (ans D s.2.2 q.1 q.2, s)
  adv s q := match q with
    | .reveal a => .pure (if a < n then .vals (B.sh s.2.2.k (s.2.1 a)) else .bit false, s)
    | .fix a z => .pure (if s.1 a = none then
        (.bit true, (put s.1 a (some z), s.2.1, { s.2.2 with xs := put s.2.2.xs a ((), B.out (s.2.1 a) z) })) else (.bit false, s))
    | .src q => if ∀ a i, q = .hand a i → ∃ z, s.1 a = some z ∧ B.test z then
        ((D.src n).adv s.2.2 q).map fun r => (.src r.1, (s.1, s.2.1, r.2)) else .pure (.bit false, s)
theorem loose_probe (hn : 0 < n) (B : Round D Ω Z) (hd : B.draw.mass = 1) (ht : ∀ z, B.test z) (i : Pt) (f : Z → Z) (p : Z → X → X → Bool) :
    ((probe i (fetch i B.z0 f) p).out (B.loose n).sys).Pr id =
      D.gen.E fun k => B.draw.E fun w => ind (p (B.sh k w) (D.kval k) (B.out w (f (B.sh k w)))) := by
  rw [probe_run (D := D) (B.loose n) (·.2.2) fun _ _ => rfl]
  refine (E_bind D.gen (fun k => (prodF (fun _ => B.draw) (fun _ => B.w0) (List.range n)).map fun w =>
    ((fun _ => none, w, { k := k, xs := fun _ => ((), D.x0) }) : Fx Z × (Nat → Ω) × SSt Pt Ky Unit X)) _).trans
    (E_congr _ fun k => (E_map _ _ _).trans ?_)
  rw [← (slot_zero hn B.draw B.w0 (G := fun w => ind (p (B.sh k w) (D.kval k) (B.out w (f (B.sh k w))))) fun _ => ind_nonneg _).2 hd]
  refine E_congr _ fun w => ?_
  simp [fetch, Round.loose, Prog.run, hn, ht, put, ans, seen]

open Lean.Grind
variable {K G G₂ : Type} [Field K] [Mod K G] [Mod K G₂] {u : List K} (hu : All u) (pt : In → HX)
omit [Field K] in
theorem point (hu : All u) (c : K) : (unif u).Pr (fun x => decide (x = c)) = (u.length : Rat)⁻¹ := by
  unfold Pr
  rw [E_unif, lsum_congr (g := fun x => if c = x then 1 else 0) fun x _ => by by_cases e : x = c <;> simp [e, Ne.symm, eq_comm],
    lsum_ite_eq hu.nodup (hu.mem c) fun _ => 1, Rat.mul_one]

/-- The round for (ρ, ρ x) that opens the product with no mask. -/
noncomputable def bareRound (u : List K) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) (sim : Dist K) :
    Round (bbCls u g₂ pt g sc) K K := ⟨unif u, 0, 0, fun x ρ => ρ * x, fun _ => True, fun ρ d => (ρ, d, 0, 0), sim⟩
/-- The round for ECDSA with no test of k γ ≠ 0. -/
noncomputable def untested (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) (sim : Dist (K × K)) :
    Round (ecdsaLate u g conv pt hs) (K × K × K) (K × K) := { ecdsaRound u g conv pt hs with test := fun _ => True, sim := sim }
include hu
theorem guess (g₂ : G₂) (g : G) (sc : In → HY → K) (x d : K) :
    ((bbCls u g₂ pt g sc).slot x).Pr (fun e => decide (e.2.2.1 = d)) ≤ ind (decide (x = 0)) + (u.length : Rat)⁻¹ := by
  have nn : (0 : Rat) ≤ (u.length : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  by_cases c : x = 0
  · have := E_test_le_one ((bbCls u g₂ pt g sc).slot x) (test_ind fun e => decide (e.2.2.1 = d))
    simp only [c, decide_true, ind_true] at this ⊢; unfold Pr; grind
  · simp only [c, decide_false, ind_false, Rat.zero_add, ← point hu (d * x⁻¹)]
    simp only [Pr, bbCls, E_map]
    exact le_of_eq' (E_congr _ fun ρ => congrArg ind (decide_eq_decide.2 (by grind)))
/-- **The mask is needed.** With ρ x opened in the clear, each simulator has error at least 1 − 2 / |K|. -/
theorem product_mask_needed (hn : 0 < n) (i : Pt) (g₂ : G₂) (g : G) (sc : In → HY → K) (sim) {δ : Rat} {σ}
    (h : Realizes δ ((bareRound u g₂ pt g sc sim).box (Pt := Pt) n) σ ((bbCls u g₂ pt g sc).src n)) : 1 - 2 * (u.length : Rat)⁻¹ ≤ δ := by
  refine error_ge h (probe i (fetch i 0 id) fun d _ v => decide (v.2.1 = d)) (le_of_eq' ?_) (Rat.le_trans
    (blind hn σ i _ _ (β := fun x => ind (decide (x = 0)) + (u.length : Rat)⁻¹)
      (fun _ => Rat.add_nonneg (ind_nonneg _) (inv_nonneg' Rat.natCast_nonneg)) fun x d => guess hu pt g₂ g sc x d) (le_of_eq' ?_))
  · refine Eq.symm ((box_probe hn (bareRound u g₂ pt g sc sim) (mass_all hu) (fun _ => trivial) i _).trans ?_)
    simp only [bareRound, decide_true, ind_true]
    exact (E_congr _ fun _ => mass_all hu).trans (mass_all hu)
  · have := point hu 0
    show (unif u).E _ = _
    rw [E_add, E_const, mass_all hu]; unfold Pr at this; rw [this]; grind
/-- **The check on the opened values is needed.** If the adversary may return another value, each simulator has error 1. -/
theorem check_needed (hn : 0 < n) (i : Pt) (g₂ : G₂) (g : G) (sc : In → HY → K) {δ : Rat} {σ}
    (h : Realizes δ ((bbRound u g₂ pt g sc).loose (Pt := Pt) n) σ ((bbCls u g₂ pt g sc).src n)) : 1 ≤ δ := by
  have m : (bbRound u g₂ pt g sc).draw.mass = 1 := by
    unfold bbRound; exact mass_bind_supp (mass_all hu) fun _ _ => (Unif.map_mass _ _).trans (mass_all hu)
  have := error_ge (a := 1) (b := 0) h (probe i (fetch i 0 (· + 1)) fun _ x v => decide (v.2.1 ≠ v.1 * x.1)) (le_of_eq' ?_) (Rat.le_trans
    (blind hn σ i _ _ (β := fun _ => 0) (fun _ => Rat.le_refl) fun x d => ?_) (le_of_eq' (E_zero _)))
  · grind
  · refine Eq.symm ((loose_probe hn (bbRound u g₂ pt g sc) m (fun _ => trivial) i _ _).trans ?_)
    refine (E_congr _ fun x => (E_congr _ fun w => ?_).trans m).trans (mass_all hu)
    have : w.2 + (w.1 * x - w.2 + 1) ≠ w.1 * x := by grind
    exact congrArg ind (decide_eq_true this)
  · simp only [Pr, bbCls, E_map]
    exact le_of_eq' ((E_congr _ fun ρ => by simp).trans (E_zero _))
/-- **The test k γ ≠ 0 is needed**: without it a slot with k = 0 is handed out, and each simulator has error at least 1 / |K|. -/
theorem test_needed (hn : 0 < n) (i : Pt) (g : G) (conv : G → K) (hs : HY → K) (sim) {δ : Rat} {σ}
    (h : Realizes δ ((untested u g conv pt hs sim).box (Pt := Pt) n) σ ((ecdsaLate u g conv pt hs).src n)) : (u.length : Rat)⁻¹ ≤ δ := by
  have a := mass_all hu
  have m : (ecdsaRound u g conv pt hs).draw.mass = 1 := by
    unfold ecdsaRound; exact mass_bind_supp a fun _ _ => mass_bind_supp a fun _ _ => (Unif.map_mass _ _).trans a
  have := error_ge (a := (u.length : Rat)⁻¹) (b := 0) h (probe i (fetch i (0, 0) id) fun _ _ v => decide (v.1 = 0)) (le_of_eq' ?_)
    (Rat.le_trans (blind hn σ i _ _ (β := fun _ => 0) (fun _ => Rat.le_refl) fun x d => ?_) (le_of_eq' (E_zero _)))
  · grind
  · refine Eq.symm ((box_probe hn (untested u g conv pt hs sim) m (fun _ => trivial) i _).trans ?_)
    have ne := List.ne_nil_of_mem (hu.mem 0)
    simp only [untested, ecdsaRound, E_bind, E_map]
    exact (E_one (nz_ne hu) _).trans ((E_congr _ fun k => (E_one ne _).trans (E_one ne _)).trans (point hu 0))
  · simp only [Pr, ecdsaLate, E_map]
    exact le_of_eq' ((E_congr_supp fun k hk => by simp [supp_nz hk]).trans (E_zero _))
end Frm.Inv
