import ExactSeeds.Proof.ReduceTrueCalls
import ExactSeeds.Proof.ValuesTools
/-! # Low, on the true wires and on the table -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx} {L : Ledger X} {h : Held X.ρ} {y : Nonces} {T : Tab (Cell.V (X := X))} {a : Name}

theorem both_sub_top (x : Fq) : ((both x : Fq) - ((top x).val : Fq)) * (16 : Fq)⁻¹ = (kappa x : Fq) := by
  have u : (16 : Fq) * (16 : Fq)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 16 (by norm_num [q])
  have e : ((both x : ℤ) : Fq) - ((top x).val : Fq) = (kappa x : Fq) * 16 := by
    rw [both_eq x, Int.cast_add, Int.cast_natCast, add_sub_cancel_right, Int.cast_mul, mul_comm]; rfl
  rw [e, mul_assoc, u, mul_one]
/-- The true value of Low is `u` plus the gate. -/
theorem lowOf_eq (h : Held X.ρ) (a g : Name) (c : Chal) (p : Place) :
    lowOf h a g (tops (X.w (h.nonce a))) c p = (X.u (h.nonce a) c p : ℤ) + (h.gate g p : ℤ) :=
  congrArg (· + ((h.gate g p : ℤ) : Fq)) ((congrArg (· + ((scale c X.s.2 p : ℤ) : Fq)) (both_sub_top _)).trans (Int.cast_add ..).symm)
theorem merge_some {P : Finset Place} {v : Vec 6 Fq} {p : Place} {V : Fq} (o : L.merge a P v p = some V) :
    L.shown a p = some V ∨ (p ∈ P ∧ L.shown a p = none ∧ v p = V) := by
  unfold Ledger.merge at o
  rcases c : L.shown a p with _ | V'
  · rw [c, Option.none_or] at o
    split_ifs at o with i
    exact .inr ⟨i, rfl, Option.some.inj o⟩
  · rw [c, Option.some_or] at o; exact .inl o
theorem merge_univ (v : Vec 6 Fq) (p : Place) : L.merge a univ v p = some (L.merged a univ v p) := by
  unfold Ledger.merged Ledger.merge
  rw [if_pos (mem_univ p)]
  cases L.shown a p <;> rfl
theorem true_low (w : L.Wf) (s : Stored L h y T) (e : Echoes L h) {g v c P} (al : L.Allowed (.low a g v c P)) :
    Coupled (fun q q' => q.1 = q'.1 ∧ TrueRel (L.record (.low a g v c P) q.1) q.2 q'.2) 1 0
      (opOf X.truth noHost (.low a g v c P) L (h, ())) (taped Cell.law ahead (.low a g v c P) L (y, T)) := by
  obtain ⟨⟨m, k, hc⟩, -, mk, ⟨r, rq, gi⟩, -, same, -⟩ := id al
  have t := (w.settled a (by simp [k])).1
  obtain ⟨z, n, q⟩ := Ledger.req_eq_some.1 rq
  obtain ⟨made, ζ, ω, l⟩ := s.laid _ r z n q
  have hg (p : Place) : h.gate g p = (made.gates g.2 p).val + L.named g p := by rw [Ledger.named, q]; exact l.gate g.2 p
  have lo (p : Place) : lowOf h a g v c p = (X.u (y a) c p : ℤ) + (h.gate g p : ℤ) := by
    rw [s.nonce a t, ← lowOf_eq, e.top a m v k]
  obtain ⟨y₁, hy⟩ : ∃ y₁ : Vec 6 Fq, y₁ = fun p => if p ∈ P ∧ L.shown a p = none then lowOf h a g v c p else 0 := ⟨_, rfl⟩
  have mg (p : Place) (V : Fq) (o : L.merge a P y₁ p = some V) : lowOf h a g v c p = V := by
    rcases merge_some o with o | ⟨i, j, o⟩
    · obtain ⟨g', lg⟩ := Option.ne_none_iff_exists'.1 (w.shown a p (by rw [o]; exact Option.some_ne_none _))
      rw [hc]; exact e.low a g m v p V k (same g' lg ▸ lg) o
    · rw [← o, hy]; exact (if_pos ⟨i, j⟩).symm
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : Vec 6 Fq, y₂ = if P = univ ∧ L.whole a = none then
    X.truth.band a g (L.doubtOf a v c (L.merged a P y₁)) h else 0 := ⟨_, rfl⟩
  refine true_still rfl s (y₁, y₂) (by rw [hy₂, hy]; rfl) ?_ ?_
  · obtain ⟨μ, hμ⟩ : ∃ μ : Gate, μ = fun p => if p ∈ P ∧ L.shown a p = none then made.gates g.2 p else 0 := ⟨_, rfl⟩
    have y1 : (fun p => if p ∈ P ∧ L.shown a p = none then ((X.u (y a) c p + (μ p).val + L.named g p : ℤ) : Fq) else 0) = y₁ := by
      rw [hy, hμ]
      funext p
      split_ifs with u
      · rw [lo, hg, ← Int.cast_add, add_assoc]; simp only [if_pos u]
      · rfl
    have an : L.lowAns y a g v c P μ = (y₁, y₂) := by
      unfold Ledger.lowAns
      dsimp only
      rw [y1, hy₂]
      refine congrArg (Prod.mk y₁) ?_
      split_ifs with u
      · funext p
        refine if_congr Iff.rfl ?_ rfl
        obtain ⟨rfl, -⟩ := u
        rw [← mg p _ (merge_univ y₁ p), lo, add_sub_cancel_left]
      · rfl
    rw [← an]
    refine Gives.map (a := μ) (Gives.each fun p => ?_) _
    rw [hμ]
    dsimp only
    split_ifs
    · exact Gives.call ((if_pos gi).mp (l.drawn.gates g.2) p)
    · exact Gives.pure _ _
  · refine e.grow w (al.le _) (fun _ _ _ => .inl) (fun _ _ _ _ _ => .inl) (fun _ _ _ _ _ _ => .inl) (fun a' p V o => ?_)
      (fun a' V mm o => ?_) fun _ _ => .inl
    · by_cases u : a' = a
      · subst u
        refine .inr fun g' m' v' k' lg => ?_
        cases k.symm.trans k'
        cases (update_self a' _ L.low).symm.trans lg
        exact hc ▸ mg p V ((congrFun (update_self a' _ L.shown) p).symm.trans o)
      · exact .inl ((congrFun (update_of_ne u ..) p).symm.trans o)
    · by_cases u : a' = a
      · subst u
        have o := (update_self a' _ L.whole).symm.trans o
        rcases wh : L.whole a' with _ | x
        · refine .inr fun g' m' v' k' lg => ?_
          cases k.symm.trans k'
          cases (update_self a' _ L.low).symm.trans lg
          rw [(al.le _).doubtOf w mk, ← hc]
          rw [wh, Option.none_or] at o
          split_ifs at o with u
          obtain ⟨o1, o2⟩ := Prod.mk.inj (Option.some.inj o)
          rw [← o1, ← o2, hy₂]
          exact (if_pos ⟨u, wh⟩).symm
        · rw [wh, Option.some_or] at o; exact .inl o
      · exact .inl ((update_of_ne u ..).symm.trans o)
end ExactSeeds.Proof.Reduce
