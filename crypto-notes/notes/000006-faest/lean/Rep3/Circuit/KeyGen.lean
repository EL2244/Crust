import Rep3.Spec.KeyGenListing
import Rep3.Circuit.Point
import Rep3.Circuit.Forest
/-! The listing for key generation is valid. -/
namespace Faest.Rep3.KeyGenProof
attribute [local irreducible] K.bit K.coord Subfield.proj coinElement
variable {P : Program} {input : (i : Party) → BitVec (P.inputs i)} {coins : BitVec P.coins} {n st : Nat} {drawn : List Nat} {ended : Bool}
  {sched : Scheduler}

theorem revealTo (p : Point P n input coins st drawn ended) {i x v L} {Q : Output → Prop} (hx : Aff p.R x ∧ x p.s = v)
    (len : ∀ σ τ, (x σ).length = (x τ).length) (k : ∀ q : Point P n input coins st drawn true, Extends p.R p.s q.R q.s →
      q.Good L fun o => Q ⟨o.opened, fun j => (if j = i then v else []) ++ o.given j⟩) : p.Good (.revealTo i x L) Q := by
  refine p.give (fun j y e => by split at e <;> cases e; exact ⟨hx.1, len _ _⟩) fun q e => (k q e).imp fun o h => ?_
  have this (j : Party) : (if j = i then some x else none).elim [] (· p.s) = if j = i then v else [] := by split; exact hx.2; rfl
  simpa only [this] using h

theorem shares_eq (C : Ctx) (a b c x y z : C.K) (i) : bitsK ((trio C).shareOf #v[a, b, c] #v[#v[x, y, z]] i).toList =
    toBits (a + (x * (trio C).point i ^ 1 + 0)).val ++ (toBits (b + (y * (trio C).point i ^ 1 + 0)).val ++
      (toBits (c + (z * (trio C).point i ^ 1 + 0)).val ++ [])) := by
  simp [Group.shareOf, Vector.toList_ofFn, List.ofFn_succ, GF.sumOver, List.finRange_succ, bitsK]

theorem shares_aff (C : Ctx) {R : Quads State} {a b c x y z : Sec C.K} (ha : Aff R a) (hb : Aff R b) (hc : Aff R c) (hx : Aff R x)
    (hy : Aff R y) (hz : Aff R z) (i) : Aff R fun σ => bitsK ((trio C).shareOf #v[a σ, b σ, c σ] #v[#v[x σ, y σ, z σ]] i).toList := by
  refine Aff.congr ?_ fun σ => shares_eq C (a σ) (b σ) (c σ) (x σ) (y σ) (z σ) i
  generalize (trio C).point i ^ 1 = e
  have one {a b : Sec C.K} (ha : Aff R a) (hb : Aff R b) := (ha.add ((hb.muls e).add (.const 0))).val.toBits
  exact (one ha hx).append ((one hb hy).append ((one hc hz).append (.const [])))

theorem handOut (p : Point P n input coins st drawn ended) {x : Party → Sec Bits} (hx : ∀ i, Aff p.R (x i))
    (len : ∀ i σ τ, (x i σ).length = (x i τ).length) :
    p.Good (.revealTo 0 (x 0) <| .revealTo 1 (x 1) <| .revealTo 2 (x 2) .done) (· = ⟨[], fun i => x i p.s⟩) := by
  refine revealTo p ⟨hx 0, rfl⟩ (len 0) fun q e => revealTo q (e.keep ⟨hx 1, rfl⟩) (len 1) fun q e' =>
    revealTo q (e'.keep (e.keep ⟨hx 2, rfl⟩)) (len 2) fun q _ => q.done (congrArg (Output.mk []) (funext fun i => ?_))
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;> simp

theorem cube (a b : GF n) : a * (a ^ 2 + b) = a ^ 3 + a * b := by grind only

theorem deal (C : Ctx) (hl : C.P.lam = 128) (hs : sched.Sound) (p : Point P C.P.lam input coins st drawn ended) {k v}
    (hk : Aff p.R k ∧ k p.s = v) (new : ∀ j ∈ drawn, 4 ≤ j) (room : 512 ≤ P.coins) : let c := element C coins
    p.Good (dealListing C sched st k) (· = ⟨[], fun i =>
      bitsK ((trio C).shareOf #v[v, c 0, c 0 ^ 3 + c 0 * v] #v[#v[c 1, c 2, c 3]] i).toList⟩) := by
  intro c
  have : GF.IsField C.P.lam := hl ▸ inferInstance
  have fits (j) (h : j < 4) : j ∉ drawn ∧ C.P.lam * (j + 1) ≤ P.coins := ⟨fun k => by have := new j k; omega, by rw [hl]; omega⟩
  refine p.draw (by decide) (by simpa only [List.forall_mem_singleton] using fits 0 (by decide)) fun p e₁ =>
    p.compute 1 hs (Nat.le_refl _) fun Γ last e₂ => ?_
  have hk := e₂.keep (e₁.keep hk)
  have hξ : _ ∧ _ = c 0 := e₂.keep (p.coinAt 0 (.head _))
  refine (Holds.mulField hl (by omega) hξ.1 (hξ.1.pow2.add hk.1)).imp fun θ hθ p e₃ => p.draw (by decide) (fun j h => ?_) fun p e₄ => ?_
  · have : j ≠ 0 ∧ j < 4 := by simp at h; omega
    exact ⟨by simpa [this.1] using (fits j this.2).1, (fits j this.2).2⟩
  have hθ : Aff p.R θ ∧ θ p.s = c 0 ^ 3 + c 0 * v := e₄.keep (e₃.keep ⟨hθ.1.mono, by
    simp only [hθ.2, hξ.2, hk.2]; exact cube (c 0) v⟩)
  have hk := e₄.keep (e₃.keep ⟨hk.1.mono, hk.2⟩)
  have hc (j) (h : j ∈ [1, 2, 3, 0]) : _ ∧ _ = c j := p.coinAt j (List.mem_append_left drawn h)
  have c₀ := hc 0 (by decide); have c₁ := hc 1 (by decide); have c₂ := hc 2 (by decide); have c₃ := hc 3 (by decide)
  have h := handOut p (shares_aff C hk.1 c₀.1 hθ.1 c₁.1 c₂.1 c₃.1) fun _ _ _ => by simp only [bitsK_length, Vector.length_toList]
  rw [hθ.2, hk.2, c₀.2, c₁.2, c₂.2, c₃.2] at h
  exact h

theorem loop {s T sk plan} (hl : (faest s T sk).P.lam = 128) (hs : sched.Sound) (hd : (plan.map Stretch.depth).sum = 10) (m : Nat)
    (p : Point P (faest s T sk).P.lam input coins n drawn ended) (en : m = 0 → ended = true) (new : ∀ j ∈ drawn, 5 ≤ j ∧ j < 5 + n)
    (room : 128 * (5 + n + m) ≤ P.coins) : p.Good (keyGenFrom s T sk sched plan n m)
      (· = generate (faest s T sk) (element _ coins) ((List.range' n m).map fun n => element _ coins (5 + n))) := by
  induction m generalizing n drawn ended with
  | zero => cases en rfl; exact p.done rfl
  | succ m ih =>
    have new' : ∀ j ∈ [5 + n] ++ drawn, 5 ≤ j ∧ j < 5 + (n + 1) := List.forall_mem_cons.2 ⟨by omega, fun j h => by have := new j h; omega⟩
    rw [List.range'_succ, List.map_cons, generate, keyGenFrom]
    refine p.draw (by simp) (List.forall_mem_singleton.2 ⟨fun h => by have := new _ h; omega, by rw [hl]; omega⟩) fun p _ =>
      p.compute 1 hs (Nat.le_refl _) fun Γ last e => ?_
    have hk : _ ∧ _ = element (faest s T sk) coins (5 + n) := e.keep (p.coinAt (5 + n) (.head _))
    refine (Holds.mulBits (by omega) (hk.1.val.getLsbD 0) (hk.1.val.getLsbD 1) (.const false)).imp fun both hb p e => ?_
    simp only [hk.2, Bool.xor_false] at hb
    have hb := e.keep ⟨hb.1.mono, hb.2⟩
    rw [← hb.2]
    refine p.reveal (hb.1.cons (.const [])) rfl fun v _ q _ => ?_
    by_cases hv : v = [true]
    · rw [ite_eq_left hv]
      refine (ih q (fun _ => rfl) new' (by omega)).imp fun o ho e => ?_
      rw [ho, ite_eq_left (List.cons.inj (e.symm.trans hv)).1, hv]; rfl
    rw [ite_eq_right hv]
    refine q.draw (by decide) (List.forall_mem_singleton.2 ⟨fun h => by have := new' _ h; omega, by rw [hl]; omega⟩) fun q _ => ?_
    have hx : _ ∧ _ = element (faest s T sk) coins 4 := q.coinAt 4 (.head _)
    refine q.reveal (hx.1.val.setWidth _).toBits (by simp only [toBits_length]) fun x _ q _ =>
      q.compute (0 + (plan.map Stretch.rounds).sum) hs (Nat.le_refl _) fun Γ last e => ?_
    have hk : _ ∧ _ = element (faest s T sk) coins (5 + n) := e.keep (q.coinAt (5 + n) (.tail _ (.head _)))
    refine (Holds.owfCircuit hl hd (by omega) hk.1.val).imp fun y hy q e => ?_
    have hy := e.keep hy
    refine q.reveal hy.1.toBits (by simp only [toBits_length]) fun y' _ q _ =>
      (deal _ hl hs q (v := element _ coins (5 + n)) (q.coinAt (5 + n) (.tail _ (.head _)))
        (List.forall_mem_cons.2 ⟨by omega, fun j h => by have := new' j h; omega⟩) (by omega)).imp fun o ho ey ex ev => ?_
    have no : both p.s = false := by simpa [ev] using hv
    simp only [ho, ey, ev, no, hy.2, hk.2, ex, hx.2, ofBits_toBits, List.append_nil, Bool.false_eq_true, ite_false, List.singleton_append]

theorem _root_.Faest.Rep3.keyGenListingValid : KeyGenListingValid := fun s T sk _ _ retries hl hs hd =>
  Point.start (faest s T sk).P.lam fun _ _ p =>
    (loop hl hs hd (retries + 1) p nofun nofun (Nat.le_of_eq (congrArg (· * (5 + (retries + 1))) hl.symm))).imp fun _ h => by
      rw [h, ← List.range_eq_range']; rfl

end Faest.Rep3.KeyGenProof
