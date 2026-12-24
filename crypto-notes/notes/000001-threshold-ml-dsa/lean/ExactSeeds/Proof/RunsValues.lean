import ExactSeeds.Proof.RunsStart
import ExactSeeds.Proof.RunsClaims
import ExactSeeds.Statement.Simulator
/-! # The output of a run is that of the steps on true values -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes Loop
open LowerBounds.Exact (law fixedHash)

/-- The slots are those of a part with the kinds and distances `x`, under some masks and choices. -/
def Laid {n : ℕ} (σ : Sorting n) (width : ℕ) (x : Vec n (Kind × ℤ)) (slot : ℕ → Slot) : Prop :=
  ∃ (ζ : ℕ → Fp) (o : ℕ → Choice), ∀ j, slot j = slotOf σ width x j (ζ j) (o j)
/-- The slots of the attempt `x` are those of its nonce. -/
structure Wired {ρ : Rule} (σ : Slots) (A : Mat) (h : Held ρ) (x : Name) : Prop where
  low : Laid σ.low 64 (spotsW (A.app (modq (h.nonce x)))) (h.slots x .low)
  kept : Laid σ.kept 32 (spotsY (keptOf (h.nonce x))) (h.slots x .kept)
  fresh : Laid σ.fresh 32 (spotsY (freshOf (h.nonce x))) (h.slots x .fresh)
theorem part_clear (M : Marks) {n : ℕ} {σ : Sorting n} (P : Part) (hP : P.width * P.height = n * 256) {x : Vec n (Kind × ℤ)}
    {slot : ℕ → Slot} (h : Laid σ P.width x slot) (e : Vec n ℤ) {l : Leak n}
    (hl : ∀ i, l i = leakAt (x i).1 (x i).2 (e i)) :
    (∀ j < σ.slots, (slot j).mark ((slot j).shift P (entry e P.width) 0) = 0) ↔ σ.Clear l := by
  obtain rfl : l = _ := funext hl
  obtain ⟨ζ, o, h⟩ := h
  obtain ⟨h1, h2⟩ := M n σ P x e ζ o hP
  rw [← h2]
  refine forall₂_congr fun j _ => ?_
  rw [h, ← h1 j 0 0, add_zero]
theorem leakW_spots (w : Vec 6 Fq) (e : Vec 6 ℤ) (i) : leakW w e i = leakAt (spotsW w i).1 (spotsW w i).2 (e i) := by
  simp only [leakW, spotsW]
theorem leak_kept (y e : Vec 5 ℤ) (i) :
    keptOf (leakY y e) i = leakAt (spotsY (keptOf y) i).1 (spotsY (keptOf y) i).2 (keptOf e i) := rfl
theorem leak_fresh (y e : Vec 5 ℤ) (i) :
    freshOf (leakY y e) i = leakAt (spotsY (freshOf y) i).1 (spotsY (freshOf y) i).2 (freshOf e i) := rfl
theorem onSlots_eq_zero {α : Type} [Zero α] {σ : Slots} {side : Bool} {g : PerSlot α} :
    onSlots σ side g = 0 ↔ ∀ P, OnSide side P → ∀ j < σ.count P, g P j = 0 := by
  simp only [onSlots, funext_iff, Pi.zero_apply, ite_eq_right_iff, and_imp]
  exact ⟨fun h P c j d => h P j c d, fun h P j c d => h P c j d⟩
theorem lift_cast {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 8380417) : (((x : Fq).val : ℕ) : ℤ) = x := by
  rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
theorem low_form (w : Fq) : ((both w : Fq) - (top w).val) * (16 : Fq)⁻¹ = kappa w := by
  have : (16 : Fq) * (16 : Fq)⁻¹ = 1 := by simpa using ZMod.coe_mul_inv_eq_one (n := q) 16 (by norm_num)
  rw [both_eq]; push_cast
  linear_combination (kappa w : Fq) * this
theorem bandPasses_congr {R w1 e' V m m'} (h : ∀ k ∈ doubt R w1 e' V, m k = m' k) :
    BandPasses R w1 e' V m ↔ BandPasses R w1 e' V m' := by
  unfold BandPasses
  rw [filter_congr fun k hk => by rw [h k hk]]
  exact and_congr_left' (forall₂_congr fun k hk => by rw [h k hk])

theorem honest_clear {H σ B A s mu y} (c : AllClear H σ A s mu y) (m : Vec 6 ℤ) : honest (fixedHash H) σ B A s mu y m =
    pure (if Releases B (tops (A.app (modq y))) (scale (chal H A mu y) (low (image A s)))
        (fun k => kappa (A.app (modq y) k) + scale (chal H A mu y) s.2 k + m k) m then
      some (assemble A (image A s) (tops (A.app (modq y))) (take 48 (H (mu ++ w1Encode (tops (A.app (modq y)))))) (chal H A mu y)
        (modq y + scale (chal H A mu y) (modq s.1))) else none) := by
  split_ifs with d
  exacts [congrArg Prog.ret (if_pos ⟨c.1, c.2, d⟩), congrArg Prog.ret (if_neg fun x => d x.2.2)]

variable {E : Scene} {r : RunReq E.Γ.N} {h : Held E.ρ} {a g : ℕ}
theorem markV_shiftV (side : Bool) : E.markV r h side a (E.shiftV r h side a) = 0 ↔ ∀ P, OnSide side P → ∀ j < E.Γ.σ.count P,
    (h.slots (E.name r a) P j).mark ((h.slots (E.name r a) P j).shift P
      (shiftsOf E.s (E.chal r [.tops (E.top0 r h)] a).2 P) 0) = 0 := by
  rw [Scene.markV, onSlots_eq_zero]
  refine forall₄_congr fun P c j d => ?_
  rw [Scene.shiftV, onSlots, if_pos ⟨c, d⟩]
theorem chal_true (ha : a < r.attempts.length) (u) : E.chal r (.tops (E.top0 r h) :: u) a =
    (take 48 (E.H (E.mu r.msg ++ w1Encode (tops (E.a.2.app (modq (h.nonce (E.name r a))))))),
      chal E.H E.a.2 (E.mu r.msg) (h.nonce (E.name r a))) := by
  simp only [Scene.chal, Scene.top0, if_pos ha, Scene.chalOf]
theorem φ0_iff (M : Marks) (ha : a < r.attempts.length) (w : Wired E.Γ.σ E.a.2 h (E.name r a)) :
    E.φ0 r h a = 0 ↔ LowClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce (E.name r a)) := by
  rw [Scene.φ0, Scene.s0, if_pos ha, if_pos ha, markV_shiftV, chal_true ha]
  have := part_clear M (n := 6) .low (by simp [Part.width, Part.height]) w.low
    (scale (chal E.H E.a.2 (E.mu r.msg) (h.nonce (E.name r a))) E.s.2) (leakW_spots _ _)
  rw [LowClear, ← this]
  refine ⟨fun x => ?_, fun x P c => ?_⟩
  · simpa only [shiftsOf, Slots.count, Part.width] using x .low (by simp [OnSide])
  · obtain rfl : P = .low := c.2 rfl
    simpa only [shiftsOf, Slots.count, Part.width] using x
theorem unmarked_iff (M : Marks) (ha : a < r.attempts.length) (w : Wired E.Γ.σ E.a.2 h (E.name r a)) :
    (∀ x ∈ [E.φ0 r h, E.φ1 r h], x a = 0) ↔ AllClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce (E.name r a)) := by
  rw [List.forall_mem_cons, List.forall_mem_singleton, AllClear, ← φ0_iff M ha w]
  refine and_congr_right fun c => ?_
  rw [Scene.φ1, Scene.s1, if_pos ha, if_pos ha, if_pos c, if_pos c, markV_shiftV, chal_true ha]
  set e := scale (chal E.H E.a.2 (E.mu r.msg) (h.nonce (E.name r a))) E.s.1
  have h1 := part_clear M (n := 3) .kept (by simp [Part.width, Part.height]) w.kept (keptOf e) (leak_kept _ _)
  have h2 := part_clear M (n := 2) .fresh (by simp [Part.width, Part.height]) w.fresh (freshOf e) (leak_fresh _ _)
  rw [Slots.ClearY, ← h1, ← h2]
  refine ⟨fun x => ⟨?_, ?_⟩, fun x P c => ?_⟩
  · simpa only [shiftsOf, Slots.count, Part.width] using x .kept (by simp [OnSide])
  · simpa only [shiftsOf, Slots.count, Part.width] using x .fresh (by simp [OnSide])
  · cases P
    · exact absurd (c.1 rfl) (by simp)
    · simpa only [shiftsOf, Slots.count, Part.width] using x.1
    · simpa only [shiftsOf, Slots.count, Part.width] using x.2

/-- One attempt with no mark, under one gate. -/
theorem honest_eq (ha : a < r.attempts.length) (key : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127)
    (hg : ∀ p, 0 ≤ h.gate (r.gates.getD g default) p ∧ h.gate (r.gates.getD g default) p ≤ E.Γ.setting.B)
    (c : AllClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce (E.name r a))) :
    let b := E.five r h
    let V := lift (E.lowAt r h b a g)
    honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) (h.nonce (E.name r a)) (h.gate (r.gates.getD g default)) =
      pure (if Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) V
        (lift (E.bandAt r h g (doubt E.Γ.setting.B (topsIn b a) (E.eps r b a) V))) then some (E.sigAt r h b a) else none) := by
  intro b V
  have hB : (E.Γ.setting.B : ℤ) ≤ 128 * 1023 := by
    simp only [Profile.setting, Online.Setting.B]; push_cast; omega
  have e1 : topsIn b a = tops (E.a.2.app (modq (h.nonce (E.name r a)))) := if_pos ha
  have e2 : E.chal r b a = _ := chal_true (h := h) ha _
  have eV : V = fun k => kappa (E.a.2.app (modq (h.nonce (E.name r a))) k) +
      scale (chal E.H E.a.2 (E.mu r.msg) (h.nonce (E.name r a))) E.s.2 k + h.gate (r.gates.getD g default) k := by
    funext k
    have t := ((lowTest _ _ (abs_shift _ key k)).2 (c.1.2 k)).2.2.2
    have := hg k
    simp only [V, lift, Scene.lowAt, e1, e2, tops, low_form, chal, G] at t ⊢
    rw [← Int.cast_add, ← Int.cast_add]
    exact lift_cast (by omega) (by omega)
  have eR : Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) V
      (lift (E.bandAt r h g (doubt E.Γ.setting.B (topsIn b a) (E.eps r b a) V))) ↔
      Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) V (h.gate (r.gates.getD g default)) :=
    and_congr_right' (or_congr_right (bandPasses_congr fun k hk => by
      have := hg k
      rw [lift, Scene.bandAt, if_pos hk]
      exact lift_cast this.1 (by omega)))
  rw [if_congr eR rfl rfl, eV, Scene.sigAt, Scene.zAt, Scene.eps, e1, e2, honest_clear c]

theorem result_no_gate {b} (hg : r.gates.length ≤ g) : ∀ l, result r h b l g = none
  | [] => rfl
  | _ :: _ => by rw [result, if_pos hg]
theorem result_eq (M : Marks) (key : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127) (w : ∀ x ∈ r.attempts, Wired E.Γ.σ E.a.2 h x)
    (gates : ∀ x ∈ r.gates, ∀ p, 0 ≤ h.gate x p ∧ h.gate x p ≤ E.Γ.setting.B) : ∀ (l : List ℕ) (g : ℕ),
    (∀ a ∈ l, a < r.attempts.length) →
    inTurn (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) (l.map fun a => h.nonce (E.name r a))
      ((r.gates.drop g).map h.gate) =
    pure (result r h (E.five r h) (l.filter fun a => ∀ x ∈ [E.φ0 r h, E.φ1 r h], x a = 0) g)
  | [], g, _ => inTurn_nil ..
  | a :: l, g, hl => by
    have ha := hl a List.mem_cons_self
    have hl' := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have wa : Wired E.Γ.σ E.a.2 h (E.name r a) := by
      rw [Scene.name, List.getD_eq_getElem _ _ ha]; exact w _ (List.getElem_mem ha)
    rcases le_or_gt r.gates.length g with hg | hg
    · rw [result_no_gate hg, List.drop_eq_nil_of_le hg]; exact inTurn_no_gate ..
    have eg : r.gates[g] = r.gates.getD g default := (List.getD_eq_getElem _ _ hg).symm
    have next := result_eq M key small w gates l g hl'
    rw [List.drop_eq_getElem_cons hg, List.map_cons] at next ⊢
    rw [List.map_cons, inTurn_cons, List.filter_cons, if_congr (decide_eq_true_iff.trans (unmarked_iff M ha wa)) rfl rfl]
    split_ifs with c
    · rw [eg, honest_eq ha key small (eg ▸ gates _ (List.getElem_mem hg)) c, pure_bind, result, if_neg hg.not_ge]
      dsimp only
      split_ifs
      exacts [rfl, result_eq M key small w gates l (g + 1) hl']
    · exact next
/-- The output of a run on wired attempts and gates in range. -/
theorem output_eq (M : Marks) (key : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127) (w : ∀ x ∈ r.attempts, Wired E.Γ.σ E.a.2 h x)
    (gates : ∀ x ∈ r.gates, ∀ p, 0 ≤ h.gate x p ∧ h.gate x p ≤ E.Γ.setting.B) :
    inTurn (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) (r.attempts.map h.nonce) (r.gates.map h.gate) =
      pure (output r h) := by
  have := result_eq M key small w gates (List.range r.attempts.length) 0 fun _ => List.mem_range.1
  rw [show (List.range r.attempts.length).map (fun a => h.nonce (E.name r a)) = r.attempts.map h.nonce from
    List.ext_getElem (by simp) fun i h1 h2 => by
      simp only [List.getElem_map, List.getElem_range, Scene.name]
      rw [List.getD_eq_getElem]] at this
  exact this
end ExactSeeds.Proof.Runs
