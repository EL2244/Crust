import Sylvanite.Proof.Math.Final.World
import Sylvanite.Spec.Bridge
/-! Models in which a set of queries can be answered from a separate table. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [DecidableEq Q']

/-- One fresh or recorded answer on each side. -/
theorem ro_lift {D : ∀ q, PMF (R q)} {D' : ∀ q, PMF (R' q)} {q : Q} {q' : Q'} (u : R' q' → R q)
    (hD : D q = (D' q').map u) {L : Log Q R} {L' : Log Q' R'} (h : L.get q = (L'.get q').map u)
    {Φ : R q × Log Q R → R' q' × Log Q' R' → Prop}
    (old : ∀ r, L'.get q' = some r → Φ (u r, L) (r, L'))
    (new : L'.get q' = none → ∀ r ∈ (D' q').support, Φ (u r, ⟨q, u r⟩ :: L) (r, ⟨q', r⟩ :: L')) :
    Lift Φ 0 (ro D q L) (ro D' q' L') := by
  cases e : L'.get q' with
  | some r => rw [ro_of_some D' e, ro_of_some D (by rw [h, e]; rfl)]; exact Lift.pure (old r e)
  | none =>
    rw [ro_of_none D' e, ro_of_none D (by rw [h, e]; rfl), hD, PMF.map_comp]
    exact Lift.of_map _ _ _ (new e)

theorem get_cons (q q' : Q) (r : R q') (L : Log Q R) :
    Log.get (⟨q', r⟩ :: L) q = if h : q' = q then some (h ▸ r) else L.get q := by
  split_ifs with h
  · subst h; simp
  · exact Log.get_cons_ne (Ne.symm h) r L

/-- A program that asks nothing in `D` runs alike on tables that agree outside `D`. -/
theorem run_avoid {P : ∀ q, PMF (R q)} (D : Q → Bool) (F : ∀ q, Option (R q)) {α} {c : Comp Q R α}
    (hc : c.Cost (fun q => if D q then 1 else 0) 0) {L L' : Log Q R}
    (h : ∀ q, L.get q = if D q then F q else L'.get q) :
    Lift (fun o o' => o.1 = o'.1 ∧ ∀ q, o.2.get q = if D q then F q else o'.2.get q) 0
      (c.run (ro P) L) (c.run (ro P) L') := by
  have := run_lift_idx (h := ro P) (h' := ro P) (w := fun _ => 0) (ε := 0)
    (fun m L L' => m = 0 ∧ ∀ q, L.get q = if D q then F q else L'.get q)
    (fun q m L L' ⟨e, h⟩ => by
      have hq : D q = false := by by_contra c; simp at c; simp [c] at e
      simp only [Nat.cast_zero, zero_mul]
      refine ro_lift id (PMF.map_id _).symm (by simp [h q, hq]) (fun r _ => ⟨rfl, by omega, h⟩)
        fun _ r _ => ⟨rfl, by omega, fun b => ?_⟩
      by_cases e : q = b
      · subst e; simp [hq]
      · simp only [get_cons, dif_neg e, h b])
    (Cost.zero c) hc ⟨rfl, h⟩
  exact this.mono (fun _ _ ⟨a, _, _, b⟩ => ⟨a, b⟩) (by simp)
end

variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem local_of_lift {M : Model Q R} (hE : M.E → False) {D twin : Q → Bool}
    (Φ : M.σ → Log Q R → M.σ → Prop) (h0 : ∀ s, s ∈ M.init.support → Φ s [] s)
    (hin : ∀ q s T s', Φ s T s' → D q = true →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2 s') 0 (M.step (.inr q) s) (ro (unif R) q T))
    (hout : ∀ q s T s', Φ s T s' → D q = false → twin q = false →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 T o'.2) 0 (M.step (.inr q) s) (M.step (.inr q) s')) :
    M.Local D twin := fun c hc => by
  simp only [run_def]
  refine bind_congr_support _ fun s hs => ?_
  rw [run_map, run_sim, PMF.map_comp, PMF.map_comp]
  refine close_zero (Lift.close (Φ := fun o o' => o.1 = o'.1) ?_ fun _ _ e => e)
  refine (run_lift_idx (h := M.step) (h' := compose (M.apart D) M.step) (w := fun _ => 0) (ε := 0)
    (fun m s t => m = 0 ∧ Φ s t.1 t.2) ?_ (Cost.zero c) hc ⟨rfl, h0 s hs⟩).mono
    (fun _ _ x => x.1) (by simp)
  rintro (e | q) m s ⟨T, s'⟩ ⟨e0, h⟩
  · exact (hE e).elim
  simp only [Nat.cast_zero, zero_mul]
  cases hq : D q
  · have : compose (M.apart D) M.step (.inr q) (T, s') =
        (M.step (.inr q) s').map fun o => (o.1, T, o.2) := by
      simp [compose, apart, hq, hon_ask, PMF.map_comp, Function.comp_def]
    rw [this]
    exact Lift.map_right ((hout q s T s' h hq (by by_contra c; simp at c; simp [c] at e0)).mono
      (fun _ _ x => ⟨x.1, by omega, x.2⟩) le_rfl)
  · have : compose (M.apart D) M.step (.inr q) (T, s') =
        (ro (unif R) q T).map fun o => (o.1, o.2, s') := by
      simp [compose, apart, hq, PMF.map_comp, Function.comp_def]
    rw [this]
    exact Lift.map_right ((hin q s T s' h hq).mono (fun _ _ x => ⟨x.1, by omega, x.2⟩) le_rfl)

/-- Direct queries are passed on; the others are programs that stay outside `D`, unless they are
in `twin`. -/
theorem local_via {Q₁ : Type} {R₁ : Q₁ → Type} [DecidableEq (Q ⊕ Q₁)]
    [∀ q, Fintype (SumR R R₁ q)] [∀ q, Nonempty (SumR R R₁ q)]
    (ι : ∀ q, Comp Q R (SumR R R₁ q)) (D twin : Q ⊕ Q₁ → Bool) (hl : ∀ b, ι (.inl b) = ask b)
    (hD : ∀ q, D (.inr q) = false) (hr : ∀ q, twin (.inr q) = false →
      (ι (.inr q)).Cost (fun b => if D (.inl b) then 1 else 0) 0) :
    ((rom Q R).via ι).Local D twin := by
  refine local_of_lift Empty.elim (fun (L : Log Q R) T (L' : Log Q R) => ∀ b, L.get b =
      if D (.inl b) then T.get (.inl b) else L'.get b)
    (fun s hs q => by cases (PMF.mem_support_pure_iff _ _).1 hs; simp) ?_ ?_
  · intro q (L : Log Q R) T (L' : Log Q R) h hq
    obtain ⟨b, rfl⟩ : ∃ b, q = .inl b := by
      cases q with
      | inl b => exact ⟨b, rfl⟩
      | inr q => simp [hD] at hq
    have e0 : (ι (.inl b)).run (ro (unif R)) L = ro (unif R) b L := by rw [hl]; exact run_ask ..
    have := ro_lift (D := unif R) (D' := unif (SumR R R₁)) (q := b) (q' := Sum.inl b) (L := L)
      (L' := T) (Φ := fun o o' => o.1 = o'.1 ∧ ∀ b, o.2.get b =
        if D (.inl b) then o'.2.get (.inl b) else L'.get b) id
      (by rw [PMF.map_id]; exact congrArg (fun i => @PMF.uniformOfFintype (R b) i _) (Subsingleton.elim _ _)) (by simp [h b, hq])
      (fun r _ => ⟨rfl, h⟩) fun _ r _ => ⟨rfl, fun b' => by
        by_cases e : b = b'
        · subst e; simp [hq]
        · simp only [get_cons, dif_neg e, h b', dif_neg (fun x => e (Sum.inl.inj x))]⟩
    rw [← e0] at this
    exact this
  · intro q (L : Log Q R) T (L' : Log Q R) h hq ht
    refine run_avoid (P := unif R) (fun b => D (.inl b)) (fun b => T.get (.inl b)) (c := ι q) ?_ h
    cases q with
    | inl b => rw [hl]; exact (Cost.ask b).mono (by simp [hq])
    | inr q => exact hr q ht

section bridge
variable {Bq A Q₁ : Type} {R₁ : Q₁ → Type} (β : Bridge Bq A Q₁ R₁) [Nonempty A] [Fintype A]
  [DecidableEq Bq]

omit [Fintype A] [DecidableEq Bq] in
theorem cost_read {w : Bq → ℕ} {q : Q₁} (h : ∀ i, w (β.enc ⟨q, i⟩) = 0) : (β.read q).Cost w 0 := by
  refine Cost.map ?_ _
  induction Finset.univ.toList (α := β.I q) with
  | nil => exact .pure ..
  | cons i l ih => exact Cost.query' (n := 0) (fun _ => ih.map _) (by simp [h])

/-- Strings in `D` are read by no typed query outside `twin`. -/
theorem local_lower [DecidableEq (Bq ⊕ Q₁)] [∀ q, Fintype (SumR (Bridge.RB Bq A) R₁ q)]
    [∀ q, Nonempty (SumR (Bridge.RB Bq A) R₁ q)] (D twin : Bq ⊕ Q₁ → Bool)
    (hD : ∀ q, D (.inr q) = false)
    (hr : ∀ q, twin (.inr q) = false → ∀ i, D (.inl (β.enc ⟨q, i⟩)) = false) :
    ((rom Bq (Bridge.RB Bq A)).via β.lower).Local D twin :=
  local_via _ D twin (fun _ => rfl) hD fun q h => cost_read β fun i => by simp [hr q h i]
end bridge

end Sylvanite.Final
