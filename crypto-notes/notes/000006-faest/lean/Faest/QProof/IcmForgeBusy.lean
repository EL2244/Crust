import Faest.Spec.QIdealSanity
import Faest.QProof.IcmForgeSane
/-! A forger that spends its budgets and meets the hypotheses of `QLevelsIdeal`. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {d : Nat} {α β : Type}

/-- No query to the random oracle, and every output satisfies `P`. -/
def Plain (P : α → Prop) : QProg C.WSig C.P.M d α → Prop
  | .pure a => P a
  | .unif _ k | .measure _ k | .query (.sign _) k => ∀ r, Plain P (k r)
  | .gate _ _ k => Plain P k
  | .query (.ro _) _ | .qquery .. => False

theorem Plain.bind {P Q} {p : QProg C.WSig C.P.M d α} {f : α → QProg C.WSig C.P.M d β} (h : Plain P p)
    (e : ∀ a, P a → Plain Q (f a)) : Plain Q (p.bind f) := by
  induction p with
  | pure a => exact e a h
  | unif n k ih => exact fun i => ih i (h i)
  | measure b k ih => exact fun i => ih i (h i)
  | gate U _ k ih => exact ih h
  | qquery => exact h.elim
  | query q k ih => cases q with
    | ro => exact h.elim
    | sign => exact fun i => ih i (h i)

theorem Plain.memo {P} {p : QProg C.WSig C.P.M d α} (h : Plain P p) {rho : Prog C.WSig C.Key}
    (hr : ∀ γ (f : _ → Prog C.WSig γ), (∀ ρ, Plain (d := d) (fun _ => True) (.ofProg (f ρ))) →
      Plain (d := d) (fun _ => True) (.ofProg (rho.bind f))) : Plain P (C.memo rho p) := by
  refine Plain.bind (P := fun r : α × _ => P r.1) ?_ fun _ e => e
  generalize ([] : List ((Bits × C.Key) × Option Bits)) = s
  induction p generalizing s with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) s
  | measure b k ih => exact fun i => ih i (h i) s
  | gate U _ k ih => exact ih h s
  | qquery => exact h.elim
  | query q k ih => cases q with
    | ro => exact h.elim
    | sign m =>
      refine Plain.bind (hr _ _ fun ρ => ?_) fun r _ => ih _ (h _) _
      split
      · trivial
      · exact fun _ => trivial

theorem Plain.punct {P} {p : QProg C.WSig C.P.M d α} (h : Plain P p) (sel) :
    Plain (fun r => ∃ a, r = some a ∧ P a) (C.punct sel p) := by
  induction p with
  | pure a => exact ⟨a, rfl, h⟩
  | unif n k ih => exact fun i => ih i (h i)
  | measure b k ih => exact fun i => ih i (h i)
  | gate U _ k ih => exact ih h
  | qquery => exact h.elim
  | query q k ih => cases q with
    | ro => exact h.elim
    | sign => exact fun i => ih i (h i)

theorem Plain.pick {P} {p : QProg C.WSig C.P.M d α} (h : Plain P p) (sel j) : Plain (· = false) (C.pick sel p j) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact fun i => ih i (h i)
  | measure b k ih => exact fun i => ih i (h i)
  | gate U _ k ih => exact ih h
  | qquery => exact h.elim
  | query q k ih => cases q with
    | ro => exact h.elim
    | sign => exact fun i => ih i (h i)

theorem Plain.sim {P σ} {p : QProg C.WSig C.P.M d α} (h : Plain P p) (H) (g : (q : WQ) → σ → Prog C.O (C.WSig.R q × σ)) (ov s) :
    (p.simulate g ov s).AllH H (P ·.1) := by
  induction p generalizing s with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) s
  | measure b k ih => exact fun i => ih i (h i) s
  | gate U _ k ih => exact ih h s
  | qquery => exact h.elim
  | query q k ih => cases q with
    | ro => exact h.elim
    | sign m => exact QProg.allH_bind.2 (QProg.allH_of_forall (fun r => ih _ (h _) _) _)

theorem Plain.game {P} {p : QProg C.WSig C.P.M d α} (h : Plain P p) {fin : α → C.View → Prog C.O Bool}
    (hf : ∀ a v, P a → All (· = false) (fin a v)) (H ov pk) : (C.qSimGame ov pk p fin).AllH H (· = false) :=
  QProg.allH_bind.2 ((h.sim H _ _ _).mono fun _ e => QProg.allH_ofProg.2 (allH_qrun (hf _ _ e)))

def flip (C : Ctx) : SuperQ C.P.lam 128 2 :=
  ⟨fun _ => ⟨true, 0, 0⟩, fun y w => if y.getLsbD 0 then w.rev else w, fun y w => ⟨rfl, by split <;> simp⟩⟩

def busy (C : Ctx) : Nat → Nat → Nat → C.QAdv C.WSig 2 (Bits × Bits)
  | p + 1, c, n => .query (.super (flip C)) fun _ => busy C p c n
  | 0, c + 1, n => .query (.call ⟨false, 0, 0⟩) fun _ => busy C 0 c n
  | 0, 0, n + 1 => .query (.ask (.sign (List.replicate n false))) fun _ => busy C 0 0 n
  | 0, 0, 0 => .pure ([], [])

theorem busy_count (P : (C.WSig.qcipher C.P.lam 128 2).Q → Bool) (P') (a b e : Bool) (ha : ∀ s, P (.super s) = a)
    (hb : ∀ s, P (.call s) = b) (he : ∀ m, P (.ask (.sign m)) = e) (p c n j) :
    (busy C p c n).AtMost P P' j ↔ a.toNat * p + b.toNat * c + e.toNat * n ≤ j := by
  fun_induction busy C p c n generalizing j with
  | case1 p c n ih => simp only [QProg.AtMost, ha, ih]; cases a <;> simp <;> omega
  | case2 c n ih => simp only [QProg.AtMost, hb, ih]; cases b <;> simp <;> omega
  | case3 n ih => simp only [QProg.AtMost, he, ih]; cases e <;> simp <;> omega
  | case4 => simp [QProg.AtMost]

theorem busy_given (E : C.Ciph) (p c n) : let B : QProg (C.withE E).WSig C.P.M 2 _ := (busy C p c n).given E
    Plain (C := C.withE E) (· = ([], [])) B ∧ B.Unitary ∧
      ∀ msg, B.AtMost (WQ.isSignOf msg) (fun _ => false) (if msg.length < n then 1 else 0) := by
  fun_induction busy C p c n with
  | case1 p c n ih =>
    refine ⟨ih.1, ⟨fun ψ => ?_, ih.2.1⟩, ih.2.2⟩
    rw [Laws.apply_perm]
    simp only [flip]; split <;> simp [qnorm, sumFin, Fin.rev, Fin.last, Rat.add_comm]
  | case2 c n ih => exact ih
  | case3 n ih =>
    refine ⟨fun _ => ih.1, fun _ => ih.2.1, fun msg => QProg.atMost_query.2 ⟨fun e => ?_, fun _ => ?_⟩⟩
    · have : msg.length = n := by simp only [WQ.isSignOf, beq_iff_eq] at e; simp [← e]
      simp [this]
    · split
      · next e =>
        have : msg.length = n := by simp only [WQ.isSignOf, beq_iff_eq] at e; simp [← e]
        simpa [this] using ih.2.2 msg
      · exact (ih.2.2 msg).mono (by split <;> split <;> omega)
  | case4 => exact ⟨rfl, trivial, fun _ => trivial⟩

theorem qIdealBusy : QIdealBusy := by
  intro s T b q qs
  have hl : (faest s T b).P.sigLen ≠ 0 := by unfold Params.sigLen; omega
  generalize faest s T b = C at *
  have c1 p c n p' c' : (busy C p c n).Calls p' c' ↔ p ≤ p' ∧ c ≤ c' := by
    unfold QProg.Calls
    rw [busy_count _ _ true false false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      busy_count _ _ false true false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    simp
  have c3 p c n j : (busy C p c n).Asks WQ.isSign j ↔ n ≤ j := by
    unfold QProg.Asks
    rw [busy_count _ _ false false true (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    simp
  have g (E : C.Ciph) := busy_given E q (q * q + C.work 0 qs) qs
  have r (E : C.Ciph) : Plain (C := C.withE E) _ _ := (g E).1.memo (rho := bits _) fun _ _ h _ => h _
  have z (E : C.Ciph) : Plain (C := C.withE E) _ _ := (g E).1.memo (rho := .pure 0) fun _ _ h => h _
  refine ⟨⟨2, fun _ => busy C q (q * q + C.work 0 qs) qs⟩, rfl, fun _ => ⟨fun t => ?_, (c3 ..).2 (Nat.le_refl _),
    (c1 ..).2 ⟨Nat.le_refl _, Nat.le_refl _⟩⟩, fun E => ⟨fun _ msg => ((g E).2.2 msg).mono (by split <;> omega), fun _ => (g E).2.1⟩,
    fun _ => ⟨fun _ _ h => (c1 ..).1 h, fun _ h => (c3 ..).1 h⟩,
    fun η hη => ⟨fun F hF fin hf => ?_, fun n F hF => ?_⟩⟩
  · exact (busy_count _ _ false false false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ..).2 (by simp)
  all_goals refine Eq.trans (congrArg icm (funext fun E => prg_zero hη fun sel pk H ov => ?_)) Ideal.Forge.icm_zero
  · have f : ∀ a v, a = ([], []) → All (· = false) (fin (C.withE E) pk a v) := fun a v e => by
      have := fin_nil (C := C.withE E) hl pk v
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst e
      rcases hf with rfl | rfl
      · exact this.1
      · exact this.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact (r E).game f ..
    · exact (((z E).punct sel).bind fun _ ⟨_, e, h⟩ => by subst e; exact h).game f ..
    · exact (z E).game f ..
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · refine Plain.game (P := (· = false)) ?_ (fun _ _ h => ?_) ..
      · exact fun _ => (r E).pick sel _
      · exact h
    · refine Plain.game (P := (· = false)) ?_ (fun _ _ h => ?_) ..
      · exact ((z E).punct sel).bind fun _ ⟨_, e, _⟩ => by subst e; rfl
      · exact h

end Faest.QI.Forge
