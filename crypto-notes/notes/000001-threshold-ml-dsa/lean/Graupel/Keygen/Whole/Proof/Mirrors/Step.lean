import Graupel.Keygen.Whole.Proof.Mirrors.Points
import Graupel.Keygen.Whole.Proof.Mirrors.Run
/-! # One step on two leads with the same vectors -/
noncomputable section
namespace Graupel.Keygen.Whole.Mirror
open Classical Finset Function Common _root_.Graupel.Keygen.Whole.Order
open Tamper (away)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {P : Public}

/-! ## True coins -/
/-- The view of round ι has the drawn values of those among the first three coins that are open. -/
def TrueCoins (P : Public) (ι : ℕ) (v : View) : Prop :=
  (24 ≤ ι → v.coin 0 = P.coin 0) ∧ (26 ≤ ι → v.coin 1 = P.coin 1) ∧ (28 ≤ ι → v.coin 2 = P.coin 2)
theorem planted_holds (P : Public) : P.planted (.inl (.expandA ((P.coin 0).bytes 10))) = some P.A ∧
    P.planted (.inl (.halvesSk ((P.coin 0).bytes 12))) = some P.halves.1 ∧
    P.planted (.inl (.halvesOk ((P.coin 0).bytes 12))) = some P.halves.2 ∧
    P.planted (.inr (.projection (P.coin 1))) = some P.bits ∧ P.planted (.inr (.claims (P.coin 2))) = some P.weights := by
  simp [Public.planted, Public.opened, Public.table]
/-- On true coins a reply brings the drawn answers. -/
theorem takes_sound {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} (h : Takes t v ι x v') (g : Grows P.planted t)
    (hv : Sound P ι v) (c : TrueCoins P (ι + 1) v') : Sound P (ι + 1) v' := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := planted_holds P
  cases h with
  | begin => exact ⟨by omega, by omega, by omega⟩
  | opened came ω y A a a' hA ha ha' =>
    obtain rfl : ω = P.coin 0 := by simpa using c.1 le_rfl
    exact ⟨fun _ => ⟨Option.some.inj (hA.symm.trans (g _ _ p1)), Option.some.inj (ha.symm.trans (g _ _ p2)),
      Option.some.inj (ha'.symm.trans (g _ _ p3))⟩, by omega, by omega⟩
  | projection ω b h =>
    obtain rfl : ω = P.coin 1 := by simpa using c.2.1 le_rfl
    exact ⟨fun _ => hv.table (by omega), fun _ => Option.some.inj (h.symm.trans (g _ _ p4)), by omega⟩
  | claims ω b h =>
    obtain rfl : ω = P.coin 2 := by simpa using c.2.2 le_rfl
    exact ⟨fun _ => hv.table (by omega), fun _ => hv.bits (by omega), fun _ => Option.some.inj (h.symm.trans (g _ _ p5))⟩
  | sums => exact ⟨fun _ => hv.table (by omega), by omega, by omega⟩
  | lengths => exact ⟨fun _ => hv.table (by omega), fun _ => hv.bits (by omega), by omega⟩
  | _ => exact ⟨fun _ => hv.table (by omega), fun _ => hv.bits (by omega), fun _ => hv.weights (by omega)⟩

/-! ## Lost states -/
variable (N C P) in
/-- An honest party has sent on a view with a false coin, or it has stopped before it sent in round 31. -/
def Doomed (s : Run) : Prop :=
  ∃ j ∈ honest N C, (∃ ι v, s.sent j ι = some v ∧ ¬ TrueCoins P ι v) ∨ (s.round j = 0 ∧ s.sent j 31 = none)
theorem doomed_step {s : Run} {t t' : Answers} {i : Party} {x : Reply} {y} (o : Orderly T N C loads s t)
    (h : Stepped T N C loads s i x t' y) (d : Doomed N C P s) : Doomed N C P y.2 := by
  obtain ⟨j, hj, d⟩ := d
  refine ⟨j, hj, ?_⟩
  cases h with
  | ignored => exact d
  | failed =>
    refine d.imp_right fun d => ⟨?_, d.2⟩
    show update s.round i 0 j = 0
    rw [update_apply]; split_ifs; exacts [rfl, d.1]
  | stored _ _ _ hι =>
    refine d.imp_right fun d => ⟨?_, d.2⟩
    show update s.round i 32 j = 0
    rw [update_of_ne (by rintro rfl; omega), d.1]
  | sent v' u h =>
    have r := h.range
    simp only [send_sent, send_round, note_sent, note_round]
    by_cases e : j = i
    · subst e
      obtain ⟨ι, v, e, d⟩ | d := d
      · have := (o.range j ι v e).2.2.2
        exact .inl ⟨ι, v, by rw [update_self, update_of_ne (by omega), e], d⟩
      · omega
    · rwa [update_of_ne e, update_of_ne e]
/-- No party stores on true coins in such a state. -/
theorem doomed_coin {s : Run} {t : Answers} (o : Orderly T N C loads s t) (h : Settled T N C s t (s.at N C 31))
    (d : Doomed N C P s) : (s.at N C 31).coin ≠ P.coin := by
  intro c
  obtain ⟨j, hj, ⟨ι, v, e, d⟩ | d⟩ := d
  · obtain ⟨-, r1, r2, -⟩ := o.range j ι v e
    obtain rfl : s.at N C ι = v := Option.some.inj ((h.common ι r1 r2 j hj).symm.trans e)
    obtain ⟨k0, -, k1, -, k2, -⟩ := h.kept ι r2
    exact d ⟨fun l => (k0 l).2.trans (congrFun c 0), fun l => (k1 l).1.trans (congrFun c 1),
      fun l => (k2 l).1.trans (congrFun c 2)⟩
  · exact absurd ((h.common 31 (by omega) le_rfl j hj).symm.trans d.2) (by simp)
theorem doomed_after {s : Run} {t t' : Answers} {i : Party} {x : Reply} {v' : View} (o : Orderly T N C loads s t)
    (hi : i ∈ honest N C) (r : 22 ≤ s.round i) (r' : s.round i < 31) (c : ¬ TrueCoins P (s.round i + 1) v') :
    ∀ a ∈ (lawWith (ro dist) (after T N C loads s i x v') t').support, Doomed N C P a.1.2 := by
  intro a ha
  unfold after at ha
  rw [if_neg r'.ne] at ha
  split_ifs at ha
  · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 ha
    exact ⟨i, hi, .inl ⟨_, v', by simp only [send_sent, update_self], c⟩⟩
  · rw [mem_lawWith_pure.1 ha]
    refine ⟨i, hi, .inr ⟨update_self .., ?_⟩⟩
    rcases e : s.sent i 31 with _ | v
    · rfl
    · have := (o.range i 31 v e).2.2.2; omega

/-! ## The step -/
variable (P) in
def Sounds (s : Run) : Prop := ∀ j ι v, s.sent j ι = some v → Sound P ι v
theorem view_sound {s : Run} {t : Answers} {i : Party} (o : Orderly T N C loads s t) (h : Sounds P s) (hi : i ∈ honest N C)
    (r : s.round i ≤ 31) : Sound P (s.round i) (s.view i) := by
  unfold Run.view
  rcases e : s.sent i (s.round i) with _ | v
  · by_cases l : 23 ≤ s.round i
    · have := (o.now i hi l).2; rw [min_eq_left r, e] at this; cases this
    · exact ⟨by omega, by omega, by omega⟩
  · exact h _ _ _ e
/-- The result of a step with the value a added to a stored share. -/
def raised (a : RQ) : Option (Message ⊕ Secrets) → Option (Message ⊕ Secrets) :=
  Option.map (Sum.map id fun p => { p with share := p.share + a })
variable (N C P) (ω : Fin 4 → Coin) (R : Others) (n : Option Names) (L L' : Lead) in
/-- The first result is lost, or the two results are those of one state under the two leads. -/
def Alike (a : RQ) (y y' : (Option (Message ⊕ Secrets) × Run) × Answers) : Prop :=
  Doomed N C P y.1.2 ∨ y.1.1 = raised a y'.1.1 ∧ y.2 = y'.2 ∧
    ∃ s, Sounds P s ∧ y.1.2 = dress N C ω R n L s ∧ y'.1.2 = dress N C ω R n L' s
variable {ω : Fin 4 → Coin} {R : Others} {n : Option Names} {L L' : Lead} {s : Run} {ok : Coefficients}
theorem Alike.intro {a : RQ} {o o' : Option (Message ⊕ Secrets)} {r r' : Run} {t : Answers} (s : Run) (h : Sounds P s)
    (e : o = raised a o') (e₁ : r = dress N C ω R n L s) (e₂ : r' = dress N C ω R n L' s) :
    Alike N C P ω R n L L' a ((o, r), t) ((o', r'), t) := .inr ⟨e, rfl, s, h, e₁, e₂⟩
variable (hF : SameForms) (hU : SameUploads) (hD : Deals) (fit : Fit T N C) (hS : Same P L L')
  (hk : ∀ k, L.value (.ok k) = L'.value (.ok k) + ok k)
include hF hU hD fit hS hk
theorem after_alike {t : Answers} {i : Party} {x : Reply} {v' : View} (h : Sounds P s) (hv : Sound P (s.round i) (s.view i))
    (hv' : Sound P (s.round i + 1) v') : Coupled (Alike N C P ω R n L L' (away C i • ringElement ok)) 1 0
      (lawWith (ro dist) (after T N C loads (dress N C ω R n L s) i x v') t)
      (lawWith (ro dist) (after T N C loads (dress N C ω R n L' s) i x v') t) := by
  have h' : Sounds P (s.note i x) := fun j ι v e => h j ι v (by rwa [note_sent] at e)
  unfold after
  simp only [dress_round, dress_view, dress_note]
  by_cases p : (dress N C ω R n L s).Passes T N C loads i (s.view i) v' (s.round i)
  · rw [if_neg (not_not.2 p), if_neg (not_not.2 ((passes_same ω R n s hD fit hU hS hv hv' i).1 p))]
    split_ifs
    · refine Coupled.pure (.intro { s.note i x with round := update (s.note i x).round i 32 } h' ?_ rfl rfl)
      have := stored_same (v := v') ω R n (s.note i x) hD fit hU hS hk i
      rw [secrets_eq, secrets_eq] at this
      show some (Sum.inr _) = some (Sum.inr _)
      rw [secrets_eq, secrets_eq, show coefficientElement _ = _ from this]
    · rw [lawWith_map, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
      refine map_same _ fun u _ => .intro (sending (s.note i x) i (s.round i + 1) v'
        (Order.padded T N C (dress N C ω R n L (s.note i x)) i (s.round i + 1) v' u)) (fun j ι v e => ?_)
        (congrArg (some ∘ Sum.inl) (message_same ω R n _ hD fit hF hU hS hv' i u)) (dress_send ..) ?_
      · change update (s.note i x).sent i (update ((s.note i x).sent i) (s.round i + 1) v') j ι = some v at e
        by_cases e1 : j = i
        · subst e1
          rw [update_self, update_apply] at e
          split_ifs at e with e2
          · cases e; exact e2 ▸ hv'
          · exact h' _ _ _ e
        · rw [update_of_ne e1] at e; exact h' _ _ _ e
      · rw [padded_same ω R n _ fit hF hU hS hv']; exact dress_send ..
  · rw [if_pos p, if_pos (mt (passes_same ω R n s hD fit hU hS hv hv' i).2 p)]
    exact Coupled.pure (.intro { s with round := update s.round i 0 } h rfl rfl rfl)
theorem step_alike {t : Answers} {i : Party} (x : Reply) (o : Orderly T N C loads (dress N C ω R n L s) t)
    (g : Grows P.planted t) (h : Sounds P s) (hi : i ∈ honest N C) :
    Coupled (Alike N C P ω R n L L' (away C i • ringElement ok)) 1 0
      (lawWith (ro dist) ((dress N C ω R n L s).step T N C loads i x) t)
      (lawWith (ro dist) ((dress N C ω R n L' s).step T N C loads i x) t) := by
  rcases e : (s.view i).take (s.round i) x with _ | p
  · rw [step_none (s := dress N C ω R n L s) e, step_none (s := dress N C ω R n L' s) e]
    exact Coupled.pure (.intro s h rfl rfl rfl)
  rw [step_some (s := dress N C ω R n L s) e, step_some (s := dress N C ω R n L' s) e, lawWith_seq, lawWith_seq]
  refine bind_same _ fun y hy => ?_
  have ht := takes_of_reads e (reads_of_mem (take_plain e) hy)
  have hv : Sound P (s.round i) (s.view i) := view_sound (s := dress N C ω R n L s) o h hi ht.range.2
  by_cases c : s.round i = 31 ∨ TrueCoins P (s.round i + 1) y.1
  · refine after_alike hF hU hD fit hS hk h hv (c.elim (fun c => ?_) (takes_sound ht (g.trans (grows_law _ _ y hy)) hv))
    rw [c] at ht hv ⊢
    rw [ht.last.1]
    exact ⟨fun _ => hv.table (by omega), fun _ => hv.bits (by omega), fun _ => hv.weights (by omega)⟩
  · rw [not_or] at c
    exact of_left _ fun a ha _ => .inl (doomed_after o hi ht.range.1 (lt_of_le_of_ne ht.range.2 c.1) c.2 a ha)
end Graupel.Keygen.Whole.Mirror
