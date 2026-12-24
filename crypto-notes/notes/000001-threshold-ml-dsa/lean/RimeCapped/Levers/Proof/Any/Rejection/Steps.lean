import RimeCapped.Levers.Proof.Any.Rejection.Claims
import RimeCapped.Levers.Proof.Rejection.Signer
import RimeCapped.Proof.Rejection.Given
/-! # The nonce of a signer is read in steps -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Reject (nonce full signer_of)
open RimeCapped.Reject (chanceOf chanceOf_ne_zero mem_given given_bind given_given mean_split map_given_const)
open scoped ENNReal

/-! ## A value y, a function f of it, and a draw that depends on it -/
section
variable {K L : Type} (N : PMF Pair) (f : Pair → K) (Fi : Pair → PMF (Option (Vec 6 ℤ)))
private abbrev joined : PMF (Pair × K × Option (Vec 6 ℤ)) := N.bind fun y => (y, f y, ·) <$> Fi y
private theorem mem_joined {v : Pair × K × Option (Vec 6 ℤ)} (h : v ∈ (joined N f Fi).support) : f v.1 = v.2.1 := by
  obtain ⟨y, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
  rfl
private theorem given_joined (k : K) : given (joined N f Fi) (·.2.1 = k) = joined (given N (f · = k)) f Fi :=
  given_bind N _ fun y v hv => by obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv; rfl
private theorem chance_joined {k : K} (h : chanceOf N (f · = k) ≠ 0) : chanceOf (joined N f Fi) (·.2.1 = k) ≠ 0 := by
  obtain ⟨y, hy, e⟩ := chanceOf_ne_zero.1 h
  obtain ⟨r, hr⟩ := (Fi y).support_nonempty
  exact chanceOf_ne_zero.2 ⟨(y, f y, r), (PMF.mem_support_bind_iff ..).2 ⟨y, hy, (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩⟩, e⟩
private theorem getD_ite (r : Option (Vec 6 ℤ)) : (if r.isSome then some (r.getD 0) else none) = r := by cases r <;> rfl
private theorem draw_step (lo : K → L) : (N.map fun y => (lo (f y), y, (0 : Vec 6 ℤ))) =
    ((N.map f).map fun k => (lo k, k, (0 : Vec 6 ℤ))).bind fun r => ((given N (f · = r.2.1)).map (·, (0 : Vec 6 ℤ))).map (r.1, ·) :=
  ext_mean fun φ => by
    rw [mean_bind, mean_map (N.map f)]
    simp only [mean_map (given ..), mean_map ((given ..).map _)]
    rw [mean_split N f fun k y => φ (lo k, y, 0), mean_map]
private theorem refined_ok {k : K} (h : chanceOf N (f · = k) ≠ 0) {r : Option (Vec 6 ℤ)}
    (hr : r ∈ ((·.2.2) <$> given (joined N f Fi) (·.2.1 = k)).support) : chanceOf (joined N f Fi) (·.2 = (k, r)) ≠ 0 := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨a, b⟩ := (mem_given (chance_joined N f Fi h)).1 hv
  exact chanceOf_ne_zero.2 ⟨v, a, Prod.ext b rfl⟩
private theorem refine_step {k : K} (h : chanceOf N (f · = k) ≠ 0) :
    (((given N (f · = k)).map (·, (0 : Vec 6 ℤ))).bind fun h : Pair × Vec 6 ℤ => (Fi h.1).map fun r => (r.isSome, h.1, r.getD 0)) =
      (((·.2.2) <$> given (joined N f Fi) (·.2.1 = k)).map fun r => (r.isSome, k, r.getD 0)).bind fun r : Bool × K × Vec 6 ℤ =>
        ((given (joined N f Fi) (·.2 = (r.2.1, if r.1 then some r.2.2 else none))).map fun v => (v.1, v.2.2.getD 0)).map (r.1, ·) :=
  ext_mean fun φ => by
    calc _ = mean (given (joined N f Fi) (·.2.1 = k)) fun v => φ (v.2.2.isSome, v.1, v.2.2.getD 0) := by
          simp only [given_joined, mean_bind, mean_map, mean_map']
      _ = _ := by
          refine (mean_split (given (joined N f Fi) (·.2.1 = k)) (·.2.2) fun r v => φ (r.isSome, v.1, v.2.2.getD 0)).symm.trans ?_
          rw [mean_bind, mean_map (_ <$> _)]
          refine mean_congr _ fun r hr => ?_
          have e (v : Pair × K × Option (Vec 6 ℤ)) : v.2.1 = k ∧ v.2.2 = r ↔ v.2 = (k, r) := (Prod.ext_iff (x := v.2) (y := (k, r))).symm
          have z := refined_ok N f Fi h hr
          simp only [mean_map, getD_ite]
          rw [given_given (by simpa only [e] using z)]
          simp only [e]
private theorem shown_fresh {k : K} (h : chanceOf N (f · = k) ≠ 0) :
    (((given N (f · = k)).map (·, (0 : Vec 6 ℤ))).bind fun h : Pair × Vec 6 ℤ => PMF.pure (f h.1)) = .pure k := by
  rw [PMF.bind_map]; exact map_given_const h fun _ _ e => e
private theorem shown_dropped {k : K} {r : Option (Vec 6 ℤ)} (h : chanceOf (joined N f Fi) (·.2 = (k, r)) ≠ 0) :
    (((given (joined N f Fi) (·.2 = (k, r))).map fun v => (v.1, v.2.2.getD 0)).bind fun h : Pair × Vec 6 ℤ => PMF.pure (f h.1)) = .pure k := by
  rw [PMF.bind_map]; exact map_given_const h fun v hv e => (mem_joined N f Fi hv).trans (congrArg Prod.fst e)
private theorem reveal_step (C : K → Vec 6 ℤ → PMF Pair) (d : K × Vec 6 ℤ) {k : K} {r : Vec 6 ℤ}
    (h : chanceOf (joined N f Fi) (·.2 = (k, some r)) ≠ 0)
    (hC : (fun v => (v.1.1, v.1.2 + r)) <$> given (joined N f Fi) (·.2 = (k, some r)) = C k r) :
    (((given (joined N f Fi) (·.2 = (k, some r))).map fun v => (v.1, v.2.2.getD 0)).bind fun h : Pair × Vec 6 ℤ =>
        PMF.pure (f h.1, h.2, (h.1.1, h.1.2 + h.2), (0 : Vec 6 ℤ))) =
      (PMF.pure (k, r, d)).bind fun s : K × Vec 6 ℤ × K × Vec 6 ℤ => ((C s.1 s.2.1).map (·, (0 : Vec 6 ℤ))).map (s.1, s.2.1, ·) :=
  ext_mean fun φ => by
    simp only [mean_bind, mean_map, mean_pure, ← hC, mean_map']
    refine mean_congr _ fun v hv => ?_
    obtain ⟨a, b⟩ := (mem_given h).1 hv
    rw [mem_joined N f Fi a, b]; rfl
private theorem flag_step (acc : Pair → PMF Bool) (d : K) :
    ((N.map (·, (0 : Vec 6 ℤ))).bind fun h : Pair × Vec 6 ℤ => (acc h.1).map fun b => if b then some h else none) =
      ((Prod.snd <$> N.bind fun y => (y, ·) <$> acc y).map fun b => if b then some d else none).bind fun r => r.elim (.pure none) fun _ =>
        ((Prod.fst <$> given (N.bind fun y => (y, ·) <$> acc y) (·.2)).map (·, (0 : Vec 6 ℤ))).map some :=
  ext_mean fun φ => by
    set T := N.bind fun y => (y, ·) <$> acc y with hT
    calc _ = mean T fun v => φ (if v.2 then some (v.1, 0) else none) := by simp only [hT, mean_bind, mean_map, mean_map']
      _ = _ := by
          rw [← mean_split T Prod.snd fun b v => φ (if b then some (v.1, 0) else none), mean_bind, mean_map (_ <$> _)]
          refine congrArg _ (funext fun b => ?_)
          cases b <;> simp
end

variable {ρ : Row} (A : Mat) (accept : ℝ → PMF Bool)
/-- The law of the nonce given the record, the index and the refinement. -/
def nonceGiven : View ρ → Held ρ → PMF (Pair × Vec 6 ℤ)
  | .gone, _ => .pure 0
  | .fresh _, h => (given (nonce ρ A) fun y => index (image A y) = h.1).map (·, 0)
  | .refined _ I b, h => (given (full A I) (·.2 = (h.1, if b then some h.2 else none))).map fun v => (v.1, v.2.2.getD 0)
  | .aimed I w, _ => (onCoset 0 A 0 I w).map (·, 0)
  | .flagged I w c x, _ => (Prod.fst <$> given (tested A accept I w c x) (·.2)).map (·, 0)
/-- The index and the outcome can occur. -/
def Occurs : View ρ → Held ρ → Prop
  | .fresh _, h => chanceOf (nonce ρ A) (fun y => index (image A y) = h.1) ≠ 0
  | .refined _ I b, h => chanceOf (full A I) (·.2 = (h.1, if b then some h.2 else none)) ≠ 0
  | _, _ => True
theorem steps_of (H : Readings) : Steps := fun ρ κ F A G D => by
  have S := signer_of H F G
  refine ⟨nonceGiven A D.laws.accept, Occurs A, fun _ => rfl, fun _ => trivial, ?_, fun r hr => ?_, fun l I h ok => ?_,
    fun l I h ok r hr => ?_, fun l h ok => ?_, fun l I h ok => ?_, fun l I h ok => ?_, fun _ _ _ _ _ _ => trivial, fun I w c x h _ => ?_,
    fun _ _ _ _ _ _ _ _ => trivial, fun I w c x h _ => ?_⟩
  · simp only [signer, Reads.engine, exactReads, Reject.exactReads, nonceGiven, Draws.exact]
    exact draw_step (nonce ρ A) (fun y => index (image A y)) Row.low
  · obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
    exact chanceOf_ne_zero.2 ⟨y, hy, rfl⟩
  · simp only [signer, Reads.engine, exactReads, Reject.exactReads, nonceGiven, Draws.exact, full]
    exact refine_step (nonce ρ A) (fun y => index (image A y)) (fun y => finer 0 A 0 0 y I) ok
  · obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    simp only [Occurs, getD_ite, full]
    exact refined_ok (nonce ρ A) (fun y => index (image A y)) (fun y => finer 0 A 0 0 y I) ok hs
  · simp only [signer, Reads.engine, nonceGiven]
    exact shown_fresh (nonce ρ A) (fun y => index (image A y)) ok
  · simp only [signer, Reads.engine, nonceGiven, full]
    exact shown_dropped (nonce ρ A) (fun y => index (image A y)) (fun y => finer 0 A 0 0 y I) ok
  · have ok' : chanceOf (full A I) (·.2 = (h.1, some h.2)) ≠ 0 := ok
    have z : idealFiner h.1 I (some h.2) ≠ 0 := fun z => by
      obtain ⟨v, hv, e⟩ := chanceOf_ne_zero.1 ok'
      have m : some h.2 ∈ ((Reject.exactReads A 0 D.laws.accept).finer h.1 I).support := (PMF.mem_support_map_iff ..).2
        ⟨v, (mem_given (chanceOf_ne_zero.2 ⟨v, hv, congrArg Prod.fst e⟩)).2 ⟨hv, congrArg Prod.fst e⟩, congrArg Prod.snd e⟩
      exact m (nonpos_iff_eq_zero.1 ((S.kept 0 _ h.1 I h.2).trans (by rw [z, mul_zero])))
    simp only [signer, Reads.engine, nonceGiven, full, if_true]
    exact reveal_step (nonce ρ A) (fun y => index (image A y)) (fun y => finer 0 A 0 0 y I)
      (fun k r => onCoset 0 A 0 I (point k + modq r)) 0 ok' (S.coset h.1 I h.2 z)
  · simp only [signer, Reads.engine, exactReads, nonceGiven, Draws.exact, tested]
    exact flag_step (onCoset 0 A 0 I w) (fun y => D.laws.accept (theta I c x y)) h
  · simp only [signer, Reads.engine, exactReads, nonceGiven]
    exact (PMF.bind_map ..).trans (PMF.bind_pure _)
end RimeCapped.Levers.Any.Teams
