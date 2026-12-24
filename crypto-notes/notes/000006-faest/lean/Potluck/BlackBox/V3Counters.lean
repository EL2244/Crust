import Potluck.Spec.WideCounters
import Potluck.Counters
import Potluck.BlackBox.V3Count
import Potluck.BlackBox.V3Model
/-! The theorems of `Potluck/Spec/WideCounters.lean`. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {α : Type} {m e : Nat}

theorem allH_renamed {H : Fn m} {ρ} {P : α → Prop} {p : Prog (RO m) α} : AllH H P (renamed ρ p) ↔ AllH (fun q => H (ρ q)) P p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact forall_congr' ih
  | query q k ih => exact ih _

theorem never {H : Fn C.P.M} (h : C.HasCounters fun q => H (widen 0#e q)) (k pk) (B : Prog C.WSig α) :
    probWith H (wideFails C e k pk B) = 0 := by
  rw [probWith_ev, ev_congr_H (P := (· = false)) (g := fun _ => 0) ?_ fun _ e => by simp [e, b2r], ev_const]
  refine allH_bind.2 (allH_simulate (I := fun s : List (Bits × Option Bits) => s.any (·.2.isNone) = false) (fun q s hs => ?_) _ rfl)
  cases q with
  | ro q => exact allH_after fun _ => hs
  | sign msg =>
    simp only [wideOracles, allH_renamed, wireOracles, signBits, bind_eq, pure_eq, bind_assoc', pure_bind']
    exact allH_after fun _ => allH_bind.2 ((sign_found (H := fun q => H (widen 0#e q)) h ..).mono fun σ e => by cases σ <;> first | exact hs | cases e)

/-- Exchange the inputs of length `n` with their extensions by `e` zeros. -/
def exchange (n e : Nat) (q : Query) : Query :=
  if q.tag = .H23 ∧ q.inp.length = n then widen 0#e q
  else if q.tag = .H23 ∧ q.inp.length = n + e ∧ q.inp.drop n = toBits 0#e then ⟨.H23, q.inp.take n⟩ else q

theorem exchange_widen {n} {x : Bits} (h : x.length = n) : exchange n e (widen 0#e ⟨.H23, x⟩) = ⟨.H23, x⟩ := by
  subst h
  cases e with
  | zero => simp [exchange, widen, toBits]
  | succ e => simp [exchange, widen]

theorem exchange_twice (n) (q : Query) : exchange n e (exchange n e q) = q := by
  obtain ⟨t, x⟩ := q
  rw [exchange.eq_1 n e ⟨t, x⟩]
  split
  · next h => obtain ⟨rfl, h⟩ := h; exact exchange_widen h
  · split
    · next h =>
      obtain ⟨rfl, l, z⟩ := h
      rw [exchange, ite_eq_left ⟨rfl, by simp at l ⊢; omega⟩, widen, ite_eq_left rfl, ← z, List.take_append_drop]
    · next a b => rw [exchange, ite_eq_right a, ite_eq_right b]

theorem exchange_tag (n) (q : Query) : exchange n e q = q ∨ (q.tag = .H23 ∧ (exchange n e q).tag = .H23) := by
  unfold exchange widen
  split
  · next h => exact .inr ⟨h.1, by simp [h.1]⟩
  · split
    · next h => exact .inr ⟨h.1, rfl⟩
    · exact .inl rfl

theorem wide_rare {s T b} {random : Tag → Bool} (hr : random .H23) (H₀ : Fn (faest s T b).P.M) (k pk) (B : Prog (faest s T b).WSig α) :
    probROM ((wideFails (faest s T b) e k pk B).lift (S := (faest s T b).O)
      fun q => if random q.tag then ask (S := (faest s T b).O) q else .pure (H₀ q)) ≤ 1 / 2 ^ 3000 := by
  refine Rat.le_trans ?_ (stems_epsNone_le s T b)
  show _ ≤ 2 ^ (10 * (faest s T b).P.lam + 64) * _
  generalize faest s T b = C at *
  let ρ := exchange (10 * C.P.lam + 64 + 32) e
  refine Rat.le_trans ?_ (mixed_rare hr H₀ (p := renamed ρ (wideFails C e k pk B)) _ fun H _ live => ?_)
  · rw [probROM_eq, probROM_eq, wp_renamed (ρ := ρ) (fun x y h => (exchange_twice _ x).symm.trans ((congrArg ρ h).trans (exchange_twice _ y))) _
      (fun o => ind (o = true)) (d := []) fun _ => rfl]
    simp only [renamed, lift_lift]
    refine (congrArg (wp · [] _) (congrArg (lift · _) (funext fun q => ?_)) : _ = _) ▸ Rat.le_refl
    rw [lift_ask (S := C.O)]
    rcases exchange_tag (e := e) (10 * C.P.lam + 64 + 32) q with h | ⟨a, b⟩
    · simp only [ρ, h]; split <;> first | rfl | exact (lift_ask (S := C.O) ..).trans (congrArg _ h)
    · simp only [ρ, a, b, hr, ite_true]; rfl
  · rw [← never (H := fun q => H (ρ q)) ?_ k pk B]
    · simp only [probWith, renamed, lift_lift]; rfl
    · intro ch2 a
      obtain ⟨x, hx⟩ := hasCounters_of_live live ch2 a
      exact ⟨x, by simpa only [Admits, ρ, exchange_widen (n := 10 * C.P.lam + 64 + 32) (x := C.z3 ch2 a.toList x) (by simp [z3]; omega)] using hx⟩

theorem wideSignFails : WideSignFails := fun s T b e k pk _ B H =>
  ⟨fun h => never h k pk B, wide_rare (random := fun t => isRandom t || t = .Hlbl) rfl H k pk B, by
    simpa only [ite_true, lift_id] using wide_rare (e := e) (random := fun _ => true) rfl H k pk B⟩

theorem widen_inj (hi : BitVec e) (x y : Query) (h : widen hi x = widen hi y) : x = y := by
  obtain ⟨t, x⟩ := x
  obtain ⟨u, y⟩ := y
  unfold widen at h
  split at h <;> split at h <;> simp_all

theorem wideFailuresAreSeen : WideFailuresAreSeen := fun C k pk =>
  ⟨fun A => by rw [wideFails, (widthZeroIsV3 C).1]; rfl, fun e msg => by
    rw [wideFails, simulate_ask (S := C.WSig), wideOracles, probROM_eq, bind_eq, wp_bind]
    simp only [pure_eq, wp_pure]
    rw [← wp_renamed (widen_inj 0#e) _ (fun r : Option Bits × List (Bits × Option Bits) => ind (r.2.any (·.2.isNone) = true)) (c := []) fun _ => rfl]
    simp only [wireOracles, signBits, pickRho, bind_eq, pure_eq, bind_assoc', pure_bind', List.any_cons, List.any_nil,
      Bool.or_false, Option.isNone_map, Bool.false_eq_true, ite_false, wp_bind, wp_bits, wp_pure,
      Option.isNone_iff_eq_none, sign_none, avg_const, epsNone_eq]⟩

end Faest.BlackBox.V3
