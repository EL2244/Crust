import MoulinUnaided.Proof.Box.NetStep
import MoulinUnaided.Proof.Box.NetTruth
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {r : ℕ} {j : Party G} {u : Run G} {L : Seen G}

theorem Known.valid_miss (K : Known) {d : Auth Moulin.Fp} (h : Valid K.row K.s K.t d) (β : Fin 982 → Moulin.F) :
    ∑ b, β b * (K.key + (d - K.t.d)).miss b = 0 :=
  sum_eq_zero fun b _ => by rw [show (K.key + _).miss b = 0 from (valid_iff h.1 K.tk).1 h b, mul_zero]
theorem Noise.near_ν (v : Noise) (c) : (v.setν c).Near v := ⟨rfl, rfl, rfl, rfl⟩
theorem Noise.near_β (v : Noise) (b c) : ((v.setβ b).setν c).Near v := ⟨rfl, rfl, rfl, rfl⟩
theorem Noise.near_α (v : Noise) (a c) : ((v.setα a).setν c).Near v := ⟨rfl, rfl, rfl, rfl⟩
section
variable (K : Known) (v : Noise) (u : Run G) (L : Seen G) (k : Then G) (σ c : Moulin.F)
theorem Known.then_ν : K.then (v.setν c) k = K.then v k := by cases k <;> rfl
theorem Known.member_coms (y) : K.member v u ⟨L, .coms y σ k⟩ =
    ⟨L, .coms y (σ + if K.Holds u L then 0 else v.ν) (K.then v k)⟩ := rfl
theorem Known.coms_ν (y) (h : ¬ K.Holds u L) : K.member (v.setν c) u ⟨L, .coms y σ k⟩ = ⟨L, .coms y (σ + c) (K.then v k)⟩ := by
  rw [Known.member_coms, if_neg h, Known.then_ν]; rfl
theorem Known.sums_ν (ls) (h : K.Shifted k) :
    K.member (v.setν c) u ⟨L, .sums ls σ k⟩ = ⟨L, .sums (K.lines v L.db ls) (σ + c) (K.then v k)⟩ := by
  rw [← K.then_ν v k c]
  exact congrArg (fun x => PartyRun.mk L (.sums _ (σ + x) _)) (if_pos h)
end
theorem mean_eq_le {S S' : Noises G → State G} (F : State G → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ n, S' n = S n) :
    avg (unif (Noises G)) (fun n => F (S n)) ≤ avg (unif (Noises G)) (fun n => F (S' n)) + c := by
  simp only [h]; exact le_self_add

variable {d : Auth Moulin.Fp} {dw : Tn → Fin 768 → Moulin.Fp} {a : Mv Moulin.Fp} {key : KeyRows}
theorem net_entered (shifts : Shifts) (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j)
    {pool} (hb : D.1.s.place r j = ⟨L, .entered key pool⟩) : Couples O D (.net r j (.sums d dw a)) := by
  have sh := f.shaped r u hu j
  rw [hb] at sh
  obtain ⟨h1, rfl⟩ := sh
  obtain ⟨P, rc, rfl⟩ : ∃ P rc, u = .batch P rc := by cases u <;> simp_all
  have hr := f.run_lt hu
  refine net_pure hu _ (by simp only [Sim.before, hu, hl, hb, Option.elim, if_true]; rfl) (step_entered _ hb) _
    (fun n => step_entered _ (Duo.plus_lead hu hl hb n)) fun F hF => ?_
  have hc : D.1.s.lawCost (.net r j (.sums d dw a)) = 1 := by simp [State.lawCost, hb, State.leads_iff hu, hl]
  rw [hc, Nat.cast_one, one_mul]
  simp only [Known.keyRows_sigma]
  set b : PartyRun G := ⟨[.sums d dw a], .coms 0 (key.sigma d) (.serve d dw pool)⟩
  by_cases hv : Valid (Run.batch P rc).row (D.holder (Run.batch P rc).of).s (D.1.told r) d
  · refine mean_eq_le F _ fun n => (D.plus_echo O n r j b none).trans (congrArg ((D.plus O n).echo r j · none) ?_)
    rw [Duo.onMember_lead O n hu hl, Known.valid_miss _ hv]
    exact congrArg (fun σ => PartyRun.mk _ (.coms 0 (_ + σ) _)) (if_pos hv)
  · refine le_of_eq_of_le (congrArg _ (funext fun n => congrArg F (Eq.symm ?_))) (entry_le shifts f hu hv
      (fun n => (D.set (D.1.s.echo r j b none)).plus O n) (fun n β c => ?_) F hF)
    · refine (Duo.plus_echo_set hr hu hl (Noise.near_ν ..) b none).trans (congrArg ((D.plus O n).echo r j · none) ?_)
      exact Known.coms_ν _ _ _ _ _ _ _ _ hv
    · rw [Duo.plus_echo_set hr hu hl (Noise.near_β ..), Duo.plus_echo_set hr hu hl (Noise.near_ν ..)]; rfl
theorem net_handing (shifts : Shifts) (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j)
    {move} (hb : D.1.s.place r j = ⟨L, .resharing key move⟩) : Couples O D (.net r j (.sums d dw a)) := by
  have hr := f.run_lt hu
  refine net_pure hu _ (by simp only [Sim.before, hu, hl, hb, Option.elim, if_true]; rfl) (step_handing _ hb) _
    (fun n => by
      rw [step_handing _ (Duo.plus_lead hu hl hb n), Known.omega_lines _ _ (Seen.db (.sums d dw a :: L)), Known.lines_sent])
    fun F hF => ?_
  have hc : D.1.s.lawCost (.net r j (.sums d dw a)) = 1 := by simp [State.lawCost, hb, State.leads_iff hu, hl]
  rw [hc, Nat.cast_one, one_mul]
  simp only [Known.keyRows_sigma]
  set b : PartyRun G := ⟨.sums d dw a :: L,
    .sums (omegaLines move.ω) (key.sigma d) (.weights d (shifted a.1 d.v.s.1) a.2 move.tie)⟩
  by_cases hv : Valid u.row (D.holder u.of).s (D.1.told r) d
  · refine mean_eq_le F _ fun n => (D.plus_put O n r j b).trans (congrArg ((D.plus O n).put r j) ?_)
    rw [Duo.onMember_lead O n hu hl, Known.valid_miss _ hv]
    exact congrArg (fun σ => PartyRun.mk _ (.sums _ (_ + σ) _)) (if_neg (not_not.2 hv))
  · refine le_of_eq_of_le (congrArg _ (funext fun n => congrArg F (Eq.symm ?_))) (entry_le shifts f hu hv
      (fun n => (D.set (D.1.s.put r j b)).plus O n) (fun n β c => ?_) F hF)
    · refine (Duo.plus_put_set hr hu hl (Noise.near_ν ..) b).trans (congrArg ((D.plus O n).put r j) ?_)
      exact Known.sums_ν _ _ _ _ _ _ _ _ hv
    · rw [Duo.plus_put_set hr hu hl (Noise.near_β ..), Duo.plus_put_set hr hu hl (Noise.near_ν ..)]; rfl

theorem Known.then_took (K : Known) (v) (k : Then G) (yq) : (K.then v k).took yq = K.then v (k.took yq) := by
  cases k <;> rfl
theorem Known.ties_congr (K : Known) {v v' : Noise} (h : ∀ l, v'.α (.inr l) = v.α (.inr l)) (x) :
    K.ties v' x = K.ties v x := by funext i; simp only [Known.ties, h]
theorem Known.tee_congr (K : Known) {v v' : Noise} (h : ∀ l, v'.α (.inr l) = v.α (.inr l)) (x) :
    K.tee v' x = K.tee v x := by simp only [Known.tee, h]
theorem Known.then_opened (K : Known) (v : Noise) {k : Then G} {x} (h : k.Opens x) (yq c ν) :
    K.then ((v.setα (update v.α x c)).setν ν) (k.took yq) = K.then (v.setν ν) (k.took yq) := by
  have e (i l) : ((v.setα (update v.α (.inl i) c)).setν ν).α (.inr l) = (v.setν ν).α (.inr l) := by
    show update v.α (.inl i) c (.inr l) = v.α (.inr l)
    rw [update_of_ne Sum.inr_ne_inl]
  cases k with
  | rho =>
    rcases x with i | x
    · exact congrArg₂ (Then.rho _ _) (K.ties_congr (e i) _) (K.tee_congr (e i) _)
    · exact h.elim
  | weights =>
    rcases x with i | x
    · exact congrArg (Then.weights _ _ _) (K.ties_congr (e i) _)
    · exact h.elim
  | serve => exact h.elim
  | _ => rfl
theorem sum_erase_update {ι : Type} [Fintype ι] [DecidableEq ι] (α e : ι → Moulin.F) (x c) :
    ∑ z ∈ univ.erase x, update α x c z * e z = ∑ z ∈ univ.erase x, α z * e z :=
  sum_congr rfl fun z hz => by rw [update_of_ne (ne_of_mem_erase hz)]
theorem net_opened (inv : Inverts) (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j)
    {ls σ k y yq} (hb : D.1.s.place r j = ⟨L, .sums ls σ k⟩) : Couples O D (.net r j (.opened y yq)) := by
  have hr := f.run_lt hu
  have sh := f.shaped r u hu j
  rw [hb] at sh
  have hh := (D.known O 0 r u).holds_opened y inv yq sh.1 sh.2
  set e := (D.1.told r).err L.db ls y
  refine net_pure hu D.1.found (by simp only [Sim.before, hu, hl, Option.elim, if_true]) (step_sums _ hb)
    (fun n => (D.plus O n).echo r j ⟨.opened y yq :: L, .coms y (σ + ls.sigma y +
      ((if (D.known O 0 r u).Shifted k then (nth n r).ν else 0) + ∑ x, (nth n r).α x * e x))
      ((D.known O n r u).then (nth n r) (k.took yq))⟩) (fun n => ?_) fun F _ => ?_
  · rw [step_sums (ls := (D.known O n r u).lines (nth n r) L.db ls) _ (Duo.plus_lead hu hl hb n), Known.then_took,
      Known.lines_sigma, add_add_add_comm]
    rfl
  set b : PartyRun G := ⟨.opened y yq :: L, .coms y (σ + ls.sigma y) (k.took yq)⟩
  by_cases h : (D.known O 0 r u).Holds u b.seen
  · refine mean_eq_le F _ fun n => (D.plus_echo O n r j b none).trans (congrArg ((D.plus O n).echo r j · none) ?_)
    rw [Duo.onMember_lead O n hu hl, if_neg (hh.1 h).1, show e = 0 from (hh.1 h).2]
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
    exact congrArg (fun σ => PartyRun.mk _ (.coms y σ _)) ((congrArg _ (if_pos h)).trans (add_zero _))
  have put (n : Noises G) (c) : (D.set (D.1.s.echo r j b none)).plus O ((Noises.field hr Noise.onν).put n c) =
      (D.plus O n).echo r j ⟨b.seen, .coms y (σ + ls.sigma y + c) ((D.known O n r u).then (nth n r) (k.took yq))⟩ := by
    refine (Duo.plus_echo_set hr hu hl (Noise.near_ν _ c) b none).trans (congrArg ((D.plus O n).echo r j · none) ?_)
    exact Known.coms_ν _ _ _ _ _ _ _ _ h
  refine le_add_right (le_of_eq (Eq.trans (congrArg _ (funext fun n => congrArg F (put n _).symm)) ?_))
  by_cases hs : (D.known O 0 r u).Shifted k
  · simp only [if_pos hs]
    exact (Noises.field hr Noise.onν).shift (fun n => ∑ x, (nth n r).α x * e x)
      (fun n c => by rw [Noises.field_put, Noises.nth_set _ _ hr]; rfl) fun n => F ((D.set _).plus O n)
  · obtain ⟨x, hx⟩ := ne_iff.1 fun h0 => h (hh.2 ⟨hs, h0⟩)
    have ho : k.Opens x := (sh.2 x).1 (by by_contra c; exact hx (if_neg c))
    simp only [if_neg hs, zero_add, ← add_sum_erase _ _ (mem_univ x)]
    refine spread_one (Noises.field hr Noise.onν) (fun n => F ((D.set _).plus O n))
      (Noises.field hr (Noise.onα.comp (.entry x))) hx (fun n => ∑ z ∈ univ.erase x, (nth n r).α z * e z)
      (fun n c => ?_) fun n c ν => congrArg F ?_
    · rw [Noises.field_put, Noises.nth_set _ _ hr]
      exact sum_erase_update (nth n r).α e x c
    · rw [Noises.put_put]
      refine (Duo.plus_echo_set hr hu hl (Noise.near_α _ (update (nth n r).α x c) ν) b none).trans
        (Eq.trans ?_ (Duo.plus_echo_set hr hu hl (Noise.near_ν _ ν) b none).symm)
      rw [Known.member_coms, Known.member_coms, Known.then_opened _ _ ho]
      rfl

theorem net_coms (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) (hl : lead u.parties = some j)
    {y σ k l} (hb : D.1.s.place r j = ⟨L, .coms y σ k⟩) : Couples O D (.net r j (.coms l)) := by
  have hr := f.run_lt hu
  have echo (n x) := (D.plus_echo O n r j ⟨.coms l :: L, .opens y l k⟩ x).trans
    (congrArg ((D.plus O n).echo r j · x) (Duo.onMember_lead O n hu hl _))
  by_cases h : (D.1.told r).Holds (D.Valid r) u L ∨ ¬ D.1.s.Tagged u.parties r L
  · refine net_play (by simp only [Sim.before, hu, hl, hb, Option.elim, if_true, if_pos h]) fun n u' hu' => ?_
    cases hu.symm.trans hu'
    rw [step_coms _ hb, step_coms _ (Duo.plus_lead hu hl hb n)]
    rcases h with h | h
    · rw [if_pos ((D.holds_iff O n hu L).1 h), add_zero]
      exact same_test Iff.rfl (echo ..)
    · rw [if_neg h, if_neg (by exact h)]
      exact same_none
  intro F _
  have ht := not_not.1 (not_or.1 h).2
  have hs (ν : Moulin.F) := fixed_net (O := O) (s := D.1.s.put r j ⟨L, .coms y (σ + ν) k⟩) hu (.coms l)
    ((step_coms _ (State.put_member ..)).trans (congrArg pure (if_pos ht)))
  have hn (n) := fixed_net (O := O) (s := D.plus O n) hu (.coms l)
    ((step_coms _ (Duo.plus_lead hu hl hb n)).trans (congrArg pure (if_pos ht)))
  have hh (n) : ¬ (D.known O n r u).Holds u L := fun e => h (.inl ((D.holds_iff O n hu L).2 e))
  rw [both_net]
  simp only [Sim.before, hu, hl, hb, Option.elim, if_true, if_neg h, onBox_map, onBox_sample, mean_bind, mean_map,
    hs, hn, mean_pure, State.put_echo, if_neg (hh _)]
  refine le_add_right (le_of_eq (Eq.trans (Eq.trans ?_ ((Noises.field hr Noise.onν).fresh (fun n ν =>
    F (some (.opening (σ + ν)), (D.set (D.1.s.echo r j ⟨.coms l :: L, .opens y l k⟩ (some (σ + ν)))).plus O n))
    fun n c => funext fun ν => ?_)) (mean_comm ..)))
  · simp only [echo]; rfl
  · refine congrArg (fun s => F (_, s)) ((Duo.plus_echo_set hr hu hl (Noise.near_ν _ c) _ _).trans ?_)
    rw [echo]
    cases k <;> rfl
end MoulinUnaided.Box
