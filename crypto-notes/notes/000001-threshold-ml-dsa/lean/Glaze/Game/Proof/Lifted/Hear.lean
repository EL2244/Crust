import Glaze.Game.Proof.Lifted.Prepare
/-! # The controls over the argument: one pool, from Reveal to Answer -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Lift
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {κ : Duties} {P : Probe Γ} {G : Table₄ Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {id : B32}

theorem mem_each {n : ℕ} {q : Fin n → PMF α} {x} (h : x ∈ (each n q).support) (i) : x i ∈ (q i).support := by
  rw [← pi_eq_each, PMF.mem_support_iff, pi_apply, prod_ne_zero_iff] at h
  exact (PMF.mem_support_iff ..).2 (h i (mem_univ _))
/-- Prove, where the host draws the proof. -/
theorem kstep_proved {Z : Type} {J : Job Γ} {Q : Plan Γ} {A : Host Γ Z} {i b s z sd y ct c o n os p} (hs : At J Q i b (.scored ct c o) s) (hd : Drew J b sd y s)
    (hc : c n = some p) (own : os i = o n) (win : κ.window → Γ.ρ.InWindow (∑ j ∈ J.S, os j)) : ∀ r ∈ (kstep κ A i (.prove J.id b n os) s z).support,
    ∃ ok : Bool, (ok, r.2.2) ∈ (A (.inr (.prove J.id (number b n) ct p (o n) (y n).1.1)) z).support ∧
      r.1 = (if ok then .proved ct n (o n) else .refused) ∧ At J Q i b (if ok then .proved ct n p os else .used) r.2.1 ∧ Drew J b sd y r.2.1 := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  simp only [kstep, Duties.control, e, a, hc]
  rw [if_pos ⟨own, win⟩, lawWith_seq, op_ask (β := Unit) rfl, call_ask, hd.2, Option.elim_some, PMF.bind_map, PMF.map_bind]
  intro r hr
  obtain ⟨⟨ok, z'⟩, h, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases ok <;> obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> cases (PMF.mem_support_pure_iff ..).1 m <;>
    exact ⟨_, h, rfl, At.staged hs l rfl rfl rfl, hd⟩
variable (κ P G id)
def poolCall (z : Ora₂ Γ) : Run.Code₄ Γ z.Ans := call (R := Hashes₃ Γ) (.inr (.inl (.inr z)))
/-- The proofs of the cheaters. -/
def shownCode (made : Mades Γ) (seed ct : Dig) (c : Chal) : Run.Code₄ Γ (Openings Γ) := forMembers P.C none fun l => (made l).elim (pure none) fun m => do
  let w ← poolCall (.tossOut seed l (number 0 P.n))
  argued (m.prove id l ⟨number 0 P.n, ct, c, w, ← poolCall (.link seed), -Γ.ρ.half, 0⟩ (lowEnd (shell w.shift w.shift')))
/-- The content of a turn. -/
def contentAt (g : Table Γ) (Q : Plan Γ) (δ : Pad 10) (y : B32 × Block Γ Drawn) : Dig :=
  content g (job P id) Q 0 (fun l => if l ∈ P.C then g.G (.padCommit id l 0 0) else g.G (.padCommit id P.i 0 y.1)) fun n =>
    cells (image Q.k.1.2 (y.2 n).2) + g.G (.cellPad id P.i 0 y.1 n) + ∑ l, (if l ∈ P.C then fun n => g.G (.cellPad id l 0 0 n) else 0) n + δ
/-- One turn: the result over the check, unless the work of a cheater runs out. -/
def turnLaw (δ : Pad 10) (made : Mades Γ) (Q : Plan Γ) (y : B32 × Block Γ Drawn) : PMF (Option Heard) :=
  let a := number 0 P.n
  (scoreFor P G.two.low Q.k Q.d δ (Q.e P.i a) (y.2 P.n)).bind fun θ =>
    (result κ P G.two.low Q.k Q.d δ (Q.e P.i a) (Q.ω a P.i) (Q.u a P.i) (y.2 P.n) θ).elim (.pure none) fun h =>
      (fixed G (shownCode P id made Q.t (contentAt P id G.two.low Q δ y) h.1)).map fun o => if ∃ l, ∃ x ∈ o l, Bare x then none else some h
variable {κ P G id}
theorem fixed_shown (l) (m : Made) (seed ct c) : fixed G (do
      let w ← poolCall (.tossOut seed l (number 0 P.n))
      argued (m.prove id l ⟨number 0 P.n, ct, c, w, ← poolCall (.link seed), -Γ.ρ.half, 0⟩ (lowEnd (shell w.shift w.shift')))) =
    let w := G.two.G (.tossOut seed l (number 0 P.n))
    fixed G.three (m.prove id l ⟨number 0 P.n, ct, c, w, G.two.G (.link seed), -Γ.ρ.half, 0⟩ (lowEnd (shell w.shift w.shift'))) := fixed_argued ..
theorem hear_cpl₃ (complete : Complete) (row : Γ.ρ ∈ rows) (tame : Γ.R.Tame) (sup : ∀ y, G y ∈ (laws₃ y).support) (size : #P.S = Γ.ρ.T) (mem : P.i ∈ P.S)
    (other : P.j ∈ P.C) {st : Captured (κ.scheme₃ Γ)} {Q : Plan Γ} (hst : ∀ l ∈ P.C, st l = some ((dealt Q.k Q.d Q.K l, fun _ => none), 0, fun _ => none))
    {made} (hm : made ∈ (fixed G (madeCode κ P id)).support) {y : B32 × Block Γ Drawn} {s R kp z} (δ : Pad 10)
    (hs : At (job P id) Q P.i 0 (.committed (G.two.low.G (.padCommit id P.i 0 y.1))) s ∨ ¬ κ.once ∧ At (job P id) Q P.i 0 .used s)
    (hd : Drew (job P id) 0 y.1 y.2 s) (pooled : Pooled P G id Q made R kp) :
    Cpl (fun r o => r.1 = o ∧ (r.1 ≠ none → At (job P id) Q P.i 0 .used r.2.1.1.1 ∧ Drew (job P id) 0 y.1 y.2 r.2.1.1.1 ∧ r.2.1.1.2 = R ∧ r.2.1.2 = kp))
      (run₃ κ P G (P.hear₃ κ (Q.k, Q.d.estimate ∅) st (muAt G.two.low.H Q.k.pk P.M) id δ (made, Q.t, G.two.low.G (.padCommit id P.i 0 y.1),
        fun n => cells (image Q.k.1.2 (y.2 n).2) + G.two.low.G (.cellPad id P.i 0 y.1 n))) (((s, R), kp), z)) (turnLaw κ P G id δ made Q y) := by
  obtain ⟨sd, y⟩ := y
  have out : P.i ∉ P.C := notMem_erase _ _
  have lt : number 0 P.n < 1 * Γ.ρ.K := number_lt (J := job P id) one_pos P.n
  have serves := pooled.serves (κ := κ)
  obtain ⟨ω, p, hp, set, seed, lam, roots, coins, one, e, m, held, made', top, leaf⟩ := pooled
  have ro (w : Site₃ Γ) := reads_option (solo₃ κ P G) w
  have tw (l n) : Tame (G.two.G (.tossOut Q.t l n)).rounded := tame _ (sup (.inr (.inl (.inr (.tossOut Q.t l n)))))
  rw [Probe.hear₃, turnLaw, contentAt]
  dsimp only
  generalize hg : G.two.low = g at *
  have ses (x w) : run₃ κ P G (Probe.ofSession κ x) w = .pure (some (g.G x), w) := hg ▸ run_session x w
  rw [run_det₃ ((ro _).members (v := fun l => g.G (.padCommit id l 0 0)) fun l _ => ses _ _),
    run_det₃ ((ro _).members (v := fun l n => g.G (.cellPad id l 0 0 n)) fun l _ => (ro _).each fun n => ses _ _)]
  generalize hc : (fun l => if l ∈ P.C then g.G (.padCommit id l 0 0) else g.G (.padCommit id P.i 0 sd)) = cms
  have ci : cms P.i = g.G (.padCommit id P.i 0 sd) := by rw [← hc]; exact if_neg out
  generalize hsum : (fun n : Fin Γ.ρ.K => cells (image Q.k.1.2 (y n).2) + g.G (.cellPad id P.i 0 sd n) +
    ∑ l, (if l ∈ P.C then fun n => g.G (.cellPad id l 0 0 n) else 0) n + δ) = sums
  obtain ⟨s₁, e₁, a₁, d₁⟩ := kstep_reveal (κ := kept κ) (cms := cms) (sums := sums) (serves (fun _ => none) s.2.2.pair (fun _ => none) none z).hash (ci ▸ hs) hd
  rw [run_seq₃, run_block (x' := .reveal id 0 cms sums) (F := .inner) (sent := fun _ => none) (by nofun) _ _ (by simp only [Duties.step₂, outer, via_map, via_call]),
    e₁, PMF.pure_map, PMF.pure_bind, Option.elim_some, run_seq₃,
    run_block (x' := .score id 0 _) (F := .inner) (sent := fun _ => none) (by nofun) _ _ (by simp only [Duties.step₂, outer, via_map, via_call]; rfl), PMF.bind_map]
  have seeds (l) (hl : l ∈ P.C) : update (0 : Party Γ.ρ → B32) P.i sd l = 0 := update_of_ne (mem_C.1 hl).1 ..
  have pk : picks g (job P id) Q 0 (update 0 P.i sd) sums = fun n => pickFor P g Q.k δ (y n) := funext fun n => by
    refine congrArg (pickAt g.H Γ.rules Q.k (muAt g.H Q.k.pk P.M)) (?_ :
      sums n - ∑ l ∈ P.S, (g.G (.cellPad id l 0 (update (0 : Party Γ.ρ → B32) P.i sd l) n) : Pad 10) = _)
    rw [sum_S mem, update_self, sum_congr rfl fun l hl => by rw [seeds l hl], ← hsum]
    simp only [ite_apply, Pi.zero_apply, sum_C]
    abel
  have c := step_score (serves_trust (κ := kept κ) (serves (fun _ => none) s₁.2.2.pair (fun _ => none) none z)) one_pos a₁ d₁ (seeds := update 0 P.i sd) fun l hl => by
    rw [← hc]
    by_cases e : l = P.i
    · subst e; rw [update_self]; exact (if_neg out).symm
    · rw [update_of_ne e]; exact (if_pos (mem_C.2 ⟨e, hl⟩)).symm
  rw [pk] at c
  have law : scoreFor P g Q.k Q.d δ (Q.e P.i (number 0 P.n)) (y P.n) =
      (scores (job P id) Q P.i 0 (fun n => pickFor P g Q.k δ (y n)) y).map (· P.n) :=
    ((bind_coord (fun n => scoreFor P g Q.k Q.d δ (Q.e P.i (number 0 n)) (y n)) P.n PMF.pure).trans (PMF.bind_pure _)).symm
  rw [law, PMF.bind_map]
  refine c.bind ?_
  rintro ⟨_, s₂, _⟩ θ ⟨rfl, a₂, d₂, rfl⟩
  dsimp only [Function.comp, Option.elim_some] at a₂ d₂ ⊢
  rw [run_det₃ (ses _ _), add_sub_cancel_right, run_det₃ ((ro _).steered (H := g.H) (fun x => hg ▸ run_oracle₃ (.inl x) _) Γ.rules _ _ _)]
  change Cpl _ (run₃ κ P G ((pickFor P g Q.k δ (y P.n)).getM >>= _) _) _
  simp only [result]
  cases hpick : pickFor P g Q.k δ (y P.n) with
  | none => exact Coupled.pure ⟨rfl, fun h => (h rfl).elim⟩
  | some pick =>
  change Cpl _ (run₃ κ P G (pure pick >>= _) _) _
  rw [LawfulMonad.pure_bind]
  have own : sent Q P.i 0 (fun n => pickFor P g Q.k δ (y n)) θ P.n = Q.u (number 0 P.n) P.i + θ P.n := by rw [sent, hpick]; rfl
  rw [own]
  generalize ho : (fun l => if l ∈ P.C then -(Γ.ρ.half : Score) else Q.u (number 0 P.n) P.i + θ P.n) = os₀
  have total : ∑ l ∈ P.S, os₀ l = Q.u (number 0 P.n) P.i + (θ P.n - (Γ.ρ.T - 1) * Γ.ρ.half : ℤ) := by
    have card : (#P.C : Score) = Γ.ρ.T - 1 := by
      rw [Probe.C, card_erase_of_mem mem, size, Nat.cast_pred (rows_sizes _ row).1]
    rw [sum_S mem, ← ho]
    dsimp only
    rw [if_neg out, sum_congr rfl fun l hl => if_pos hl, sum_const, nsmul_eq_mul, card]
    push_cast; ring
  rw [show (if P.j ∈ P.C then -(Γ.ρ.half : Score) else Q.u (number 0 P.n) P.i + θ P.n) = os₀ P.j from congrFun ho _]
  generalize hos : (if κ.proofs then os₀ else update os₀ P.j (os₀ P.j + Γ.ρ.start - ∑ l ∈ P.S, os₀ l)) = os
  have oi : os P.i = Q.u (number 0 P.n) P.i + θ P.n := by
    rw [← hos]
    split_ifs
    · rw [← ho]; exact if_neg out
    · rw [update_of_ne (mem_C.1 other).1.symm, ← ho]; exact if_neg out
  have win : (κ.window → Γ.ρ.InWindow (∑ l ∈ P.S, os l)) ↔
      (κ.window → κ.proofs → Γ.ρ.InWindow (Q.u (number 0 P.n) P.i + (θ P.n - (Γ.ρ.T - 1) * Γ.ρ.half : ℤ))) := by
    rw [← hos, ← total]
    split_ifs with pr
    · simp only [pr, true_imp_iff]
    · rw [sum_update_of_mem (mem_C.1 other).2, ← erase_eq, ← sub_eq_iff_eq_add'.2 (add_sum_erase _ os₀ (mem_C.1 other).2).symm,
        show os₀ P.j + Γ.ρ.start - ∑ l ∈ P.S, os₀ l + (∑ l ∈ P.S, os₀ l - os₀ P.j) = Γ.ρ.start by ring]
      simp only [pr, false_imp_iff, start_in row]
  simp only [Option.bind_some, ← win]
  have pc : (fun n => (pickFor P g Q.k δ (y n)).map (·.c)) P.n = some pick.c := by simp only [hpick, Option.map_some]
  rw [run_seq₃, run_block (x' := .prove id 0 P.n os) (F := fun r => if r = .refused then .inner .refused else .proved r ((p.coins (number 0 P.n)).link p.lam))
    (sent := fun _ => none) (by nofun) _ _ (by simp only [Duties.step₂, outer, via_map, via_call, hp, Option.elim_some]), PMF.bind_map]
  by_cases w : κ.window → Γ.ρ.InWindow (∑ l ∈ P.S, os l)
  swap
  · obtain ⟨s₃, e₃⟩ := kstep_miss (κ := kept κ) (A := mid (host κ P G (fun _ => none) P.i) P.i s₂.2.2.pair fun _ => none) (z := (R, (kp, none), z)) a₂ pc w
    rw [e₃, PMF.pure_bind, if_neg fun h => w h.1]
    simp only [Function.comp, if_true]
    exact Coupled.pure ⟨rfl, fun h => (h rfl).elim⟩
  generalize content g (job P id) Q 0 cms sums = ct at a₂
  refine Cpl.draw_left _ ?_
  rintro ⟨said, s₃, z₃⟩ hr
  obtain ⟨ok, hok, rfl, a₃, d₃⟩ := kstep_proved (κ := kept κ) a₂ d₂ pc (oi.trans own.symm) w _ hr
  rw [own] at hok ⊢
  rw [mid_prove (g := G.two) hp, show host κ P G (fun _ => none) P.i (.inr (.prove _ _ _)) _ = _ from low₃_prove (os := fun _ => none) .., held, Option.elim_some,
    PMF.map_comp, seed] at hok
  obtain ⟨opening, ha, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 hok
  have same : (e (number 0 P.n)).Proves ⟨number 0 P.n, ct, pick.c, G.two.G (.tossOut Q.t P.i (number 0 P.n)), p.lam, Q.u (number 0 P.n) P.i + θ P.n,
      (p.coins (number 0 P.n)).link p.lam⟩ (y P.n).1.1 ↔ (Q.e P.i (number 0 P.n)).1.Proves Γ.ρ (Q.ω (number 0 P.n) P.i) pick.c (y P.n).1.1 (θ P.n) := by
    simp [(leaf _ lt).1, Leaf.Proves, Coin.link, ω, (coins _ lt).2]
  have fit : ∀ t, |pick.c t| ≤ 1 := (fit_of_pick hpick).2.2
  by_cases pass : (Q.e P.i (number 0 P.n)).1.Proves Γ.ρ (Q.ω (number 0 P.n) P.i) pick.c (y P.n).1.1 (θ P.n)
  swap
  · rw [Made.prove, dif_neg fun x => pass (same.1 (made_values made' ▸ x.2.1))] at ha
    cases (PMF.mem_support_pure_iff ..).1 ha
    rw [if_neg (mt And.right pass)]
    simp only [Function.comp, Option.isSome_none, Bool.false_eq_true, if_false, if_true]
    exact Coupled.pure ⟨rfl, fun h => (h rfl).elim⟩
  obtain ⟨_, rfl, -⟩ := complete Γ G.three id P.i 1 e ⟨_, ct, pick.c, _, _, _, _⟩ _ row (fun z => sup (.inr (.inr z))) (tw _ _) fit lt (leaf _ lt).2
    (same.2 pass) m made' _ ha
  rw [if_pos (And.intro w pass)]
  simp only [Function.comp, Option.isSome_some, if_true, reduceCtorEq, if_false, Option.elim_some] at a₃ ⊢
  rw [run_seq₃, forMembers, run_still _ (fun l => fixed G (if l ∈ P.C then (made l).elim (pure none) fun m => do
      let w ← poolCall (.tossOut Q.t l (number 0 P.n))
      argued (m.prove id l ⟨number 0 P.n, ct, pick.c, w, ← poolCall (.link Q.t), -Γ.ρ.half, 0⟩ (lowEnd (shell w.shift w.shift'))) else pure none)) _ fun l => ?one,
    ← fixed_each, PMF.bind_map]
  case one =>
    split_ifs
    · cases made l with
      | none => exact (PMF.pure_map (fun a => (some a, _)) none).symm
      | some m => rw [Option.elim_some, Option.elim_some, run_det₃ (run_pool _ _), run_det₃ (run_pool _ _), run_proof, fixed_shown]
    · exact (PMF.pure_map (fun a => (some a, _)) none).symm
  refine Cpl.draw _ fun shown hsh => ?_
  simp only [Function.comp, Option.elim_some]
  by_cases bare : ∃ l, ∃ x ∈ shown l, Bare x
  · rw [if_pos bare, if_pos (show ∃ l, ∃ o ∈ shown l, ∀ p, o.proof.shown p = none from bare)]
    exact Coupled.pure ⟨rfl, fun h => (h rfl).elim⟩
  rw [if_neg bare, if_neg (show ¬ ∃ l, ∃ o ∈ shown l, ∀ p, o.proof.shown p = none from bare)]
  have got (l) : received P.i (s₃, R) id 0 (fun l => some ((ct, P.n, os l), 0)) l = some 0 := by
    obtain ⟨-, f, e, a, -⟩ := a₃
    simp [received, hp, e, a, (coins _ lt).1]
  obtain ⟨s₅, e₅, a₅, d₅⟩ := kstep_answer (κ := kept κ) (serves shown s₃.2.2.pair (received P.i (s₃, R) id 0 fun l => some ((ct, P.n, os l), 0)) none z).hash a₃ d₃
    fun _ l hl => by
      rw [mid_check (g := G.two) hp (h := got l), host, under, Duties.argue]
      split_ifs with pr
      swap; · simp only [lawWith_pure, PMF.pure_map]
      have hl : l ∈ P.C := hl
      rw [madeCode, forMembers, fixed_each] at hm
      rw [fixed_each] at hsh
      have a := mem_each hm l; have b := mem_each hsh l
      rw [if_pos hl, if_pos pr, fixed_map, fixed_argued] at a
      obtain ⟨m', hm', e'⟩ := (PMF.mem_support_map_iff ..).1 a
      rw [if_pos hl, ← e', Option.elim_some, fixed_shown] at b
      obtain ⟨o, ho', checks⟩ := complete Γ G.three id l 1 _ ⟨_, ct, pick.c, _, _, _, _⟩ _ row (fun z => sup (.inr (.inr z))) (tw _ _) fit lt rfl
        ⟨by erw [sub_zero]; exact blank_proves .., by simp⟩ m' hm' _ b
      refine (congrArg _ (low₃_verify (G := G) (bad := (· ∈ P.C)) (i := P.i) (os := shown) ..)).trans ?_
      rw [show shown l = some o from ho', Option.elim_some, roots l hl, ← e', seed, lam, show os l = -Γ.ρ.half by rw [← hos, if_pos pr, ← ho]; exact if_pos hl]
      dsimp only [Option.elim_some]
      rw [one]
      erw [checks (not_forall.1 fun b => bare ⟨l, o, ho', b⟩), PMF.pure_map, PMF.pure_map, decide_true]
  rw [run_seq₃, run_block (x' := .answer id 0) (F := .inner) (by nofun) _ _ (by simp only [Duties.step₂, outer, via_map, via_call]; rfl), e₅,
    PMF.pure_map, PMF.pure_bind, Option.elim_some, masks, LawfulMonad.bind_assoc,
    run_det₃ ((ro _).members (v := fun l => g.G (.mask (P.pair κ st l) ct (number 0 P.n))) fun l _ => ses _ _), LawfulMonad.pure_bind]
  refine Coupled.pure ⟨congrArg (fun x => some (pick.c, x)) ?_, fun _ => ⟨a₅, d₅, rfl, rfl⟩⟩
  rw [sum_congr rfl fun l hl => by beta_reduce; rw [if_pos hl, pair_eq hst hl], response, add_sub_cancel_right, sum_congr rfl fun l hl => by rw [hst l hl],
    ← sum_timesShare row Q.d size, sum_S mem]
  simp only [Option.elim_some, dealt]
  abel

end Glaze.Game.Untested.Proof.Lift
