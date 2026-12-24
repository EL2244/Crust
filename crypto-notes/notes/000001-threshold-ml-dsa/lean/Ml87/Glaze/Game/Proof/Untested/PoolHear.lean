import Ml87.Glaze.Game.Proof.Untested.PoolPrepare
import Ml87.Glaze.Game.Proof.Figures.Tables
import Ml87.Glaze.Game.Proof.Figures.HonestWrap
-- A copy of `Glaze.Game.Proof.Untested.PoolHear` at the constants of ML-DSA-87.
/-! # One pool: from Reveal to Answer -/
noncomputable section
namespace Glaze.Game.Untested.Proof.OnePool
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {κ : Duties} {P : Probe Γ} {g : Table Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {id : B32}

theorem blank_near {ρ : Row} {R : Rotation} {w : Twist R} {c r x} (h : blank.Proves ρ w c r x) : ∃ s : ℤ, |s| ≤ slack ∧ x + ρ.half = s := by
  have top : blank.top ρ w c = 0 := by simp [Entry.top, blank]
  simpa only [top, mul_zero, add_zero] using h.2.2.2
/-- The entry of zeros proves each score near `-B²/2` at the lower end of its shell. -/
theorem blank_proves' (ρ : Row) {R : Rotation} (w : Twist R) (c : Chal) {x : Score} (h : ∃ s : ℤ, |s| ≤ slack ∧ x + ρ.half = s) :
    blank.Proves ρ w c (lowEnd (shell w.shift w.shift')) x := by
  have sh : blank.shell w = shell w.shift w.shift' := by simp [Entry.shell, blank]
  have top : blank.top ρ w c = 0 := by simp [Entry.top, blank]
  have room : blank.room ρ c = ρ.b ^ 2 := by
    have : selfAdjoint (0 : Fin 128 → ℤ) = 0 := funext fun t => by unfold selfAdjoint; split_ifs <;> rfl
    simp [Entry.room, blank, this, polyMul]
  obtain ⟨lo, hi⟩ := Qty.tables _ (Prem.shell_lt w.shift w.shift')
  have gap : ∀ s < 63, lowTable.getD s 0 ≤ highTable.getD s 0 ∧ highTable.getD s 0 ≤ lowTable.getD s 0 + 6560 := by decide +kernel
  have := gap _ (Prem.shell_lt w.shift w.shift')
  refine ⟨⟨fun t => by simp [blank], fun t => by simp only [blank, Pi.zero_apply, abs_zero]; split_ifs <;> norm_num, by simp [blank],
    by rw [room]; positivity, by rw [top]; norm_num⟩, by simp [sh], ?_, by simpa only [top, mul_zero, add_zero] using h⟩
  rw [sh, lo, hi, Set.mem_Icc]; omega
theorem blank_proves (ρ : Row) {R : Rotation} (w : Twist R) (c : Chal) :
    blank.Proves ρ w c (lowEnd (shell w.shift w.shift')) (-(ρ.half : Score)) := blank_proves' ρ w c ⟨0, by simp [slack], by simp⟩
theorem start_in {ρ : Row} (row : ρ ∈ rows) : ρ.InWindow (ρ.start : Score) := by
  have := Qty.Honest.window_mem; have := Qty.Honest.start_mem row
  rw [Row.InWindow, ZMod.val_intCast, Qty.Honest.prime_eq]; omega
theorem sum_C {M : Type} [AddCommMonoid M] (f : Party Γ.ρ → M) : ∑ l, (if l ∈ P.C then f l else 0) = ∑ l ∈ P.C, f l := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
theorem sum_S {M : Type} [AddCommMonoid M] (mem : P.i ∈ P.S) (f : Party Γ.ρ → M) : ∑ l ∈ P.S, f l = f P.i + ∑ l ∈ P.C, f l :=
  (add_sum_erase _ _ mem).symm
theorem check_twist {Q z n} (tied : Tied P Q id z) (lt : n < 1 * Γ.ρ.K) : fixed g (check none (.twist id n) z) = .pure (some (Q.ω n), z) := by
  obtain ⟨p, hp, f, -⟩ := tied
  rw [fixed_check, poolFor_some (x := .twist id n) hp]
  simp only [Option.elim_some, served, Pool.serve]
  rw [if_pos ⟨by simp [f.tag], f.blocks ▸ lt⟩]
  simp only [Witness.fixed_map, fixed_cell, cellLaw, f.twists n lt, Option.elim_some, PMF.pure_map, Ask.pool]
  rw [show ({ p with twists := p.twists } : Pool Γ) = p from rfl, ← hp, update_eq_self]
/-- A statement is on record. -/
def OnRecord (id : B32) (z : Pools Γ) (x : Claimed Γ) : Prop := ∃ p, z id = some p ∧ p.proved x ≠ none
theorem check_proved {z l x} (h : OnRecord id z x) : calls P g l (.inr (.check id x)) z = .pure (true, z) := by
  obtain ⟨p, hp, h⟩ := h
  refine (fixed_check g _ (.check id x) z).trans ?_
  rw [poolFor_some (x := .check id x) hp]
  simp only [Option.elim_some, served, Pool.serve, Pg.pure_eq, fixed_ret, PMF.pure_map, Ask.pool, h, ne_eq, not_false_eq_true, decide_true]
  rw [← hp, update_eq_self]
theorem check_any {z l x p} (hp : z id = some p) : calls P g l (.inr (.check id x)) z = .pure (decide (p.proved x ≠ none), z) := by
  refine (fixed_check g _ (.check id x) z).trans ?_
  rw [poolFor_some (x := .check id x) hp]
  simp only [Option.elim_some, served, Pool.serve, Pg.pure_eq, fixed_ret, PMF.pure_map, Ask.pool]
  rw [← hp, update_eq_self]
theorem tied_prove {Q z l n} (same : Γ.row #P.S = Γ.ρ) (tied : Tied P Q id z) (hl : l ∈ P.S) (lt : n < 1 * Γ.ρ.K) (ct c o r) :
    let ok := (Q.e l n).1.Proves Γ.ρ (Q.ω n l) c r (o - Q.u n l)
    ∃ z', calls P g l (.inr (.prove id n ct c o r)) z = .pure (decide ok, z') ∧ Tied P Q id z' ∧ (∀ x, OnRecord id z x → OnRecord id z' x) ∧
      (ok → OnRecord id z' (n, l, ct, c, o)) := by
  obtain ⟨p, e, f, sound⟩ := tied
  intro ok
  refine ⟨update z id (some { p with proved := if ok then update p.proved (n, l, ct, c, o) (some r) else p.proved }), ?_,
    ⟨_, update_self .., ⟨f.set, f.blocks, f.joined, f.tag, f.entries, f.twists, f.shares⟩, fun x h => ?_⟩, ?_, fun h => ⟨_, update_self .., by simp [h]⟩⟩
  · refine (asks_pool (poolFor_some (x := .prove id n ct c o r) e)).trans ?_
    simp only [served, Pool.serve]
    rw [if_pos ⟨by simp [f.tag], f.set ▸ hl, f.blocks ▸ lt⟩, show Γ.row #p.set = Γ.ρ from f.set ▸ same]
    simp [Witness.fixed_bind, fixed_cell, cellLaw, f.twists n lt, f.shares n lt, f.entries l hl n lt, PMF.pure_map, Ask.pool, ok]
  · dsimp only at h
    split_ifs at h with y
    · by_cases j : x = (n, l, ct, c, o)
      · subst j; exact ⟨r, y⟩
      · exact sound x (by rwa [update_of_ne j] at h)
    · exact sound x h
  · rintro x ⟨q, e', h⟩
    cases e.symm.trans e'
    refine ⟨_, update_self .., ?_⟩
    dsimp only
    split_ifs
    · by_cases j : x = (n, l, ct, c, o)
      · simp [j]
      · rwa [update_of_ne j]
    · exact h
/-- The cheaters ask for their proofs. -/
theorem run_proves {Q s z ct c} {os : Party Γ.ρ → Score} {r : Party Γ.ρ → ℤ} (same : Γ.row #P.S = Γ.ρ) (tied : Tied P Q id z) : ∃ v z', run κ P g
    (forMembers P.C false fun l => Probe.desk κ l (.prove id (number 0 P.n) ct c (os l) (r l))) (s, z) = .pure (some v, s, z') ∧ Tied P Q id z' ∧
      ∀ l ∈ P.C, (Q.e l (number 0 P.n)).1.Proves Γ.ρ (Q.ω (number 0 P.n) l) c (r l) (os l - Q.u (number 0 P.n) l) →
        OnRecord id z' (number 0 P.n, l, ct, c, os l) := by
  have key := run_each (κ := κ) (P := P) (g := g) (fun l => if l ∈ P.C then Probe.desk κ l (.prove id (number 0 P.n) ct c (os l) (r l)) else pure false)
    (fun m w => w.1 = s ∧ Tied P Q id w.2 ∧ ∀ l ∈ P.C, l.val < m →
      (Q.e l (number 0 P.n)).1.Proves Γ.ρ (Q.ω (number 0 P.n) l) c (r l) (os l - Q.u (number 0 P.n) l) →
        OnRecord id w.2 (number 0 P.n, l, ct, c, os l)) (w := (s, z)) ?_ ⟨rfl, tied, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · obtain ⟨v, ⟨_, z'⟩, e, rfl, t, r⟩ := key
    exact ⟨v, z', e, t, fun l hl => r l hl l.2⟩
  rintro l ⟨s', z⟩ ⟨es, t, all⟩
  obtain rfl : s = s' := es.symm
  split_ifs with hl
  · obtain ⟨z', e, t', le, pr⟩ := tied_prove (g := g) same t (mem_C.1 hl).2 (number_lt (J := job P id) one_pos P.n) ct c (os l) (r l)
    refine ⟨_, (s, z'), desk_det e, rfl, t', fun l' hl' lt ok => ?_⟩
    by_cases e : l' = l
    · subst e; exact pr ok
    · exact le _ (all l' hl' (by have := Fin.val_ne_of_ne e; omega) ok)
  · exact ⟨_, _, rfl, rfl, t, fun l' hl' lt => all l' hl' (by have := Fin.val_ne_of_ne (show l' ≠ l from fun e => hl (e ▸ hl')); omega)⟩

theorem det_cpl {α β : Type} {Rel : α → β → Prop} {p : PMF α} {b : β} (h : ∃ a, p = .pure a ∧ Rel a b) : Cpl Rel p (.pure b) :=
  let ⟨_, e, r⟩ := h; e ▸ Coupled.pure r

variable (κ P g k d)
/-- The pick, the score and the result of one turn, for entry `e`, twist `t`, coin `E` and nonce `y`. -/
def pickFor (δ : Pad 11) (y : Drawn) : Option Pick := pickAt g.H (Γ.rules #P.S) k (muAt g.H k.pk P.M) (cells (image k.1.2 y.2) + δ)
def scoreFor (δ : Pad 11) (e : Run.Listed) (y : Drawn) : PMF ℤ :=
  (pickFor P g k δ y).elim (pure 0) fun p => scored Γ.ρ (Γ.Δ.rest d P.S P.i) e.1.κ y.1.2 p.c
def result (δ : Pad 11) (e : Run.Listed) (t : Twist Γ.R) (E : Score) (y : Drawn) (θ : ℤ) : Option Heard := (pickFor P g k δ y).bind fun p =>
  if (κ.window → κ.proofs → Γ.ρ.InWindow (E + (θ - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ))) ∧ e.1.Proves Γ.ρ t p.c y.1.1 θ then
    some (p.c, modq y.2.1 + scale p.c (modq d.secret.1)) else none
/-- The value lies within the slack of the start of the window, modulo the prime. -/
def Close (ρ : Row) (v : Score) : Prop := ∃ s : ℤ, |s| ≤ slack ∧ ρ.start - v = s
def resultAs (true' : Prop) (δ : Pad 11) (e : Run.Listed) (t : Twist Γ.R) (E : Score) (y : Drawn) (θ : ℤ) : Option Heard := (pickFor P g k δ y).bind fun p =>
  if ((κ.window → true' → Γ.ρ.InWindow (E + (θ - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ))) ∧ e.1.Proves Γ.ρ t p.c y.1.1 θ) ∧
      (κ.proofs → ¬ true' → Close Γ.ρ (E + (θ - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ))) then
    some (p.c, modq y.2.1 + scale p.c (modq d.secret.1)) else none
theorem resultAs_proofs : resultAs κ P g k d κ.proofs = result κ P g k d := by
  funext δ e t E y θ
  exact congrArg _ (funext fun p => if_congr (and_iff_left fun a b => (b a).elim) rfl rfl)
variable {κ P g k d}
theorem hearAs_cpl (true' : Prop) (row : Γ.ρ ∈ rows) (size : #P.S = Γ.ρ.T') (same : Γ.row #P.S = Γ.ρ) (mem : P.i ∈ P.S) (other : P.j ∈ P.C) {st : Captured (κ.scheme Γ)}
    (hst : ∀ l ∈ P.C, st l = some (dealt k d K l)) {Q} (pl : Planned P k d K Q) {sd y} {w : Site Γ} (δ : Pad 11)
    (hs : At (job P id) Q P.i 0 (.committed (g.G (.padCommit id P.i 0 sd))) w.1 ∨ ¬ κ.once ∧ At (job P id) Q P.i 0 .used w.1)
    (hd : Drew (job P id) 0 sd y w.1) (tied : Tied P Q id w.2) :
    Cpl (fun r θ => r.1 = resultAs κ P g k d true' δ (Q.e P.i (number 0 P.n)) (Q.ω (number 0 P.n) P.i) (∑ l ∈ P.S, Q.u (number 0 P.n) l) (y P.n) θ ∧
        (r.1 ≠ none → At (job P id) Q P.i 0 .used r.2.1 ∧ Drew (job P id) 0 sd y r.2.1 ∧ Tied P Q id r.2.2))
      (run κ P g (P.hear κ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id δ
        (g.G (.padCommit id P.i 0 sd), fun n => cells (image k.1.2 (y n).2) + g.G (.cellPad id P.i 0 sd n)) true') w)
      (scoreFor P g k d δ (Q.e P.i (number 0 P.n)) (y P.n)) := by
  obtain ⟨s, z⟩ := w
  obtain ⟨rfl, rfl, rfl, zero⟩ := pl
  have out : P.i ∉ P.C := notMem_erase _ _
  have lt : number 0 P.n < 1 * Γ.ρ.K := number_lt (J := job P id) one_pos P.n
  have serves (l) (hl : l ∈ P.S) (z) (t : Tied P Q id z) := (Run.ideal g (· ∈ P.C) (job P id) Q).serves l hl z t.ideal
  have ro (w : Site Γ) := reads_option (solo κ P g) w
  rw [Probe.hear]
  dsimp only
  rw [run_det ((ro _).members (v := fun l => g.G (.padCommit id l 0 0)) fun l _ => run_oracle _ _),
    run_det ((ro _).members (v := fun l n => g.G (.cellPad id l 0 0 n)) fun l _ => (ro _).each fun n => run_oracle _ _)]
  generalize hc : (fun l => if l ∈ P.C then g.G (.padCommit id l 0 0) else g.G (.padCommit id P.i 0 sd)) = cms
  have ci : cms P.i = g.G (.padCommit id P.i 0 sd) := by rw [← hc]; exact if_neg out
  generalize hm : (fun n : Fin Γ.ρ.K => cells (image Q.k.1.2 (y n).2) + g.G (.cellPad id P.i 0 sd n) +
    ∑ l, (if l ∈ P.C then fun n => g.G (.cellPad id l 0 0 n) else 0) n + δ) = sums
  obtain ⟨s₁, e₁, a₁, d₁⟩ := kstep_reveal (κ := κ) (cms := cms) (sums := sums) (serves _ mem z tied).hash (ci ▸ hs) hd
  erw [step_then e₁]
  rw [Option.elim_some, run_seq, run_step, PMF.bind_map]
  have seed (l) (hl : l ∈ P.C) : update (0 : Party Γ.ρ → B32) P.i sd l = 0 := update_of_ne (mem_C.1 hl).1 ..
  have pk : picks g (job P id) Q 0 (update 0 P.i sd) sums = fun n => pickFor P g Q.k δ (y n) := funext fun n => by
    refine congrArg (pickAt g.H (Γ.rules #P.S) Q.k (muAt g.H Q.k.pk P.M)) (?_ :
      sums n - ∑ l ∈ P.S, (g.G (.cellPad id l 0 (update (0 : Party Γ.ρ → B32) P.i sd l) n) : Pad 11) = _)
    rw [sum_S mem, update_self, sum_congr rfl fun l hl => by rw [seed l hl], ← hm]
    simp only [ite_apply, Pi.zero_apply, sum_C]
    abel
  have c := step_score (serves_trust (κ := κ) (serves _ mem z tied)) one_pos a₁ d₁ (seeds := update 0 P.i sd) fun l hl => by
    rw [← hc]
    by_cases e : l = P.i
    · subst e; rw [update_self]; exact (if_neg out).symm
    · rw [update_of_ne e]; exact (if_pos (mem_C.2 ⟨e, hl⟩)).symm
  rw [pk] at c
  have law : scoreFor P g Q.k Q.d δ (Q.e P.i (number 0 P.n)) (y P.n) =
      (scores (job P id) Q P.i 0 (fun n => pickFor P g Q.k δ (y n)) y).map (· P.n) := by
    rw [scores, show Γ.row #(job P id).S = Γ.ρ from same]
    exact ((bind_coord (fun n => scoreFor P g Q.k Q.d δ (Q.e P.i (number 0 n)) (y n)) P.n PMF.pure).trans (PMF.bind_pure _)).symm
  rw [law]
  refine Cpl.map_right (c.bind_left ?_)
  rintro ⟨_, s₂, z₂⟩ θ ⟨rfl, a₂, d₂, ez⟩
  obtain rfl : z = z₂ := ez.symm
  refine det_cpl ?_
  dsimp only [Function.comp, Option.elim_some] at a₂ d₂ ⊢
  rw [run_det (run_oracle _ _), add_sub_cancel_right, run_det ((ro _).steered (H := g.H) (fun x => run_hash x _) (Γ.rules #P.S) _ _ _)]
  change ∃ a, run κ P g ((pickFor P g Q.k δ (y P.n)).getM >>= _) _ = _ ∧ _
  simp only [resultAs]
  cases hp : pickFor P g Q.k δ (y P.n) with
  | none => exact ⟨_, rfl, rfl, fun h => (h rfl).elim⟩
  | some p =>
  change ∃ a, run κ P g (pure p >>= _) _ = _ ∧ _
  rw [pure_bind, run_det ((ro _).members (v := fun l => Q.u (number 0 P.n) l - (Γ.ρ.half : Score)) fun l hl =>
    (ro _).map (a := some (Q.u (number 0 P.n) l)) _ (desk_det ((serves l (mem_C.1 hl).2 z tied).share _ lt)))]
  have own : sent Q P.i 0 (fun n => pickFor P g Q.k δ (y n)) θ P.n = Q.u (number 0 P.n) P.i + θ P.n := by rw [sent, hp]; rfl
  rw [own]
  generalize ho : (fun l => if l ∈ P.C then Q.u (number 0 P.n) l - (Γ.ρ.half : Score) else Q.u (number 0 P.n) P.i + θ P.n) = os₀
  have total : ∑ l ∈ P.S, os₀ l = ∑ l ∈ P.S, Q.u (number 0 P.n) l + (θ P.n - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ) := by
    have card : (#P.C : Score) = Γ.ρ.T' - 1 := by
      rw [Probe.C, card_erase_of_mem mem, size, Nat.cast_pred (size ▸ card_pos.2 ⟨_, mem⟩)]
    rw [sum_S mem, sum_S mem, ← ho]
    dsimp only
    rw [if_neg out, sum_congr rfl fun l hl => if_pos hl, sum_sub_distrib, sum_const, nsmul_eq_mul, card]
    push_cast; ring
  generalize hos : (if true' then os₀ else update os₀ P.j (os₀ P.j + Γ.ρ.start - ∑ l ∈ P.S, os₀ l)) = os
  have oi : os P.i = Q.u (number 0 P.n) P.i + θ P.n := by
    rw [← hos]
    split_ifs
    · rw [← ho]; exact if_neg out
    · rw [update_of_ne (mem_C.1 other).1.symm, ← ho]; exact if_neg out
  have win : (κ.window → Γ.ρ.InWindow (∑ l ∈ P.S, os l)) ↔
      (κ.window → true' → Γ.ρ.InWindow (∑ l ∈ P.S, Q.u (number 0 P.n) l + (θ P.n - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ))) := by
    rw [← hos, ← total]
    split_ifs with pr
    · simp only [pr, true_imp_iff]
    · rw [sum_update_of_mem (mem_C.1 other).2, ← erase_eq, ← sub_eq_iff_eq_add'.2 (add_sum_erase _ os₀ (mem_C.1 other).2).symm,
        show os₀ P.j + Γ.ρ.start - ∑ l ∈ P.S, os₀ l + (∑ l ∈ P.S, os₀ l - os₀ P.j) = Γ.ρ.start by ring]
      simp only [pr, false_imp_iff, start_in row]
  simp only [Option.bind_some, ← win]
  rw [← total]
  have pc : (fun n => (pickFor P g Q.k δ (y n)).map (·.c)) P.n = some p.c := by simp only [hp, Option.map_some]
  by_cases w : κ.window → Γ.ρ.InWindow (∑ l ∈ P.S, os l)
  swap
  · obtain ⟨s₃, e₃⟩ := kstep_miss (A := calls P g P.i) (z := z) same a₂ pc w
    erw [step_then e₃]
    rw [if_neg fun h => w h.1.1]
    exact ⟨_, rfl, rfl, fun h => (h rfl).elim⟩
  generalize content g (job P id) Q 0 cms sums = ct at a₂
  obtain ⟨z₃, e, t₃, -, -⟩ := tied_prove (g := g) same tied mem lt ct p.c
    (sent Q P.i 0 (fun n => pickFor P g Q.k δ (y n)) θ P.n) (y P.n).1.1
  obtain ⟨s₃, e₃, a₃, d₃⟩ := kstep_prove (κ := κ) same a₂ d₂ pc (oi.trans own.symm) w e
  rw [own, add_sub_cancel_left] at e₃ a₃
  erw [step_then e₃]
  by_cases ok : (Q.e P.i (number 0 P.n)).1.Proves Γ.ρ (Q.ω (number 0 P.n) P.i) p.c (y P.n).1.1 (θ P.n)
  swap
  · rw [if_neg (by simpa using ok), if_neg fun h => ok h.1.2]
    exact ⟨_, rfl, rfl, fun h => (h rfl).elim⟩
  rw [if_pos (by simpa using ok)]
  rw [if_pos (by simpa using ok)] at a₃
  dsimp only [Option.elim_some]
  rw [run_det (desk_det (check_twist t₃ lt))]
  change ∃ a, run κ P g (pure (Q.ω (number 0 P.n)) >>= _) _ = _ ∧ _
  obtain ⟨_, z₄, e₄, t₄, rec⟩ := run_proves (κ := κ) (g := g) (s := s₃) (ct := ct) (c := p.c) (os := os)
    (r := fun l => lowEnd (shell (Q.ω (number 0 P.n) l).shift (Q.ω (number 0 P.n) l).shift')) same t₃
  have plain (l) (hl : l ∈ P.C) : os₀ l - Q.u (number 0 P.n) l = -Γ.ρ.half := by
    rw [← ho]
    dsimp only
    rw [if_pos hl, sub_sub_cancel_left]
  have lied (no : ¬ true') : os P.j - Q.u (number 0 P.n) P.j + Γ.ρ.half = Γ.ρ.start - ∑ l ∈ P.S, os₀ l := by
    rw [← hos, if_neg no, update_self]
    linear_combination plain _ other
  rw [pure_bind, run_det e₄]
  by_cases near : κ.proofs → ¬ true' → Close Γ.ρ (∑ l ∈ P.S, os₀ l)
  swap
  · obtain ⟨pr, no, far⟩ : κ.proofs ∧ ¬ true' ∧ ¬ Close Γ.ρ (∑ l ∈ P.S, os₀ l) := by simpa only [Classical.not_imp] using near
    obtain ⟨q, hq, -, sound⟩ := t₄
    obtain ⟨s₅, e₅⟩ := kstep_deny (κ := κ) (A := calls P g P.i) (z := z₄) a₃ pr (fun l _ => check_any hq) other
      (decide_eq_false fun h => far (by
        obtain ⟨r, h⟩ := sound _ h
        rw [zero _ other] at h
        rw [Close, ← lied no]
        exact blank_near h))
    erw [step_then e₅]
    rw [if_neg fun h => near h.2]
    exact ⟨_, rfl, rfl, fun h => (h rfl).elim⟩
  rw [if_pos ⟨⟨w, ok⟩, near⟩]
  obtain ⟨s₅, e₅, a₅, d₅⟩ := kstep_answer (κ := κ) (A := calls P g P.i) (serves _ mem z₄ t₄).hash a₃ d₃ fun pr l hl =>
    check_proved (rec l hl (by
      rw [zero l hl]
      by_cases lie : ¬ true' ∧ l = P.j
      · exact blank_proves' _ _ _ (by rw [lie.2, lied lie.1]; exact near pr lie.1)
      · rw [show os l = os₀ l by rw [← hos]; split_ifs with a; exacts [rfl, update_of_ne (fun e => lie ⟨a, e⟩) ..], plain l hl]
        exact blank_proves ..))
  erw [step_then e₅]
  let y' (l : P.S) : Drawn := if l.1 = P.i then y P.n else ((0, 0), 0)
  rw [Option.elim_some, run_det ((ro _).members (v := fun l => response g (job P id) Q l (number 0 P.n) ct p.c ((0, 0), 0)) fun l hl => by
    rw [hst l hl]
    change lawWith _ (OptionT.run (m := Prog _ _) (pure (dealt Q.k Q.d Q.K l) >>= _)) _ = _
    rw [pure_bind]
    refine (ro _).map (a := (response g (job P id) Q l (number 0 P.n) ct p.c ((0, 0), 0), (dealt Q.k Q.d Q.K l).2.2)) _ ?_
    refine (run_obey l _ _).trans ?_
    rw [respond_eq (A := calls P g l) (z := z₄) (serves l (mem_C.1 hl).2 z₄ t₄).hash, PMF.pure_map]
    rfl)]
  refine ⟨_, rfl, congrArg (fun x => some (p.c, x)) ?_, fun _ => ⟨a₅, d₅, t₄⟩⟩
  have := sum_response (g := g) (J := job P id) (P := Q) row ((congrArg (· ∈ rows) same).mpr row) (size.trans (congrArg Row.T' same).symm) (number 0 P.n) ct p.c y'
  erw [show ∑ l : P.S, (y' l).2.1 = (y P.n).2.1 by
    rw [Fintype.sum_eq_single (⟨P.i, mem⟩ : P.S) fun l ne => by simp [y', Subtype.ext_iff.not.1 ne]]; simp [y']] at this
  dsimp only
  rw [← this, sum_C]
  refine congrArg (· - scale p.c (modq (Q.d.estimate ∅).1)) ?_
  refine ((sum_coe_sort P.S fun l => response g (job P id) Q l (number 0 P.n) ct p.c (if l = P.i then y P.n else ((0, 0), 0))).trans ?_).symm
  rw [sum_S mem, if_pos rfl, sum_congr rfl fun l hl => by rw [if_neg (mem_C.1 hl).1]]
theorem hear_cpl (row : Γ.ρ ∈ rows) (size : #P.S = Γ.ρ.T') (same : Γ.row #P.S = Γ.ρ) (mem : P.i ∈ P.S) (other : P.j ∈ P.C) {st : Captured (κ.scheme Γ)}
    (hst : ∀ l ∈ P.C, st l = some (dealt k d K l)) {Q} (pl : Planned P k d K Q) {sd y} {w : Site Γ} (δ : Pad 11)
    (hs : At (job P id) Q P.i 0 (.committed (g.G (.padCommit id P.i 0 sd))) w.1 ∨ ¬ κ.once ∧ At (job P id) Q P.i 0 .used w.1)
    (hd : Drew (job P id) 0 sd y w.1) (tied : Tied P Q id w.2) :
    Cpl (fun r θ => r.1 = result κ P g k d δ (Q.e P.i (number 0 P.n)) (Q.ω (number 0 P.n) P.i) (∑ l ∈ P.S, Q.u (number 0 P.n) l) (y P.n) θ ∧
        (r.1 ≠ none → At (job P id) Q P.i 0 .used r.2.1 ∧ Drew (job P id) 0 sd y r.2.1 ∧ Tied P Q id r.2.2))
      (run κ P g (P.hear κ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id δ
        (g.G (.padCommit id P.i 0 sd), fun n => cells (image k.1.2 (y n).2) + g.G (.cellPad id P.i 0 sd n))) w)
      (scoreFor P g k d δ (Q.e P.i (number 0 P.n)) (y P.n)) :=
  resultAs_proofs κ P g k d ▸ hearAs_cpl κ.proofs row size same mem other hst pl δ hs hd tied

end Glaze.Game.Untested.Proof.OnePool
