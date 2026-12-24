import Potluck.Quantum.SignRhoTable
/-! The guarded game with randomised signing is the game with a uniform table. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Rho
variable (strong : Bool) (k : C.Key) (pk : PK C.P) (ss : List (Session C)) {n : Nat} (H : Fn C.P.M) (g : Req C → Prog C.O (Coin C))

noncomputable def V (B : Run C d) (s : Guard C) (ψ : QState d) : Rat :=
  (given g (guardedOn strong k pk ss B s)).runK H ψ fun b χ => b2r b * qnorm χ

theorem V_unif (j) (f : _ → Run C d) (s ψ) : V strong k pk ss H g (.unif j f) s ψ = avg fun i => V strong k pk ss H g (f i) s ψ := rfl
theorem V_measure (b) (f : _ → Run C d) (s ψ) : V strong k pk ss H g (.measure b f) s ψ =
    V strong k pk ss H g (f true) s (cut b true ψ) + V strong k pk ss H g (f false) s (cut b false ψ) := rfl

theorem V_query (q) (f : _ → Run C d) (s ψ) : V strong k pk ss H g (.query q f) s ψ =
    ((coinOr k pk ss q s).lift (S := KS C) (coinsBy g)).ev H fun r => V strong k pk ss H g (f r.1) r.2 ψ := by
  simp only [V, given, guardedOn, QProg.simulate, QProg.bind_assoc, QProg.lift_bind (S := KS C), QProg.lift_ofProg (S := KS C),
    runK_ofProg_bind]

theorem V_other {q : C.PreQ} (h : q.isSign = false) (f : _ → Run C d) (s ψ) : V strong k pk ss H g (.query q f) s ψ =
    (oracles C pk ss q s.live).ev H fun r => V strong k pk ss H g (f r.1) { s with live := r.2 } ψ := by
  rw [V_query]
  cases q with
  | sign => cases h
  | _ => simp only [coinOr, lift_bind, up_lift, lift_pure, ev_bind, ev_pure]

theorem V_sign (msg ρ) (f : _ → Run C d) (s ψ) : V strong k pk ss H g (.query (.sign msg ρ) f) s ψ =
    if s.bad || clashes s.seen msg (muOf pk H msg) then V strong k pk ss H g (f none) { s with bad := true } ψ
    else (g (muOf pk H msg, ρ)).ev H fun c => (through s.live (body k pk (muOf pk H msg) c.1 c.2)).ev H fun σ =>
      V strong k pk ss H g (f σ) { s with live := { s.live with signed := (msg, σ) :: s.live.signed }, seen := (msg, muOf pk H msg) :: s.seen } ψ := by
  rw [V_query]; unfold clashes
  simp only [coinOr, lift_bind, up_lift, ev_bind, ev_digest]
  by_cases h : (s.bad || s.seen.any fun e => e.2 == muOf pk H msg && e.1 != msg) = true
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; simp only [lift_bind, up_lift, lift_ask (S := KS C), lift_pure, coinsBy, ev_bind, ev_pure]

theorem doomed (B : Run C d) (s : Guard C) (h : s.bad = true) (ψ) : V strong k pk ss H g B s ψ = 0 := by
  induction B generalizing s ψ with
  | pure a => simp only [V, given, guardedOn, QProg.simulate, QProg.bind, h, ite_true]; exact Rat.zero_mul _
  | unif j f ih => rw [V_unif, avg_congr fun i => ih i s h ψ, avg_zero]
  | gate U _ f ih => exact ih s h _
  | measure b f ih => rw [V_measure, ih _ s h, ih _ s h, Rat.add_zero]
  | qquery x put _ f ih => exact ih s h _
  | query q f ih =>
    cases q with
    | sign msg ρ => rw [V_sign, ite_eq_left (by simp [h])]; exact ih _ _ rfl ψ
    | _ => rw [V_other (h := rfl)]; refine Eq.trans (congrArg _ (funext fun r => ?_)) (ev_const H _ 0); exact ih _ _ (by exact h) ψ

def rem (p : Run C d) (tb : Memo C) : Run C d := ((p.lift (drawRho C)).simulate (again C) (fun _ _ => none) tb).bind (.pure ·.1)

theorem rem_sign (msg ρ) (f : _ → Run C d) (tb) : rem (.query (.sign msg ρ) f) tb = (QProg.ofProg (bits _)).bind fun ρ =>
    (tb.lookup (msg, ρ)).elim (.query (S := C.PreSig) (.sign msg ρ) fun σ => rem (f σ) (((msg, ρ), σ) :: tb)) fun σ => rem (f σ) tb := by
  simp only [rem, QProg.lift, drawRho, QProg.ofProg_bind, QProg.bind_assoc, QProg.simulate_bind, QProg.simulate_ofProg, simulate_bits,
    simulate_ask (S := C.PreSig), again, QProg.ofProg_pure, QProg.pure_bind]
  refine congrArg _ (funext fun ρ => ?_)
  cases tb.lookup (msg, ρ) <;> rfl

theorem rem_other {q : C.PreQ} (h : q.isSign = false) (f : _ → Run C d) (tb) :
    rem (.query q f) tb = .query q fun r => rem (f r) tb := by
  cases q with
  | sign => cases h
  | _ => rfl

theorem V_bits (f : C.Key → Run C d) (s ψ) :
    V strong k pk ss H g ((QProg.ofProg (bits _)).bind f) s ψ = avg fun ρ => V strong k pk ss H g (f ρ) s ψ := by
  simp only [V, given, guardedOn, QProg.simulate_bind, QProg.simulate_ofProg, simulate_bits, QProg.ofProg_bind, QProg.bind_assoc,
    QProg.ofProg_pure, QProg.pure_bind, QProg.lift_bind (S := KS C), QProg.lift_ofProg (S := KS C), lift_bits, runK_ofProg_bind, ev_bits]

structure Rel (z : C.Key) (tb : Memo C) (s : Guard C) (t : Tab C) : Prop where
  good : s.bad = false
  live : s.live = t.live
  seen : ∀ e, e ∈ s.seen ↔ e ∈ t.log
  one : ∀ e ∈ t.log, clashes t.log e.1 e.2 = false
  memo : ∀ msg ρ, clashes t.log msg (muOf pk H msg) = false → tb.lookup (msg, ρ ^^^ z) = t.tb.lookup (muOf pk H msg, ρ)
  known : ∀ msg ρ, tb.lookup (msg, ρ) ≠ none → (msg, muOf pk H msg) ∈ t.log

theorem clashes_false {l : List (Bits × C.Mu)} {msg mu} : clashes l msg mu = false ↔ ∀ m, (m, mu) ∈ l → m = msg := by
  simp only [clashes, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, Classical.not_not]
  exact ⟨fun h m e => h _ e rfl, fun h e he z => h _ (z ▸ he)⟩

theorem avg_shift (z : C.Key) (f : C.Key → Rat) : avg f = avg fun ρ => f (ρ ^^^ z) :=
  (avg_bij (· ^^^ z) (fun _ _ e => BitVec.xor_left_inj z |>.1 e)
    (fun b => ⟨b ^^^ z, by simp [BitVec.xor_assoc]⟩) f).symm

attribute [local irreducible] Single.Detach.body avg in
theorem tape (z : C.Key) (p : Run C d) {tb s t} (r : Rel pk H z tb s t)
    (hp : ∀ msg, clashes t.log msg (muOf pk H msg) = false →
      p.AtMost (isSignOf C msg) (fun _ => false) (n - cnt t.log (muOf pk H msg))) (ψ) :
    V strong k pk ss H g (rem p tb) s ψ =
      avg fun ω : C.Mu × Fin n → C.Key => val' strong k pk ss H (fun x => g (x.1, x.2 ^^^ z)) ω p t ψ := by
  induction p generalizing tb s t ψ with
  | pure a =>
    simp only [avg_const, V, val', rem, given, guardedOn, tabled, QProg.lift, QProg.simulate, QProg.bind, r.good, Bool.false_eq_true, ite_false,
      QProg.lift_ofProg (S := KS C), up_lift, r.live]
  | unif j f ih => exact (avg_congr fun i => ih i r (fun m e => hp m e i) ψ).trans (avg_comm _)
  | gate U _ f ih => exact ih r hp _
  | measure b f ih =>
    simp only [val_measure, avg_add]
    rw [← ih true r fun m e => hp m e _, ← ih false r fun m e => hp m e _]; rfl
  | qquery x put _ f ih =>
    have := ih r (fun m e => by simpa only [QProg.touches_false, Bool.false_eq_true, ite_false] using (QProg.atMost_qquery.1 (hp m e)).2)
      fun w => ψ (put ((t.live.prog.lookup (x w)).getD (H (x w))) w)
    rw [← r.live] at this
    refine this.trans (avg_congr fun ω => ?_)
    rw [r.live]; rfl
  | query q f ih =>
    by_cases hq : q.isSign = false
    · rw [rem_other hq, V_other (h := hq), avg_congr fun ω => val_other (h := hq) .., ← ev_avg, r.live]
      refine congrArg _ (funext fun a => ih a.1 (s := { s with live := a.2 }) (t := { t with live := a.2 }) ⟨r.good, rfl, r.seen, r.one, r.memo, r.known⟩ (fun m e => ?_) ψ)
      have := (QProg.atMost_query.1 (hp m e)).2 a.1
      rwa [show isSignOf C m q = false by cases q <;> first | rfl | cases hq] at this
    obtain ⟨msg, ρ0, rfl⟩ : ∃ msg ρ, q = .sign msg ρ := by cases q <;> first | exact ⟨_, _, rfl⟩ | cases hq rfl
    have same : clashes s.seen msg (muOf pk H msg) = clashes t.log msg (muOf pk H msg) := by
      rw [← Bool.not_inj_iff, Bool.eq_iff_iff]; simp only [Bool.not_eq_true', clashes_false, r.seen]
    rw [rem_sign, V_bits]
    simp only [val_sign]
    cases hc : clashes t.log msg (muOf pk H msg) with
    | true =>
      rw [show slot n t.log msg (muOf pk H msg) = none from dite_eq_right (by simp [hc])]
      simp only [Option.elim, avg_const]
      refine (avg_congr (g := fun _ => 0) fun ρ => ?_).trans avg_zero
      cases e : tb.lookup (msg, ρ) with
      | some σ => have := r.one _ (r.known msg ρ (by simp [e])); rw [hc] at this; cases this
      | none => dsimp only; rw [V_sign, ite_eq_left (by simp [same, hc])]; exact doomed _ _ _ _ _ _ _ _ rfl _
    | false =>
      obtain ⟨a, b⟩ := QProg.atMost_query.1 (hp msg hc)
      have lt : cnt t.log (muOf pk H msg) < n := by have := a (by simp [isSignOf]); omega
      rw [show slot n t.log msg (muOf pk H msg) = some ⟨_, lt⟩ from dite_eq_left ⟨hc, lt⟩, avg_shift z]
      refine Eq.trans ?_ ((avg_upd (muOf pk H msg, (⟨_, lt⟩ : Fin n)) _).trans (avg_comm _)).symm
      refine avg_congr fun ρ => ?_
      have nc := clashes_false.1 hc
      have eq : ∀ m, clashes ((msg, muOf pk H msg) :: t.log) m (muOf pk H m) = false →
          clashes t.log m (muOf pk H m) = false ∧ (muOf pk H msg = muOf pk H m → msg = m) := fun m e =>
        ⟨clashes_false.2 fun _ h => clashes_false.1 e _ (List.mem_cons_of_mem _ h), fun h => clashes_false.1 e _ (h ▸ List.mem_cons_self)⟩
      have next : ∀ σ m, clashes ((msg, muOf pk H msg) :: t.log) m (muOf pk H m) = false →
          (f σ).AtMost (isSignOf C m) (fun _ => false) (n - cnt ((msg, muOf pk H msg) :: t.log) (muOf pk H m)) := fun σ m e => by
        refine ((QProg.atMost_query.1 (hp m (eq m e).1)).2 σ).mono ?_
        rw [cnt_cons]
        by_cases h : msg = m
        · subst h; simp [isSignOf]; omega
        · rw [ite_eq_right fun z => h ((eq m e).2 z), ite_eq_right (by simpa [isSignOf] using h)]; omega
      have one : ∀ e ∈ (msg, muOf pk H msg) :: t.log, clashes ((msg, muOf pk H msg) :: t.log) e.1 e.2 = false := fun e he =>
        clashes_false.2 fun m hm => by
          rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 hm with hm | hm
          · exact (Prod.mk.inj hm).1
          · exact nc m hm
          · obtain ⟨rfl, h⟩ := Prod.mk.inj hm; exact (nc e.1 (by rw [← h]; exact ‹e ∈ t.log›)).symm
          · exact clashes_false.1 (r.one e he) m hm
      have later : ∀ (u : Tab C) (B : Run C d), u.log = (msg, muOf pk H msg) :: t.log → ∀ g',
          (avg fun ω : C.Mu × Fin n → C.Key => val' strong k pk ss H g' ω B u ψ) =
            avg fun ω => val' strong k pk ss H g' (upd ω (muOf pk H msg, ⟨_, lt⟩) ρ) B u ψ := fun u B e g' =>
        avg_congr fun ω => future strong k pk ss H B u ψ (fun i hi => (upd_ne _ _ fun z => by
          rw [z, e, cnt_cons, ite_eq_left rfl] at hi; dsimp only at hi; omega).symm) fun _ _ _ => rfl
      simp only [Option.elim, upd_same, ev_reply, r.memo msg ρ hc]
      cases e : t.tb.lookup (muOf pk H msg, ρ) with
      | some σ =>
        have m := r.known msg (ρ ^^^ z) (by rw [r.memo msg ρ hc, e]; simp)
        exact (ih σ (t := { t with log := (msg, muOf pk H msg) :: t.log }) ⟨r.good, r.live,
          fun y => (r.seen y).trans ⟨List.mem_cons_of_mem _, fun h => (List.mem_cons.1 h).elim (· ▸ m) id⟩, one,
          fun m ρ h => r.memo m ρ (eq m h).1, fun m ρ h => List.mem_cons_of_mem _ (r.known m ρ h)⟩ (next σ) ψ).trans (later _ _ rfl _)
      | none =>
        dsimp only
        rw [V_sign, ite_eq_right (by simp [same, hc, r.good]), ← ev_avg, r.live]
        refine congrArg _ (funext fun c => Eq.trans (congrArg _ (funext fun σ => ?_)) (ev_avg ..))
        refine (ih σ (s := ⟨_, (msg, muOf pk H msg) :: s.seen, s.bad⟩) (t := ⟨_, (msg, muOf pk H msg) :: t.log, ((muOf pk H msg, ρ), σ) :: t.tb⟩) ⟨r.good, rfl,
          fun y => by simp only [List.mem_cons, r.seen], one, fun m ρ' h => ?_, fun m ρ' h => ?_⟩ (next σ) ψ).trans (later _ _ rfl _)
        · by_cases y : (muOf pk H m, ρ') = (muOf pk H msg, ρ)
          · obtain ⟨y1, rfl⟩ := Prod.mk.inj y
            obtain rfl := (eq m h).2 y1.symm
            simp only [List.lookup_cons_self]
          · rw [H3.lk_ne y, H3.lk_ne (a := (m, ρ' ^^^ z)) (b := (msg, ρ ^^^ z)) fun w => y (by
              obtain ⟨rfl, v⟩ := Prod.mk.inj w; exact congrArg _ ((BitVec.xor_left_inj z).1 v))]
            exact r.memo m ρ' (eq m h).1
        · by_cases y : (m, ρ') = (msg, ρ ^^^ z)
          · rw [(Prod.mk.inj y).1]; exact List.mem_cons_self
          · rw [H3.lk_ne y] at h; exact List.mem_cons_of_mem _ (r.known m ρ' h)

end Rho
end Faest.Quantum.Sign
