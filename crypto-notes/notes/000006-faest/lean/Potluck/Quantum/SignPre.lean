import Potluck.Quantum.SignBounds
import Potluck.Quantum.Main
/-! The presignatures are treated first, with the signer inside the forger. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat} {α : Type}

variable {A : C.QPreForger} {B : Run C d} {q q3 qs qp : Nat} (strong : Bool) (k : C.Key) (pk : PK C.P)

theorem qsim_ov {S S' S'' : Sig} {m : Nat} {σ τ : Type} (h : Handler S S' σ) (g : Handler S' S'' τ) (ov) (B : QProg S m d α) (s t) :
    ((B.simulate h (fun _ _ => none) s).simulate g ov t) =
      (B.simulate (comp h g) (fun st => ov st.2) (s, t)).bind fun r => .pure ((r.1, r.2.1), r.2.2) := by
  induction B generalizing s t <;>
    simp [QProg.simulate, QProg.bind, QProg.bind_assoc, QProg.ofProg_bind, QProg.simulate_bind,
      QProg.simulate_ofProg, comp, *]

theorem via_sim (s) (p : Prog C.O α) : (viaRO C p).simulate (C.preOracles k pk) s = p.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => exact congrArg (Prog.query (S := C.O) q) (funext ih)

theorem via_online (ss s) (p : Prog C.O α) : (viaRO C p).simulate (oracles C pk ss) s = (through s p).bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih =>
    simp only [viaRO, through, Prog.lift, simulate_bind, simulate_ask (S := C.PreSig), oracles, bind_assoc', pure_bind'] at ih ⊢
    exact congrArg _ (funext ih)

theorem sign_noCoin (msg ρ) : NoCoin (C.sign' k pk msg ρ) := by
  rw [Single.Detach.sign_eq]
  exact fun _ _ _ => det_noCoin (det_body ..)

noncomputable def signV (H : Fn C.P.M) (msg : Bits) (ρ : C.Key) : Option (Signature C.P) := val H (C.sign' k pk msg ρ)

theorem ev_signV (H msg ρ f) : (C.sign' k pk msg ρ).ev H f = f (signV k pk H msg ρ) := ev_noCoin (sign_noCoin k pk msg ρ) H f

theorem ev_signs (H msg ρ) (s : C.PreState) (f) : Prog.ev (α := no_index _) H (C.preOracles k pk (.sign msg ρ) s) f =
    f (signV k pk H msg ρ, { s with signed := (msg, signV k pk H msg ρ) :: s.signed }) := by
  simp only [Ctx.preOracles, bind_eq, pure_eq]
  exact (ev_bind ..).trans (ev_signV ..)

attribute [local irreducible] signV

theorem fresh_mono {s t : C.Signed} (h : ∀ e ∈ t, e ∈ s) {msg σ} (f : C.isFresh strong s msg σ = true) :
    C.isFresh strong t msg σ = true := by
  simp only [Ctx.isFresh, Bool.not_eq_true'] at f ⊢
  exact List.any_eq_false.2 fun e he => List.any_eq_false.1 f e (h e he)

theorem fresh_of {s t u : C.Signed} (h : ∀ e ∈ s, e ∈ t ∨ e ∈ u) {msg σ} (f : C.isFresh strong t msg σ = true)
    (g : C.isFresh strong u msg σ = true) : C.isFresh strong s msg σ = true := by
  simp only [Ctx.isFresh, Bool.not_eq_true'] at f g ⊢
  exact List.any_eq_false.2 fun e he => (h e he).elim (List.any_eq_false.1 f e) (List.any_eq_false.1 g e)

theorem b2r_mono {a b : Bool} (h : a = true → b = true) (χ : QState d) : b2r a * qnorm χ ≤ b2r b * qnorm χ :=
  Rat.mul_le_mul_of_nonneg_right (by simp only [b2r_eq]; exact ind_mono h) (qnorm_nonneg _)

theorem b2r_nn (a : Bool) (χ : QState d) : 0 ≤ b2r a * qnorm χ := Rat.mul_nonneg (b2r_range _).1 (qnorm_nonneg _)

/-- Two states of the game that differ only in the signed messages get the same answers. -/
theorem other_step {H : Fn C.P.M} {q : C.PreQ} (hq : q.isSign = false) {s t : C.PreState} (h1 : s.presigs = t.presigs) (h2 : s.used = t.used)
    {F F' : C.PreSig.R q × C.PreState → Rat} (h : ∀ r s' t' l, s'.presigs = t'.presigs → s'.used = t'.used →
      s'.signed = l ++ s.signed → t'.signed = l ++ t.signed → F (r, s') ≤ F' (r, t')) :
    (C.preOracles k pk q s).ev H F ≤ (C.preOracles k pk q t).ev H F' := by
  cases q with
  | sign _ _ => cases hq
  | ro x => exact h _ _ _ [] h1 h2 rfl rfl
  | pre =>
    simp only [Ctx.preOracles, bind_eq, pure_eq, ev_bind, ev_pure]
    exact ev_mono _ _ fun p => h _ _ _ [] (by simp only [h1]) h2 rfl rfl
  | fin j msg =>
    simp only [Ctx.preOracles, h1, h2]
    split
    · simp only [bind_eq, pure_eq, ev_bind, ev_pure]
      exact ev_mono _ _ fun _ => ev_mono _ _ fun σ => h _ _ _ [(msg, σ)] rfl rfl rfl rfl
    · exact h _ _ _ [] h1 h2 rfl rfl

theorem remembered_le (A : C.QPreForger) : probQROM (C.qPreGame strong A) ≤ probQROM (C.qPreGame strong (remembered C A)) := by
  refine probQROM_mono (d := A.d) fun H => ?_
  simp only [Ctx.qPreGame, remembered, QProg.run, runK_ofProg_bind]
  refine ev_mono _ _ fun ⟨k, pk⟩ => ?_
  simp only [QProg.simulate_bind, qsim_sim, QProg.simulate, runK_bind, QProg.runK_pure, runK_ofProg, bind_eq, pure_eq, ev_bind, ev_pure]
  refine runK_sim_le (fun (s : C.PreState) (t : Memo C × C.PreState) => s.presigs = t.2.presigs ∧ s.used = t.2.used ∧
      (∀ e ∈ t.2.signed, e ∈ s.signed) ∧ ∀ x σ, t.1.lookup x = some σ → σ = signV k pk H x.1 x.2)
    (fun _ _ _ => rfl) (fun q s t ⟨r1, r2, r3, r4⟩ F F' _ hF => ?_) (fun _ _ => ev_nonneg _ _ fun _ => b2r_nn ..)
    (fun a s t ψ r => ev_mono _ _ fun ok => b2r_mono (fun h => ?_) _) _ ⟨rfl, rfl, by simp, by simp⟩ _
  · have other : q.isSign = false → again C q t.1 = ((ask (S := C.PreSig) q).bind fun r => .pure (r, t.1)) →
        (C.preOracles k pk q s).ev H F ≤ (comp (again C) (C.preOracles k pk) q t).ev H F' := fun hq e => by
      simp only [comp, e, simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure]
      refine other_step k pk hq r1 r2 fun r s' t' l a b c e => hF _ _ _ ⟨a, b, ?_, r4⟩
      simp only [c, e, List.mem_append]
      exact fun x hx => hx.imp_right (r3 x)
    cases q with
    | ro x => exact other rfl rfl
    | pre => exact other rfl rfl
    | fin j msg => exact other rfl rfl
    | sign msg ρ =>
      simp only [comp, again]
      cases e : t.1.lookup (msg, ρ) with
      | some σ =>
        simp only [simulate_pure, ev_bind, ev_pure, ev_signs, ← r4 _ _ e]
        exact hF _ _ _ ⟨r1, r2, fun e he => List.mem_cons_of_mem _ (r3 e he), r4⟩
      | none =>
        simp only [simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure, ev_signs]
        refine hF _ _ _ ⟨r1, r2, List.forall_mem_cons.2 ⟨List.mem_cons_self, fun e he => List.mem_cons_of_mem _ (r3 e he)⟩, fun x σ h => ?_⟩
        by_cases c : x = (msg, ρ)
        · subst c; simpa only [List.lookup_cons_self, Option.some.injEq, eq_comm] using h
        · exact r4 x σ (by rwa [H3.lk_ne c] at h)
  · rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, fresh_mono strong r.2.2.1 h.2⟩

theorem verify_nil (msg) : C.verifyBits' pk msg [] = .pure false := by
  have : Signature.parse C.P [] = none := ite_eq_right (by simp only [Params.sigLen, List.length_nil]; omega)
  simp only [Ctx.verifyBits', this]

theorem signer_other {q : C.PreQ} (hq : q.isSign = false) (s) :
    signer C k pk q s = (ask (S := C.PreSig) q).bind fun r => .pure (r, s) := by cases q <;> first | rfl | cases hq

def signRun (B : Run C d) : Run C d := (B.simulate (signer C k pk) (fun _ _ => none) []).bind fun r =>
  .pure (if C.isFresh strong r.2 r.1.1 r.1.2 then r.1 else ([], []))

def advanceRun (w : Bool) (qp : Nat) (B : Run C d) : QProg C.O C.P.M d Bool :=
  (QProg.ofProg (vec (C.freshPresig k pk) qp)).bind fun ps =>
    (online C pk (ps.toList.map (session C w)) B).bind fun r => .ofProg (wins C strong pk r)

theorem real_le_keyed (hA : C.QPreBounded A q qs qp) : probQROM (C.qPreGame strong A) ≤ probQROM (keyed false strong A qp) := by
  show _ ≤ probQROM ((QProg.ofProg C.keyGen).bind fun kp => advanceRun strong kp.1 kp.2 false qp (signRun strong kp.1 kp.2 (A.run kp.2)))
  refine probQROM_mono fun H => ?_
  simp only [Ctx.qPreGame, advanceRun, run_bind, runK_ofProg, run_ofProg]
  refine ev_mono _ _ fun ⟨k, pk⟩ => ?_
  have := advance_run k pk H (fun r s c χ => (wins C strong pk (r, ⟨0, [], s, c⟩)).ev H b2r * qnorm χ)
    (signRun strong k pk (A.run pk)) (n := qp)
    (QProg.AtMost.mono (signer_count strong k pk (P := Ctx.PreQ.isSign) (c := 0) (n := 0) (p := fun _ => false) (fun _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => via_none (fun _ => rfl) _)
      (QProg.atMost_false _ _) (hA pk).2.1) (by omega))
    (QProg.AtMost.mono (signer_count strong k pk (c := 0) (fun _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => via_none (fun _ => rfl) _)
      (hA pk).2.2 (hA pk).2.1) (by omega)) {} (qinit _)
  rw [← ev_vec_draws] at this
  refine Rat.le_trans ?_ (Std.le_of_eq this)
  clear this
  simp only [signRun, QProg.simulate_bind, qsim_sim, QProg.simulate, runK_bind, QProg.runK_pure, wins, bind_eq, pure_eq, ev_bind, ev_pure,
    ev_lift (ev_askOver _ H)]
  refine runK_sim_le (fun (s : C.PreState) (t : C.Signed × C.PreState) => s.presigs = t.2.presigs ∧ s.used = t.2.used ∧
      (∀ e ∈ t.2.signed, e ∈ s.signed) ∧ ∀ e ∈ t.1, e ∈ s.signed)
    (fun _ _ _ => rfl) (fun q s t ⟨r1, r2, r3, r4⟩ F F' _ hF => ?_)
    (fun _ _ => Rat.mul_nonneg (ev_nonneg _ _ fun _ => (b2r_range _).1) (qnorm_nonneg _))
    (fun a s t ψ r => Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)) _ ⟨rfl, rfl, by simp, by simp⟩ _
  · cases e : q.isSign
    · simp only [comp, signer_other k pk e, simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure]
      refine other_step k pk e r1 r2 fun r s' t' l a b c e => hF _ _ _ ⟨a, b, ?_, ?_⟩ <;> simp only [c, e, List.mem_append]
      · exact fun x hx => hx.imp_right (r3 x)
      · exact fun x hx => .inr (r4 x hx)
    · cases q <;> first | cases e | skip
      simp only [comp, signer, simulate_bind, via_sim, simulate_pure, ev_bind, ev_pure, ev_signs, ev_signV]
      exact hF _ _ _ ⟨r1, r2, fun e he => List.mem_cons_of_mem _ (r3 e he),
        List.forall_mem_cons.2 ⟨List.mem_cons_self, fun e he => List.mem_cons_of_mem _ (r4 e he)⟩⟩
  · cases f : C.isFresh strong s.signed a.1 a.2
    · simp only [Bool.and_false, show b2r false = 0 from rfl, ev_const]
      exact ev_nonneg _ _ fun _ => (b2r_range _).1
    · simp only [fresh_mono strong r.2.2.2 f, fresh_mono strong r.2.2.1 f, ite_true]
      exact Rat.le_refl

theorem keyed_zero (A : C.QPreForger) : keyed false strong A 0 = keyed true strong A 0 := rfl

theorem advance_le_world (A : C.QPreForger) : probQROM (advance C true strong (withSigner C strong A k) qp k pk) ≤
    probQROM (world strong k pk (realSigner k pk) qp (A.run pk)) := by
  show probQROM (advanceRun strong k pk true qp (signRun strong k pk (A.run pk))) ≤ _
  refine probQROM_mono fun H => ?_
  simp only [advanceRun, world, worldOn, online, run_bind, runK_ofProg, run_ofProg]
  refine ev_mono _ _ fun ps => ?_
  generalize ps.toList.map (session C true) = ss
  simp only [signRun, QProg.simulate_bind, qsim_ov, QProg.simulate, runK_bind, QProg.runK_pure, wins, ev_bind, ev_pure]
  refine runK_sim_le (fun (s : C.Signed × Live C) (t : Live C) => s.2.count = t.count ∧ s.2.used = t.used ∧ s.2.prog = t.prog ∧
      ∀ e ∈ t.signed, e ∈ s.1 ∨ e ∈ s.2.signed)
    (fun _ _ r => by rw [r.2.2.1]) (fun q s t ⟨r1, r2, r3, r4⟩ F F' _ hF => ?_)
    (fun _ _ => Rat.mul_nonneg (ev_nonneg _ _ fun _ => (b2r_range _).1) (qnorm_nonneg _))
    (fun a s t ψ r => Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)) _ ⟨rfl, rfl, rfl, by simp⟩ _
  · cases q with
    | sign msg ρ =>
      simp only [comp, signer, serve, realSigner, simulate_bind, via_online, simulate_pure, ev_bind, ev_pure, through, r3,
        ev_lift (ev_askOver _ H), ev_signV]
      refine hF _ _ _ ⟨r1, r2, r3, List.forall_mem_cons.2 ⟨.inl List.mem_cons_self, fun e he => ?_⟩⟩
      exact (r4 e he).imp_left (List.mem_cons_of_mem _)
    | ro x =>
      simp only [comp, signer, serve, oracles, simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure, r3]
      exact ev_mono _ _ fun _ => hF _ _ _ ⟨r1, r2, r3, r4⟩
    | pre =>
      simp only [comp, signer, serve, oracles, simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure, r1]
      exact hF _ _ _ ⟨rfl, r2, r3, r4⟩
    | fin j msg =>
      simp only [comp, signer, serve, oracles, simulate_bind, simulate_ask (S := C.PreSig), simulate_pure, ev_bind, ev_pure, r1, r2, r3]
      split
      · exact hF _ _ _ ⟨r1, r2, r3, r4⟩
      · simp only [ev_bind, ev_pure]
        refine ev_mono _ _ fun _ => ev_mono _ _ fun _ => hF _ _ _ ⟨rfl, rfl, rfl, List.forall_mem_cons.2 ⟨.inr List.mem_cons_self, fun e he => ?_⟩⟩
        exact (r4 e he).imp_right (List.mem_cons_of_mem _)
  · cases f : C.isFresh strong s.1 a.1 a.2
    · simp only [Bool.false_eq_true, ite_false, verify_nil, lift_pure, ev_pure, Bool.false_and]
      exact ev_nonneg _ _ fun _ => (b2r_range _).1
    · simp only [ite_true, r.2.2.1]
      refine ev_mono _ _ fun ok => ?_
      simp only [b2r_eq, Bool.and_eq_true]
      exact ind_mono fun h => ⟨h.1, fresh_of strong r.2.2.2 f h.2⟩

/-! ### The tests -/

def keyTest (w : Bool) (A : C.QPreForger) (qp j : Nat) : QProg C.O C.P.M (A.d + A.d) Bool :=
  (QProg.ofProg (C.freshPresig k pk)).bind fun p => test C w A qp j k pk (p.pub, p.a)

theorem keyTest_eq (w) (A : C.QPreForger) {j} (hj : j < qp) : probQROM (keyTest k pk w A qp j) =
    wp (vec (C.freshPresig k pk) qp) [] fun r => accFrom r.2 (testAt w A j pk r.1.toList) := by
  rw [← probQROM_prefix _ fun v : Vector _ qp => testAt w A j pk v.toList]
  refine probQROM_congr fun H => ?_
  simp only [keyTest, test, run_bind, runK_ofProg]
  rw [ev_vec_draws H _ qp fun l => (testAt w A j pk l).run H (qinit _) b2r, draws_set _ _ _ j]
  simp only [← ev_vec_draws]
  refine congrArg _ (funext fun p => congrArg _ (funext fun v => ?_))
  rw [testAt, show (v.toList.set j p).getD j (noPresig C) = p by simp [hj]]
  simp only [testOn, List.eraseIdx_set_eq, List.set_set]

theorem key_hop (A : C.QPreForger) : probQROM (advance C false strong A qp k pk) ≤ 2 * probQROM (advance C true strong A qp k pk) +
    625 / 72 * lsum (List.range qp) fun j => probQROM (keyTest k pk false A qp j) + probQROM (keyTest k pk true A qp j) := by
  rw [lsum_congr fun j hj => by rw [keyTest_eq k pk _ A (List.mem_range.1 hj), keyTest_eq k pk _ A (List.mem_range.1 hj)]]
  simp only [advance, probQROM_prefix, wp, ← expect_add, ← expect_lsum, ← expect_mul_left]
  refine expect_mono_on (run_lookup_of_atMost_zero (P := hasTag .H23)
    ((atMost_vec (Count.fresh_count .H23 k pk) qp).mono (by simp [Count.costPre, tg])) []) fun r hr => ?_
  have := reprog_cache strong A pk r.1.toList (c := r.2) fun q hq => hr q (by simpa using hq)
  rwa [Vector.length_toList] at this

def signTest (w : Bool) (A : C.QPreForger) (qp j : Nat) : QProg C.O C.P.M (A.d + A.d) Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => keyTest kp.1 kp.2 w (withSigner C strong A kp.1) qp j

theorem keyed_le (A : C.QPreForger) : probQROM (keyed false strong A qp) ≤ 2 * probQROM (keyed true strong A qp) +
    625 / 72 * lsum (List.range qp) fun j => probQROM (signTest strong false A qp j) + probQROM (signTest strong true A qp j) := by
  have e1 : ∀ w, probQROM (keyed w strong A qp) = (C.keyGen (S := Sig.empty)).expect fun kp =>
      probQROM (advance C w strong (withSigner C strong A kp.1) qp kp.1 kp.2) := fun w => probQROM_keyGen (d := A.d) C _
  have e2 : ∀ w j, probQROM (signTest strong w A qp j) = (C.keyGen (S := Sig.empty)).expect fun kp =>
      probQROM (keyTest kp.1 kp.2 w (withSigner C strong A kp.1) qp j) := fun w j => probQROM_keyGen (d := A.d + A.d) C _
  simp only [e1, e2, ← expect_add, ← expect_lsum, ← expect_mul_left]
  exact expect_mono _ fun kp => key_hop strong kp.1 kp.2 (withSigner C strong A kp.1)

theorem small (s : ParamSet) : s.params.tau + 1 ≤ 2 ^ 32 ∧ 2 * s.params.nmult ≤ 2 ^ 32 := by cases s <;> decide

open Final Ctx in
theorem prp_hop (s T b) (hT : (faest s T b).TablesOK) (hW : (faest s T b).WtreeInjective) {A : (faest s T b).QPreForger}
    (hA : (faest s T b).QPreBounded A q qs qp) (hn : qp + qs ≤ 2 ^ 64) (hq : q ≤ 2 ^ ((faest s T b).P.lam / 2)) :
    probQROM (keyed false strong A qp) ≤
      2 * probQROM (keyed true strong A qp) + 9 * prpSum _ strong A qp + 1 / 2 ^ (faest s T b).P.lam := by
  have F := facts s T b
  have hC := faest_OK s T b hT
  have hM : Marked.OK (faest s T b).P := Marked.ok s
  have hB := fun k => signer_bounded (C := faest s T b) strong k (small s).1 (small s).2 hA
  generalize faest s T b = C at *
  have hp : qp ≤ 2 ^ 64 := by omega
  have tests : ∀ w j, probQROM (signTest strong w A qp j) ≤ 51 / 50 *
      (sumTo C.nMarked (fun J => C.advQPRP (1 / 2 ^ 14) (prpAdv C strong A qp w j J)) + total C.P / 2 ^ (5 * C.P.lam)) := fun w j =>
    Marked.marked_hop_abstract (d := A.d + A.d) hC.params hM hT hW (fun k => test C w (withSigner C strong A k) qp j k) fun H k pk pub =>
      Rat.le_trans (test_sum (hB k) (n := 2 ^ (C.P.lam / 2) + 2 ^ 96) (by omega) w j H k pk pub)
        (Rat.add_le_add_right.2 (Rat.natCast_le_natCast.2 hp))
  refine arith_tests (x := qp * (total C.P / 2 ^ (5 * C.P.lam))) (keyed_le strong A) ?_ ?_ (Rat.mul_nonneg Rat.natCast_nonneg F.guess.1)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hp) F.guess.1) (by decide)) F.guess.2)
  · refine Rat.le_trans (lsum_mono fun j _ => Rat.le_trans (Rat.add_le_add_right.2 (tests false j)) (Rat.add_le_add_left.2 (tests true j))) ?_
    simp only [prpSum, sumTo_eq, lsum_add, lsum_mul_left, lsum_const, List.length_range]
    clear tests hq hB; grind
  · simp only [prpSum, sumTo_eq]
    exact lsum_nonneg fun _ _ => lsum_nonneg fun _ _ => Rat.add_nonneg (max0 _).1 (max0 _).1

/-! ### Oracle calls -/
open Res in
theorem prp_ro (hS : Small C) (hA : C.QPreBounded A q qs qp) (w j J t) : Both (S := C.QPrpSig) (isPrpRO t) t (prpAdv C strong A qp w j J)
    (q + 2 ^ 11 * (qp + qs + 2) + if t = .H23 then 2 ^ 32 * (qp + qs) else 0) q := by
  have cost : tg .H20 t + (tg .H3 t + (tg .H7 t + (Count.costPre C t + 2 ^ 32 * tg .H23 t))) ≤ 2003 + 2 ^ 32 * tg .H23 t := by
    have := (hS.costs t).1
    have : ∀ x, tg x t ≤ 1 := fun x => by unfold tg; split <;> omega
    have a := this .H20; have b := this .H3; have c := this .H7
    omega
  have : ∀ k pk x, Both (S := C.O) (hasTag t) t (test C w (withSigner C strong A k) qp j k pk x)
      (qp * 2000 + (q + (2003 + 2 ^ 32 * tg .H23 t) * qs + (tg .H20 t + 2 ^ 32 * tg .H23 t) * qp)) q := fun k pk x =>
    Both.pre (atMost_vec ((Count.fresh_count t k pk).mono (hS.costs t).1) qp) fun v => by
      have h1 := signer_count strong k pk (P := Ctx.PreQ.isRO t) (fun _ => rfl) rfl (fun _ _ => rfl)
        (fun msg ρ => via_count (fun _ => rfl) ((sign_count k pk t msg ρ).mono cost)) ((hA pk).1 t) (hA pk).2.1
      have h2 : ((withSigner C strong A k).run pk).AtMost (fun _ => false) (hasTag t) q := (QProg.atMost_sim_q ((hA pk).1 t) _).map _
      unfold testOn; split
      · exact ⟨trivial, trivial⟩
      refine ⟨probe_count (QProg.AtMost.map (QProg.AtMost.mono (Count.online_count (cf := 2 ^ 32 * tg .H23 t) (fun _ => Ctx.atMost_hash ..) (fun x hx mu => ?_)
        (Count.halt_count (Count.hits_tag (C := C) t ▸ h1) j 0)) ?_) _), probe_count ((QProg.atMost_sim_q (Count.halt_count h2 j 0) _).map _)⟩
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact Count.session_count ..
      · rw [List.length_map, List.length_set, Vector.length_toList]; exact Nat.le_refl _
  refine Both.coins (Ctx.atMost_keyGen _ _) fun kp => (Both.pre ((Marked.marked_hash_queries (p := isPrpRO t) t (fun _ => rfl) (fun _ => rfl) J kp.1 kp.2).mono
    (hS.costs t).2.2.2.2) fun x => (this kp.1 kp.2 x).lift (P := isPrpRO t) (g := C.prpRO) fun x => atMost_ask (S := C.QPrpSig) (.ro x)).mono ?_
  cases t <;> simp [tg] <;> omega

end Faest.Quantum.Sign
namespace Faest
open Quantum Quantum.Sign

theorem qSignResources : QSignResources := fun s T b strong _ _ A q qs qp hA _ => by
  have hS := Res.small s T b
  have hM : Marked.OK (faest s T b).P := Marked.ok s
  refine ⟨without_bounded (remembered_bounded (randomised_bounded hA)),
    without_bounded (watched_bounded (small s).1 (small s).2 (remembered_bounded hA)), fun R hR w j J => ⟨?_, ?_⟩⟩
  · exact Res.pre0 (Ctx.atMost_keyGen _ _) fun kp => (QProg.atMost_ofProg (Marked.marked_prp_queries hM J kp.1 kp.2)).bind (n' := 0)
      fun _ => Res.lift_none (fun x => Prog.atMost_ask (S := (faest s T b).QPrpSig) (p := Ctx.QPrpQ.isPrp) (.ro x)) _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact prp_ro strong hS (remembered_bounded (randomised_bounded hA)) w j J
    · exact prp_ro strong hS (remembered_bounded hA) w j J

end Faest
