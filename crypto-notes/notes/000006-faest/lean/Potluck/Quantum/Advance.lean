import Potluck.Quantum.Link
import Potluck.Quantum.Count
/-! From the real game to Game 2, and the total of the test over all values of `a`. -/
namespace Faest.Quantum
open Prog hiding pure bind
open Ctx (tg hasTag)
variable {m d : Nat} {α : Type} {C : Ctx}

/-- The expectation over `n` independent runs. -/
noncomputable def draws (H : Fn m) (P : Prog (RO m) α) : Nat → (List α → Rat) → Rat
  | 0, f => f []
  | n + 1, f => P.ev H fun a => draws H P n fun l => f (a :: l)

theorem draws_snoc (H : Fn m) (P : Prog (RO m) α) (n f) :
    draws H P (n + 1) f = draws H P n fun l => P.ev H fun a => f (l ++ [a]) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact congrArg (Prog.ev H P) (funext fun a => ih fun l => f (a :: l))

theorem ev_vec_draws (H : Fn m) (P : Prog (RO m) α) (n) (f : List α → Rat) :
    (vec P n).ev H (fun v => f v.toList) = draws H P n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [draws_snoc, ← ih]; simp only [vec, ev_bind, ev_pure, Vector.toList_push]

theorem draws_set (H : Fn m) (P : Prog (RO m) α) (n j f) :
    draws H P n f = P.ev H fun x => draws H P n fun l => f (l.set j x) := by
  induction n generalizing j f with
  | zero => simp only [draws, List.set_nil, ev_const]
  | succ n ih =>
    cases j with
    | zero => simp only [draws, List.set_cons_zero, ev_const]
    | succ j => simp only [draws, List.set_cons_succ]; rw [ev_comm]; exact congrArg _ (funext fun a => ih j _)

theorem advance_run (k : C.Key) (pk) (H : Fn C.P.M) (K : α → C.Signed → Cache C.P.M → QState d → Rat)
    (B : QProg C.PreSig C.P.M d α) {n} (h0 : B.AtMost Ctx.PreQ.isSign (fun _ => false) 0)
    (hn : B.AtMost Ctx.PreQ.isPre (fun _ => false) n) (s : C.PreState) (ψ) :
    (B.simulate (C.preOracles k pk) (fun _ _ => none) s).runK H ψ (fun r => K r.1 r.2.signed []) =
      draws H (C.freshPresig k pk) n fun l =>
        (B.simulate (oracles C pk ((s.presigs ++ l).map (session C false))) (fun s q => s.prog.lookup q)
          ⟨s.presigs.length, s.used, s.signed, []⟩).runK H ψ fun r => K r.1 r.2.signed r.2.prog := by
  induction B generalizing n s ψ with
  | pure a => simp only [← ev_vec_draws, runK_sim_pure, ev_const]
  | unif j f ih => simp only [runK_sim_unif, ih _ (h0 _) (hn _), ← ev_vec_draws, ev_avg]
  | gate U h f ih => exact ih h0 hn s _
  | measure b f ih => simp only [runK_sim_measure, ih _ (h0 _) (hn _), ← ev_vec_draws, ev_add]
  | qquery x put h f ih =>
    simp only [QProg.atMost_qquery, QProg.touches_false] at h0 hn
    exact ih h0.2 hn.2 s _
  | query q f ih =>
    obtain ⟨a0, b0⟩ := QProg.atMost_query.1 h0
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hn
    cases q with
    | sign _ _ => exact absurd (a0 rfl) (by omega)
    | ro x => exact ih (H x) (b0 _) (b _) s ψ
    | pre =>
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := a rfl; omega⟩
      simp only [runK_sim_query, Ctx.preOracles, oracles, bind_eq, pure_eq, ev_bind, ev_pure, draws]
      refine congrArg _ (funext fun p => (ih _ (n := n) (b0 _) (b _) _ ψ).trans (congrArg _ (funext fun l => ?_)))
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton, List.getElem?_map,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      rfl
    | fin j msg =>
      simp only [runK_sim_query, Ctx.preOracles, oracles]
      by_cases h : j < s.presigs.length ∧ j ∉ s.used
      · simp only [ite_eq_left h, List.getElem?_map, List.getElem?_append_left h.1, List.getElem?_eq_getElem h.1, Option.map_some,
          show s.used.contains j = false by simpa using h.2, bind_eq, pure_eq, ev_bind, ev_pure, Setup.ev_session_false,
          Ctx.digest, Ctx.ev_hash]
        rw [← ev_vec_draws, ev_comm]
        exact congrArg _ (funext fun σ => (ih _ (n := n) (b0 _) (b _) _ ψ).trans (ev_vec_draws ..).symm)
      · simp only [ite_eq_right h]
        split
        · rename_i e1 e2
          exact absurd ⟨(List.getElem?_eq_some_iff.1 e1).1, by simpa using e2⟩ h
        · exact ih none (b0 _) (b _) s ψ

/-- Presignatures may be made in advance. -/
theorem real_eq_advance {A : C.QPreForger} {q qp} (hA : C.QPreBounded A q 0 qp) (strong) :
    probQROM (C.qPreGame strong A) = probQROM (gameAdvance C false strong A qp) := by
  refine probQROM_congr fun H => ?_
  simp only [Ctx.qPreGame, gameAdvance, advance, play, run_bind, runK_ofProg, run_ofProg]
  refine congrArg _ (funext fun kp => ?_)
  have := advance_run kp.1 kp.2 H (fun r s c χ => (wins C strong kp.2 (r, ⟨0, [], s, c⟩)).ev H b2r * qnorm χ)
    (A.run kp.2) (hA _).2.1 (hA _).2.2 {} (qinit _)
  rw [← ev_vec_draws] at this
  refine Eq.trans (congrArg _ (funext fun r => funext fun χ => ?_)) this
  simp only [wins, bind_eq, pure_eq, ev_bind, ev_pure]
  rw [ev_lift (ev_askOver _ H)]; rfl

/-- The acceptance probability when part of the oracle has been sampled. -/
def accFrom (c : Cache m) (p : QProg (RO m) m d Bool) : Rat := wp (p.weight (qinit d)) c (·.1)

theorem probQROM_prefix (P : Prog (RO m) α) (f : α → QProg (RO m) m d Bool) :
    probQROM ((QProg.ofProg P).bind f) = wp P [] fun r => accFrom r.2 (f r.1) := by
  have : ((QProg.ofProg P).bind f).weight (qinit d) = P.bind fun a => (f a).weight (qinit d) := by
    induction P <;> simp [QProg.ofProg, QProg.bind, QProg.weight, *]
  show wp _ [] (·.1) = _
  rw [this, wp_bind]; rfl

theorem accFrom_eq {L} {p : QProg (RO m) m d Bool} (h : p.Within L) (c) :
    accFrom c p = Es L (fun H => acc p (ovr (c.lookup ·) H)) fun _ => 0 := by
  refine (wp_eq_Es (weight_within h _) c id _).trans (Es_congr fun H => ?_)
  have := ev_weight (ovr (c.lookup ·) H) p (qinit d) 0
  simp only [Rat.zero_add] at this; exact this

theorem reprog_cache (strong) (A : C.QPreForger) (pk) (ps : List C.Presig) {c : Cache C.P.M}
    (hc : ∀ q : Query, q.tag = .H23 → c.lookup q = none) :
    accFrom c (play C strong A pk (ps.map (session C false))) ≤ 2 * accFrom c (play C strong A pk (ps.map (session C true))) +
      625 / 72 * lsum (List.range ps.length) fun j => accFrom c (testAt false A j pk ps) + accFrom c (testAt true A j pk ps) := by
  obtain ⟨N, h⟩ := reprog_fixed strong A pk ps
  obtain ⟨N', h'⟩ := within_family ps.length fun w j => testAt w A j pk ps
  obtain ⟨L, -, hL, w0, w1⟩ := exists_list (play C strong A pk (ps.map (session C false))) (play C strong A pk (ps.map (session C true))) (N + N')
  rw [accFrom_eq w0, accFrom_eq w1, lsum_congr fun j hj => by
    rw [accFrom_eq (h' L (hL.mono (by omega)) false j (List.mem_range.1 hj)), accFrom_eq (h' L (hL.mono (by omega)) true j (List.mem_range.1 hj))]]
  simp only [← Es_add, ← Es_lsum, ← Es_mul_left]
  rw [Es_filter L (·.tag = .H23), Es_filter L (·.tag = .H23)]
  refine Es_mono fun H => ?_
  have := h (L.filter (·.tag = .H23)) (fun q a b => List.mem_filter.2 ⟨hL q (by omega), by simpa using a⟩) (ovr (c.lookup ·) H)
  have e : ∀ q ∈ L.filter (·.tag = .H23), c.lookup q = none := fun q hq => hc q (by simpa using (List.mem_filter.1 hq).2)
  rwa [Es_ovr e, Es_ovr e] at this

/-- The test on a real presignature. -/
def realTest (C : Ctx) (w : Bool) (A : C.QPreForger) (qp j : Nat) : QProg C.O C.P.M (A.d + A.d) Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (C.freshPresig kp.1 kp.2)).bind fun p =>
    test C w A qp j kp.1 kp.2 (p.pub, p.a)

theorem realTest_eq (w) (A : C.QPreForger) {qp j} (hj : j < qp) : probQROM (realTest C w A qp j) =
    (C.keyGen (S := Sig.empty)).expect fun kp => wp (vec (C.freshPresig kp.1 kp.2) qp) [] fun r =>
      accFrom r.2 (testAt w A j kp.2 r.1.toList) := by
  rw [realTest, probQROM_keyGen]
  refine congrArg _ (funext fun kp => ?_)
  rw [← probQROM_prefix _ fun v : Vector _ qp => testAt w A j kp.2 v.toList]
  refine probQROM_congr fun H => ?_
  simp only [test, run_bind, runK_ofProg]
  rw [ev_vec_draws H _ qp fun l => (testAt w A j kp.2 l).run H (qinit _) b2r, draws_set _ _ _ j]
  simp only [← ev_vec_draws]
  refine congrArg _ (funext fun p => congrArg _ (funext fun v => ?_))
  rw [testAt, show (v.toList.set j p).getD j (noPresig C) = p by simp [hj]]
  simp only [testOn, List.eraseIdx_set_eq, List.set_set]

theorem advance_le (strong) (A : C.QPreForger) (qp) : probQROM (gameAdvance C false strong A qp) ≤
    2 * probQROM (gameAdvance C true strong A qp) +
      625 / 72 * lsum (List.range qp) fun j => probQROM (realTest C false A qp j) + probQROM (realTest C true A qp j) := by
  rw [lsum_congr fun j hj => by rw [realTest_eq _ A (List.mem_range.1 hj), realTest_eq _ A (List.mem_range.1 hj)]]
  rw [gameAdvance, gameAdvance, probQROM_keyGen, probQROM_keyGen]
  simp only [advance, probQROM_prefix, wp, ← expect_add, ← expect_lsum, ← expect_mul_left]
  refine expect_mono _ fun kp => expect_mono_on (run_lookup_of_atMost_zero (P := hasTag .H23)
    ((atMost_vec (Count.fresh_count .H23 kp.1 kp.2) qp).mono (by simp [Count.costPre, tg])) []) fun r hr => ?_
  have := reprog_cache strong A kp.2 r.1.toList (c := r.2) fun q hq => hr q (by simpa using hq)
  rwa [Vector.length_toList] at this

theorem test_sum {A : C.QPreForger} {q qs qp} (hA : C.QPreBounded A q qs qp) {n : Nat} (hn : q + 2 ^ 32 * qp ≤ n) (w j H k pk pub) :
    lsum Enum.elems (fun a => (test C w A qp j k pk (pub, a)).run H (qinit _) b2r) ≤ qp + 8 * ((n + 2) * (n + 2)) * n := by
  simp only [test, run_bind, runK_ofProg, ← ev_lsum]
  refine ev_le _ _ fun v => ?_
  have h1 := probe_sum (l := Enum.elems) (B := block C pub.ch2) (T := hasTag .H23)
    (fun a x h => Bool.eq_false_iff.2 fun b => by simp [block_tag b] at h) (fun x => by
      by_cases h : ∃ a, block C pub.ch2 a x = true
      · obtain ⟨a, h⟩ := h
        rw [ind_true (by simp [block_tag h])]
        exact lsum_ind_le_length (s := [a]) Enum.nodup fun b _ hb => by simp [(block_inj hb h).2]
      · rw [lsum_congr fun a _ => ind_false fun b => h ⟨a, b⟩, lsum_zero]; exact ind_nonneg _) H
    ((Count.halted_count hA .H23 w j pk (v.toList.set j ⟨pub, .replicate _ 0, #[]⟩)).mono (n' := n) (by simpa [tg] using hn))
  have h2 := lsum_ind_le_length (l := Enum.elems) (s := v.toList.map (·.a)) Enum.nodup fun a _ h => h
  rw [List.length_map, Vector.length_toList] at h2
  refine Rat.le_trans ?_ (Rat.le_trans (Rat.add_le_add_right.2 h2) (Rat.add_le_add_left.2 h1))
  rw [← lsum_add]
  refine lsum_mono fun a _ => ?_
  have z : ∀ {x y z : Rat}, 0 ≤ z → x ≤ y → x ≤ y + z ∧ x ≤ z + y := by clear h1 h2; grind
  unfold testOn; split
  · rename_i h
    obtain ⟨p, hp, e⟩ := List.any_eq_true.1 h
    rw [ind_true (List.mem_map.2 ⟨p, List.mem_of_mem_eraseIdx hp, (of_decide_eq_true e).2⟩)]
    exact (z (acc_range ..).1 (Rat.le_trans (acc_range ..).2 (qnorm_init_le _))).1
  · exact (z (ind_nonneg _) Rat.le_refl).2

end Faest.Quantum
