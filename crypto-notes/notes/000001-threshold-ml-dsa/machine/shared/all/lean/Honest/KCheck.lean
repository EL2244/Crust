import Honest.KTrue
import Honest.KCheckA
/-! The check of an honest key generation passes. -/
namespace E2E.Hon
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.k play
noncomputable section
theorem addPad_getC {β : Type} (st : Lab → Id → Id → Nat → FP) (l : Lab) (G : List Id) (i : Id) (L : List β) (g : β → FP) {n : Nat} {x : β}
    (h : L[n]? = some x) : (addPad st l G i (L.map g)).getD n 0 = g x + padAt st l G i n := by
  simp [addPad, List.getD_eq_getElem?_getD, h]
variable {R : Par} (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side) (h : AllHonest R) (hk : R.kind = .keygen)
include h hk
theorem msgC {r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ 21) {i : Id} (hi : i ∈ R.S) :
    msg R A ω key sd r i = R.sendKB (vw ω i) i ((play R A ω key sd r).tr i) ∧
    ((play R A ω key sd r).tr i).map (·.com) = (play R A ω key sd 21).cs.take r ∧ ((play R A ω key sd r).tr i).length = r ∧
    R.shP (vw ω i) i ((play R A ω key sd r).tr i) = PE.shAtP R ω (stAt R A ω key sd 22) i ∧
    R.shQ (vw ω i) i ((play R A ω key sd r).tr i) = PE.shAtQ R ω (stAt R A ω key sd 22) i := by
  haveI := PE.Plain.of_kg hk
  have nr : R.kind ≠ .reshare := by rw [hk]; decide
  have x := PE.core_sh_take (R := R) (vw ω i) i ((play R A ω key sd 22).tr i) (r := r) (by omega)
  rw [tr_take R A ω key sd (by omega)] at x
  refine ⟨?_, by rw [tr_com, cs_take R A ω key sd h2], by rw [tr_eq]; exact PE.Snd.tab_len _ _, ?_, ?_⟩
  · unfold msg
    rw [if_pos ⟨List.mem_append_left _ hi, .inl (by rw [PE.stop_plain, if_neg nr, PE.k_kg hk]; omega)⟩, PE.send_plain, if_neg nr]
  · unfold PE.shAtP; rw [viewAt_eq A ω key sd h]; exact x.1
  · unfold PE.shAtQ; rw [viewAt_eq A ω key sd h]; exact x.2
theorem entC {r : Nat} (h1 : 1 ≤ r) (h2 : r < 21) {L : Lst} (e : R.lst r = some L) {i : Id} (hi : i ∈ L.snd) (hS : i ∈ R.S) :
    ((play R A ω key sd 21).cs.getD r .nil).ents i = PE.entOf R i ((play R A ω key sd 21).cs.take r)
      (PE.shAtP R ω (stAt R A ω key sd 22) i) (PE.shAtQ R ω (stAt R A ω key sd 22) i) := by
  haveI := PE.Plain.of_kg hk
  obtain ⟨a, b, -, c, d⟩ := msgC A ω key sd h hk h1 (Nat.le_of_lt h2) hS
  rw [cs_get R A ω key sd h2, com_ents, e]
  simp only [hi, if_true]
  rw [a, PE.send_ent, b, c, d]
theorem dataC : Ck.Data R (play R A ω key sd 21).cs (PE.shAtP R ω (stAt R A ω key sd 22)) (PE.shAtQ R ω (stAt R A ω key sd 22))
    (PE.secP R ω (stAt R A ω key sd 22)) (PE.secQ R ω (stAt R A ω key sd 22)) := by
  haveI := PE.Plain.of_kg hk
  have nr : R.kind ≠ .reshare := by rw [hk]; decide
  have k15 := PE.k_kg hk
  have g := good_K A ω key sd h hk
  have rS : ∀ n, PE.rcvH R (.inr n) = R.S := fun _ => hon_eq h _
  have rD : ∀ n, PE.rcvH R (.inl n) = R.D := fun _ => hon_eq h _
  refine ⟨by rw [cs_eq, k15]; exact PE.Snd.tab_len _ _, fun v hv => ?_, fun n hn => ?_, fun v hv => if_neg hv, fun n hn => ?_,
    fun n hn => ?_, g.rel, fun c hc i hi => ?_, fun i hi => ?_, fun r hr n T hn hT => ?_⟩
  · refine (g.fitP h.1 hv).subset ?_
    cases v
    · rw [rD]; exact fun _ x => x
    · rw [rS]; exact PE.D_sub h.1
  · have := g.fitP h.1 (v := .inr n) hn
    rwa [rS] at this
  · have := g.consQ (.inl n) hn
    rwa [rD] at this
  · have := g.fitQ h.1 (v := .inr n) hn
    rwa [rS] at this
  · have e : ∃ L, R.lst (R.k + 2 * c) = some L ∧ L.snd = R.D := by
      unfold Par.lst
      rw [if_neg (PE.npk R), if_neg (by omega), if_neg nr]
      by_cases c0 : c = 0
      · rw [if_pos (by omega)]; exact ⟨_, rfl, rfl⟩
      · rw [if_neg (by omega), if_pos (by omega)]; exact ⟨_, rfl, rfl⟩
    obtain ⟨L, e, e'⟩ := e
    exact entC A ω key sd h hk (by omega) (by omega) e (e' ▸ hi) (PE.D_sub h.1 hi)
  · have e : ∃ L, R.lst (R.k + 5) = some L ∧ L.snd = R.S := by
      unfold Par.lst
      rw [if_neg (PE.npk R), if_neg (by omega), if_neg nr, if_neg (by omega), if_neg (by omega), if_pos rfl]; exact ⟨_, rfl, rfl⟩
    obtain ⟨L, e, e'⟩ := e
    exact entC A ω key sd h hk (by omega) (by omega) e (e' ▸ hi) hi
  · refine ⟨fun a b => stP ω (.show (r + 2)) a b n, ?_⟩
    have pl : R.places = R.S := by unfold Par.places; rw [PE.N_plain R h.1 nr, List.append_nil]
    rw [cs_get R A ω key sd (by omega), com_sum]
    unfold sumV
    rw [PE.Snd.tab_getD _ _ hn, pl, lsum_subset (PE.S_nodup h.1) (PE.D_nodup h.1) (PE.D_sub h.1) fun i hi hd => by
      dsimp only
      rw [(msgC A ω key sd h hk (r := r) (by omega) (by omega) hi).1, PE.send_sum, if_neg hd]; rfl]
    refine lsum_congr fun i hi => ?_
    obtain ⟨a, b, c, d, -⟩ := msgC A ω key sd h hk (r := r) (by omega) (by omega) (PE.D_sub h.1 hi)
    dsimp only
    rw [a, PE.send_sum, if_pos hi, b, c, d]
    show (addPad _ _ _ _ _).getD n 0 = _
    rw [addPad_getC _ _ _ _ _ _ hT, (reads_p ω i).padAt, Par.wt, if_pos hi]
theorem check_K (hr : ¬ RareK R A ω key sd) {r : Nat} (h15 : 15 ≤ r) (h22 : r < 22) :
    R.testKB (play R A ω key sd r).cs (comAt R A ω key sd r) := by
  haveI := PE.Plain.of_kg hk
  have nr : R.kind ≠ .reshare := by rw [hk]; decide
  have k15 := PE.k_kg hk
  by_cases e : r = 21
  · have l : (play R A ω key sd r).cs.length = r := by rw [cs_eq]; exact PE.Snd.tab_len _ _
    unfold Par.testKB
    simp only [l]
    exact ⟨fun x => by omega, fun _ x => by omega, fun _ x => by omega, fun x => by omega, fun x => by omega, fun x => by omega,
      fun x => by omega⟩
  · have := (dataC A ω key sd h hk).test h.1 nr (fun j j1 j2 x => hr (.inr (.inr (.inr ⟨j, j1, j2, ?_⟩)))) (r := r) (by omega) (by omega)
    · rwa [cs_take R A ω key sd (by omega), cs_get R A ω key sd (by omega)] at this
    · rw [← cs_take R A ω key sd (show 21 ≤ 22 by omega), PE.coinAt_take (by omega), k15] at x
      exact x
end
end E2E.Hon
