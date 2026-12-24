import Honest.RSum
/-! Honest resharing. -/
namespace E2E.Hon
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable {R : Par} (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side) (h : AllHonest R) (hk : R.kind = .reshare)
  {κ : Sec} (hl : ∀ i ∈ R.S, (key i).Len (2176, 1024)) (hf : FitS R.f R.S (fun i => (key i).sec) κ)
include hk in
theorem lst_R {r : Nat} {L : Lst} (hL : R.lst r = some L) : (r = 1 ∧ L = ⟨some .dealt, R.places, R.places, fun _ => (0, 0)⟩) ∨
    (r = 3 ∧ L = ⟨some .coin, R.S, R.places, fun _ => (16, 32)⟩) ∨ (r = 4 ∧ L = ⟨some .rows, R.places, R.N, fun _ => (16, 32)⟩) := by
  by_cases c1 : r = 1
  · subst c1; rw [PR.lst1 hk] at hL; exact .inl ⟨rfl, (Option.some.inj hL).symm⟩
  by_cases c3 : r = 3
  · subst c3; rw [PR.lst3 hk] at hL; exact .inr (.inl ⟨rfl, (Option.some.inj hL).symm⟩)
  by_cases c4 : r = 4
  · subst c4; rw [PR.lst4 hk] at hL; exact .inr (.inr ⟨rfl, (Option.some.inj hL).symm⟩)
  simp [Par.lst, hk, PR.npk hk, c1, c3, c4] at hL
include hk in
theorem ents_R {r : Nat} {L : Lst} (hL : R.lst r = some L) {j : Id} (hs : j ∈ L.snd) :
    (comAt R A ω key sd r).ents j = (R.send (vw ω j) (key j) j ((play R A ω key sd r).tr j)).ent := by
  rw [com_ents, hL]
  show (if j ∈ L.snd then _ else _) = _
  rw [if_pos hs]
  rcases lst_R hk hL with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · rw [msg_all A ω key sd hk (by omega) hs]
  · rw [msg_old A ω key sd hk (by omega) hs]
  · rw [msg_all A ω key sd hk (by omega) hs]
theorem tab_len' {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by rw [tab, List.length_map, List.length_range]
include h hk hl hf
theorem form_R {r : Nat} {i : Id} (hi : i ∈ R.places) (hr : r < R.stop i) : R.Form i r (repAt R A ω key sd r i) := by
  unfold Par.Form
  rw [if_neg (PR.npk hk)]
  refine ⟨?_, ?_, fun L hL j hj => ?_, fun e j => ?_⟩
  · show (comAt R A ω key sd r).sum.Len _
    rw [com_sum]; exact ⟨tab_len' .., tab_len' ..⟩
  · show R.WordOk r (comAt R A ω key sd r).word
    rw [com_word R A ω key sd (PR.npk hk)]
    exact fun x => by rw [hk] at x; cases x.1
  · show ((comAt R A ω key sd r).ents j).Len _
    rw [ents_R A ω key sd hk hL hj]
    rcases lst_R hk hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [PR.sendE hk (by rw [tr_len]; omega) fun _ => by rw [tr_len]; omega]; exact ⟨rfl, rfl⟩
    · rw [PR.send3 hk (tr_len ..) hj]; exact ⟨tab_len' .., tab_len' ..⟩
    · rw [PR.send4 hk (tr_len ..)]; exact ⟨(tab_len' ..).trans PR.dimP, (tab_len' ..).trans PR.dimQ⟩
  · subst e
    have p := rep_pieces R A ω key sd 0 i j
    refine ⟨fun s => ?_, fun s => ?_⟩
    · have hj : j ∈ R.S := D_S hk ▸ s.1
      rw [p.1, msg_old A ω key sd hk (by omega) hj, PR.send0 hk (tr_len ..) hj]
      simp only [Par.dealMsg, Par.piece, if_pos s]
      exact ⟨tab_len' .., tab_len' ..⟩
    · have hj : j ∈ R.S := D_S hk ▸ s.1
      rw [p.2, msg_old A ω key sd hk (by omega) hj, PR.send0 hk (tr_len ..) hj]
      simp only [Par.dealMsg, Par.piece, if_pos s]
      exact ⟨tab_len' .., tab_len' ..⟩
theorem own_R {r : Nat} {i : Id} (hi : i ∈ R.places) (hr : r < R.stop i) (L : Lst) (hL : R.lst r = some L) (hs : i ∈ L.snd) :
    (comAt R A ω key sd r).ents i = (R.send (vw ω i) (key i) i ((play R A ω key sd r).tr i)).ent :=
  ents_R A ω key sd hk hL hs
theorem test_R (r : Nat) : R.testR (play R A ω key sd r).cs (comAt R A ω key sd r) := by
  have len : (play R A ω key sd r).cs.length = r := by rw [cs_eq, tab_len']
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain rfl : r = 3 := len ▸ e
    have o := old_R A ω key sd h hk (m := 3) (by omega)
    refine ⟨fun n _ hn => ?_, fun n _ hn => ?_⟩
    · refine (fit_old h.1 hk (stP ω) (fun i => (vw ω i).s.p) (fun i => PR.delP ((play R A ω key sd 3).tr i)) o.1 (m := n)
        (by omega)).cons.congr fun j hj => ?_
      show ((comAt R A ω key sd 3).ents j).p.getD n 0 = _
      rw [ents_R A ω key sd hk (PR.lst3 hk) hj, PR.send3 hk (tr_len ..) hj]
      dsimp only
      rw [PR.tab_getD, if_pos hn]
    · refine (fit_old h.1 hk (stQ ω) (fun i => (vw ω i).s.q) (fun i => PR.delQ ((play R A ω key sd 3).tr i)) o.2 (m := n)
        (by omega)).cons.congr fun j hj => ?_
      show ((comAt R A ω key sd 3).ents j).q.getD n 0 = _
      rw [ents_R A ω key sd hk (PR.lst3 hk) hj, PR.send3 hk (tr_len ..) hj]
      dsimp only
      rw [PR.tab_getD, if_pos hn]
  · obtain rfl : r = 4 := len ▸ e
    have o := old_R A ω key sd h hk (m := 4) (by omega)
    have w := new_sh A ω key sd h hk (m := 4) (by omega)
    have s := sum_R A ω key sd h hk hl hf
    have en : ∀ j ∈ R.places, (comAt R A ω key sd 4).ents j =
        ⟨coords XP' (PR.row R ptP XP' (vw ω j).s.p (PR.delP ((play R A ω key sd 4).tr j)) ((key j).p.getD · 0) 2176 16
            (R.coinP' (comAt R A ω key sd 3)) j),
         coords XQ' (PR.row R ptQ XQ' (vw ω j).s.q (PR.delQ ((play R A ω key sd 4).tr j)) ((key j).q.getD · 0) 1024 32
            (R.coinQ' (comAt R A ω key sd 3)) j)⟩ := fun j hj => by
      rw [ents_R A ω key sd hk (PR.lst4 hk) hj, PR.send4 hk (tr_len ..), tr_get R A ω key sd (by omega : 3 < 4)]; rfl
    have a := rows_gen h.1 hk PE.Snd.hpP (stP ω) (fun i => (vw ω i).s.p) (fun i => PR.delP ((play R A ω key sd 4).tr i)) o.1 w.1
      (k := fun i => ((key i).p.getD · 0)) hf.1 XP' PR.dimP (R.coinP' (comAt R A ω key sd 3))
      (e := fun j => ((comAt R A ω key sd 4).ents j).p) (fun j hj => by rw [en j hj]) s.1
    have b := rows_gen h.1 hk PE.Snd.hpQ (stQ ω) (fun i => (vw ω i).s.q) (fun i => PR.delQ ((play R A ω key sd 4).tr i)) o.2 w.2
      (k := fun i => ((key i).q.getD · 0)) hf.2 XQ' PR.dimQ (R.coinQ' (comAt R A ω key sd 3))
      (e := fun j => ((comAt R A ω key sd 4).ents j).q) (fun j hj => by rw [en j hj]) s.2
    rw [cs_get R A ω key sd (by omega : 2 < 4), cs_get R A ω key sd (by omega : 3 < 4)]
    exact ⟨a.1, b.1, a.2.1, b.2.1, a.2.2, b.2.2⟩
theorem passes_R : Passes R A ω key sd := fun r i hi hr => by
  dsimp only
  rw [tr_get R A ω key sd (Nat.lt_succ_self r)]
  refine ⟨form_R A ω key sd h hk hl hf hi hr, own_R A ω key sd h hk hl hf hi hr, ?_⟩
  unfold Par.test
  rw [if_pos hk]
  exact test_R A ω key sd h hk hl hf r
omit h hk hl hf in
theorem engR : EngR := fun _ A ω key sd _ h hk hl hf => ⟨passes_R A ω key sd h hk hl hf, new_R A ω key sd h hk hl hf⟩
end
end E2E.Hon
