import Rime.Estimates.Repair.Proof.Forgery.SessKeep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Estimates.Masked
open Function (update update_self update_of_ne update_eq_self)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W}

section
variable {P : Option (Proc ρ W)} {st : Store ρ W} {L : Links ρ.n} {lk : ℕ × ℕ → Link ρ W} {m l : ℕ} {hd : Dig} {salt : Key}
  (h : Kept g P st L lk m hd)
include h
theorem offer_kept {c} (o : (lk (m, l)).other = some ((hd, salt), c)) (x) :
    ∀ l' ∈ L.offered (m, hd), P.isSome ∧ update lk (m, l) x (m, l') = ⟨some hd, none⟩ :=
  offer_off x h fun e => by rw [e] at o; cases o
theorem committed_kept {c} (o : (lk (m, l)).other = some ((hd, salt), c)) (ne : c ≠ .committed) (x) :
    Tied g P (update lk (m, l) x ⟨m, ·⟩) hd ((st.committed hd).map (·, .committed)) (L.committed (m, hd)) :=
  tied_off x h.committed fun y hy _ e => by
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [o] at e; cases e; exact ne rfl
theorem revealed_kept {c} (o : (lk (m, l)).other = some ((hd, salt), c)) (ne : ∀ d, c ≠ .revealed d) (x) :
    Tied g P (update lk (m, l) x ⟨m, ·⟩) hd ((st.revealed hd).map fun y => (y.1, .revealed y.2)) (L.revealed (m, hd)) :=
  tied_off x h.revealed fun y hy _ e => by
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [o] at e; cases e; exact ne _ rfl
theorem flagged_kept {c} (o : (lk (m, l)).other = some ((hd, salt), c)) (ne : ∀ f, c ≠ .flagged f) (x) :
    Tied g P (update lk (m, l) x ⟨m, ·⟩) hd ((st.flagged hd).map fun y => (y.1, .flagged y.2)) (L.flagged (m, hd)) :=
  tied_off x h.flagged fun y hy _ e => by
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [o] at e; cases e; exact ne _ rfl
theorem kept_gone (o : (lk (m, l)).other = some ((hd, salt), .committed)) (x) :
    Kept g P { st with committed := update st.committed hd none } { L with committed := update L.committed (m, hd) none }
      (update lk (m, l) x) m hd :=
  ⟨h.offered, offer_kept h o x, by simp only [update_self]; exact tied_none, revealed_kept h o nofun x, flagged_kept h o nofun x⟩
theorem kept_bound {v c} (o : (lk (m, l)).other = some ((hd, salt), .committed)) (hv : ∃ a ∈ P, Valued g a hd salt v) :
    Kept g P { st with committed := update st.committed hd none, revealed := update st.revealed hd (some (v, c)) }
      { L with committed := update L.committed (m, hd) none, revealed := update L.revealed (m, hd) l }
      (update lk (m, l) { lk (m, l) with other := some ((hd, salt), .revealed c) }) m hd :=
  ⟨h.offered, offer_kept h o _, by simp only [update_self]; exact tied_none,
    by simp only [update_self, Option.map_some]; exact tied_new (salt := salt) (by rw [update_self]) hv, flagged_kept h o nofun _⟩
theorem kept_unsigned {c} (o : (lk (m, l)).other = some ((hd, salt), .revealed c)) (x) :
    Kept g P { st with revealed := update st.revealed hd none } { L with revealed := update L.revealed (m, hd) none }
      (update lk (m, l) x) m hd :=
  ⟨h.offered, offer_kept h o x, committed_kept h o nofun x, by simp only [update_self]; exact tied_none, flagged_kept h o nofun x⟩
theorem kept_signed {v c f} (o : (lk (m, l)).other = some ((hd, salt), .revealed c)) (hv : ∃ a ∈ P, Valued g a hd salt v) :
    Kept g P { st with revealed := update st.revealed hd none, flagged := update st.flagged hd (some (v, f)) }
      { L with revealed := update L.revealed (m, hd) none, flagged := update L.flagged (m, hd) l }
      (update lk (m, l) { lk (m, l) with other := some ((hd, salt), .flagged f) }) m hd :=
  ⟨h.offered, offer_kept h o _, committed_kept h o nofun _, by simp only [update_self]; exact tied_none,
    by simp only [update_self, Option.map_some]; exact tied_new (salt := salt) (by rw [update_self]) hv⟩
theorem kept_answered {f} (o : (lk (m, l)).other = some ((hd, salt), .flagged f)) (x) :
    Kept g P { st with flagged := update st.flagged hd none } { L with flagged := update L.flagged (m, hd) none }
      (update lk (m, l) x) m hd :=
  ⟨h.offered, offer_kept h o x, committed_kept h o nofun x, revealed_kept h o nofun x, by simp only [update_self]; exact tied_none⟩
end

theorem reveal (lg : Plan.Logged) {k : Counts} (fits : ∀ s : State ρ W, ¬ Over k s → Fits k s.log)
    (rm : ∀ (l l' : Log ρ W) gid, Logs l l' → ∀ j S ct msg, Fits k ((gid, j, .bind S ct msg) :: l) →
      (room (G := setting ρ W) l' gid).bind ct) (m hd S cms sum ctx msg) :
    Moves g k (.request m (.reveal hd S cms sum ctx msg)) := by
  intro O Rep γ s L b F F' h hF dead
  have K := h.kept m hd
  have t := K.committed
  cases hr : (s.kept m).committed hd with
  | none =>
    rw [hr] at t
    simp only [relay, tied_unnoted t, mean_pure]
    cases hP : s.processes[m]? with
    | none => rw [up_none hP]; exact hF _ _ _ _ h
    | some P =>
      rw [up_some hP, upper_reveal_none _ _ _ hr, avg_pure]
      simp only [notes, List.map_nil, upper_same]; exact hF _ _ _ _ h
  | some v =>
    rw [hr] at t
    obtain ⟨l, hl, salt, o, P, hP, hv⟩ := tied_some t
    have hP : s.processes[m]? = some P := hP
    have used : L.next ≤ L.next ∧ l < L.next := ⟨le_rfl, h.used fun e => by rw [e] at o; cases o⟩
    obtain rfl : v = _ := valued.1 hv
    have gone (x) := h.change (kept_gone K o x) (fun u hu => ⟨rfl, update_of_ne hu .., rfl, rfl⟩)
      (fun _ hy => ⟨rfl, update_of_ne hy .., rfl, rfl⟩) (keyed_old o) used rfl ((lg _ _ _ _ h.logs).1 [])
    simp only [relay, hl]
    rw [up_some hP, upper_reveal _ _ _ hr, avg_pure, mean_map, low_some γ (h.procs ▸ hP), lower_reveal _ _ _ _ o, avg_pure]
    dsimp only
    by_cases c1 : P.2.i ∈ S.1 ∧ ctx.length < 256
    swap
    · rw [if_neg (fun e => c1 e.1), if_neg c1]; exact hF _ _ _ _ (gone _)
    rw [if_pos c1]
    by_cases c2 : cms P.2.i = (eval (answers g P.2) (values P.1.toGroup P.2.toShare hd salt)).commit
    swap
    · rw [if_neg (fun e => c2 e.2), if_neg (fun e => c2 e.1)]; exact hF _ _ _ _ (gone _)
    rw [if_pos ⟨c1, c2⟩]
    refine (_root_.em (Over k _)).elim (fun out => (dead _ _ out).le.trans zero_le) fun live => ?_
    rw [if_pos ⟨c2, rm _ _ _ h.logs _ _ _ _ (fits _ live)⟩]
    exact hF _ _ _ _ (h.change (kept_bound K o ⟨P, hP, hv⟩) (fun u hu => ⟨rfl, update_of_ne hu .., update_of_ne hu .., rfl⟩)
      (fun _ hy => ⟨rfl, update_of_ne hy .., update_of_ne hy .., rfl⟩) (keyed_old o) used rfl ((lg _ _ _ _ h.logs).1 _))
theorem sign (lg : Plan.Logged) {k : Counts} (m hd sd) : Moves g k (.request m (.sign hd sd)) := by
  intro O Rep γ s L b F F' h hF _
  have K := h.kept m hd
  have t := K.revealed
  cases hr : (s.kept m).revealed hd with
  | none =>
    rw [hr] at t
    simp only [relay, tied_unnoted t, mean_pure]
    cases hP : s.processes[m]? with
    | none => rw [up_none hP]; exact hF _ _ _ _ h
    | some P =>
      rw [up_some hP, upper_sign_none _ _ _ hr, avg_pure]
      simp only [notes, List.map_nil, upper_same]; exact hF _ _ _ _ h
  | some y =>
    obtain ⟨v, c⟩ := y
    rw [hr] at t
    obtain ⟨l, hl, salt, o, P, hP, hv⟩ := tied_some t
    have hP : s.processes[m]? = some P := hP
    have used : L.next ≤ L.next ∧ l < L.next := ⟨le_rfl, h.used fun e => by rw [e] at o; cases o⟩
    obtain rfl : v = _ := valued.1 hv
    simp only [relay, hl]
    rw [up_some hP, upper_sign _ _ _ hr, avg_pure, mean_map, low_some γ (h.procs ▸ hP), lower_sign _ _ _ _ o, avg_pure]
    cases eval (answers g P.2) (signing P.1 P.2.toShare (eval (answers g P.2) (values P.1.toGroup P.2.toShare hd salt)) c sd) with
    | none =>
      exact hF _ _ _ _ (h.change (kept_unsigned K o _) (fun u hu => ⟨rfl, rfl, update_of_ne hu .., rfl⟩)
        (fun _ hy => ⟨rfl, rfl, update_of_ne hy .., rfl⟩) (keyed_old o) used rfl ((lg _ _ _ _ h.logs).1 _))
    | some y =>
      exact hF _ _ _ _ (h.change (kept_signed K o ⟨P, hP, hv⟩) (fun u hu => ⟨rfl, rfl, update_of_ne hu .., update_of_ne hu ..⟩)
        (fun _ hy => ⟨rfl, rfl, update_of_ne hy .., update_of_ne hy ..⟩) (keyed_old o) used rfl ((lg _ _ _ _ h.logs).1 _))
theorem respond (lg : Plan.Logged) {k : Counts} (m hd want) : Moves g k (.request m (.answer hd want)) := by
  intro O Rep γ s L b F F' h hF _
  have K := h.kept m hd
  have t := K.flagged
  cases hr : (s.kept m).flagged hd with
  | none =>
    rw [hr] at t
    simp only [relay, tied_unnoted t, mean_pure]
    cases hP : s.processes[m]? with
    | none => rw [up_none hP]; exact hF _ _ _ _ h
    | some P =>
      rw [up_some hP, upper_answer_none _ _ _ hr, avg_pure]
      simp only [notes, List.map_nil, upper_same]; exact hF _ _ _ _ h
  | some y =>
    obtain ⟨v, f⟩ := y
    rw [hr] at t
    obtain ⟨l, hl, salt, o, P, hP, hv⟩ := tied_some t
    have hP : s.processes[m]? = some P := hP
    have used : L.next ≤ L.next ∧ l < L.next := ⟨le_rfl, h.used fun e => by rw [e] at o; cases o⟩
    obtain rfl : v = _ := valued.1 hv
    have gone (x) := h.change (kept_answered K o x) (fun u hu => ⟨rfl, rfl, rfl, update_of_ne hu ..⟩)
      (fun _ hy => ⟨rfl, rfl, rfl, update_of_ne hy ..⟩) (keyed_old o) used rfl ((lg _ _ _ _ h.logs).1 [])
    simp only [relay, hl]
    rw [up_some hP, upper_answer _ _ _ hr, avg_pure, mean_map, low_some γ (h.procs ▸ hP), lower_answer _ _ _ _ o, avg_pure]
    split_ifs <;> exact hF _ _ _ _ (gone _)
end Rime.Estimates.Repair.Model.Sess
