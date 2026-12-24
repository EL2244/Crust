import MoulinMajority.Witness.Bytes.RunLapE
import MoulinMajority.Witness.Bytes.RunLapStep
import MoulinMajority.Witness.Bytes.RunNoRep
import MoulinMajority.Witness.OnBytes.RunBytesLap
noncomputable section
namespace MoulinMajority.ByteMove.Run.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Witness (servedLog logged)
open MoulinMajority.Approvals (pubs hashOf)
variable {S : Script} (ct : Sit → Sit → Bytes) (y : Bytes) {h : Bytes → Dig}

theorem lap_fitE (ok : S.Ok) {L : Low Below S.g h} (st : Steps S L) (rid : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid)
    (nu : ∀ i, (S.ν i).length = 64) : (lap S ct y).FitE L := by
  have nr := OnBytes.Witness.nr_script S ok
  refine ⟨lap_fit ct y ok st rid nu, fun n hn D j hj A l m ⟨b, inj, p⟩ wt la sd => ?_⟩
  have got : (lap S ct y).got h n = S.got n := by simp only [Lap.got, lap, ridOf, rid]; rfl
  obtain ⟨w1, w2, -, w4, -, -, -, w8⟩ := wt
  have w2 : l.task = tK := w2
  have u := (p j).1; rw [lvl_out hj] at u
  have fin (z' : GameState Tri) (a : ℕ ⊕ ℕ) (b' : Base S z') (f : Frame (A j) (L.core m) z') (r : RunAt S z' j (n + 1) a)
      (new : a = A j ∨ a = .inr (L.core m).2.runs.length) (s : n = 26 → (j, S.key, S.v j) ∈ z'.2.stored) :
      (lap S ct y).P n (insert j D) (update A j a) z' := by
    refine ⟨b', ?_, fun i => ?_⟩
    · rcases new with rfl | rfl
      · rwa [update_eq_self]
      · have new (i) (e : A i = .inr (L.core m).2.runs.length) : False := by
          have := (p i).1; rw [e] at this
          obtain ⟨-, x, hx, -⟩ := this
          exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hx).1
        intro a b e
        by_cases ea : a = j <;> by_cases eb : b = j <;> simp only [ea, eb, update_self, update_of_ne, ne_eq, not_false_eq_true] at e ⊢
        exacts [(new _ e.symm).elim, (new _ e).elim, inj e]
    · by_cases e : i = j
      · subst e; rw [lvl_self, update_self]; exact ⟨r, fun e => s (by omega)⟩
      · rw [lvl_other e, update_of_ne e]; exact ⟨(p i).1.frame f (inj.ne (Ne.symm e)), fun e => f.2.2 ((p i).2 e)⟩
  rw [got]
  rcases e : A j with c | c <;> rw [e] at u la
  · obtain ⟨z', s, b', f, rc, r, x₁, x₂⟩ := wl_early ok nr b u
    have n22 : n < 23 := u.1
    have e1 (a b : Sit → Option (PairStreams × PairStreams)) : (if l.n = 1 then a else b) = if n = 0 then a else b :=
      if_congr (by rw [show l.n = n + 1 from w4]; simp) rfl rfl
    have st1 := st.1 l (S.got n) (S.mine n j) m c (.sent (S.B (n + 1) j)) z' la (.inl w2) (fun _ => sd rfl)
      (by rw [(w8 (by omega)).1, ridOf, rid]; simp)
    rw [e1, show l.party = j from w1] at st1
    obtain ⟨m', a, cm, kp⟩ := st1 (by
      rw [if_congr (P := l.n = 23 ∧ _) (Q := n = 22) (by rw [show l.n = n + 1 from w4, w2]; simp) rfl rfl]; exact s)
    refine ⟨_, m', a, kp, ⟨(if_neg fun c => c.2).symm, cm ▸ ?_, cm ▸ ?_⟩, cm ▸ ?_, cm ▸ x₁, cm ▸ x₂⟩
    · rw [e]; exact fin z' _ b' (e ▸ f) r (by split_ifs <;> simp [e]) (by omega)
    · rw [if_neg (show ¬ (lap S ct y).st n from show ¬ n = 26 by omega), rc]
    · rw [if_neg (show ¬ (lap S ct y).st n from show ¬ n = 26 by omega)]; exact rc
  · obtain ⟨z', s, b', f, ln, rc, r, x₁, x₂⟩ := wl_late ok nr hn b u
    obtain ⟨m', a, cm, kp⟩ := st.2 l (S.got n) (S.mine n j) m c _ z' la s
    refine ⟨_, m', a, kp, ⟨(if_neg fun c => c.2).symm, cm ▸ ?_, cm ▸ ?_⟩, cm ▸ ?_, cm ▸ x₁, cm ▸ x₂⟩
    · rw [if_neg (by omega), e]; exact fin z' _ b' (e ▸ f) r (.inl e.symm) fun e => by simp [rc, e]
    · split_ifs with e' <;> simp [pubs, rc, show (n = 26) = (lap S ct y).st n from rfl, e'] <;> rfl
    · by_cases e' : n = 26
      · rw [if_pos (show (lap S ct y).st n from e')]; exact ⟨S.v j, by rw [rc, if_pos e']; rfl⟩
      · rw [if_neg (show ¬ (lap S ct y).st n from e'), rc, if_neg e']; rfl
end MoulinMajority.ByteMove.Run.OnBytes
