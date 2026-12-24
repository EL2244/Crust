import MoulinMajority.Witness.PackedOnBytes.PassDutyBase
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Duty
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.Pass
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at' namedOf)
open MoulinMajority.ByteMove.PkWit.R5.OnBytes (Sup took' bare_reply heard_ok sup_pure)

theorem next_fly (S : PkScript) (ok : S.Ok) {n : ℕ} (hn : n < 17) (j : Sit) :
    ∃ m k, S.p (n + 1) j = .send m k ∧ m.body (S.own (n + 1) j) = S.B (n + 1) j := by
  rcases (show n + 1 < 17 ∨ n + 1 = 17 by omega) with h | h
  · obtain ⟨m, k, e, -, -, b, -⟩ := ok.early (n + 1) h j; exact ⟨m, k, e, b⟩
  · obtain ⟨m, k, e, -, -, b, -⟩ := ok.lock j; rw [h]; exact ⟨m, k, e, b⟩

theorem pk_early : PkEarly := by
  intro S ok z j n c hn ht u
  obtain ⟨w, s⟩ := z
  obtain ⟨-, x, hx, x1, x2, x3, m, k, pm, xw, xl⟩ := u
  obtain ⟨m', k', pm', sp, -, -, t2, nx⟩ := ok.early n hn j
  rw [pm] at pm'; cases pm'
  set p : Private Tri := { S.mine n j with named := if n = 0 then namedOf S.T j else fun _ => none }
  have hk : x.heard (S.got n) p = some (.inr (S.p (n + 1) j)) := by
    rw [heard_ok x _ p xw xl (by rw [sp, x1]; exact t2) rfl, sp, ← nx]; rfl
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have len : x.transcript.past.length = n := by rw [x2]; exact past_length S n
  set a := took' x (S.got n) p (if n = 1 then dithP (tP S.key) j else 0) with ha
  have a1 : a.party = j := x1
  have a2 : a.transcript = ⟨tP S.key, S.past (n + 1)⟩ := by simp only [ha, took', x2]; rfl
  have a3 : a.own = (⟨if 1 ≤ n + 1 then namedOf S.T j else fun _ => none, S.held j (n + 1), ∅⟩,
      if 2 ≤ n + 1 then dithP (tP S.key) j else 0) := by
    simp only [ha, took', len, p, x3]
    refine Prod.ext ?_ ?_
    · simp only
      congr 1
      · by_cases e : n = 0 <;> simp [e]
      · rw [x2]; rfl
    · by_cases e : n = 1
      · subst e; simp
      · simp only [if_neg e]; by_cases e2 : 2 ≤ n <;> simp [e2] <;> omega
  obtain ⟨m₂, k₂, e₂, bd⟩ := next_fly S ok hn j
  have own := own_at S w ht a (n + 1) j a1 a3
  refine ⟨(w.flown c a m₂ k₂, s), bare_reply hx hk (by rw [e₂, settle_fly, own, bd]; exact sup_pure _), ht,
    ⟨fun c' ne => List.getElem?_set_ne (by simpa using ne), fun _ _ _ => rfl, fun _ => id⟩, rfl, rfl, by omega, _,
    List.getElem?_set_self lt, a1, a2, a3, m₂, k₂, e₂, rfl, ?_⟩
  show some (m₂, m₂.body (w.own a)) = _
  rw [own, bd]
end MoulinMajority.ByteMove.PkWit.Pass.Duty
