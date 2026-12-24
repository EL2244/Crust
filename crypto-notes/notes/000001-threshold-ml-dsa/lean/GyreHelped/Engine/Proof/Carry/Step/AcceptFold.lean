import GyreHelped.Engine.Proof.Carry.Step.AcceptFacts
import GyreHelped.Engine.Proof.Carry.Step.Lanes
/-! # The hand-offs that the simulator asks at a first take

At the first take of a label of the planted run the simulator asks the bare layer for one hand-off for each live attempt of the
label, in order, while it has asked fewer than `n`. In the middle game the bare layer takes each of them with no call and no draw,
and its records are then those of the longer list of attempts (`serve_handoffs`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

variable {p : Setup} {L : Layer.LockField}

theorem idxOf?_snoc_self {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∉ l) : (l ++ [a]).idxOf? a = some l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : ¬ b = a := fun e => h (e ▸ .head _)
    simp [List.idxOf?_cons, hb, ih fun h' => h (.tail _ h')]
theorem idxOf?_snoc_ne {α : Type} [BEq α] [LawfulBEq α] (l : List α) {a b : α} (h : a ≠ b) : (l ++ [a]).idxOf? b = l.idxOf? b := by
  induction l with
  | nil => simp [h]
  | cons c l ih => simp [List.idxOf?_cons, ih]

section Fold
variable (H : Bytes → Out) (expandA : Rho → Mat) {n : ℕ} (x : Draws p L n)
/-- The middle game's answers of the simulator's calls, on the draws `x`. -/
abbrev midCallOn := midCall H expandA (expandA x.2.1) x.2.2.1.secret
  (PK.of (x.2.1, expandA x.2.1) (image (expandA x.2.1) x.2.2.1.secret)) x.2.2.2.1 fun k => toBareDraw (x.2.2.2.2 k)

/-- The bare layer's records are those of the first `n` attempts of the list `pre`, each with the hand-off of its number. -/
def RecsOf (K : Fin p.N → Fin L.ℓ → L.F) (s : State p L) (pre : List (Name p)) (u : Bare.State (Name p) L p.N) : Prop :=
  ∀ a, u.nonces a = ((pre.take n).idxOf? a).bind fun k =>
    some (bareRec expandA x K s a k ((u.nonces a).elim (fun _ => none) (·.v3)))

/-- A hand-off of a new attempt, under named keys, to `T` signers and below the count `n`, is taken. -/
theorem midCall_handoff (K : Fin p.N → Fin L.ℓ → L.F) (s : State p L) (u : Bare.State (Name p) L p.N) (a : Name p)
    (hK : u.K = some K) (hT : #a.1.req.signers = p.T) (ha : u.nonces a = none) (hc : u.count < n)
    (h1 : s.msg1 a = fun _ => none) (h2 : s.e2 a = fun _ => none) :
    midCallOn H expandA x (.inl (.inr (.handoff a ((a.pub.map (·.2)).getD 0) a.1.req.signers (fun _ => 0) 0))) u =
      pure (true, { u with count := u.count + 1, nonces := update u.nonces a (some (bareRec expandA x K s a u.count fun _ => none)) }) := by
  simp only [midCallOn, midCall, partiesU, hK, hT, ha, ne_eq, not_true_eq_false, or_self, if_false, dif_pos hc, bareRec,
    bareTotal, drawAt, h1, h2]

/-- **The hand-offs of a first take.** With the records of the list `pre`, the simulator's hand-offs of the new attempts `l` of a
label are all taken while fewer than `n` are handed off, and leave the records of `pre ++ l`. -/
theorem serve_handoffs (K : Fin p.N → Fin L.ℓ → L.F) (s : State p L) (lab : Label p) (hT : #lab.req.signers = p.T)
    (l pre : List (Name p)) (u : Bare.State (Name p) L p.N) (hK : u.K = some K) (hc : u.count = min n pre.length)
    (hr : RecsOf expandA x K s pre u) (hn : (pre ++ l).Nodup)
    (hl : ∀ a ∈ l, a.1 = lab ∧ (s.msg1 a = fun _ => none) ∧ s.e2 a = fun _ => none) :
    ∃ u' : Bare.State (Name p) L p.N,
      (l.foldlM (fun k a => if k < n then (fun _ => k + 1) <$> bare (p := p) (L := L) H expandA
          (.handoff a ((a.pub.map (·.2)).getD 0) lab.req.signers (fun _ => 0) 0) else pure k) u.count).serve
        (midCallOn H expandA x) u = pure (u'.count, u') ∧
      u'.K = some K ∧ u'.count = min n (pre ++ l).length ∧ RecsOf expandA x K s (pre ++ l) u' ∧
      ∀ a rec j, u'.nonces a = some rec → (rec.v3 j).isSome → ∃ rec₀, u.nonces a = some rec₀ ∧ (rec₀.v3 j).isSome := by
  induction l generalizing pre u with
  | nil => exact ⟨u, rfl, hK, by simpa using hc, by simpa using hr, fun a rec j h h' => ⟨rec, h, h'⟩⟩
  | cons a l ih =>
    obtain ⟨rfl, h1, h2⟩ := hl a (.head _)
    have hn' : (pre ++ [a] ++ l).Nodup := by simpa using hn
    have hl' := fun b hb => hl b (.tail _ hb)
    have hap : a ∉ pre := fun h => (List.nodup_append.1 hn).2.2 a h a (.head _) rfl
    rw [List.foldlM_cons, serve_seq, show pre ++ a :: l = pre ++ [a] ++ l by simp]
    by_cases hk : u.count < n
    · have hlen : u.count = pre.length := by omega
      have hpre : pre.take n = pre := List.take_of_length_le (by omega)
      have ha : u.nonces a = none := by rw [hr a, hpre, List.idxOf?_eq_none_iff.2 hap]; rfl
      obtain ⟨u', e, k1, k2, k3, k4⟩ := ih (pre ++ [a])
        { u with count := u.count + 1, nonces := update u.nonces a (some (bareRec expandA x K s a u.count fun _ => none)) }
        hK (by simp; omega) (fun b => by
          rw [List.take_of_length_le (by simp; omega)]
          by_cases hb : a = b
          · subst hb
            simp only [update_self, idxOf?_snoc_self hap, Option.bind_some, Option.elim_some, hlen]
            rfl
          · rw [idxOf?_snoc_ne _ hb]
            simp only [update_of_ne (Ne.symm hb)]
            conv_lhs => rw [hr b, hpre]) hn' hl'
      refine ⟨u', ?_, k1, k2, k3, fun b rec j h h' => ?_⟩
      · rw [if_pos hk, serve_map, bare, serve_call, midCall_handoff H expandA x K s u a hK hT ha hk h1 h2]
        exact e
      · obtain ⟨rec₀, g1, g2⟩ := k4 b rec j h h'
        by_cases hb : b = a
        · subst hb
          simp only [update_self, Option.some.injEq] at g1
          subst g1
          simp [bareRec] at g2
        · exact ⟨rec₀, by simpa only [update_of_ne hb] using g1, g2⟩
    · have hlen : n ≤ pre.length := by omega
      obtain ⟨u', e, k1, k2, k3, k4⟩ := ih (pre ++ [a]) u hK (by simp; omega)
        (fun b => by rw [List.take_append_of_le_length hlen]; exact hr b) hn' hl'
      refine ⟨u', ?_, k1, k2, k3, k4⟩
      rw [if_neg hk]
      exact e
end Fold
end GyreHelped.Engine
