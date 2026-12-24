import Cost.Proof.Range.Sim
import RangeKeys.Statement.Few
/-! # The simulation for the session of a given rank -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Circuit Shape
open RangeKeys.Lists (ranked)
variable {F : Form} {V : View F} {K : Keying V.G} {G : Setting}

/-- The sessions in the order of their first openings: their number, and for each its place plus one. -/
def ranks : Rep (List (Fin G.U)) := fun o w => o.Nodup ∧ w.fst = num o.length ∧ ∀ κ : Fin G.U, w.snd.get (code κ).path = num (if κ ∈ o then o.idxOf κ + 1 else 0)
abbrev Ranked (G : Setting) := List (Fin G.U) × Shown G × DrawnAt G
/-- The host of `toRank` on needs, with the drawn values in its state. -/
def rankHost (E : Fin G.f ↪ Party G) (j : ℕ) (A : Mat) (y : Need G) (s : Ranked G) : Prog (ToSigner G ⊕ Side G) (LowsAt G) (y.Ans × Ranked G) :=
  (fun r => (r.1.1, ranked s.1 y, r.1.2, r.2)) <$> (simulated E A (ranked s.1 y)[j]? y s.2.1).serve held s.2.2
theorem ranked_eq (o : List (Fin G.U)) (y : Need G) : ranked o y = (session y).elim o fun κ => if κ ∈ o then o else o ++ [κ] := by cases y <;> rfl
theorem at_rank {o : List (Fin G.U)} (h : o.Nodup) {κ} (hκ : κ ∈ o) (j : ℕ) : o.idxOf κ + 1 = j + 1 ↔ o[j]? = some κ := by
  rw [Nat.add_right_cancel_iff]
  refine ⟨fun e => e ▸ List.getElem?_idxOf hκ, fun e => ?_⟩
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 e
  rw [← e]; exact h.idxOf_getElem j l
variable [Roomy F]
/-- On (the code of a session, the ranks): the ranks with the session, and the bit that tells whether it has rank `j`. -/
theorem rank_made (j : ℕ) (hj : j < 2 ^ 64) : Made 200 fun c => ∀ (V : View F) (o : List (Fin V.G.U)) (κ : Fin F.U) w, ranks o w → Ev lib (pair (code κ) w) ()
    (fun _ z => ranks (if κ ∈ o then o else o ++ [κ]) z.fst ∧ sized 2 ((if κ ∈ o then o else o ++ [κ])[j]? = some κ) z.snd) c 6000 := by
  have sj : (num (j + 1)).size ≤ 66 := Nilas.size_nat (k := 65) (by omega)
  have : Sized (.num (j + 1)) 66 := ⟨sj⟩
  let more : Code := ap .add (.comp .fst .snd) (.num 1)
  let seen : Code := ap .get (.comp .snd .snd) .fst
  refine ⟨.comp (.pair .fst (ap .eq (.num (j + 1)) .snd)) (.ite seen (.pair .snd seen) (.pair (.pair more (ap .put (.comp .snd .snd) (.pair .fst more))) more)),
    fun V o κ w ⟨nd, len, pos⟩ => ?_, by unfold more seen; exact Sized.out.trans (by decide +kernel)⟩
  have sκ := size_session κ
  have lo : o.length ≤ 2 ^ 512 := (nd.length_le_card.trans_eq (Fintype.card_fin _)).trans (ranges (F := F)).2.2.1
  have r₁ : run lib seen (pair (code κ) w) = pure (num (if κ ∈ o then o.idxOf κ + 1 else 0), 3 + 1 + 1 + 2 * (code κ).size + 1) := by rw [← pos κ]; rfl
  have fin {o' : List (Fin V.G.U)} {z : Val} (h : ranks o' z) (hκ : κ ∈ o') (l : o'.length ≤ 2 ^ 512 + 1) : Ev lib (pair z (num (o'.idxOf κ + 1))) ()
      (fun _ t => ranks o' t.fst ∧ sized 2 (o'[j]? = some κ) t.snd) (.pair .fst (ap .eq (.num (j + 1)) .snd)) 700 := by
    have a : (num (o'.idxOf κ + 1)).size ≤ 515 := Nilas.size_nat (k := 514) (by have := List.idxOf_lt_length_iff.2 hκ; omega)
    refine ⟨pair z (num (if num (j + 1) = num (o'.idxOf κ + 1) then 1 else 0)), 1 + ((num (j + 1)).size + 1 + 1 + ((num (j + 1)).size + (num (o'.idxOf κ + 1)).size) + 1) + 1,
      rfl, ⟨h, by simp only [Val.snd, code, num.injEq, ← at_rank h.1 hκ j, eq_comm], by change (num _).size ≤ 2; split_ifs <;> decide⟩, by omega⟩
  by_cases m : κ ∈ o
  · rw [if_pos m] at r₁ ⊢
    exact (evAfter (k := 3 + 1 + 1 + 2 * (code κ).size + 1 + (1 + (3 + 1 + 1 + 2 * (code κ).size + 1) + 1) + 1) (fin ⟨nd, len, pos⟩ m (by omega))
      (run_then r₁ (by simp) (by simp only [run, r₁]; rfl))).le (by omega)
  · rw [if_neg m] at r₁ ⊢
    have sl : o.length.size ≤ 513 := Nat.size_le.2 (by omega)
    have r₂ : run lib more (pair (code κ) w) = pure (num (o.length + 1), 3 + 2 + 1 + (o.length.size + 1 + 1) + 1) := by
      change (pure (num (w.fst.nat + 1), 3 + 2 + 1 + (w.fst.nat.size + Nat.size 1 + 1) + 1) : Cost.Run _) = _; rw [len, Nat.size_one]; rfl
    have idx : (o ++ [κ]).idxOf κ = o.length := by rw [List.idxOf_append_of_notMem m]; simp
    have new : ranks (o ++ [κ]) (pair (num (o.length + 1)) (w.snd.put (code κ).path (num (o.length + 1)))) := ⟨by
      rw [List.nodup_append]; exact ⟨nd, List.nodup_singleton _, fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact fun e => m (e ▸ ha)⟩, by simp [Val.fst], fun k => by
      change (w.snd.put _ _).get _ = _
      rw [get_put]
      by_cases e : k = κ
      · rw [e, if_pos rfl, if_pos (by simp), idx]
      · rw [if_neg fun u => e (code_inj u), pos k]
        by_cases i : k ∈ o
        · rw [if_pos i, if_pos (List.mem_append_left _ i), List.idxOf_append_of_mem i]
        · rw [if_neg i, if_neg (by simp [i, e])]⟩
    have := fin new (by simp) (by simp; omega)
    rw [idx] at this
    exact (evAfter (k := 3 + 1 + 1 + 2 * (code κ).size + 1 + ((3 + 2 + 1 + (o.length.size + 1 + 1) + 1) + (3 + (1 + (3 + 2 + 1 + (o.length.size + 1 + 1) + 1) + 1) + 1 + 2 * (code κ).size + 1) + 1 +
      (3 + 2 + 1 + (o.length.size + 1 + 1) + 1) + 1) + 1) this (run_else r₁ (by simp only [run, r₂]; rfl))).le (by omega)
variable (K) in
/-- The desk of the simulation, with the ranks as the value for the caller. -/
def rankDesk (E : Fin V.G.f ↪ Party V.G) (A : Mat) : Rep (Ranked V.G) := fun s w => ∃ v, ranks s.1 v ∧ desk' (K := K) ⟨E, A, v, 0, 0, num 0⟩ s.2 w
/-- On ((the need, the desk), (the new ranks, the bit)): ((the need, the bit), the desk with the new ranks). -/
abbrev reseat : Code := .pair (.pair (.comp .fst .fst) (.comp .snd .snd)) (.comp (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd (.comp .snd .fst)))
  (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) (.pair .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))))) (.pair (.comp .snd .fst) (.comp .fst .snd)))
variable (K) in
theorem rankCode (j : ℕ) (hj : j < 2 ^ 64) : Made (2 ^ 21 + 2 ^ 10) fun c => ∀ E γ m W Γ A t₀, Hosts lib 0 (stepPort V.G W (simFees F γ m W Γ)) (lowAt V.G γ m)
    (fun k s w => rankDesk K E A s w ∧ ∃ i, k = i * Γ ∧ (cellTable F.r.b).Writes keyBits t₀ w.fst (i * 2 ^ 19)) (rankHost E j A) c := by
  refine ⟨.ite (ap .sub (.comp .fst .fst) (.num 5)) (.comp (needCode K).code (.comp reseat (.pair .id (.comp (rank_made (F := F) j hj).code
      (.pair (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))))))))
    (.comp (needCode K).code (.pair (.pair .fst (.num 0)) .snd)), fun E γ m W Γ A t₀ => ⟨?_, fun x z s h => nomatch h.1⟩, Sized.out.trans (by decide +kernel)⟩
  rintro y v ⟨o, s⟩ t _ ⟨same, sure⟩ ⟨⟨ks, hk, hd⟩, i, rfl, wr⟩
  obtain rfl : v = needed y := Sum.inl.inj same
  obtain ⟨tag, u, e₀, t₁, l₁, l₂⟩ := need_head y
  have st := Nat.size_le.2 (show tag < 2 ^ 3 by omega)
  have cut : run lib (ap .sub (.comp .fst .fst) (.num 5)) (pair (needed y) t) = pure (num (tag - 5), 3 + (Nat.size 5 + 1) + 1 + (tag.size + Nat.size 5 + 1) + 1) := by rw [e₀]; rfl
  have s5 : Nat.size 5 = 3 := by decide
  have close {ks' n j' c} (hk' : ranks (ranked o y) ks') (h : Ex lib 0 (lowAt V.G γ m) (pair (needed y) t) (lift' (simulated E A (ranked o y)[j]? y) s)
      (fun a z => (z.fst = code a.1 ∧ Met y a.1) ∧ At (K := K) ⟨E, A, ks', γ, m, t₀⟩ (i + j') a.2 z.snd) c n) (fee : n + 1 + j' * Γ ≤ (stepPort V.G W (simFees F γ m W Γ)).fee y) :
      Cost.Sim 0 (lowAt V.G γ m) (fun a (z : Val × ℕ) g => (stepPort V.G W (simFees F γ m W Γ)).reply y a.1 z.1.fst ∧ ∃ k', (rankDesk K E A a.2 z.1.snd ∧
        ∃ i, k' = i * Γ ∧ (cellTable F.r.b).Writes keyBits t₀ z.1.snd.fst (i * 2 ^ 19)) ∧ z.2 + 1 + g + k' ≤ (stepPort V.G W (simFees F γ m W Γ)).fee y + i * Γ)
        (rankHost E j A y (o, s)) (run lib c (pair (needed y) t)) := by
    rw [show rankHost E j A y (o, s) = (fun r => (r.1, ranked o y, r.2)) <$> lift' (simulated E A (ranked o y)[j]? y) s by rw [rankHost, lift', Functor.map_map]]
    exact h.out.left _ fun a z g ⟨p, p'⟩ => ⟨p.1, (i + j') * Γ, ⟨⟨ks', hk', p.2.1⟩, i + j', rfl, p.2.2⟩, by rw [Nat.add_mul]; omega⟩
  cases hs : session y with
  | none =>
    have low : tag - 5 = 0 := by cases y <;> first | (cases num.inj (pair.inj e₀).1; rfl) | cases hs
    have same : ranked o y = o := by rw [ranked_eq, hs]; rfl
    obtain ⟨j', n, h, fee⟩ := (needCode K).spec ⟨E, A, ks, γ, m, t₀⟩ W Γ (ranked o y)[j]? y (num 0) s t i sure (by rw [hs]; exact nofun) ⟨hd, wr⟩
    exact close (same.symm ▸ hk) (ex_zero (low ▸ cut) (h.after (k := 5) rfl)) (by dsimp only at fee; omega)
  | some κ =>
    have high : tag - 5 ≠ 0 := by
      have six : 6 ≤ tag := by cases y <;> first | (cases hs; done) | exact (num.inj (pair.inj e₀).1) ▸ (by simp)
      omega
    have same : ranked o y = if κ ∈ o then o else o ++ [κ] := by rw [ranked_eq, hs]; rfl
    obtain ⟨z, k, r, ⟨p, p'⟩, lk⟩ := ((rank_made (F := F) j hj).spec V o κ ks hk).out
    obtain ⟨d₀, d₁, d₂, d₃, d₄, d₅, d₆⟩ := hd
    let t' := pair t.fst (pair t.snd.fst (pair t.snd.snd.fst (pair t.snd.snd.snd.fst (pair z.fst t.snd.snd.snd.snd.snd))))
    obtain ⟨j', n, h, fee⟩ := (needCode K).spec ⟨E, A, z.fst, γ, m, t₀⟩ W Γ (ranked o y)[j]? y z.snd s t' i sure (fun κ' e => by
      rw [hs] at e; cases e; rw [same]; exact p') ⟨⟨rfl, d₁, d₂, d₃, d₄, rfl, d₆⟩, wr⟩
    rw [hs] at fee
    refine close (same.symm ▸ p) (ex_pos cut (fun e => high (num.inj e)) (h.after (k := 1 + (5 + 11 + 1 + k + 1) + 1 + 57 + 1) ?_)) (by dsimp only [Option.elim] at fee; omega)
    have e₁ : (needed y).snd.fst = code κ := by rw [e₀]; exact l₂ κ hs
    have e₂ : run lib (rank_made (F := F) j hj).code (pair (needed y).snd.fst t.snd.snd.snd.snd.fst) = pure (z, k) := by rw [e₁, show t.snd.snd.snd.snd.fst = ks from d₅]; exact r
    change Prog.bind (Prog.bind (Prog.bind (run lib (rank_made (F := F) j hj).code (pair (needed y).snd.fst t.snd.snd.snd.snd.fst)) _) _) _ = _
    rw [e₂]; rfl
end Cost.Range
