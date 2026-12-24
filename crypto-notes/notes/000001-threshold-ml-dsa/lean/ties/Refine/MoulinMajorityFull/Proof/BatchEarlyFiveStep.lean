import Refine.MoulinMajorityFull.Proof.KeyRunOnStep
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable {G : Setup} {β γ : Type}

theorem shows_step_game (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) {R : β → γ → Prop} {a : Affine → Fp} {plain kept : Array Fp}
    {pts : Bool → ℕ → Fp} (hp : pts false = rd' plain) (hk : pts true = rd' kept) {m m' : Prog} {n : ℕ}
    {Q Q' : Ys → Program Fp γ} {e : PreCommit G (β × List OpenedRelation × ℕ)}
    (hlen : m.values.length = m.count) (hland : m.landed = m.count)
    (hagree : ∀ v, ∃ seen', ShowsAgree t i o R a plain kept (Q (m.path v)) e (m.taken false, m.taken true) seen' n ∧
      seen'.toList = m.seen (m.path v))
    (hs : ∀ ys, Prog.Steps pts ys m m' [Q ys] [Q' ys]) (hq : ∀ ys, (Q ys).Flies)
    (hg : m'.landed = m.landed ∧ m'.values = m.values) :
    ∃ s κ, e = .send s κ ∧ (s.body o).sum = o.padded t i n m'.waiting (fun j => (m'.boarding (m'.path 0)).getD j 0) ∧
      ∀ r l, ShowRounds (κ r l) →
        ShowsAt t i o R a plain kept Q' (κ r l) (m'.land (landedSums m'.waiting r)) (n + 1) := by
  have hc0 : ∀ ys, (m.board ys).length = m.count := fun ys => by simp [Prog.board, Prog.count]
  have hl' : m'.landed = m.count := hg.1.trans hland
  have hpath : m'.path = m.path := path_of_values hg.2
  have hwait : ∀ ys, (m'.boarding ys).length = m'.waiting := fun ys =>
    boarding_length ys (by rw [hg.1, hg.2, hland, hlen])
  obtain ⟨seen0, hA0, -⟩ := hagree 0
  obtain ⟨sent, κ, he, hsum, -⟩ := shows_send t i o hp hk hA0 (hs _) (hq _) hl' (hc0 _)
  refine ⟨sent, κ, he, ?_, fun r l hrest => ?_⟩
  · rw [hsum, paddedC_vals, hwait, hpath]
    congr 1
    funext j
    rw [rd_toArray]
  · have hb0 := (Prog.steps_one.1 (hs 0)).2.1
    have hcount : m.count ≤ m'.count := by
      have := congrArg List.length hb0.1
      simp only [Prog.board, List.length_map, List.length_append] at this
      simp only [Prog.count]; omega
    have hsl : (landedSums m'.waiting r).length = m'.waiting := by simp [landedSums]
    refine ⟨hrest, ?_, ?_, fun v' => ?_⟩
    · show (m'.values ++ landedSums m'.waiting r).length = m'.claims.length
      rw [List.length_append, hsl]
      simp only [Prog.waiting, Prog.count, hg.2, hlen] at hcount ⊢
      omega
    · simp [Prog.land, Prog.count]
    · set sums := landedSums m'.waiting r with hsums
      set w : ℕ → Fp := fun i => if i < sums.length then sums.getD i 0 else v' (i - sums.length) with hw
      have hp' : (m'.land sums).path v' = m.path w := by rw [Prog.Round.land_path, hpath]
      obtain ⟨seen', hAg, hseen⟩ := hagree w
      obtain ⟨sent', κ', he', -, hk''⟩ := shows_send t i o hp hk hAg (hs (m.path w)) (hq (m.path w)) hl' (hc0 _)
      rw [he] at he'
      injection he' with _ hκ
      subst hκ
      have hr : ∀ j < (m'.boarding (m.path w)).length, (r.sum j).1 = m.path w (m.count + j) := by
        intro j hj
        rw [hwait] at hj
        have hj' : j < sums.length := by rw [hsl]; exact hj
        simp only [Prog.path, hlen, show ¬ (m.count + j < m.count) by omega, if_false, Nat.add_sub_cancel_left, hw,
          hsums, landedSums]
        simp [List.getD_eq_getElem?_getD, hj]
      refine ⟨_, by rw [hp']; exact hk'' r l hr, ?_⟩
      have hb := (Prog.steps_one.1 (hs (m.path w))).2.1
      rw [hp', seen_eq_board]
      show _ = (m'.board (m.path w)).zip (m'.values ++ sums)
      rw [hb.1, hg.2, List.zip_append (by rw [hc0, hlen]), ← seen_eq_board, ← hseen, Array.toList_append, Array.toList_zip,
        toList_tab, hwait]
      congr 2
      · simp only [lowC, Array.toList_map, Array.toList_zip]
        generalize (masksAt pts (Q (m.path w)).first m.taken).1 = ms
        generalize (Q (m.path w)).first = cs
        induction cs generalizing ms with
        | nil => simp
        | cons x cs ih => cases ms with
          | nil => simp
          | cons r ms => simp [ih]
end Refine.MoulinMajorityFull
