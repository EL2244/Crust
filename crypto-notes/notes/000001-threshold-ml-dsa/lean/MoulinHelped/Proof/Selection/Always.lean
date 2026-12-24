import MoulinHelped.Proof.Selection.SureNote
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup}

theorem foldl_addNew_append {α : Type} [DecidableEq α] (l : List α) : ∀ o : List α,
    ∃ r, l.foldl (fun l e => if e ∈ l then l else l ++ [e]) o = o ++ r ∧ ∀ e ∈ r, e ∈ l := by
  induction l with
  | nil => intro o; exact ⟨[], by simp, by simp⟩
  | cons a l ih =>
    intro o
    simp only [List.foldl_cons]
    split_ifs with ha
    · obtain ⟨r, hr, hrl⟩ := ih o
      exact ⟨r, hr, fun e he => List.mem_cons_of_mem _ (hrl e he)⟩
    · obtain ⟨r, hr, hrl⟩ := ih (o ++ [a])
      refine ⟨a :: r, by rw [hr]; simp, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hrl e he)

theorem judge_extends (ρ : ℕ) (p : Selector G) (S : List (Party G)) (x : Party G → MoulinMajority.Vals) :
    ∀ fuel (named : List (Party G)), ∃ l, (blameByDecoding ρ p S x fuel named).1 = named ++ l := by
  intro fuel
  induction fuel with
  | zero => intro named; exact ⟨[], by simp [blameByDecoding]⟩
  | succ n ih =>
    intro named
    simp only [blameByDecoding]
    rcases misfitValue ρ x (S.filter fun i => decide (i ∉ named)) with _ | v
    · exact ⟨[], by simp⟩
    · simp only [Option.elim]
      split
      next c _ =>
        split_ifs
        · exact ⟨[], by simp⟩
        · obtain ⟨l, hl⟩ := ih (named ++ off ρ v c (S.filter fun i => decide (i ∉ named)))
          exact ⟨off ρ v c (S.filter fun i => decide (i ∉ named)) ++ l, by rw [hl, List.append_assoc]⟩
      next => exact ⟨[], by simp⟩

theorem note_named_extends (ρ : ℕ) (p : Selector G) (S : List (Party G)) (y : Finding G) :
    ∃ l, (Selector.note ρ p S y).blamed = p.blamed ++ l := by
  have hf := note_fields ρ p S y
  dsimp only at hf
  rw [hf.1]
  rcases y.misfit with _ | x
  · exact ⟨_, rfl⟩
  · obtain ⟨l, hl⟩ := judge_extends ρ p S x (S.length + 1) _
    simp only [Option.elim]
    rw [hl, List.append_assoc]
    exact ⟨_, rfl⟩
theorem note_named_many (ρ : ℕ) (p : Selector G) (S : List (Party G)) (y : Finding G) {i : Party G} (hiS : i ∈ G.members ρ)
    (hc : G.f ρ < (Selector.note ρ p S y).disputes.countP (i ∈ ·)) : i ∈ (Selector.note ρ p S y).blamed := by
  have hf := note_fields ρ p S y
  dsimp only at hf
  obtain ⟨hN, hP, -⟩ := hf
  rw [hP] at hc
  rw [hN]
  have h0 : i ∈ p.blamed ++ ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < (y.disputes.foldl
      (fun l e => if e ∈ l then l else l ++ [e]) p.disputes).countP (i ∈ ·)).toFinset \ p.blamed.toFinset).sort (· ≤ ·) := by
    by_cases hin : i ∈ p.blamed
    · exact List.mem_append_left _ hin
    · refine List.mem_append_right _ ?_
      simp only [Finset.mem_sort, Finset.mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨Or.inr ⟨hiS, hc⟩, hin⟩
  rcases y.misfit with _ | x
  · exact h0
  · obtain ⟨l, hl⟩ := judge_extends ρ p S x (S.length + 1) _
    simp only [Option.elim]
    rw [hl]; exact List.mem_append_left _ h0

theorem noteRaisesOn {ρ : ℕ} {L K : Finset (Party G)} {p : Selector G} {W S : List (Party G)} {y : Finding G} (hG : G.Ok)
    (hL : #(L ∩ G.members ρ) ≤ G.f ρ) (h : p.Inv ρ L) (hfew : p.Few ρ) (hS : Picked ρ p S) (hWS : W <+: S)
    (hy : y.TrueOn ρ L K W S) : let p' := Selector.note ρ p W y
    p'.Few ρ ∧ potential ρ L p ≤ potential ρ L p' ∧ (y.disputes ≠ [] ∨ p.blamed.length < p'.blamed.length → potential ρ L p < potential ρ L p') := by
  dsimp only
  have hf := note_fields ρ p W y
  dsimp only at hf
  obtain ⟨-, hP, -⟩ := hf
  obtain ⟨r, hr, hrl⟩ := foldl_addNew_append y.disputes p.disputes
  have hpairs' : (Selector.note ρ p W y).disputes = p.disputes ++ r := hP.trans hr
  obtain ⟨ln, hln⟩ := note_named_extends ρ p W y
  have hinv' := noteInvOn hG hL h hS hWS hy
  obtain ⟨hSnd, hSmem, hSpairs⟩ := hS
  obtain ⟨-, hyp, -, -⟩ := hy
  have hrS : ∀ e ∈ r, e ⊆ S.toFinset := fun e he => (hyp e (hrl e he)).2.1
  have hcount : ∀ i, (Selector.note ρ p W y).disputes.countP (i ∈ ·) = p.disputes.countP (i ∈ ·) + r.countP (i ∈ ·) :=
    fun i => by rw [hpairs', List.countP_append]
  have hold : ∀ i ∈ p.blamed, i ∈ (Selector.note ρ p W y).blamed := fun i hi => hln ▸ List.mem_append_left _ hi
  have hfew' : (Selector.note ρ p W y).Few ρ := by
    intro i hi
    by_cases hiS : i ∈ G.members ρ
    · by_contra hc
      exact hi (note_named_many ρ p W y hiS (Nat.lt_of_not_le hc))
    · have hr0 : r.countP (i ∈ ·) = 0 := List.countP_eq_zero.mpr fun e he hie =>
        hiS (hSmem i (List.mem_toFinset.mp (hrS e he (by simpa using hie)))).1
      rw [hcount, hr0, add_zero]
      exact hfew i fun hin => hi (hold i hin)
  have hle : ∀ i ∈ L ∩ G.members ρ, (if i ∈ p.blamed then G.f ρ + 1 else p.disputes.countP (i ∈ ·)) ≤
      (if i ∈ (Selector.note ρ p W y).blamed then G.f ρ + 1 else (Selector.note ρ p W y).disputes.countP (i ∈ ·)) := by
    intro i _
    by_cases hp : i ∈ p.blamed
    · rw [if_pos hp, if_pos (hold i hp)]
    · rw [if_neg hp]
      by_cases hq : i ∈ (Selector.note ρ p W y).blamed
      · rw [if_pos hq]; exact Nat.le_succ_of_le (hfew i hp)
      · rw [if_neg hq, hcount]; exact Nat.le_add_right _ _
  refine ⟨hfew', Finset.sum_le_sum hle, fun hc => Finset.sum_lt_sum hle ?_⟩
  rcases hc with hc | hc
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hc
    have hSe := (hyp e he).2.1
    have her : e ∈ r := by
      have hmem : e ∈ (Selector.note ρ p W y).disputes := by
        rw [hP]; exact ((foldl_addNew y.disputes p.disputes).2 e).mpr (Or.inr he)
      rw [hpairs'] at hmem
      rcases List.mem_append.mp hmem with hm | hm
      · exact absurd hSe (hSpairs e hm)
      · exact hm
    obtain ⟨i, hie, hiL⟩ := not_disjoint_iff.mp (hyp e he).2.2
    have hiS : i ∈ S := List.mem_toFinset.mp (hSe hie)
    have hin : i ∉ p.blamed := (hSmem i hiS).2
    refine ⟨i, Finset.mem_inter.mpr ⟨hiL, (hSmem i hiS).1⟩, ?_⟩
    rw [if_neg hin]
    by_cases hq : i ∈ (Selector.note ρ p W y).blamed
    · rw [if_pos hq]; exact Nat.lt_succ_of_le (hfew i hin)
    · rw [if_neg hq, hcount]
      have : 0 < r.countP (i ∈ ·) := List.countP_pos_iff.mpr ⟨e, her, by simpa using hie⟩
      omega
  · have hne : ln ≠ [] := by
      intro h0; rw [hln, h0, List.append_nil] at hc; exact lt_irrefl _ hc
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    have hiq : i ∈ (Selector.note ρ p W y).blamed := hln ▸ List.mem_append_right _ hi
    have hin : i ∉ p.blamed := fun hp => by
      have hnd := hinv'.nodup
      rw [hln] at hnd
      exact (List.nodup_append.mp hnd).2.2 i hp i hi rfl
    refine ⟨i, Finset.mem_inter.mpr ⟨(hinv'.named i hiq).1, (hinv'.named i hiq).2⟩, ?_⟩
    rw [if_neg hin, if_pos hiq]; exact Nat.lt_succ_of_le (hfew i hin)

end MoulinHelped
