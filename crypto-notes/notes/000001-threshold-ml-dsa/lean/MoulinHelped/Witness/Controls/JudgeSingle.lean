import MoulinHelped.Proof.Selection.SmallJudge
import MoulinHelped.Proof.Selection.SureJudge
import MoulinHelped.Witness.Controls.JudgeRost
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem pts_one (i : Party G) (k : ℕ) : pts G [1] i k = if i.val = 0 ∧ k = 0 then 1 else 0 := by
  unfold pts
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => by_cases hk : k = 0 <;> simp [hk]
  | succ i => simp [Pi.single_apply]
theorem curve_zero {V : Type} [AddCommGroup V] [Module Twin V] (f e : ℕ) : curve f (0 : ℕ → V) e = 0 := by simp [curve]
theorem fit_honest {T : Finset (Party G)} (hT : ∀ j ∈ T, j.val ≠ 0) (f : ℕ) : (fit G.point T f (pts G [1])).isSome :=
  fit_isSome.2 ⟨0, fun j hj => by funext k; rw [curve_zero]; simp [pts_one, hT j hj]⟩
theorem fit_place {T : Finset (Party G)} {f : ℕ} {x : Party G → Vals} {c : ℕ → Vals} (h : fit G.point T f x = some c)
    (k : ℕ) : (fit G.point T f (fun j => x j k)).isSome :=
  fit_isSome.2 ⟨fun m => c m k, fun j hj => by rw [fit_spec h j hj, curve_apply]⟩

theorem nofit_one (hG : G.Ok) {T T' : Finset (Party G)} (hT : ∀ j ∈ T', j ∈ G.members ρ) {i : Party G} (hi : i ∈ T)
    (hi0 : i.val = 0) (hT' : T' ⊆ T) (h0' : ∀ j ∈ T', j.val ≠ 0) (hf : G.f ρ + 1 ≤ #T') :
    fit G.point T (G.f ρ) (fun j => pts G [1] j 0) = none := by
  cases hc : fit G.point T (G.f ρ) (fun j => pts G [1] j 0) with
  | none => rfl
  | some c =>
    exfalso
    have hs := fit_spec hc
    have hu : ∀ k ≤ G.f ρ, c k = (0 : ℕ → Twin) k := curve_unique ((point_injOn hG ρ).mono fun j hj => hT j hj)
      (fun j _ => (point_le hG j).2) hf fun j hj => by
        have h1 := hs j (hT' hj)
        simp only [pts_one, h0' j hj, false_and, if_false] at h1
        rw [← h1, curve_zero]
    have h2 := hs i hi
    rw [curve_congr hu (G.point i), curve_zero] at h2
    simp [pts_one, hi0] at h2
theorem misfit_zero {x : Party G → Vals} {s : List (Party G)} (h : fit G.point s.toFinset (G.f ρ) (fun j => x j 0) = none) :
    misfitValue ρ x s = some (fun j => x j 0) := by
  have hk : ∃ k, fit G.point s.toFinset (G.f ρ) (fun j => x j k) = none := ⟨0, h⟩
  unfold misfitValue
  rw [dif_pos hk, (Nat.find_eq_zero hk).2 h]
theorem misfit_none {s : List (Party G)} (hs : ∀ j ∈ s, j.val ≠ 0) : misfitValue ρ (pts G [1]) s = none := by
  unfold misfitValue
  rw [dif_neg]
  rintro ⟨k, hk⟩
  have : (fit G.point s.toFinset (G.f ρ) (fun j => pts G [1] j k)).isSome := fit_isSome.2 ⟨0, fun j hj => by
    rw [curve_zero]; simp [pts_one, hs j (List.mem_toFinset.1 hj)]⟩
  rw [hk] at this; simp at this
theorem fairFit_one (hG : G.Ok) {S : List (Party G)} (hS : ∀ j ∈ S, j ∈ G.members ρ) {i : Party G} (hi : i ∈ S) (hi0 : i.val = 0)
    (hf : G.f ρ + 1 ≤ #(S.toFinset.filter fun j => j.val ≠ 0)) : FairFit G ρ {i} S (pts G [1]) := by
  refine ⟨fit_honest (fun j hj h => (mem_sdiff.1 hj).2 (mem_singleton.2 (Fin.ext (h.trans hi0.symm)))) _, ?_⟩
  cases hc : fit G.point S.toFinset (G.f ρ) (pts G [1]) with
  | none => rfl
  | some c =>
    have h1 := fit_place hc 0
    rw [nofit_one hG (T' := S.toFinset.filter fun j => j.val ≠ 0) (fun j hj => hS j (List.mem_toFinset.1 (mem_filter.1 hj).1))
      (List.mem_toFinset.2 hi) hi0 (filter_subset _ _) (fun j hj => (mem_filter.1 hj).2) hf] at h1
    simp at h1

theorem decode_one (hG : G.Ok) {S : List (Party G)} (hS : S.Nodup) (hon : ∀ i ∈ S, i ∈ G.members ρ)
    (hfew : G.f ρ + 3 ≤ S.length) : ∃ c, decode ρ (fun j => pts G [1] j 0) S = some c ∧ ∀ e, curve (G.f ρ) c e = 0 := by
  have hL : #(univ.filter fun j : Party G => j.val = 0) ≤ 1 :=
    card_le_one.2 fun a ha b hb => Fin.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have hLS := card_le_card (inter_subset_left : (univ.filter fun j : Party G => j.val = 0) ∩ S.toFinset ⊆ _)
  obtain ⟨c, hc, hcA⟩ := decode_honest (ρ := ρ) hG (L := univ.filter fun j : Party G => j.val = 0) (v := fun j => pts G [1] j 0) (A := 0) hS hon
    (fun j _ hj => by simp only [mem_filter, mem_univ, true_and] at hj; simp [pts_one, hj, curve_zero]) (by omega)
  exact ⟨c, hc, fun e => by rw [curve_congr hcA e, curve_zero]⟩
theorem off_one {S : List (Party G)} {c : ℕ → Twin} (hc : ∀ e, curve (G.f ρ) c e = 0) :
    off ρ (fun j => pts G [1] j 0) c S = S.filter fun j => decide (j.val = 0) := by
  unfold off
  refine List.filter_congr fun j _ => ?_
  rw [hc]
  by_cases h : j.val = 0 <;> simp [pts_one, h]

theorem decode_none_of {v : Party G → Twin} {S : List (Party G)} (h0 : (S.length - G.f ρ - 1) / 2 = 0)
    (hv : fit G.point S.toFinset (G.f ρ) v = none) : decode ρ v S = none := by
  unfold decode
  rw [dif_neg]
  rintro ⟨-, c, hc⟩
  rw [h0] at hc
  exact off_ne_nil hv c (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hc))
theorem judge_go (p : Selector G) (S : List (Party G)) (x : Party G → Vals) (n : ℕ) (named : List (Party G))
    (hX : p.matched = []) {v : Party G → Twin} (hm : misfitValue ρ x (S.filter (· ∉ named)) = some v) :
    blameByDecoding ρ p S x (n + 1) named = match decode ρ v (S.filter (· ∉ named)) with
      | some c => if ((S.filter (· ∉ named)).length - (off ρ v c (S.filter (· ∉ named))).length : ℤ) <
          2 * G.f ρ + 1 - named.length then (named, some v) else blameByDecoding ρ p S x n (named ++ off ρ v c (S.filter (· ∉ named)))
      | none => (named, some v) := by
  rw [blameByDecoding]
  simp only [hm, Option.elim, hX, List.filter_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, decide_true,
    List.filter_true, List.length_nil, Nat.cast_zero, sub_zero]
  rfl
theorem judge_stop (p : Selector G) (S : List (Party G)) (x : Party G → Vals) (n : ℕ) (named : List (Party G))
    (hm : misfitValue ρ x (S.filter (· ∉ named)) = none) : blameByDecoding ρ p S x (n + 1) named = (named, none) := by
  rw [blameByDecoding]; simp only [hm, Option.elim]

theorem note_named {q : Selector G} (hb : Bare q) {S : List (Party G)} {x : Party G → Vals} {l : List (Party G)}
    (hj : blameByDecoding ρ q S x (S.length + 1) [] = (l, none)) : (Selector.note ρ q S (misfitOnly x)).blamed = l := by
  rcases q with ⟨named, queue, suspects, pairs, matched, wide, stuck, failed⟩
  simp only [Bare] at hb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb
  simp [Selector.note, misfitOnly, hj]
theorem note_wide {q : Selector G} (hb : Bare q) {S : List (Party G)} {x : Party G → Vals} {v : Party G → Twin}
    (hj : blameByDecoding ρ q S x (S.length + 1) [] = ([], some v)) (hd : decode ρ v S = none) :
    let r := Selector.note ρ q S (misfitOnly x)
    r.blamed = [] ∧ r.disputes = [] ∧ r.queue = [] ∧ r.suspects = [] ∧ r.wide = true ∧ r.stuck = false := by
  rcases q with ⟨named, queue, suspects, pairs, matched, wide, stuck, failed⟩
  simp only [Bare] at hb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb
  simp [Selector.note, misfitOnly, hj, hd]
theorem note_suspects {q : Selector G} (hb : Bare q) {S : List (Party G)} {x : Party G → Vals} {v : Party G → Twin}
    {c : ℕ → Twin} (hj : blameByDecoding ρ q S x (S.length + 1) [] = ([], some v)) (hd : decode ρ v S = some c) :
    (Selector.note ρ q S (misfitOnly x)).suspects = off ρ v c S ∧ (Selector.note ρ q S (misfitOnly x)).wide = false := by
  rcases q with ⟨named, queue, suspects, pairs, matched, wide, stuck, failed⟩
  simp only [Bare] at hb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb
  simp [Selector.note, misfitOnly, hj, hd]

theorem dataWide : DataWide := by
  have hG : (rost 4 3).Ok := (rosters 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hon : ∀ j : Party (rost 4 3), j ∈ (rost 4 3).members 0 := fun j => by rw [rost_on]; simp
  have hf : (rost 4 3).f 0 = 1 := rfl
  have hmis : fit (rost 4 3).point ([0, 1, 2] : List (Party (rost 4 3))).toFinset ((rost 4 3).f 0)
      (fun j => pts _ [1] j 0) = none :=
    nofit_one hG (T' := {1, 2}) (fun j _ => hon j) (i := 0) (by simp) rfl (by decide) (by decide) (by rw [hf]; decide)
  have hdec : decode 0 (fun j => pts (rost 4 3) [1] j 0) [0, 1, 2] = none := decode_none_of (by rw [hf]; rfl) hmis
  have hs : ([0, 1, 2] : List (Party (rost 4 3))).filter (· ∉ []) = [0, 1, 2] := by simp
  have hj : ∀ q : Selector (rost 4 3), q.matched = [] →
      blameByDecoding 0 q [0, 1, 2] (pts _ [1]) 4 [] = ([], some fun j => pts _ [1] j 0) := by
    intro q hm
    rw [judge_go q _ _ 3 [] hm (by rw [hs]; exact misfit_zero hmis), hs, hdec]
  refine ⟨fairFit_one hG (fun j _ => hon j) (i := 0) (by simp) rfl (by rw [hf]; decide), fun q hb => ?_⟩
  obtain ⟨hn, hq, hs', hp, hm, hw, hst⟩ := hb
  exact ⟨by rw [hj q hm], note_wide ⟨hn, hq, hs', hp, hm, hw, hst⟩ (hj q hm) hdec⟩

theorem dataNamed : DataNamed := by
  have hG : (rost 5 4).Ok := (rosters 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hon : ∀ j : Party (rost 5 4), j ∈ (rost 5 4).members 0 := fun j => by rw [rost_on]; simp
  have hf : (rost 5 4).f 0 = 1 := rfl
  have hmis : fit (rost 5 4).point ([0, 1, 2, 3] : List (Party (rost 5 4))).toFinset ((rost 5 4).f 0)
      (fun j => pts _ [1] j 0) = none :=
    nofit_one hG (T' := {1, 2}) (fun j _ => hon j) (i := 0) (by simp) rfl (by decide) (by decide) (by rw [hf]; decide)
  obtain ⟨c, hdec, hc⟩ := decode_one (ρ := 0) hG (S := ([0, 1, 2, 3] : List (Party (rost 5 4)))) (by decide)
    (fun j _ => hon j) (by rw [hf]; rfl)
  have hoff : off 0 (fun j => pts (rost 5 4) [1] j 0) c [0, 1, 2, 3] = [0] := by rw [off_one hc]; decide
  have hs : ([0, 1, 2, 3] : List (Party (rost 5 4))).filter (· ∉ []) = [0, 1, 2, 3] := by simp
  have hj : ∀ q : Selector (rost 5 4), q.matched = [] → blameByDecoding 0 q [0, 1, 2, 3] (pts _ [1]) 5 [] = ([0], none) := by
    intro q hm
    rw [judge_go q _ _ 4 [] hm (by rw [hs]; exact misfit_zero hmis), hs, hdec]
    dsimp only
    rw [hoff, if_neg (by simp [hf]), judge_stop q _ _ 3 _ (misfit_none (by decide))]
    rfl
  refine ⟨fairFit_one hG (fun j _ => hon j) (i := 0) (by simp) rfl (by rw [hf]; decide), fun q hb => ?_⟩
  exact ⟨hj q hb.2.2.2.2.1, note_named hb (hj q hb.2.2.2.2.1)⟩

theorem dataSuspects : DataSuspects := by
  have hG : (rost 6 5).Ok := (rosters 6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hon : ∀ j : Party (rost 6 5), j ∈ (rost 6 5).members 0 := fun j => by rw [rost_on]; simp
  have hf : (rost 6 5).f 0 = 2 := rfl
  have hmis : fit (rost 6 5).point ([0, 1, 2, 3, 4] : List (Party (rost 6 5))).toFinset ((rost 6 5).f 0)
      (fun j => pts _ [1] j 0) = none :=
    nofit_one hG (T' := {1, 2, 3}) (fun j _ => hon j) (i := 0) (by simp) rfl (by decide) (by decide) (by rw [hf]; decide)
  obtain ⟨c, hdec, hc⟩ := decode_one (ρ := 0) hG (S := ([0, 1, 2, 3, 4] : List (Party (rost 6 5)))) (by decide)
    (fun j _ => hon j) (by rw [hf]; rfl)
  have hoff : off 0 (fun j => pts (rost 6 5) [1] j 0) c [0, 1, 2, 3, 4] = [0] := by rw [off_one hc]; decide
  have hs : ([0, 1, 2, 3, 4] : List (Party (rost 6 5))).filter (· ∉ []) = [0, 1, 2, 3, 4] := by simp
  have hj : ∀ q : Selector (rost 6 5), q.matched = [] →
      blameByDecoding 0 q [0, 1, 2, 3, 4] (pts _ [1]) 6 [] = ([], some fun j => pts _ [1] j 0) := by
    intro q hm
    rw [judge_go q _ _ 5 [] hm (by rw [hs]; exact misfit_zero hmis), hs, hdec]
    dsimp only
    rw [hoff, if_pos (by simp [hf])]
  refine ⟨fairFit_one hG (fun j _ => hon j) (i := 0) (by simp) rfl (by rw [hf]; decide), fun q hb => ?_⟩
  have hn := note_suspects hb (hj q hb.2.2.2.2.1) hdec
  exact ⟨by rw [hj q hb.2.2.2.2.1], by rw [hn.1, hoff], hn.2⟩
end MoulinHelped.Ablation.Judge
