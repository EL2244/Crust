import NilasRoot.Proof.Rime
import Rime.Main
/-! # The root under Rime can be won

A weak win in Rime's game is a forgery against the root at the right identifier. So at the rows where toy primitives let an
adversary win by luck, the left side of the bounds under Rime is above 0. -/
noncomputable section
namespace NilasRoot.RimeWon
open Classical Function Common Rime Rime.Model NilasRoot
variable {ρ : Row} {W : Rime.World ρ.n}
theorem win_sum {Q σ α ι : Type} {R : Q → Type} [Fintype ι] (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) {f : α → Prog Q R Prop}
    {f' : ι → α → Prog Q R Prop} (s : σ) (e : ∀ r ∈ (lawWith h p s).support, Ladder.win h (f r.1) r.2 ≤ ∑ i, Ladder.win h (f' i r.1) r.2) :
    Ladder.win h (p >>= f) s ≤ ∑ i, Ladder.win h (p >>= f' i) s := by
  simp only [Ladder.win_bind]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← Finset.mul_sum]
  by_cases hr : r ∈ (lawWith h p s).support
  · gcongr; exact e r hr
  · rw [PMF.mem_support_iff, not_not] at hr; simp [hr]
theorem le_total_sum {ι : Type} [Fintype ι] (f : ι → ENNReal) (i : ι) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
theorem session_back (g a) (y : Masked.Req ρ W) (s) : Leaves (fun r => r.1.isSome → ∀ hd S cms sum ctx M,
    y = .reveal hd S cms sum ctx M → ∃ con, .bind S con (format ctx M) ∈ r.2.2) (session g a y s) := by
  cases y with
  | reveal hd S cms sum ctx M =>
    unfold session; dsimp only; split
    · refine leaves_ite (leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun con _ _ _ _ _ _ _ _ e => ?_) ?_) ?_
      · cases e; exact ⟨con, by simp⟩
      all_goals exact fun h => by simp at h
    · exact fun h => by simp at h
  | _ => exact Nilas.Plan.leaves_imp (leaves_true _) fun _ _ _ _ _ _ _ _ _ e => by cases e
def Back (s : Model.State ρ W × List (Model.Move ρ W)) : Prop := ∀ n hd S cms sum ctx M,
  .request n (.reveal hd S cms sum ctx M) ∈ s.2 → ∃ p ∈ s.1.processes[n]?, ∃ j con, (p.1.gid, j, .bind S con (format ctx M)) ∈ s.1.log
theorem step_back (x k least y s) (n : Back s) : Leaves (fun r => Back r.2) ((Root.rime (W := W) x k least).logged.answer y s) := by
  rcases y with z | y
  · exact fun _ => n
  refine leaves_map ?_
  cases y with
  | name p => show Back (ite _ _ _, s.2); split_ifs <;> exact n
  | start j =>
    show Leaves (fun r => Back (r.2, s.2)) (Model.answer x (.start j) s.1)
    cases h : s.1.description <;> simp only [Model.answer, h]
    exacts [n, leaves_ite (leaves_bind (leaves_true _) fun _ _ => n) n]
  | deliver m r =>
    show Leaves (fun r => Back (r.2, s.2)) (Model.answer x (.deliver m r) s.1)
    cases h : s.1.description <;> rcases h' : s.1.runs[m]? with _ | ⟨j, _ | a⟩ <;> simp only [Model.answer, h, h']
    iterate 5 exact n
    exact leaves_bind (leaves_true _) fun _ _ => n
  | recover j r =>
    show Leaves (fun r => Back (r.2, s.2)) (Model.answer x (.recover j r) s.1)
    cases h : s.1.description <;> simp only [Model.answer, h]
    · exact n
    refine leaves_ite (leaves_bind (leaves_true _) fun _ _ m hd S cms sum ctx M h => ?_) n
    obtain ⟨p, hp, e⟩ := n m hd S cms sum ctx M h
    exact ⟨p, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1).trans hp, e⟩
  | ack j gid => exact leaves_ite (fun _ => leaves_all _ fun _ => n) n
  | request m y =>
    show Leaves (fun r : Option y.Rep × _ => Back (r.2, if r.1.isSome then .request m y :: s.2 else s.2))
      (Model.answer x (.request m y) s.1)
    rcases e : s.1.processes[m]? with _ | ⟨g, a⟩ <;> simp only [Model.answer, e]
    · exact n
    refine leaves_map (Nilas.Plan.leaves_imp (leaves_via (session_back ..) _) fun r h m' hd S cms sum ctx M i => ?_)
    have old (i : Model.Move.request m' (.reveal hd S cms sum ctx M) ∈ s.2) : ∃ p ∈ s.1.processes[m']?, ∃ j con,
        (p.1.gid, j, Note.bind S con (format ctx M)) ∈ r.2.2.map (g.gid, a.i, ·) ++ s.1.log := by
      obtain ⟨p, hp, j, con, b⟩ := n m' hd S cms sum ctx M i
      exact ⟨p, hp, j, con, List.mem_append_right _ b⟩
    dsimp only at i
    split_ifs at i with c
    · rcases List.mem_cons.1 i with i | i
      · cases i
        obtain ⟨con, b⟩ := h c _ _ _ _ _ _ rfl
        exact ⟨_, e, a.i, con, List.mem_append_left _ (List.mem_map.2 ⟨_, b, rfl⟩)⟩
      · exact old i
    · exact old i
def naming (x k least) (A : (Root.rime (W := W) x k least).Adversary (Model.Output ρ W)) (d : Rime.Dig) :
    (Root.rime (W := W) x k least).logged.Adversary (Unit × Bytes × Model.Output ρ W × Rime.Dig) :=
  fun i => (fun f => ((), format f.ctx f.msg, f, d)) <$> A i
/-- The converse of rime_le: a weak win in Rime's game is a forgery against the root, at the right identifier. -/
theorem rime_ge (x k least) (A : (Root.rime (W := W) x k least).Adversary (Model.Output ρ W)) :
    chance x (typed _) k least true A ≤ ∑ d : Rime.Dig, (Root.rime (W := W) x k least).forge (naming x k least A d) := by
  rw [chance_typed, lazy_bool, ← win_lazy]
  simp only [Root.forge, Challenger.adv, pr_lazy]
  rw [← ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (Ladder.win_le_one ..)]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (Ladder.win_le_one ..)) ?_
  show _ ≤ ∑ d, Ladder.win _ ((_ <$> setup) >>= _) _
  simp only [_root_.map_bind, bind_map_left]
  refine win_sum _ _ _ fun a ha => ?_
  simp only [naming, serve_map, bind_map_left]
  rw [serve_image (h := (Root.rime (W := W) x k least).logged.answer) Prod.fst _ _ (a.1.2, []), bind_map_left]
  swap
  · rintro (z | y) s
    · rfl
    · exact (id_map _).symm.trans (Functor.map_map (x := Model.answer x y s.1)
        (fun r => (r.1, r.2, if (Root.rime (W := W) x k least).took y r.1 then y :: s.2 else s.2)) fun r => (r.1, r.2.1)).symm
  refine win_sum _ _ _ fun r hr => ?_
  have n : Back r.1.2 := serve_keeps _ _ (fun s _ => Back s) (fun y s U n => leaves_support (step_back x k least y s n) _ U) _ _ _
    (fun _ _ _ _ _ _ _ h => by simp at h) r hr
  show Ladder.win _ (_ <$> final ..) _ ≤ ∑ d, Ladder.win _ (Option.elim _ _ _ >>= _) _
  rw [final]
  dsimp only
  cases r.1.2.1.description with
  | none => exact (Ladder.win_eq_zero _ (leaves_support (P := Not) (p := pure _) (by simp [Leaves, pure]) _ _)).trans_le zero_le
  | some p =>
    simp only [Option.elim_some, _root_.map_bind, LawfulMonad.bind_assoc]
    refine win_sum _ _ _ ?_
    rintro ⟨_ | g, U⟩ -
    · exact (Ladder.win_eq_zero _ (leaves_support (P := Not) (p := pure _) (by simp [Leaves, pure]) _ _)).trans_le zero_le
    refine le_trans ?_ (le_total_sum _ g.gid)
    simp only [Option.elim_some, _root_.map_bind, LawfulMonad.bind_assoc]
    refine Ladder.win_bind_mono _ _ _ fun v _ => win_le_pure _ (p := pure _) ?_ _ _
    intro h
    obtain ⟨l, ⟨y, hy, no⟩, w, -⟩ := of_decide_eq_true h
    refine ⟨⟨trivial, trivial, l, Option.isSome_iff_exists.2 ⟨y, hy⟩, w⟩, ?_⟩
    rintro ⟨m, y', hm, q, hq, e⟩
    obtain ⟨hm, nm⟩ := List.mem_filter.1 hm
    have nm := @of_decide_eq_true _ (_) nm
    cases y' with
    | reveal hd S cms sum ctx M =>
      obtain ⟨q', hq', j, con, b⟩ := n m hd S cms sum ctx M hm
      obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
      have f : format ctx M = format r.1.1.ctx r.1.1.msg := by simpa using nm
      exact no j S con (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨b, decide_eq_true e⟩, by rw [f]⟩)
    | _ => simp at nm
/-- The same adversary on the split oracles. -/
def splitUp {α : Type} (x k least) (B : (Root.rime (W := W) x k least).logged.Adversary α) :
    ((Root.rime (W := W) x k least).over rimeHash).logged.Adversary α := fun i => (B i).via fun
  | .inl (.f y) => call (R := Two (sharedH.sum (rimeHash (ρ := ρ) (W := W)).rest).V Model.Move.Reply) (.inl (.inl y))
  | .inl (.h y) => call (R := Two (sharedH.sum (rimeHash (ρ := ρ) (W := W)).rest).V Model.Move.Reply) (.inl (.inr ⟨.h y, by rintro ⟨_, e⟩; cases e⟩))
  | .inl (.a y) => call (R := Two (sharedH.sum (rimeHash (ρ := ρ) (W := W)).rest).V Model.Move.Reply) (.inl (.inr ⟨.a y, by rintro ⟨_, e⟩; cases e⟩))
  | .inl (.s y) => call (R := Two (sharedH.sum (rimeHash (ρ := ρ) (W := W)).rest).V Model.Move.Reply) (.inl (.inr ⟨.s y, by rintro ⟨_, e⟩; cases e⟩))
  | .inr y => call (R := Two (sharedH.sum (rimeHash (ρ := ρ) (W := W)).rest).V Model.Move.Reply) (.inr y)
theorem joined_splitUp {α : Type} (x k least) (B : (Root.rime (W := W) x k least).logged.Adversary α) :
    Root.joined rimeHash (Root.rime (W := W) x k least) (splitUp x k least B) = B := by
  funext i
  unfold Root.joined splitUp
  rw [via_via]
  refine Eq.trans (congrArg (fun g => Prog.via g (B i)) (funext fun y => ?_)) (via_call (B i))
  rcases y with (y | y | y | y) | y <;> rfl
/-- Control: at each live row and corrupt set, some world meets `Rime.Bound.Fit` and the counts, and the root is forged there with a chance above 0. -/
theorem root_can_be_won : ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), C.card < ρ.t → h ∉ C →
    ∃ W : Rime.World ρ.n, W.C = C ∧ (∃ C' ld, Rime.Bound.Fit (G := setting ρ W) C' ld) ∧ (Witness.counts ρ).Under W ∧
      ∀ x, ∃ B, 0 < ((Root.rime (W := W) x (Witness.counts ρ) False).over rimeHash).forge B := by
  intro ρ hρ C h few hh
  obtain ⟨W, e, -, -, -, fit, u, -, faces, -⟩ := Witness.capped_wins ρ hρ C h few hh
  refine ⟨W, e, fit, u, fun x => ?_⟩
  obtain ⟨A, -, -, -, pos⟩ := (faces x).2 False true
  by_contra none
  refine absurd (pos.trans_le (rime_ge x _ False A)) (not_lt.2 (Finset.sum_nonpos fun d _ => ?_))
  refine not_lt.1 fun p => none ⟨splitUp x _ False (naming x _ False A d), ?_⟩
  rwa [(splits _ _ rimeHash _ _).1, joined_splitUp]
end NilasRoot.RimeWon
