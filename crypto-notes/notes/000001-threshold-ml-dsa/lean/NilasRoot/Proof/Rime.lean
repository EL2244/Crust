import NilasRoot.Statement.Rime
import NilasRoot.Proof.Families
import NilasRoot.Proof.Quantum
/-! # Rime's game as a root -/
noncomputable section
namespace NilasRoot
open Classical Function Common Rime Rime.Model
variable {ρ : Row} {W : Rime.World ρ.n}

/-- The answer of Rime's game, as the answer to the split call. -/
def rimeReply : (y : (sharedH.sum (rimeHash (ρ := ρ) (W := W)).rest).Z ⊕ Model.Move ρ W) →
    Two (Ora.Ans (T := signer ρ W)) Model.Move.Reply (rimeCall y) → Two (sharedH.sum (rimeHash (ρ := ρ) (W := W)).rest).V Model.Move.Reply y
  | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
theorem lazy_bool {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) (T) :
    lazy ν p T true = lazy ν ((· = true) <$> p) T True := by
  rw [lazy_map, PMF.map_apply, tsum_bool]; simp
/-- A process binds a session only when it answers a Reveal request on that message. -/
theorem session_binds (g a) (y : Masked.Req ρ W) (s) : Leaves (fun r => ∀ S con msg, .bind S con msg ∈ r.2.2 →
    r.1.isSome ∧ ∃ hd S' cms sum ctx M, y = .reveal hd S' cms sum ctx M ∧ format ctx M = msg) (session g a y s) := by
  cases y with
  | offer => exact leaves_bind (leaves_true _) fun _ _ _ _ _ h => by simp at h
  | commit hd salt =>
    refine leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_ite (leaves_bind (leaves_true _) fun _ _ => ?_) ?_) ?_ <;>
      exact fun _ _ _ h => by simp at h
  | reveal hd S cms sum ctx M =>
    unfold session; dsimp only; split
    · refine leaves_ite (leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ _ _ _ h => ?_) ?_) ?_
      · exact ⟨rfl, _, _, _, _, _, _, rfl, by simp_all⟩
      all_goals exact fun _ _ _ h => by simp at h
    · exact fun _ _ _ h => by simp at h
  | sign hd sd =>
    unfold session; dsimp only; split
    · refine leaves_bind (leaves_true _) fun _ _ => leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_ite
        (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_) ?_) ?_ <;>
        exact fun _ _ _ h => by simp at h
    · exact fun _ _ _ h => by simp at h
/-- Each bound session has a request that its process took. -/
def Bound (s : Model.State ρ W × List (Model.Move ρ W)) : Prop := ∀ gid j S con msg, (gid, j, .bind S con msg) ∈ s.1.log →
  ∃ n hd S' cms sum ctx M, .request n (.reveal hd S' cms sum ctx M) ∈ s.2 ∧ format ctx M = msg ∧ ∃ p ∈ s.1.processes[n]?, p.1.gid = gid
theorem step_bound (x k least y s) (n : Bound s) : Leaves (fun r => Bound r.2) ((Root.rime (W := W) x k least).logged.answer y s) := by
  rcases y with z | y
  · exact fun _ => n
  refine leaves_map ?_
  cases y with
  | name p => show Bound (ite _ _ _, s.2); split_ifs <;> exact n
  | start j =>
    show Leaves (fun r => Bound (r.2, s.2)) (Model.answer x (.start j) s.1)
    cases h : s.1.description <;> simp only [Model.answer, h]
    exacts [n, leaves_ite (leaves_bind (leaves_true _) fun _ _ => n) n]
  | deliver m r =>
    show Leaves (fun r => Bound (r.2, s.2)) (Model.answer x (.deliver m r) s.1)
    cases h : s.1.description <;> rcases h' : s.1.runs[m]? with _ | ⟨j, _ | a⟩ <;> simp only [Model.answer, h, h']
    iterate 5 exact n
    exact leaves_bind (leaves_true _) fun _ _ => n
  | recover j r =>
    show Leaves (fun r => Bound (r.2, s.2)) (Model.answer x (.recover j r) s.1)
    cases h : s.1.description <;> simp only [Model.answer, h]
    · exact n
    refine leaves_ite (leaves_bind (leaves_true _) fun _ _ gid j S con msg h => ?_) n
    obtain ⟨m, hd, S', cms, sum, ctx, M, a, b, p, hp, e⟩ := n gid j S con msg h
    exact ⟨m, hd, S', cms, sum, ctx, M, a, b, p, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1).trans hp, e⟩
  | ack j gid => exact leaves_ite (fun _ => leaves_all _ fun _ => n) n
  | request m y =>
    show Leaves (fun r : Option y.Rep × _ => Bound (r.2, if r.1.isSome then .request m y :: s.2 else s.2))
      (Model.answer x (.request m y) s.1)
    rcases e : s.1.processes[m]? with _ | ⟨g, a⟩ <;> simp only [Model.answer, e]
    · exact n
    refine leaves_map (Nilas.Plan.leaves_imp (leaves_via (session_binds ..) _) fun r h gid j S con msg i => ?_)
    rcases List.mem_append.1 i with i | i
    · obtain ⟨t, ht, e'⟩ := List.mem_map.1 i
      obtain ⟨rfl, -, rfl⟩ : g.gid = gid ∧ a.i = j ∧ t = .bind S con msg := by simpa using e'
      obtain ⟨ok, hd, S', cms, sum, ctx, M, rfl, b⟩ := h _ _ _ ht
      exact ⟨m, hd, S', cms, sum, ctx, M, by simp [ok], b, _, e, rfl⟩
    · obtain ⟨m', hd, S', cms, sum, ctx, M, a, b⟩ := n gid j S con msg i
      refine ⟨m', hd, S', cms, sum, ctx, M, ?_, b⟩
      dsimp only; split_ifs
      exacts [List.mem_cons_of_mem _ a, a]
theorem chance_typed (x k least) (A : (Root.rime (W := W) x k least).Adversary (Model.Output ρ W)) :
    chance x (typed _) k least true A = (lazy (rimeOracles ρ W).ν (setup >>= fun y =>
      (A y.1).serve (Root.rime x k least).answer y.2 >>= fun r => final k least true (r.1, 0) r.2) (fun _ => none) true).toReal := by
  have h : host x (typed _) = (Root.rime (W := W) x k least).answer :=
    funext fun | .inl _ => rfl | .inr y => funext fun s => via_call (Model.answer x y s)
  refine (Hop.chance_on ..).trans (congrArg (fun p : X (signer ρ W) Bool => (lazy Ora.law p (fun _ => none) true).toReal)
    (congrArg₂ Bind.bind (via_call setup) (funext fun y => ?_)))
  rw [h]
  exact ((congrArg (· >>= _) (serve_map (Root.rime x k least).answer (·, 0) (A y.1) y.2)).trans (bind_map_left ..)).trans
    (congrArg _ (funext fun r => via_call (final k least true (r.1, 0) r.2)))
theorem rime_le (x k least) (B) :
    (Root.rime (W := W) x k least).forge B ≤ chance x (typed _) k least true (asRime B) := by
  rw [chance_typed, Root.forge, Challenger.adv, pr_lazy, lazy_bool, ← win_lazy]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Ladder.win_le_one ..)) ?_
  show Ladder.win _ ((_ <$> setup) >>= _) _ ≤ _
  rw [_root_.map_bind, bind_map_left]
  refine Ladder.win_bind_mono _ _ _ fun a ha => ?_
  rw [asRime, serve_map, bind_map_left, _root_.map_bind,
    serve_image (h := (Root.rime (W := W) x k least).logged.answer) Prod.fst _ _ (a.1.2, []), bind_map_left]
  swap
  · rintro (z | y) s
    · rfl
    · exact (id_map _).symm.trans (Functor.map_map (x := Model.answer x y s.1)
        (fun r => (r.1, r.2, if (Root.rime (W := W) x k least).took y r.1 then y :: s.2 else s.2)) fun r => (r.1, r.2.1)).symm
  refine Ladder.win_bind_mono _ _ _ fun r hr => ?_
  have start : a.1.2.log = [] := leaves_support (P := fun y : Keys ρ W × Model.State ρ W => y.2.log = []) (p := setup)
    (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl) _ _ a ha
  have n : Bound r.1.2 := serve_keeps _ _ (fun s _ => Bound s) (fun y s U n => leaves_support (step_bound x k least y s n) _ U) _ _ _
    (fun _ _ _ _ _ h => by simp [start] at h) r hr
  show Ladder.win _ (Option.elim _ _ _ >>= _) _ ≤ Ladder.win _ (_ <$> final ..) _
  rw [final]
  dsimp only
  cases r.1.2.1.description with
  | none => exact win_le_pure _ (p := pure _) (fun h => h.1.elim) _ _ |>.trans (by rfl)
  | some p =>
    simp only [Option.elim_some, _root_.map_bind, LawfulMonad.bind_assoc]
    refine Ladder.win_bind_mono _ _ _ ?_
    rintro ⟨_ | g, U⟩ -
    · exact win_le_pure _ (p := pure _) (fun h => h.1.elim) _ _
    simp only [Option.elim_some, _root_.map_bind, LawfulMonad.bind_assoc]
    refine Ladder.win_bind_mono _ _ _ fun v _ => win_le_pure _ (p := pure _) ?_ _ _
    rintro ⟨⟨e₁, e₂, l, i, w⟩, no⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 i
    refine decide_eq_true ⟨l, ⟨y, hy, fun j S con h => no ?_⟩, w, Nat.zero_le _⟩
    obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    obtain ⟨gid, t⟩ := t
    obtain ⟨ht, eg⟩ := List.mem_filter.1 ht
    subst e
    obtain ⟨m, hd, S', cms, sum, ctx, M, a, b, q, hq, e⟩ := n _ _ _ _ _ ht
    exact ⟨m, _, List.mem_filter.2 ⟨a, @decide_eq_true _ (_) (by rw [e₂, ← b])⟩, q, hq, e.trans ((of_decide_eq_true eg).trans e₁)⟩
theorem joined_rime {x k least} (B : ((Root.rime (W := W) x k least).over rimeHash).logged.Adversary (Unit × Bytes × Model.Output ρ W × Rime.Dig)) :
    asRime (Root.joined rimeHash (Root.rime (W := W) x k least) B) =
      fun i => (·.2.2.1) <$> (B i).via fun y => rimeReply y <$> call (rimeCall y) :=
  funext fun i => congrArg (fun g => _ <$> (B i).via g) (funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
theorem underRime : UnderRime := by
  intro ρ W x k least B B'
  have e := joined_rime (W := W) (x := x) (k := k) (least := least) B
  have mark : ∀ y, (rimeCall (ρ := ρ) (W := W) y).isLeft = y.isLeft := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl
  refine ⟨(splits _ _ rimeHash _ _).1.trans_le (rime_le x k least _), fun all c n h i => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · show NilasRoot.Within all c (asRime _ i) n
    rw [e]
    refine within_iff.2 (((within_iff.1 (h i)).via (c' := c) fun y => ?_).map fun _ h => h)
    rcases y with (y | y) | y <;> exact ⟨le_rfl, fun _ => trivial⟩
  · show v.Bounds Sum.isLeft (asRime _)
    rw [e]; exact (bounds_renamed rimeCall rimeReply _ mark B).1 v hv
  · show v.Bounds Sum.isLeft (asRime _)
    rw [e]; exact (bounds_renamed rimeCall rimeReply _ mark B).2 v hv
end NilasRoot
