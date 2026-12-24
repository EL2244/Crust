import Refine.Serac.Statement.Coordinator
/-! # Signing and the calls before a request leave the batch in work alone -/
noncomputable section
namespace Refine.Serac.Proof.Joined.Leads
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator)
variable {c : Coordinator} {b : Board}

theorem closeIf_work (x : Option Live) : (b.closeIf x).work = b.work := by cases x <;> rfl
theorem cutIf_work (x : Option Live) : (b.cutIf x).work = b.work := by cases x <;> rfl
theorem closeFlights_work : b.closeFlights.work = b.work := (closeIf_work _).trans (cutIf_work _)
theorem start_work (M m) : (b.start c M m).2.1.work = b.work := by unfold Board.start; split <;> rfl
theorem getD_work {α : Type} {o : Option α} {d : α} (f : α → Board) (h : ∀ a ∈ o, (f a).work = b.work) (hd : (f d).work = b.work) :
    (f (o.getD d)).work = b.work := by
  cases o with
  | none => exact hd
  | some a => exact h a rfl
theorem nameKit_work (x m) : (b.nameKit x m).1.work = b.work := by
  refine getD_work Prod.fst (fun a ha => ?_) rfl
  obtain ⟨i, -, ha⟩ := Option.bind_eq_some_iff.1 ha
  obtain ⟨s, -, ha⟩ := Option.bind_eq_some_iff.1 ha
  obtain ⟨κ, -, rfl⟩ := Option.map_eq_some_iff.1 ha
  rfl
theorem spend_work (y x) : (b.spend y x).1.work = b.work := by
  refine getD_work Prod.fst (fun a ha => ?_) rfl
  obtain ⟨i, -, ha⟩ := Option.bind_eq_some_iff.1 ha
  obtain ⟨h, -, rfl⟩ := Option.map_eq_some_iff.1 ha
  rfl
theorem look_work (M m) : (b.look c M m).1.work = b.work := by
  unfold Board.look; split
  · exact start_work M m
  · rfl
theorem ite_work {α : Type} (f : α → Board) {p : Prop} [Decidable p] {x y : α} {w} (h : (f x).work = w) (h' : (f y).work = w) :
    (f (if p then x else y)).work = w := by split <;> assumption
theorem advance_work (M x) : (b.advance c M x).2.work = b.work := by
  have one : ∀ (b' : Board) x m, (if x.sent = stages c.group.profile then b'.nameKit x m else (b', x, m)).1.work = b'.work :=
    fun b' x m => ite_work Prod.fst (nameKit_work x m) rfl
  have two : ∀ (b' : Board) (x : Live) y, (if x.sent ≤ stages c.group.profile + 1 then b'.spend y x else (b', x)).1.work = b'.work :=
    fun b' x y => ite_work Prod.fst (spend_work y x) rfl
  have three : ∀ (b' : Board) (n : ℕ) m, (if n ≤ stages c.group.profile then b'.look c M m else (b', m)).1.work = b'.work :=
    fun b' n m => ite_work Prod.fst (look_work M m) rfl
  exact (three ..).trans ((two ..).trans (one ..))
theorem opens_work (M) : (b.opens c M).2.work = b.work := by
  unfold Board.opens; split
  · split <;> rfl
  · exact start_work ..
theorem promote_work : b.promote.work = b.work := by unfold Board.promote; split <;> rfl
theorem settle_work : (b.settle c).2.work = b.work := by
  unfold Board.settle; dsimp only; split
  · exact promote_work
  · split <;> exact promote_work
theorem goOn_work : (b.goOn c).2.work = b.work := by
  unfold Board.goOn; split
  · rfl
  rename_i M _
  have one : (({ b with told := [], lastKit := none } : Board).settle c).2.work = b.work := settle_work
  dsimp only
  generalize Board.settle c _ = u at one ⊢
  have two : (if u.1 then u else u.2.settle c).2.work = b.work := ite_work Prod.snd one (settle_work.trans one)
  generalize (if u.1 then u else u.2.settle c) = r at two ⊢
  split
  · exact two
  · cases e : r.2.current with
    | none => exact (opens_work M).trans two
    | some x => exact (advance_work M x).trans two
theorem resume_work : (b.resume c).2.work = b.work := goOn_work.trans (ite_work id closeFlights_work rfl)
theorem begin_work (ctx M) : (b.begin c ctx M).2.work = b.work := by
  unfold Board.begin; dsimp only; split
  · rfl
  · exact goOn_work.trans closeFlights_work
theorem refuse_work (x e) : (b.refuse x e).2.work = b.work := closeIf_work _
theorem takeAhead_work (m) : (b.takeAhead c m).work = b.work := by
  unfold Board.takeAhead; split
  · rfl
  · split <;> rfl
theorem finish_work (x z) : (b.finish c x z).2.work = b.work := by
  unfold Board.finish; dsimp only; split
  · rfl
  · exact goOn_work
theorem release_work (x own) : ∀ s ∈ b.release c x own, s.2.work = b.work := by
  intro s hs
  unfold Board.release at hs
  dsimp only at hs
  split at hs
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hs
    cases y
    · exact refuse_work ..
    · exact finish_work ..
  · obtain rfl := Option.some.inj hs
    split
    · exact refuse_work ..
    · generalize openReply _ _ _ _ _ _ _ = o
      cases o
      · exact refuse_work ..
      · exact goOn_work
theorem mem_ite {α : Type} {p : Prop} {_ : Decidable p} {x y : Option α} {s} (h : s ∈ if p then x else y) : s ∈ x ∨ s ∈ y := by
  split at h
  exacts [.inl h, .inr h]
theorem round_work (m) : ∀ s ∈ b.round c m, s.2.work = b.work := by
  intro s hs
  unfold Board.round at hs
  split at hs
  · cases hs
    exact ite_work Prod.snd rfl (ite_work Prod.snd goOn_work closeFlights_work)
  dsimp only at hs
  rcases mem_ite hs with hs | hs
  · cases hs; exact refuse_work ..
  rcases mem_ite hs with hs | hs
  · exact (release_work _ _ s hs :)
  · obtain rfl := Option.some.inj hs
    generalize Live.add _ _ _ _ = o
    split
    · exact goOn_work.trans (ite_work id (takeAhead_work _) (takeAhead_work _))
    · exact refuse_work ..
theorem lacks_work (a n) : (b.lacks c a n).2.work = b.work := ite_work id closeFlights_work rfl
theorem locked_work (want n) : (b.locked c want n).work = b.work := ite_work id rfl rfl
theorem hold_work (key void x) : (Board.hold key void b x).work = b.work := by
  unfold Board.hold; dsimp only
  generalize placeOf _ _ = o
  cases o
  · exact ite_work id rfl rfl
  · exact ite_work id (ite_work id rfl rfl) (ite_work id rfl rfl)
theorem foldl_work {α : Type} (f : Board → α → Board) (h : ∀ b a, (f b a).work = b.work) (l : List α) (b : Board) : (l.foldl f b).work = b.work := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (h b a)
theorem pass_work (w sums seen) : (b.pass w sums seen).work = none := by
  unfold Board.pass; dsimp only; split
  · exact foldl_work _ (fun _ _ => foldl_work _ (fun _ _ => hold_work ..) _ _) _ _
  · rfl
  · rfl

end Refine.Serac.Proof.Joined.Leads
