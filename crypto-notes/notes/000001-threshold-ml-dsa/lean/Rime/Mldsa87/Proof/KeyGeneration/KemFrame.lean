import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Mldsa87.Proof.KeyGeneration.Box
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type}
def Gives (P : α → Prop) (p : Act T α) : Prop := Leaves (fun o => ∀ a ∈ o, P a) p.run
theorem Gives.bind {P : β → Prop} {S : α → Prop} {p : Act T α} {k : α → Act T β} (h : Gives S p) (h' : ∀ a, S a → Gives P (k a)) :
    Gives P (p >>= k) := leaves_bind (p := p.run) h fun | none, _ => fun _ c => nomatch c | some a, u => h' a (u a rfl)
theorem Gives.any {P : β → Prop} {p : Act T α} {k : α → Act T β} (h' : ∀ a, Gives P (k a)) : Gives P (p >>= k) :=
  leaves_bind (p := p.run) (leaves_true _) fun | none, _ => fun _ c => nomatch c | some a, _ => h' a
theorem Gives.pure {P : α → Prop} {a : α} (h : P a) : Gives P (Pure.pure a : Act T α) := fun _ c => Option.some.inj c ▸ h
theorem Gives.fail {P : α → Prop} : Gives P (failure : Act T α) := fun _ c => nomatch c
theorem Gives.map {P : β → Prop} {p : Act T α} {k : α → β} (h : ∀ a, P (k a)) : Gives P (k <$> p) := by
  rw [map_eq_pure_bind]; exact .any fun a => .pure (h a)
theorem Gives.must {P : β → Prop} {c : Prop} {k : Unit → Act T β} (h : c → Gives P (k ())) : Gives P (Keygen.must c >>= k) := by
  unfold Keygen.must; split_ifs with e
  · exact h e
  · exact .fail
theorem Gives.got {P : β → Prop} {o : Option α} {k : α → Act T β} (h : ∀ a, o = some a → Gives P (k a)) : Gives P (Keygen.got o >>= k) := by
  cases o
  · exact .fail
  · exact h _ rfl
theorem Gives.ite {P : α → Prop} {c : Prop} [Decidable c] {p q : Act T α} (h : c → Gives P p) (h' : ¬ c → Gives P q) :
    Gives P (if c then p else q) := by split_ifs with e; exacts [h e, h' e]
theorem Gives.mono {P S : α → Prop} {p : Act T α} (h : Gives S p) (u : ∀ a, S a → P a) : Gives P p := by
  have := h.bind fun a c => Gives.pure (T := T) (u a c); rwa [bind_pure] at this
structure Keep (s s' : Box' T) : Prop where
  (sent : s'.sent = s.sent) (taken : s'.taken = s.taken) (star : s'.star = s.star) (piece : s'.piece = s.piece)
  (shown : s'.shown = s.shown) (lost : s'.lost = s.lost) (past : s.past ⊆ s'.past)
  (made : ∀ m, (s'.made m).isSome → (s.made m).isSome ∨ m < G.W.qRun)
theorem Keep.easy {s s' : Box' T} (a : s'.sent = s.sent := by rfl) (b : s'.taken = s.taken := by rfl) (c : s'.star = s.star := by rfl)
    (d : s'.piece = s.piece := by rfl) (e : s'.shown = s.shown := by rfl) (f : s'.lost = s.lost := by rfl)
    (g : s.past ⊆ s'.past := by first | exact fun _ => id | exact List.subset_cons_self ..) (h : s'.made = s.made := by rfl) : Keep s s' :=
  ⟨a, b, c, d, e, f, g, fun _ u => .inl (h ▸ u)⟩
variable (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
def Moves : Op T → Box' T → Prop
  | .send a j .., s' => Keep s { s' with sent := s.sent } ∧ s.sent a j = none ∧ ∃ y, s'.sent = update s.sent a (update (s.sent a) j (some y))
  | .take j .., s' => Keep s { s' with taken := s.taken } ∧ s'.taken = j :: s.taken
  | .star ms, s' => s' = { s with star := some ms } ∧ s.star = none ∧ ∀ a, Honest a → ms a ∉ s.past ∧ (s.made (ms a)).map (·.1) = some a
  | .deal m _, s' => Keep s { s' with shown := s.shown } ∧ (s'.shown = s.shown ∨ ∃ k, s'.shown = s.shown ++ [(m, k)] ∧
      m ∉ s.shown.map (·.1) ∧ m ∈ s'.past ∧ (3 ≤ lv → (s.made m).isSome) ∧ ∀ ms ∈ s.star, Honest ld → ms ld ≠ m)
  | .tries, s' => s.piece = none ∧ ∃ r, s' = { s with piece := some r }
  | _, s' => Keep s s'
theorem moves_make (m i pid mine) : Gives (fun r => Keep s r.2) (act C' ld lv s (.make m i pid mine)) :=
  .must fun c => .any fun _ => .any fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id, fun m' e => by
    by_cases q : m' = m
    · exact .inr (q ▸ c.2.1)
    · exact .inl (by simpa [update_of_ne q] using e)⟩
theorem moves_deal (m x) : Gives (fun r => Moves ld lv s (.deal m x) r.2) (act C' ld lv s (.deal m x)) := by
  refine .must fun c => ?_
  by_cases l : Late C' x <;> simp only [l, ↓reduceIte] <;> refine .ite (fun e => ?_) fun _ => .map fun _ => ⟨Keep.easy, .inl rfl⟩
  · have d : Gives (fun _ => 3 ≤ lv → (s.made m).isSome) (dealOf lv { s with past := m :: s.past } m (.seed C')) :=
      .ite (fun _ => by
        change Gives _ ((_ <$> _) >>= _)
        rw [bind_map_left]; exact .got fun a q => .mono (S := fun _ => True) (leaves_bind (leaves_true _) fun _ _ _ _ => trivial)
          fun _ _ _ => by rw [show s.made m = some a from q]; rfl) fun n => .any fun _ => .any fun _ =>
          .mono (S := fun _ => True) (leaves_bind (leaves_true _) fun _ _ _ _ => trivial) fun _ _ q => (n q).elim
    change Gives _ ((_ <$> _) >>= _)
    rw [bind_map_left]
    exact d.bind fun k q => .map fun _ => ⟨Keep.easy, .inr ⟨k, rfl, e.2, List.mem_cons_self, q, fun ms w h n => (c.2 ms w ld h n l).1 rfl⟩⟩
  · exact (l (by rw [e.1]; rfl)).elim
theorem moves_send (a j W y) : Gives (fun r => Moves ld lv s (.send a j W y) r.2) (act C' ld lv s (.send a j W y)) := by
  refine .any fun _ => .any fun _ => .any fun _ => .must fun c => ?_
  repeat' first
    | exact Gives.pure ⟨Keep.easy, c.2.1, _, rfl⟩ | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
theorem moves_close (i gid k x) : Gives (fun r => Keep s r.2) (act C' ld lv s (.close i gid k x)) := by
  simp only [act]
  repeat' first | exact Gives.pure Keep.easy | exact Gives.fail | exact Gives.map fun _ => Keep.easy | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
theorem moves (x : Op T) : Gives (fun r => Moves ld lv s x r.2) (act C' ld lv s x) := by
  cases x
  case make => exact moves_make ..
  case deal => exact moves_deal ..
  case send => exact moves_send ..
  case close => exact moves_close ..
  case own i x =>
    cases x
    · exact .map fun _ => Keep.easy
    all_goals exact .any fun _ => .map fun _ => Keep.easy
  case draw m W x =>
    cases x
    case sig => exact .map fun _ => Keep.easy
    case m => exact .any fun _ => .map fun _ => Keep.easy
    all_goals exact .fail
  case take => exact .any fun _ => .any fun _ => .any fun _ => .map fun _ => ⟨Keep.easy, rfl⟩
  case star => exact .must fun c => .pure ⟨rfl, c.1, c.2.2⟩
  case tries =>
    refine .must fun c => ?_
    repeat' first
      | exact Gives.pure ⟨c, _, rfl⟩ | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
  all_goals
    change Gives (fun r : _ × Box' T => Keep s r.2) _
    simp only [act]
    repeat' first | exact Gives.pure Keep.easy | exact Gives.fail | exact Gives.map fun _ => Keep.easy | refine Gives.any fun _ => ?_ | refine Gives.ite (fun _ => ?_) fun _ => ?_
def Stepped (x : Op T) (s' : Box' T) : Prop :=
  s' = s ∨ (¬ s.lost ∧ ¬ s.won ∧ (s' = { s with lost := true } ∨ Moves ld lv s x s'))
theorem refuse_steps (x : Op T) : Leaves (fun r => Stepped ld lv s x r.2) (refuse C' ld lv s x) := by
  unfold refuse; split_ifs with c
  · exact .inl rfl
  · exact leaves_bind (moves C' ld lv s x) fun
      | none, _ => .inr ⟨fun e => c (.inl e), fun e => c (.inr e), .inl rfl⟩
      | some a, u => .inr ⟨fun e => c (.inl e), fun e => c (.inr e), .inr (u a rfl)⟩
theorem answer_steps (x : Op T) : Leaves (fun r => Stepped ld lv s x r.2) (answer C' ld lv x s) := by
  cases x
  case pub => exact leaves_map _ fun _ => .inl rfl
  all_goals exact refuse_steps ..
theorem Gives.all (p : Act T α) : Gives (fun _ => True) p := by
  have := leaves_bind (P' := fun o : Option α => ∀ a ∈ o, True) (leaves_true p.run) (f := Pure.pure) fun _ _ _ _ => trivial
  rwa [bind_pure] at this
theorem star_honest (a : Party G) : Gives (fun _ => Honest a) (starOf s a) := .must fun c => (Gives.all _).mono fun _ _ => c
theorem send_pair (a j W y) : Gives (fun _ => Honest a ∧ Honest j ∧ a < j) (act C' ld lv s (.send a j W y)) :=
  (star_honest s a).bind fun _ u => (star_honest s j).bind fun _ w => .any fun _ => .must fun c =>
    (Gives.all _).mono fun _ _ => ⟨u, w, c.1⟩
end Rime.Mldsa87.Keygen.Kem
