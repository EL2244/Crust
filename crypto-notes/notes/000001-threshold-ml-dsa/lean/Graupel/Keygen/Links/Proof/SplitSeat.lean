import Graupel.Keygen.Links.Statement.Wire
import Graupel.Keygen.Links.Proof.SplitBase
/-! # The calls of a party name that party, a peer and its session -/
noncomputable section
namespace Graupel.Keygen.Links.Split
open Classical Function Common Whole
open Common.Channels (Only leaves_bind)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {s : Λ.Name} {i : Party} {p : Seat Λ}

/-- A call of party i in the session s that links no keys. -/
def Fit (s : Λ.Name) (i : Party) : (Oracle ⊕ Stream) ⊕ Prim Λ → Prop
  | .inr (.link ..) => False
  | .inr (.pad k _ h _) | .inr (.vow k h _) => k = i ∧ h.1 = s
  | .inr (.tag k j _ h) | .inr (.test k j _ h _) | .inr (.point k j _ h) | .inr (.encrypt k j h _) | .inr (.decrypt k j h _) =>
    k = i ∧ j ≠ i ∧ h.1 = s
  | .inr (.stored k j n) => k = i ∧ j ≠ i ∧ n = s
  | _ => True
def Seated (s : Λ.Name) (p : Seat Λ) : Prop := p.hist.1 = s ∧ (24 ≤ p.round → p.dealt.1 = s)
theorem only_among {Q β : Type} {R : Q → Type} [Zero β] {G : Q → Prop} {q : Party → Prop} {f : Party → Prog Q R β}
    (h : ∀ j, q j → Only G (f j)) : Only G (among q f) := only_each fun j => only_ite (h j) fun _ => trivial
theorem only_prim {G} {x : Prim Λ} (h : G (.inr x)) : Only G (prim x) := ⟨h, fun _ => trivial⟩
theorem only_tagsTo (h : p.hist.1 = s) (e) : Only (Fit s p.me) (p.tagsTo N e) := only_among fun _ q => only_prim ⟨rfl, q.2, h⟩
theorem only_tested (h : p.hist.1 = s) (e t) : Only (Fit s p.me) (p.tested N e t) :=
  .map _ (only_each fun _ => only_ite (fun q => .map _ (only_prim ⟨rfl, q.2, h⟩)) fun _ => trivial)
theorem only_hear (h : p.hist.1 = s) (t x) : Only (Fit s p.me) (p.hear N t x) := by
  cases x with
  | digits => exact only_tested h ..
  | vows => exact .map _ (only_tested h ..)
  | openings =>
    refine (only_tested h ..).bind fun _ => .bind (only_each fun _ => ?_) fun _ => trivial
    exact only_ite (fun _ => .map _ (only_prim trivial)) fun _ => trivial
  | _ => trivial
theorem only_gather (h : p.dealt.1 = s) : Only (Fit s p.me) (p.gather T N) :=
  .map _ (only_among fun _ q => only_ite (fun _ => only_prim ⟨rfl, q.2, h⟩) fun _ => only_prim ⟨rfl, q.2, h⟩)
theorem only_speak (h : p.hist.1 = s) (ι) : Only (Fit s p.me) (p.speak T N ι) := by
  have pad (x) : Only (Fit s p.me) (used ι <$> prim (.pad p.me ι p.hist x)) := .map _ (only_prim ⟨rfl, h⟩)
  have tags (e) : Only (Fit s p.me) (Seat.tagsTo N { p with round := ι } e) := only_tagsTo (p := { p with round := ι }) h e
  unfold Seat.speak
  dsimp only
  split
  · refine only_ite (fun _ => .bind (only_prim trivial) fun _ => .bind (only_among fun _ q => ?_) fun _ => .bind (only_among fun _ q => ?_)
      fun _ => trivial) fun _ => trivial
    exacts [only_prim ⟨rfl, (Finset.mem_filter.1 q).2.2.1, h⟩, only_prim ⟨rfl, q.1.2, h⟩]
  · exact (pad _).bind fun _ => trivial
  · exact (pad _).bind fun _ => (tags _).bind fun _ => trivial
  · exact (pad _).bind fun _ => trivial
  · exact (only_prim ⟨rfl, h⟩).bind fun _ => (tags _).bind fun _ => trivial
  · exact (only_prim trivial).bind fun _ => (tags _).bind fun _ => trivial
  · exact (pad _).bind fun _ => trivial
theorem leaves_speak (ι) : Leaves (fun y => y.2.me = p.me ∧ y.2.hist = p.hist ∧ y.2.dealt = p.dealt ∧ y.2.round = ι) (p.speak T N ι) := by
  unfold Seat.speak
  dsimp only
  split
  · exact leaves_ite (fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl, rfl⟩
  all_goals first | exact leaves_bind _ fun _ => ⟨rfl, rfl, rfl, rfl⟩ | exact leaves_bind _ fun _ => leaves_bind _ fun _ => ⟨rfl, rfl, rfl, rfl⟩
theorem only_store (h : p.hist.1 = s) : Only (Fit s p.me) (p.store T N) := by
  refine .bind (only_among fun _ q => ?_) fun _ => .bind (only_prim ?_) fun _ => .bind (only_tagsTo h _) fun _ => trivial
  exacts [only_prim ⟨rfl, q.2, h⟩, trivial]

theorem reply_idle (h : p.round = 22) (x sealed tags) : p.step T N loads (.reply x sealed tags) = pure (none, none, p) := by
  have : p.view.take p.round ((x.cut N).reply 0 0 0 0 0) = none := by rw [h]; cases x <;> rfl
  simp only [Seat.step, this]
theorem only_reply (h : Seated s p) (x sealed tags) : Only (Fit s p.me) (p.step T N loads (.reply x sealed tags)) := by
  simp only [Seat.step]
  split
  · trivial
  refine (only_hear h.1 ..).bind fun _ => only_ite (fun _ => trivial) fun _ => only_ite
    (fun e => .bind (only_gather (h.2 (by omega))) fun y => ?_) fun _ => .bind (.pure _) fun y => ?_
  all_goals
    refine .bind (Only.via (fun _ _ => by exact ⟨trivial, fun _ => trivial⟩) (.all _)) fun v => only_ite (fun _ => trivial) fun _ => ?_
    exact only_ite (fun _ => .map _ (only_store (p := Seat.after { p with points := y } (x.cut N) sealed v) h.1)) fun _ =>
      .map _ (only_speak (p := Seat.after { p with points := y } (x.cut N) sealed v) h.1 _)
theorem Seated.after (h : Seated s p) (x sealed v) {q : Seat Λ} (e : q.hist = (p.after x sealed v).hist ∧ q.dealt = (p.after x sealed v).dealt ∧
    q.round = p.round + 1) : Seated s q := by
  refine ⟨e.1 ▸ h.1, fun l => e.2.1 ▸ ?_⟩
  simp only [Seat.after]
  split_ifs
  exacts [h.1, h.2 (by omega)]
theorem leaves_reply (h : Seated s p) (x sealed tags) : Leaves (fun y => y.2.2.me = p.me ∧ Seated s y.2.2) (p.step T N loads (.reply x sealed tags)) := by
  simp only [Seat.step]
  split
  · exact ⟨rfl, h⟩
  refine leaves_bind _ fun _ => leaves_ite (fun _ => ⟨rfl, h.1, nofun⟩) fun _ => leaves_ite (fun _ => leaves_bind _ fun y => ?_) fun _ => leaves_bind _ fun y => ?_
  all_goals
    refine leaves_bind _ fun v => leaves_ite (fun _ => ⟨rfl, h.1, nofun⟩) fun _ => leaves_ite (fun e => leaves_bind _ fun _ => ?_) fun _ => leaves_map ?_
    · exact ⟨rfl, Seated.after (p := { p with points := y }) h _ sealed v ⟨rfl, rfl, congrArg (· + 1) e.symm⟩⟩
    · exact leaves_imp (leaves_speak _) fun _ e => ⟨e.1, Seated.after (p := { p with points := y }) h _ sealed v e.2⟩

variable (T) in
/-- The draw of a party in round 23, and its seat after it. -/
def drawing (p : Seat Λ) (s : Λ.Name) : Steps Λ Draw := if p.me.val < T then masks <$> prim (.masks p.me s) else pure p.draw
def begun (p : Seat Λ) (h : Λ.Hist) (f : Draw) : Seat Λ := { p with hist := h, draw := f, round := 23 }
theorem step_begin (h : p.round = 22) (name past names keys) : p.step T N loads (.begin name past names keys) =
    prim (.link p.me names keys) >>= fun _ => drawing T p name >>= fun f => let q := begun p (name, past.map .inl) f
      (fun y => (some { padded := used 23 y }, none, q)) <$> prim (.pad p.me 23 q.hist (q.share T 23)) := by
  simp only [Seat.step, h, ne_eq, not_true, if_false, drawing, begun]
  refine congrArg _ (funext fun _ => ?_)
  split_ifs <;> simp only [Seat.speak, bind_map_left, bind_pure_comp, Functor.map_map, pure_bind]
theorem begin_idle (h : p.round ≠ 22) (name past names keys) : p.step T N loads (.begin name past names keys) = pure (none, none, p) := if_pos h
theorem only_drawing : Only (Fit s i) (drawing T p s) := only_ite (fun _ => .map _ (only_prim trivial)) fun _ => trivial
theorem seated_begun (h : Λ.Hist) (f) : Seated h.1 (begun p h f) := ⟨rfl, fun e => absurd e (show ¬ 24 ≤ 23 by decide)⟩
end Graupel.Keygen.Links.Split
