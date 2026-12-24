import Graupel.Keygen.Links.Proof.ManyNames
/-! # In rounds 23 to 32 each stream of a pair names two parties of the committee -/
noncomputable section
namespace Graupel.Keygen.Links.Many
open Classical Finset Function Common Common.Threshold Whole
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

variable (N) in
def Apart : Public ⊕ Λ.Secret Λ.Name Λ.Hist → Prop | .inr (.inl (_, a, b, _)) => a.val < N ∧ Peer N a b | _ => True
variable (N) in
def Between : (Oracle ⊕ Stream) ⊕ Prim Λ → Prop
  | .inr (.pad i ..) | .inr (.vow i ..) => i.val < N
  | .inr (.tag i j ..) | .inr (.test i j ..) | .inr (.point i j ..) | .inr (.encrypt i j ..) | .inr (.decrypt i j ..)
  | .inr (.stored i j _) => i.val < N ∧ Peer N i j
  | _ => True
theorem asks_among' {Q β : Type} {R : Q → Type} [Zero β] {ok : Q → Prop} {p : Party → Prop} {f : Party → Prog Q R β}
    (h : ∀ j, p j → Asks ok (f j)) : Asks ok (among p f) := asks_each fun j => Only.ite (h j) fun _ => trivial
theorem peer_swap {i j : Party} (h : i.val < N ∧ Peer N i j) : j.val < N ∧ Peer N j i := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem peer_ends {i j : Party} (h : i.val < N ∧ Peer N i j) : (min i j).val < N ∧ Peer N (min i j) (max i j) := by
  rcases le_total i j with c | c
  · rwa [min_eq_left c, max_eq_right c]
  · rw [min_eq_right c, max_eq_left c]; exact peer_swap h
theorem apart_stream (w : Ring Λ) (i j : Party) {a b : Party} (x) (h : a.val < N ∧ Peer N a b) :
    Asks (Apart N) (w.stream C i j (a, b, x)) := Only.ite (fun _ => trivial) fun _ => ⟨h, fun _ => trivial⟩
theorem apart_share (w : Ring Λ) {i : Party} (ι h) (e : i.val < N) : Asks (Apart N) (w.zeroShare N C i ι h) :=
  Asks.map (asks_among' fun _ p => Asks.map (apart_stream _ _ _ _ (peer_ends ⟨e, p⟩)))
theorem apart_below (x) (w : Ring Λ) (e : Between N x) : Asks (Apart N) (below Λ N C x w) := by
  rcases x with z | x
  · exact ⟨trivial, fun _ => trivial⟩
  cases x with
  | link | reveal => trivial
  | pad => exact Asks.map (apart_share _ _ _ e)
  | point i j sends => cases sends; exacts [Asks.map (apart_stream _ _ _ _ (peer_swap e)), Asks.map (apart_stream _ _ _ _ e)]
  | masks | errors | coinKey | G => exact ⟨trivial, fun _ => trivial⟩
  | vow =>
    simp only [below, Ring.answer]; split
    · trivial
    · exact (apart_share _ _ _ e).bind fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
  | tag | encrypt => exact Asks.map (apart_stream _ _ _ _ e)
  | test | decrypt => exact Asks.map (apart_stream _ _ _ _ (peer_swap e))
  | stored => exact Asks.map (apart_stream _ _ _ _ (peer_ends e))

theorem between (x : Prim Λ) (e : Between N (.inr x)) : Asks (Between N) (prim x) := ⟨e, fun _ => trivial⟩
variable {s : Seat Λ}
theorem between_tags (e : s.me.val < N) (x) : Asks (Between N) (s.tagsTo N x) := asks_among' fun _ p => between _ ⟨e, p⟩
theorem between_tested (e : s.me.val < N) (x t) : Asks (Between N) (s.tested N x t) :=
  Asks.map (asks_each fun _ => Only.ite (fun p => Asks.map (between _ ⟨e, p⟩)) fun _ => trivial)
theorem between_hear (e : s.me.val < N) (t p) : Asks (Between N) (s.hear N t p) := by
  cases p with
  | digits => exact between_tested e ..
  | vows => exact Asks.map (between_tested e ..)
  | openings =>
    refine (between_tested e ..).bind fun _ => Asks.bind (asks_each fun _ => Only.ite (fun _ => ?_) fun _ => trivial) fun _ => trivial
    exact Asks.map (between (.G _) trivial)
  | _ => trivial
theorem between_speak (e : s.me.val < N) (ι) : Only (Between N) (fun y => y.2.me = s.me) (s.speak T N ι) := by
  have tags (b : Seat Λ) (e : b.me.val < N) (x) := between_tags (N := N) e x
  have next {j} (m : j ∈ follows T N s.me) : Peer N s.me j := let h := (mem_filter.1 m).2; ⟨h.1, h.2.1⟩
  unfold Seat.speak; dsimp only; split <;> (try split_ifs) <;>
    repeat first
      | exact rfl
      | refine Asks.bind (by first | exact between _ e | exact Asks.map (between _ e) | exact tags _ e _ | exact between _ trivial
                                   | exact asks_among' fun _ p => between _ ⟨e, next p⟩ | exact asks_among' fun _ p => between _ ⟨e, p.1⟩) fun _ => ?_
theorem between_step (hT : T ≤ N) (e : s.me.val < N) (o : Order Λ) : Only (Between N) (fun y => y.2.2.me = s.me) (s.step T N loads o) := by
  cases o with
  | begin m past names keys =>
    have speak (f : Draw) : Only (Between N) (fun y => y.2.2.me = s.me) ((fun y => (some y.1, (none : Option Secrets), y.2)) <$>
        Seat.speak T N { s with hist := (m, past.map .inl), draw := f } 23) := (between_speak (by exact e) 23).map fun _ => id
    unfold Seat.step; dsimp only
    refine Only.ite (fun _ => rfl) fun _ => (between (.link ..) trivial).bind fun _ => Only.ite (fun _ => ?_) fun _ => speak _
    exact (between (.masks ..) trivial).map.bind speak
  | reply p sealed tags =>
    rcases step_reply s p sealed tags with h | ⟨next, r, h⟩ <;> rw [h]
    · exact rfl
    refine (between_hear e ..).bind fun ok => Only.ite (fun _ => rfl) fun _ => Asks.bind (Only.ite (fun u => ?_) fun _ => trivial) fun y =>
      Asks.bind ((asks_all next).via fun _ _ => ⟨trivial, fun _ => trivial⟩) fun v => Only.ite (fun _ => rfl) fun _ => ?_
    · exact Asks.map (asks_among' fun _ p => Only.ite (fun _ => between _ ⟨e, p.1.trans_le hT, p.2⟩) fun _ => between _ ⟨e, p.1.trans_le hT, p.2⟩)
    refine Only.ite (fun _ => Only.map (P := fun _ => True) ?_ fun _ _ => rfl) fun _ =>
      (between_speak (s := Seat.after { s with points := y } _ _ v) e _).map fun _ => id
    refine Asks.bind (asks_among' fun _ p => between (.stored ..) ⟨e, p⟩) fun _ => Asks.bind (between (.coinKey ..) trivial) fun _ => ?_
    exact Asks.bind (between_tags (by exact e) _) fun _ => trivial
/-- Each party sits at its own place. -/
def Placed (y : (wire Λ T N C loads F).S) : Prop := ∀ i, (y.1.1 i).me = i
theorem apart_answer (hT : T ≤ N) (x : Call Λ T N F) (y : (wire Λ T N C loads F).S) (h : Placed y) :
    Only (Apart N) (fun r => Placed r.2) ((wire Λ T N C loads F).answer x y) := by
  obtain ⟨⟨s, g, l⟩, w⟩ := y
  refine Only.map (Only.serve (P := fun r : _ × Floor Λ T N F => ∀ i, (r.2.1 i).me = i) ?_ apart_below w) fun _ u => u
  rcases x with x | z | x | ⟨i, o⟩
  · exact Only.ite (fun _ => Only.map ((asks_all _).via fun _ _ => ⟨trivial, fun _ => trivial⟩) fun _ _ => h) fun _ => h
  · exact ⟨trivial, fun _ => h⟩
  · exact ⟨trivial, fun _ => h⟩
  · refine Only.ite (fun _ => h) fun m => (between_step hT ((h i).symm ▸ (mem_filter.1 (not_not.1 m)).2.1) o).map fun y u j => ?_
    rcases eq_or_ne j i with rfl | e
    · simpa using u.trans (h j)
    · simpa [e] using h j
end Graupel.Keygen.Links.Many
