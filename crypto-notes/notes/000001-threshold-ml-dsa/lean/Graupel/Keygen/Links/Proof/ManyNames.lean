import Graupel.Keygen.Links.Statement.Many
import Graupel.Keygen.Links.Proof.ManyTools
/-! # A session reads the secret streams of its own name alone -/
noncomputable section
namespace Graupel.Keygen.Links.Many
open Classical Finset Function Common Common.Threshold Whole
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

/-! ## A step in parts -/
/-- The rest of a step, once the party holds the points y and the reply has moved the view to v. -/
def finish (T N : ℕ) (loads : Table → Prop) (s : Seat Λ) (p : Part) (sealed : Party → Point) (y : Point) (v : View) :
    Steps Λ (Option Message × Option Secrets × Seat Λ) :=
  let b := Seat.after { s with points := y } p sealed v
  if ¬ Seat.Passes T N loads { s with points := y } v s.round then pure (none, none, { s with round := 0 }) else
  if s.round = 31 then (fun y => (some y.1, some y.2, { b with round := 32 })) <$> b.store T N
  else (fun y => (some y.1, none, y.2)) <$> b.speak T N (s.round + 1)
theorem step_reply (s : Seat Λ) (p : Part) (sealed tags) : s.step T N loads (.reply p sealed tags) = pure (none, none, s) ∨
    ∃ next, s.view.take s.round ((p.cut N).reply 0 0 0 0 0) = some next ∧
    s.step T N loads (.reply p sealed tags) = s.hear N tags (p.cut N) >>= fun ok =>
      if ¬ ok then pure (none, none, { s with round := 0 }) else (if s.round = 28 then s.gather T N else pure s.points) >>= fun y =>
        (next.via fun z => (.ask (.inl z) .ret : Steps Λ _)) >>= finish T N loads s (p.cut N) sealed y := by
  rcases e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · exact .inl (by simp only [Seat.step, e])
  refine .inr ⟨next, rfl, ?_⟩
  simp only [Seat.step, e]
  refine congrArg _ (funext fun ok => congrArg _ ?_)
  split_ifs <;> rfl
theorem take_round {v : View} {ι : ℕ} {p : Part} {a b c d e next} (h : v.take ι (p.reply a b c d e) = some next) :
    23 ≤ ι ∧ ∀ r, p = .openings r → ι = 31 := by
  unfold View.take at h
  split at h <;> cases p <;> simp_all [Part.reply]

/-! ## Names -/
/-- The name of the session that an input holds. -/
def nameOf : Λ.Secret Λ.Name Λ.Hist → Λ.Name
  | .inl (_, _, _, .pad _ h) | .inl (_, _, _, .tag _ h) | .inr (.coinKey _ h _) => h.1
  | .inl (_, _, _, .point n _) | .inl (_, _, _, .encrypt n _) | .inl (_, _, _, .stored n) | .inr (.masks n _) | .inr (.errors n ..)
  | .inr (.opening n ..) => n
variable (n : Λ.Name)
def Under : Public ⊕ Λ.Secret Λ.Name Λ.Hist → Prop | .inl _ => True | .inr z => nameOf z = n
def Serves : (Oracle ⊕ Stream) ⊕ Prim Λ → Prop
  | .inr (.pad _ _ h _) | .inr (.tag _ _ _ h) | .inr (.test _ _ _ h _) | .inr (.point _ _ _ h) | .inr (.encrypt _ _ h _)
  | .inr (.decrypt _ _ h _) | .inr (.errors _ h) | .inr (.coinKey _ h _) | .inr (.vow _ h _) => h.1 = n
  | .inr (.stored _ _ m) | .inr (.masks _ m) => m = n
  | _ => True
/-- A party that has begun holds histories of the session n. -/
def Sits (s : Seat Λ) : Prop := (23 ≤ s.round → s.hist.1 = n) ∧ (24 ≤ s.round → s.dealt.1 = n)
variable {n}
theorem asks_among {Q β : Type} {R : Q → Type} [Zero β] {ok : Q → Prop} {p : Party → Prop} {f : Party → Prog Q R β}
    (h : ∀ j, Asks ok (f j)) : Asks ok (among p f) := asks_each fun j => Only.ite (fun _ => h j) fun _ => trivial
theorem under_stream (w : Ring Λ) (i j a b : Party) (x) (h : ∀ k, nameOf (.inl (k, a, b, x)) = n) :
    Asks (Under n) (w.stream C i j (a, b, x)) := Only.ite (fun _ => trivial) fun _ => ⟨h _, fun _ => trivial⟩
theorem under_share (w : Ring Λ) (i ι) {h : Λ.Hist} (e : h.1 = n) : Asks (Under n) (w.zeroShare N C i ι h) :=
  Asks.map (asks_among fun _ => Asks.map (under_stream _ _ _ _ _ _ fun _ => e))
theorem under_below (x) (w : Ring Λ) (e : Serves n x) : Asks (Under n) (below Λ N C x w) := by
  rcases x with z | x
  · exact ⟨trivial, fun _ => trivial⟩
  cases x with
  | link | reveal => trivial
  | pad => exact Asks.map (under_share _ _ _ e)
  | point i j sends => cases sends <;> exact Asks.map (under_stream _ _ _ _ _ _ fun _ => e)
  | masks | errors | coinKey | G => exact ⟨e, fun _ => trivial⟩
  | vow =>
    simp only [below, Ring.answer]; split
    · trivial
    · exact (under_share _ _ _ e).bind fun _ => ⟨e, fun _ => ⟨trivial, fun _ => trivial⟩⟩
  | _ => exact Asks.map (under_stream _ _ _ _ _ _ fun _ => e)

theorem serves (x : Prim Λ) (e : Serves n (.inr x)) : Asks (Serves n) (prim x) := ⟨e, fun _ => trivial⟩
variable {s : Seat Λ}
theorem serves_tags (e : s.hist.1 = n) (x) : Asks (Serves n) (s.tagsTo N x) := asks_among fun _ => serves _ e
theorem serves_tested (e : s.hist.1 = n) (x t) : Asks (Serves n) (s.tested N x t) :=
  Asks.map (asks_each fun _ => Only.ite (fun _ => Asks.map (serves _ e)) fun _ => trivial)
theorem serves_hear (e : s.hist.1 = n) (t p) : Asks (Serves n) (s.hear N t p) := by
  cases p with
  | digits => exact serves_tested e ..
  | vows => exact Asks.map (serves_tested e ..)
  | openings =>
    refine (serves_tested e ..).bind fun _ => Asks.bind (asks_each fun _ => Only.ite (fun _ => ?_) fun _ => trivial) fun _ => trivial
    exact Asks.map (serves (.G _) trivial)
  | _ => trivial
theorem serves_speak (e : s.hist.1 = n) (ι) :
    Only (Serves n) (fun y => y.2.round = ι ∧ y.2.hist = s.hist ∧ y.2.dealt = s.dealt) (s.speak T N ι) := by
  have tags (b : Seat Λ) (e : b.hist.1 = n) (x) := serves_tags (N := N) e x
  unfold Seat.speak; dsimp only; split <;> (try split_ifs) <;>
    repeat first
      | exact ⟨rfl, rfl, rfl⟩
      | refine Asks.bind (by first | exact serves _ e | exact Asks.map (serves _ e) | exact tags _ e _ | exact serves _ trivial
                                   | exact asks_among fun _ => serves _ e) fun _ => ?_
theorem serves_step (h : Sits n s) (o : Order Λ) (f : ∀ m a b c, o = .begin m a b c → m = n) :
    Only (Serves n) (fun y => Sits n y.2.2) (s.step T N loads o) := by
  have stop : Sits n { s with round := 0 } := ⟨nofun, nofun⟩
  cases o with
  | begin m past names keys =>
    obtain rfl := f _ _ _ _ rfl
    have speak (f : Draw) : Only (Serves m) (fun y => Sits m y.2.2) ((fun y => (some y.1, (none : Option Secrets), y.2)) <$>
        Seat.speak T N { s with hist := (m, past.map .inl), draw := f } 23) :=
      (serves_speak rfl 23).map fun y u => ⟨fun _ => congrArg _ u.2.1, fun l => absurd (u.1 ▸ l) (by decide)⟩
    unfold Seat.step; dsimp only
    refine Only.ite (fun _ => h) fun _ => (serves (.link ..) trivial).bind fun _ => Only.ite (fun _ => ?_) fun _ => speak _
    exact (serves (.masks ..) rfl).map.bind speak
  | reply p sealed tags =>
    rcases step_reply s p sealed tags with e | ⟨next, r, e⟩ <;> rw [e]
    · exact h
    have l := (take_round r).1; have a := h.1 l
    refine (serves_hear a ..).bind fun ok => Only.ite (fun _ => stop) fun _ => Asks.bind (Only.ite (fun u => ?_) fun _ => trivial) fun y =>
      Asks.bind ((asks_all next).via fun _ _ => ⟨trivial, fun _ => trivial⟩) fun v => Only.ite (fun _ => stop) fun _ => ?_
    · have d := h.2 (by omega)
      exact Asks.map (asks_among fun _ => Only.ite (fun _ => serves _ d) fun _ => serves _ d)
    have d : (Seat.after { s with points := y } (p.cut N) sealed v).dealt.1 = n := by
      simp only [Seat.after]; split_ifs; exacts [a, h.2 (by omega)]
    refine Only.ite (fun _ => Only.map (P := fun _ => True) ?_ fun _ _ => ⟨fun _ => a, fun _ => d⟩) fun _ =>
      (serves_speak (s := Seat.after { s with points := y } _ _ v) a _).map fun y u => ⟨fun _ => (congrArg _ u.2.1).trans a, fun _ => (congrArg _ u.2.2).trans d⟩
    refine Asks.bind (asks_among fun _ => serves (.stored ..) a) fun _ => Asks.bind (serves (.coinKey ..) a) fun _ => ?_
    exact Asks.bind (serves_tags (by exact a) _) fun _ => trivial

/-! ## The session -/
variable (n) in
def Seated (y : (wire Λ T N C loads F).S) : Prop := ∀ i, Sits n (y.1.1 i)
theorem under_answer (x : Call Λ T N F) (y : (wire Λ T N C loads F).S) (f : x.Fits n) (h : Seated n y) :
    Only (Under n) (fun r => Seated n r.2) ((wire Λ T N C loads F).answer x y) := by
  obtain ⟨⟨s, g, l⟩, w⟩ := y
  refine Only.map (Only.serve (P := fun r : _ × Floor Λ T N F => ∀ i, Sits n (r.2.1 i)) ?_ under_below w) fun _ u => u
  rcases x with x | z | x | ⟨i, o⟩
  · exact Only.ite (fun _ => Only.map ((asks_all _).via fun _ _ => ⟨trivial, fun _ => trivial⟩) fun _ _ => h) fun _ => h
  · exact ⟨trivial, fun _ => h⟩
  · exact ⟨trivial, fun _ => h⟩
  · refine Only.ite (fun _ => h) fun _ => (serves_step (h i) o ?_).map fun y u j => ?_
    · rintro m a b c rfl; exact f
    · rcases eq_or_ne j i with rfl | e
      · simpa using u
      · simpa [e] using h j
theorem public_last (f) (y : (wire Λ T N C loads F).S) : Asks (·.isLeft) ((wire Λ T N C loads F).last f y) :=
  Asks.map ((asks_all _).via fun _ _ => ⟨rfl, fun _ => trivial⟩)
end Graupel.Keygen.Links.Many
